/-
  scripts/proofdb/Extract.lean -- the extractor of the proof database (see scripts/proofdb/README.md).

  Run from `lean/`:  lake env lean --run scripts/proofdb/Extract.lean <RootModule | @rootsfile> <out.tsv>

  Walks the import closure of the root module through the compiled `.olean` files (one file at a time, no
  environment is loaded) and writes, for every constant of every module in the closure:

    M <tab> module <tab> import1 <tab> import2 ...
    D <tab> name <tab> kind <tab> module <tab> typeHash <tab> valueHash <tab> dep1 <tab> dep2 ...

  The dependencies are exactly the constants that `Lean.CollectAxioms.collect` (behind `#print axioms`)
  visits from this constant: statement and body for theorems, definitions and opaques; statement only for
  axioms, constructors and recursors; statement and constructors for inductives; nothing for the quotient
  primitives. The hashes are 64-bit structural hashes (`fullHash`; Lean's own `Expr.hash` is a 32-bit value);
  they detect changes and are not a security device. Nothing here is trusted: the database built from this file is checked against the kernel's
  own axiom messages (scripts/proofdb/build_db.py).
-/
import Lean
open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-- A 64-bit digest of a natural number from all its 64-bit pieces (Lean's `Expr.hash` reduces numerals mod
  `2^64`, so certificate numbers that differ only above `2^64` would otherwise hash alike). -/
def bigNatDigest (n : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 7
  let mut m := n
  while m > 0 do
    h := mixHash h (UInt64.ofNat (m % 18446744073709551616))
    m := m / 18446744073709551616
  return h

/-- **A 64-bit structural hash** of an expression. Lean's `Expr.hash` is a 32-bit value (the hash field of
  `Expr.Data`) and reduces numerals mod `2^64`; both caused collisions between different statements. Here every
  node is hashed with 64-bit mixing: constants by their name (`Name.hash`, 64 bits) and universe levels (Lean's
  `Level` hash), numerals
  by all their digits (`bigNatDigest`), strings by their content; binder names, binder information and metadata
  are ignored, so terms equal up to renaming of bound variables hash alike. Computed bottom-up with an explicit
  stack; each shared subterm (by pointer) is hashed once. -/
unsafe def fullHash (e : Expr) : UInt64 := Id.run do
  let mut memo : Std.HashMap USize UInt64 := {}
  let mut stack : Array (Expr × Bool) := #[(e, false)]
  let key (x : Expr) : USize := ptrAddrUnsafe x
  while h : stack.size > 0 do
    let (x, ready) := stack.back
    stack := stack.pop
    if memo.contains (key x) then continue
    let kids : Array Expr := match x with
      | .app f a => #[f, a]
      | .lam _ t b _ => #[t, b]
      | .forallE _ t b _ => #[t, b]
      | .letE _ t v b _ => #[t, v, b]
      | .mdata _ b => #[b]
      | .proj _ _ b => #[b]
      | _ => #[]
    if !ready && kids.any (fun k => !memo.contains (key k)) then
      stack := stack.push (x, true)
      for k in kids do
        unless memo.contains (key k) do stack := stack.push (k, false)
      continue
    let hk (k : Expr) : UInt64 := memo.getD (key k) 0
    let hx : UInt64 := match x with
      | .bvar i => mixHash 11 (UInt64.ofNat i)
      | .fvar f => mixHash 12 f.name.hash
      | .mvar m => mixHash 13 m.name.hash
      | .sort u => mixHash 14 (hash u)
      | .const n us => mixHash (mixHash 15 n.hash) (hash us)
      | .app f a => mixHash (mixHash 16 (hk f)) (hk a)
      | .lam _ t b _ => mixHash (mixHash 17 (hk t)) (hk b)
      | .forallE _ t b _ => mixHash (mixHash 18 (hk t)) (hk b)
      | .letE _ t v b _ => mixHash (mixHash (mixHash 19 (hk t)) (hk v)) (hk b)
      | .lit (.natVal n) => mixHash 20 (bigNatDigest n)
      | .lit (.strVal s) => mixHash 21 (hash s)
      | .mdata _ b => hk b
      | .proj s i b => mixHash (mixHash (mixHash 22 s.hash) (UInt64.ofNat i)) (hk b)
    memo := memo.insert (key x) hx
  return memo.getD (key e) 0

/-- The constants `CollectAxioms.collect` visits from `ci`, and the hash of the body if it is visited. -/
unsafe def depsOf (ci : ConstantInfo) : Array Name × UInt64 :=
  match ci with
  | .axiomInfo v => (v.type.getUsedConstants, 0)
  | .defnInfo v => (v.type.getUsedConstants ++ v.value.getUsedConstants, fullHash v.value)
  | .thmInfo v => (v.type.getUsedConstants ++ v.value.getUsedConstants, fullHash v.value)
  | .opaqueInfo v => (v.type.getUsedConstants ++ v.value.getUsedConstants, fullHash v.value)
  | .quotInfo _ => (#[], 0)
  | .ctorInfo v => (v.type.getUsedConstants, 0)
  | .recInfo v => (v.type.getUsedConstants, 0)
  | .inductInfo v => (v.type.getUsedConstants ++ v.ctors.toArray, 0)

def dedup (xs : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  for x in xs do
    unless seen.contains x do
      seen := seen.insert x
      out := out.push x
  return out

unsafe def main (args : List String) : IO Unit := do
  -- the roots: one module, or `@file` with one module name per line
  let roots : Array Name ←
    if args[0]!.startsWith "@" then
      pure (((← IO.FS.lines (args[0]!.drop 1).toString).filter (· ≠ "")).map String.toName)
    else pure #[args[0]!.toName]
  let outPath := args[1]!
  -- `--norec`: process exactly the listed modules (the driver extract_all.py walks the imports in batches,
  -- one process per batch, so that the memory of the regions is returned between batches)
  let recurse := !(args.drop 2).contains "--norec"
  initSearchPath (← findSysroot)
  let h ← IO.FS.Handle.mk outPath .write
  let mut todo : Array Name := roots
  let mut seen : NameSet := roots.foldl (fun s r => s.insert r) {}
  let mut nMods := 0
  let mut nConsts := 0
  while h0 : todo.size > 0 do
    let m := todo.back
    todo := todo.pop
    let path ← findOLean m
    -- Modules compiled with the module system keep their complete kernel constants (theorem bodies included)
    -- in the `.olean.private` part; the public `.olean` exports theorems without bodies. Read all parts then.
    let priv := path.addExtension "private"
    let md ← if (← priv.pathExists) then do
        let parts ← readModuleDataParts #[path, path.addExtension "server", priv]
        match parts.back? with
        | some p => pure p.1
        | none => throw (IO.userError s!"no module data in {path}")
      else do
        let (md, _) ← readModuleData path
        pure md
    -- copy the import names out of the module's memory region before it is freed
    let imps : Array String := md.imports.map (fun i => toString i.module)
    h.putStrLn ("M\t" ++ toString m ++ String.join (imps.toList.map (fun i => "\t" ++ i)))
    for ci in md.constants do
      let (ds, vh) := depsOf ci
      let ds := dedup ds
      h.putStrLn ("D\t" ++ toString ci.name ++ "\t" ++ kindOf ci ++ "\t" ++ toString m ++ "\t" ++
        toString (fullHash ci.type) ++ "\t" ++ toString vh ++ String.join (ds.toList.map (fun d => "\t" ++ toString d)))
      nConsts := nConsts + 1
    -- The regions are not freed: freeing one while objects read from it are still referenced crashed (2026-11-15).
    if recurse then
      for i in imps do
        let n := i.toName
        unless seen.contains n do
          seen := seen.insert n
          todo := todo.push n
    nMods := nMods + 1
  h.flush
  IO.println s!"modules {nMods}, constants {nConsts}"

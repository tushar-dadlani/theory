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
  primitives. The hashes are Lean's structural `Expr.hash` (64 bits) mixed with the full value of every numeral
  `≥ 2^64` (`fullHash`); they detect changes and are not a security device. Nothing here is trusted: the database built from this file is checked against the kernel's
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

/-- `Expr.hash` mixed with the full values of the numerals `≥ 2^64` in the expression, in a fixed traversal order.
  Shared subterms are visited once (pointer set); the traversal uses an explicit work list. -/
unsafe def fullHash (e : Expr) : UInt64 := Id.run do
  let mut acc : UInt64 := e.hash
  let mut seen : PtrSet Expr := mkPtrSet
  let mut work : Array Expr := #[e]
  while h : work.size > 0 do
    let x := work.back
    work := work.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .lit (.natVal n) => if n ≥ 18446744073709551616 then acc := mixHash acc (bigNatDigest n)
    | .app f a => work := (work.push a).push f
    | .lam _ t b _ => work := (work.push b).push t
    | .forallE _ t b _ => work := (work.push b).push t
    | .letE _ t v b _ => work := ((work.push b).push v).push t
    | .mdata _ b => work := work.push b
    | .proj _ _ b => work := work.push b
    | _ => pure ()
  return acc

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

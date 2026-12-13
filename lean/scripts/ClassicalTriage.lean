/-
  scripts/ClassicalTriage.lean -- classical entry points of the `Classical.choice` headlines.

  Not part of the build (it only reads oleans; nothing here is a theorem). Driven by
  `scripts/classical_triage.py`, which writes the inputs and turns the output into
  `docs/constructive/classical_triage.tsv`. Inputs (environment variables):

      HEADLINES  file, one fully qualified declaration name per line
      MODULES    file, one module name per line: the modules to import (e.g. the Audit modules
                 holding the guards of HEADLINES; they import the source modules)
      OUT        output file
      OPAQUE     optional, comma-separated module prefixes assumed choice-free (see `isOpaque`)
      SCAN       optional; if set, also emit the `S` records below

  Output, one record per headline (tab-separated, first field the record kind):

      H  <decl> <module> <usesChoice 0|1>      headline; `M <decl>` if it is not in the env
      G  <gateway> <module>                    proof+statement entry point (kind (a) below)
      T  <gateway> <module>                    entry point reached from the STATEMENT alone
      K  <classical const> <TDLean const>      kind (b): a TDLean constant in the closure that
                                               refers directly to a `Classical.*` constant
      S  <TDLean const> <module> <targets>     (SCAN only) every TDLean constant in the env that
                                               refers directly to one of `scanTargets`

  How to run (compiled: the interpreter is far too slow on the larger closures; see
  docs/constructive/README.md for the capped `systemd-run` wrapper the machine requires):

      lake env lean -c /tmp/triage.c scripts/ClassicalTriage.lean
      leanc -O3 -rdynamic /tmp/triage.c -o /tmp/triage      # -rdynamic: imported [init] decls
      HEADLINES=h.txt MODULES=m.txt OUT=out.txt lake env /tmp/triage

  (a) A *gateway* (entry point) is a non-TDLean constant (mathlib, Batteries, core) that is
      referenced DIRECTLY by a TDLean constant in the headline's dependency closure and that itself
      depends on `Classical.choice` (same definition as `scripts/ChoiceGateways.lean`).
  (b) Direct uses of `Classical.*` (em, choice, choose, propDecidable, dec, byContradiction,
      byCases, ...) inside TDLean constants: these are also gateways in (a), the K record names
      the TDLean constant that uses them (one user per classical constant, first found).

  "TDLean constant" = defined in a module whose root is `TDLean` (the `RVZ*` namespaces live in
  `TDLean/Audit/` modules, so the module test covers them). Auxiliary constants (`_proof_`, `match_`, `eq_1`, ...) of TDLean modules count as
  TDLean constants, so `by_cases`/`classical`/`decide` inside a TDLean proof show up as their
  library gateway (`Classical.propDecidable`, `instDecidableEqOfFintype`-style instances, ...).
-/
import Lean

open Lean

namespace ClassicalTriage

/-- The constants a declaration depends on, as `#print axioms` (`Lean.CollectAxioms`) sees them:
  type and value; for an inductive also its constructors' types (an inductive's own type is just
  a sort, so e.g. mathlib's `Real` reaches `CauSeq` only through `Real.ofCauchy`); a constructor
  or recursor depends on its inductive. Constructors are folded into their inductive so that the
  only cycles left in this graph are mutual/nested inductives. -/
def refsOf (env : Environment) (ci : ConstantInfo) : Array Name :=
  match ci with
  | .inductInfo v =>
    v.ctors.foldl (init := ci.type.getUsedConstants ++ v.all.toArray) fun acc c =>
      match env.find? c with
      | some cc => acc ++ cc.type.getUsedConstants
      | none => acc
  | .ctorInfo v => #[v.induct]
  | .recInfo v => ci.type.getUsedConstants ++ v.all.toArray
  | _ => ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

def isInternal (env : Environment) (n : Name) : Bool :=
  (moduleOf env n).getRoot == `TDLean

/-- Module prefixes treated as choice-free without walking them (env `OPAQUE`, comma-separated,
  e.g. `TDLean.Constructive,TDLean.PureReal`). Sound only for towers whose audit policy forbids
  `Classical.choice` (Constructive: at most propext/Quot.sound; PureReal: no axioms); it skips
  their large certificate terms. Off by default. -/
initialize opaqueRef : IO.Ref (Array Name) ← IO.mkRef #[]

def isOpaque (env : Environment) (n : Name) : IO Bool := do
  let ps ← opaqueRef.get
  if ps.isEmpty then return false
  let m := moduleOf env n
  return ps.any (·.isPrefixOf m)

def isClassical (n : Name) : Bool := n.getRoot == `Classical

/-- Mutable memo tables, in `IO.Ref`s updated with `modify` (so the hash maps stay unshared and
  are updated in place). `adj` caches, per TDLean constant, its TDLean children, its direct
  references to choice-dependent library constants (gateways) and to `Classical.*`; the per-headline
  closure is then a plain graph search over these cached arrays. -/
structure Memo where
  choice : IO.Ref (Std.HashMap Name Bool)
  adj : IO.Ref (Std.HashMap Name (Array Name × Array Name × Array Name))

/-- Does `n` depend on `Classical.choice`? Memoised over the whole environment. -/
partial def usesChoice (env : Environment) (m : Memo) (n : Name) : IO Bool := do
  if let some b := (← m.choice.get)[n]? then return b
  if n == ``Classical.choice then
    m.choice.modify (·.insert n true); return true
  m.choice.modify (·.insert n false)  -- cycle guard (mutual/nested inductives)
  if ← isOpaque env n then return false
  let b ← match env.find? n with
    | none => pure false
    | some ci => (refsOf env ci).anyM fun r => if r == n then pure false else usesChoice env m r
  m.choice.modify (·.insert n b)
  return b

def adjOf (env : Environment) (m : Memo) (n : Name) : IO (Array Name × Array Name × Array Name) := do
  if let some e := (← m.adj.get)[n]? then return e
  let mut kids := #[]
  let mut gws := #[]
  let mut cls := #[]
  unless ← isOpaque env n do
    if let some ci := env.find? n then
      for r in refsOf env ci do
        if r == n then continue
        if isInternal env r then kids := kids.push r
        else
          if isClassical r then cls := cls.push r
          if ← usesChoice env m r then gws := gws.push r
  let e := (kids, gws, cls)
  m.adj.modify (·.insert n e)
  return e

/-- Gateways and direct classical uses (with one TDLean user each) reachable from the TDLean
  constants `roots` through TDLean constants. -/
def closure (env : Environment) (m : Memo) (roots : Array Name) :
    IO (Std.HashSet Name × Std.HashMap Name Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  let mut gws : Std.HashSet Name := {}
  let mut cls : Std.HashMap Name Name := {}
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let (kids, gs, cs) ← adjOf env m n
    for g in gs do gws := gws.insert g
    for c in cs do
      unless cls.contains c do cls := cls.insert c n
    for k in kids do
      unless seen.contains k do stack := stack.push k
  return (gws, cls)

/-- Constants whose direct use is recorded by the `SCAN` pass. -/
def scanTargets : List Name :=
  [`Real.decidableLT, `Real.decidableLE, `Real.decidableEq, `Complex.instDecidableEq, `limUnder,
   `lim, ``Classical.choose, ``Classical.epsilon, ``Classical.choice, ``Classical.indefiniteDescription,
   `Exists.choose, `Function.invFun, `Set.ncard, ``Classical.propDecidable, ``Classical.em,
   ``Classical.byContradiction, ``Classical.byCases, `Classical.dec, `Classical.decEq,
   `Classical.decPred, `Classical.decRel]

def run : IO Unit := do
  let some hp ← IO.getEnv "HEADLINES" | throw (IO.userError "set HEADLINES")
  let some mp ← IO.getEnv "MODULES" | throw (IO.userError "set MODULES")
  let some op ← IO.getEnv "OUT" | throw (IO.userError "set OUT")
  let names := (← IO.FS.lines hp).filter (· ≠ "") |>.map String.toName
  let mods := (← IO.FS.lines mp).filter (· ≠ "") |>.map fun m => ({ module := m.toName } : Import)
  if let some o ← IO.getEnv "OPAQUE" then
    opaqueRef.set ((o.splitOn ",").filter (· ≠ "") |>.map String.toName |>.toArray)
  initSearchPath (← findSysroot)
  let env ← importModules mods {} (loadExts := true)
  let m : Memo := { choice := ← IO.mkRef {}, adj := ← IO.mkRef {} }
  let h ← IO.FS.Handle.mk op .write
  let t0 ← IO.monoMsNow
  IO.eprintln s!"imported {mods.size} modules"
  for n in names do
    IO.eprintln s!"{(← IO.monoMsNow) - t0} ms: {n}"
    let some ci := env.find? n | do h.putStrLn s!"M\t{n}"; continue
    let c ← usesChoice env m n
    h.putStrLn s!"H\t{n}\t{moduleOf env n}\t{if c then 1 else 0}"
    if c then
      let (gs, cls) ← closure env m #[n]
      for g in gs do h.putStrLn s!"G\t{g}\t{moduleOf env g}"
      for (k, u) in cls do h.putStrLn s!"K\t{k}\t{u}"
      -- statement level: the constants of the type only
      let tys := ci.type.getUsedConstants
      let (ts, _) ← closure env m (tys.filter (isInternal env))
      let mut ts := ts
      for r in tys do
        unless isInternal env r do
          if ← usesChoice env m r then ts := ts.insert r
      for g in ts do h.putStrLn s!"T\t{g}\t{moduleOf env g}"
    h.flush
  -- SCAN=1: also list every TDLean constant in the environment that refers DIRECTLY to one of
  -- the classical principles / choice operators / undecidable tests below (one `S` record each).
  if (← IO.getEnv "SCAN").isSome then
    for (n, ci) in env.constants.map₁ do
      unless isInternal env n do continue
      if ← isOpaque env n then continue  -- OPAQUE towers are choice-free by their audit policy
      let hits := (refsOf env ci).filter (scanTargets.contains ·)
      unless hits.isEmpty do
        h.putStrLn s!"S\t{n}\t{moduleOf env n}\t{",".intercalate (hits.toList.eraseDups.map toString)}"
    h.flush

end ClassicalTriage

/-- Entry point when compiled (`lean -c` + `leanc`, see the header). `lake env lean --run` also
  works but is much slower on the large closures. -/
def main : IO Unit := ClassicalTriage.run

/-
  scripts/ChoiceGateways.lean -- where does `Classical.choice` enter TDLean?

  Not part of the build. Run through `scripts/choice_report.py`, which writes the headline list
  to `HEADLINES` (one fully qualified name per line, from the `#guard_msgs` axiom guards) and
  reads the output file `OUT` (set `ROOT=<module>` to load one module instead of all of TDLean):

      H <headline> <module> <usesChoice:0|1>
      G <gateway>  <module of gateway>          (one line per gateway of the headline above)
      T <gateway>  <module of gateway>          (gateways reached from the STATEMENT alone)

  A `T` line means the statement itself (its type, through TDLean definitions it mentions)
  depends on `Classical.choice`: no change of proof can remove it, only a restatement.

  A *gateway* of a headline is a constant defined outside TDLean (mathlib, Batteries, Lean core)
  that is referenced DIRECTLY by a TDLean constant in the headline's dependency closure and that
  itself depends on `Classical.choice`. Replacing (or avoiding) every gateway of a headline is
  exactly what it takes to make that headline choice-free without touching library code.
-/
import TDLean

open Lean

/-- Does `n` depend on `Classical.choice`? Memoised over the whole environment. -/
partial def usesChoice (env : Environment) (n : Name) : StateM (Std.HashMap Name Bool) Bool := do
  if let some b := (← get)[n]? then return b
  if n == ``Classical.choice then
    modify (·.insert n true); return true
  modify (·.insert n false)  -- guards against cycles through mutual definitions
  let b ← match env.find? n with
    | none => pure false
    | some ci =>
      let refs := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      refs.anyM (usesChoice env)
  modify (·.insert n b)
  return b

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

def isInternal (env : Environment) (n : Name) : Bool :=
  (moduleOf env n).getRoot == `TDLean

structure Memo where
  choice : Std.HashMap Name Bool := {}
  gw : Std.HashMap Name (Array Name) := {}

/-- The gateways reachable from `n` through TDLean-internal constants: external constants
  referenced directly by internal code that depend on `Classical.choice`. Memoised per constant,
  so shared lemmas are walked once. -/
partial def gateways (env : Environment) (n : Name) : StateM Memo (Array Name) := do
  if let some g := (← get).gw[n]? then return g
  modify fun m => { m with gw := m.gw.insert n #[] }  -- cycle guard
  let some ci := env.find? n | return #[]
  let refs := ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
  let mut out : Std.HashSet Name := {}
  for r in refs do
    if r == n then continue
    if isInternal env r then
      for g in ← gateways env r do out := out.insert g
    else
      let memo := (← get).choice
      let (c, memo') := (usesChoice env r).run memo
      modify fun m => { m with choice := memo' }
      if c then out := out.insert r
  let arr := out.toArray
  modify fun m => { m with gw := m.gw.insert n arr }
  return arr

def main : IO Unit := do
  let headlinesPath ← IO.getEnv "HEADLINES"
  let outPath ← IO.getEnv "OUT"
  let some headlinesPath := headlinesPath | throw (IO.userError "set HEADLINES")
  let some outPath := outPath | throw (IO.userError "set OUT")
  let names := (← IO.FS.lines headlinesPath).filter (· ≠ "") |>.map String.toName
  initSearchPath (← findSysroot)
  -- ROOT (optional): import only this module instead of all of TDLean (faster spot checks)
  let root := ((← IO.getEnv "ROOT").getD "TDLean").toName
  let env ← importModules #[{ module := root }] {} (loadExts := true)
  let mut memo : Memo := {}
  let h ← IO.FS.Handle.mk outPath .write
  for n in names do
    if env.find? n |>.isNone then
      h.putStrLn s!"M {n}"; continue
    let (c, choice') := (usesChoice env n).run memo.choice
    memo := { memo with choice := choice' }
    h.putStrLn s!"H {n} {moduleOf env n} {if c then 1 else 0}"
    if c then
      let (gs, memo') := (gateways env n).run memo
      memo := memo'
      for g in gs do
        h.putStrLn s!"G {g} {moduleOf env g}"
      -- statement-level gateways: start from the constants of the type only
      let some ci := env.find? n | continue
      let mut ts : Std.HashSet Name := {}
      for r in ci.type.getUsedConstants do
        if isInternal env r then
          let (g, memo') := (gateways env r).run memo
          memo := memo'
          for x in g do ts := ts.insert x
        else
          let (c, choice') := (usesChoice env r).run memo.choice
          memo := { memo with choice := choice' }
          if c then ts := ts.insert r
      for g in ts do
        h.putStrLn s!"T {g} {moduleOf env g}"
    h.flush

#eval main

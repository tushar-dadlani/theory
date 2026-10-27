/-
  TDLean.Audit.ConstructiveWave515 -- axiom guards for: Selberg D15 — diagonal weights are the terms of S(eps).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWmatch

/-! ### Selberg D15 — diagonal weights are the terms of S(eps)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lnat_LG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_LG

/-- info: 'TDLean.Constructive.Cx.w_match_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w_match_gen

/-- info: 'TDLean.Constructive.Cx.w_match0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w_match0

/-- info: 'TDLean.Constructive.Cx.w_matchε' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w_matchε


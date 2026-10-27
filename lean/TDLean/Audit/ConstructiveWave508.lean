/-
  TDLean.Audit.ConstructiveWave508 -- axiom guards for: Selberg D8 — the terms of |K|^2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPairT

/-! ### Selberg D8 — the terms of |K|^2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tm4_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm4_line

/-- info: 'TDLean.Constructive.Cx.pair_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pair_prod

/-- info: 'TDLean.Constructive.Cx.ibp_bd_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ibp_bd_gen

/-- info: 'TDLean.Constructive.Cx.wv_eE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wv_eE


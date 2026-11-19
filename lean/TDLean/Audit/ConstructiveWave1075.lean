/-
  TDLean.Audit.ConstructiveWave1075 -- axiom guards for: γ(0) ≥ 1 and the reduction to positivity of γ(n), n ≥ 1 (jg_gam0, jensen_rh_of0); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgPos0

/-! ### W1075

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jg_jq_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_jq_line

/-- info: 'TDLean.Constructive.Cx.jg_mom0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_mom0

/-- info: 'TDLean.Constructive.Cx.jg_jM0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_jM0

/-- info: 'TDLean.Constructive.Cx.jg_gam0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_gam0_alg

/-- info: 'TDLean.Constructive.Cx.jg_gam0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_gam0

/-- info: 'TDLean.Constructive.Cx.jensen_rh_of0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jensen_rh_of0

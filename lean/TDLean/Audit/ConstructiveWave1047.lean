/-
  TDLean.Audit.ConstructiveWave1047 -- axiom guards for: the composition φ(z) = ξ(1/(1−z)) with an exact remainder (lp_err, lp_comp); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiComp

/-! ### W1047

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lp_esum_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_esum_add

/-- info: 'TDLean.Constructive.Cx.lp_esum_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_esum_mul

/-- info: 'TDLean.Constructive.Cx.lp_esum_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_esum_neg

/-- info: 'TDLean.Constructive.Cx.lp_esum_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_esum_congr

/-- info: 'TDLean.Constructive.Cx.lp_esum_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_esum_norm

/-- info: 'TDLean.Constructive.Cx.lp_ofR_liSum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_ofR_liSum

/-- info: 'TDLean.Constructive.Cx.liSum_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_le_of

/-- info: 'TDLean.Constructive.Cx.lpP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpP

/-- info: 'TDLean.Constructive.Cx.lp_bin_cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_bin_cx

/-- info: 'TDLean.Constructive.Cx.lp_Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_Q

/-- info: 'TDLean.Constructive.Cx.lp_diag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_diag

/-- info: 'TDLean.Constructive.Cx.lp_zv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_zv

/-- info: 'TDLean.Constructive.Cx.lp_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_T

/-- info: 'TDLean.Constructive.Cx.lpEs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpEs

/-- info: 'TDLean.Constructive.Cx.lp_ofR_cPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_ofR_cPhi

/-- info: 'TDLean.Constructive.Cx.lp_alg_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_alg_sum

/-- info: 'TDLean.Constructive.Cx.lp_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_err

/-- info: 'TDLean.Constructive.Cx.lpp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpp

/-- info: 'TDLean.Constructive.Cx.lpp_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpp_nonneg

/-- info: 'TDLean.Constructive.Cx.lp_P_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_P_bd

/-- info: 'TDLean.Constructive.Cx.lp_bterm_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_bterm_nonneg

/-- info: 'TDLean.Constructive.Cx.lp_wsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_wsum

/-- info: 'TDLean.Constructive.Cx.lp_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_comp

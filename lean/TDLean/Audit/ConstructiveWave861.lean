/-
  TDLean.Audit.ConstructiveWave861 -- axiom guards for: one prime term on the right edge of the Weil contour, with certified signs of log n + k (prime_line, lnat_signs); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPrime

/-! ### W861

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hl_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hl_loc

/-- info: 'TDLean.Constructive.Cx.hl_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hl_dec

/-- info: 'TDLean.Constructive.Cx.two_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_abs

/-- info: 'TDLean.Constructive.Cx.locuc_sc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_sc2

/-- info: 'TDLean.Constructive.Cx.decay_sc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decay_sc2

/-- info: 'TDLean.Constructive.Cx.rE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE

/-- info: 'TDLean.Constructive.Cx.tfW_rE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_rE

/-- info: 'TDLean.Constructive.Cx.npow_rE_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_rE_alg

/-- info: 'TDLean.Constructive.Cx.npow_rE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_rE

/-- info: 'TDLean.Constructive.Cx.wP_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wP_point

/-- info: 'TDLean.Constructive.Cx.e_ge2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_ge2

/-- info: 'TDLean.Constructive.Cx.e_le3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_le3

/-- info: 'TDLean.Constructive.Cx.e2_ge7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e2_ge7

/-- info: 'TDLean.Constructive.Cx.e2_le8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e2_le8

/-- info: 'TDLean.Constructive.Cx.lnat_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_le_of

/-- info: 'TDLean.Constructive.Cx.lnat_ge_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_ge_of

/-- info: 'TDLean.Constructive.Cx.sgn_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgn_pos

/-- info: 'TDLean.Constructive.Cx.sgn_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgn_neg

/-- info: 'TDLean.Constructive.Cx.shift_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_ge

/-- info: 'TDLean.Constructive.Cx.shift_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_le

/-- info: 'TDLean.Constructive.Cx.lnat_signs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_signs

/-- info: 'TDLean.Constructive.Cx.lnat_absB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_absB

/-- info: 'TDLean.Constructive.Cx.prime_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prime_line

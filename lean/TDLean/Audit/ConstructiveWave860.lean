/-
  TDLean.Audit.ConstructiveWave860 -- axiom guards for: the symmetry of the Weil contour: evenness of the test weight and ∮ tfW·ξ′/ξ = 2·(bottom + right) (tfH_even, wFh_odd, rint_odd, windh_sym); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilSym

/-! ### W860

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tfa_odd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfa_odd

/-- info: 'TDLean.Constructive.Cx.pow_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_m1

/-- info: 'TDLean.Constructive.Cx.nat_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nat_parity

/-- info: 'TDLean.Constructive.Cx.tfc_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfc_sign

/-- info: 'TDLean.Constructive.Cx.norm_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_m1

/-- info: 'TDLean.Constructive.Cx.tfS_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_even

/-- info: 'TDLean.Constructive.Cx.tfH_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfH_even

/-- info: 'TDLean.Constructive.Cx.tfW_refl_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_refl_alg

/-- info: 'TDLean.Constructive.Cx.tfW_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_refl

/-- info: 'TDLean.Constructive.Cx.wFh_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh_odd

/-- info: 'TDLean.Constructive.Cx.uci_reflc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_reflc

/-- info: 'TDLean.Constructive.Cx.wsub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsub_le

/-- info: 'TDLean.Constructive.Cx.negneg_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negneg_c

/-- info: 'TDLean.Constructive.Cx.hfQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hfQ

/-- info: 'TDLean.Constructive.Cx.hfQ_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hfQ_abs

/-- info: 'TDLean.Constructive.Cx.refl_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_pt

/-- info: 'TDLean.Constructive.Cx.rint_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_odd

/-- info: 'TDLean.Constructive.Cx.windh_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_sym

/-
  TDLean.Audit.ConstructiveWave573 -- axiom guards for: W573: the sign of Xi(t) from the certificates; the sixth zero.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhaseHalf31
import TDLean.Constructive.CxZSign
import TDLean.Constructive.CxZetaHalf31
import TDLean.Constructive.CxZetaZero30

/-! ### W573: the sign of Xi(t) from the certificates; the sixth zero

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cos_lip1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_lip1

/-- info: 'TDLean.Constructive.Cx.cos_near1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_near1

/-- info: 'TDLean.Constructive.Cx.ivMul_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivMul_lo

/-- info: 'TDLean.Constructive.Cx.ivMul_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivMul_hi

/-- info: 'TDLean.Constructive.Cx.phX_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phX_box

/-- info: 'TDLean.Constructive.Cx.xi_nonpos_of_boxes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_nonpos_of_boxes

/-- info: 'TDLean.Constructive.Cx.xi_nonneg_of_boxes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_nonneg_of_boxes

/-- info: 'TDLean.Constructive.Cx.zeta_half31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half31

/-- info: 'TDLean.Constructive.Cx.phase_half31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half31

/-- info: 'TDLean.Constructive.Cx.xi30_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi30_nonpos

/-- info: 'TDLean.Constructive.Cx.xi31_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi31_nonneg

/-- info: 'TDLean.Constructive.Cx.zeta_zero_30_31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_30_31


/-
  TDLean.Audit.ConstructiveWave832 -- axiom guards for: Θ ≤ σ as a cut statement and its links with zero-free half-planes (ThetaLe, zfh_thetaLe, thetaLe_nozero, mono_thetaLe); Move 8

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQuasiTheta

/-! ### W832

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ThetaLe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ThetaLe

/-- info: 'TDLean.Constructive.Cx.NoZeroQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.NoZeroQ

/-- info: 'TDLean.Constructive.Cx.gq_xi_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gq_xi_far

/-- info: 'TDLean.Constructive.Cx.gq_quarter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gq_quarter

/-- info: 'TDLean.Constructive.Cx.gq_double' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gq_double

/-- info: 'TDLean.Constructive.Cx.gq_no_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gq_no_right

/-- info: 'TDLean.Constructive.Cx.zfh_thetaLe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfh_thetaLe

/-- info: 'TDLean.Constructive.Cx.mono_thetaLe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_thetaLe

/-- info: 'TDLean.Constructive.Cx.mcv_re_lowQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_re_lowQ

/-- info: 'TDLean.Constructive.Cx.thetaLe_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaLe_nozero

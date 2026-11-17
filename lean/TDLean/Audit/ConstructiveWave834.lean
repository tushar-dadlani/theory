/-
  TDLean.Audit.ConstructiveWave834 -- axiom guards for: the quasi-RH ladder QLadder σ: zero-free, Θ ≤ σ, certificates, Mertens and ψ rungs equivalent at every rational σ ∈ [½,1); qladder_half_iff_rh; Move 8

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQuasiLadder

/-! ### W834

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.CertRung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertRung

/-- info: 'TDLean.Constructive.Cx.MertensRung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MertensRung

/-- info: 'TDLean.Constructive.Cx.PSRung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PSRung

/-- info: 'TDLean.Constructive.Cx.QLadder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QLadder

/-- info: 'TDLean.Constructive.Cx.q_le_of_not_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_le_of_not_lt

/-- info: 'TDLean.Constructive.Cx.q_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_mid

/-- info: 'TDLean.Constructive.Cx.beyond_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.beyond_one

/-- info: 'TDLean.Constructive.Cx.q_half_lt_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_half_lt_rat

/-- info: 'TDLean.Constructive.Cx.thetaLe_iff_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaLe_iff_cert

/-- info: 'TDLean.Constructive.Cx.rung_margin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rung_margin

/-- info: 'TDLean.Constructive.Cx.mertensRung_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertensRung_zfhpU

/-- info: 'TDLean.Constructive.Cx.psRung_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psRung_zfhpU

/-- info: 'TDLean.Constructive.Cx.zfhpU_mertensRung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhpU_mertensRung

/-- info: 'TDLean.Constructive.Cx.zfhpU_psRung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhpU_psRung

/-- info: 'TDLean.Constructive.Cx.qladder_of_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_zfhpU

/-- info: 'TDLean.Constructive.Cx.qladder_of_zfhp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_zfhp

/-- info: 'TDLean.Constructive.Cx.qladder_of_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_nozero

/-- info: 'TDLean.Constructive.Cx.qladder_of_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_theta

/-- info: 'TDLean.Constructive.Cx.qladder_of_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_cert

/-- info: 'TDLean.Constructive.Cx.qladder_of_mertens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_mertens

/-- info: 'TDLean.Constructive.Cx.qladder_of_ps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_ps

/-- info: 'TDLean.Constructive.Cx.qladder_of_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_mono

/-- info: 'TDLean.Constructive.Cx.qladder_iff_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_iff_zfhpU

/-- info: 'TDLean.Constructive.Cx.qladder_iff_zfhp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_iff_zfhp

/-- info: 'TDLean.Constructive.Cx.qladder_iff_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_iff_nozero

/-- info: 'TDLean.Constructive.Cx.qladder_iff_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_iff_theta

/-- info: 'TDLean.Constructive.Cx.qladder_iff_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_iff_cert

/-- info: 'TDLean.Constructive.Cx.qladder_iff_mertens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_iff_mertens

/-- info: 'TDLean.Constructive.Cx.qladder_iff_ps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_iff_ps

/-- info: 'TDLean.Constructive.Cx.qladder_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_mono

/-- info: 'TDLean.Constructive.Cx.thetaLe_half_iff_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaLe_half_iff_rh

/-- info: 'TDLean.Constructive.Cx.qladder_half_iff_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_half_iff_rh

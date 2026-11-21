/-
  TDLean.Audit.ConstructiveWave1164 -- axiom guards for: the shifted Laplace transform is holomorphic on Re s > δ (twE_holo); Move 18 Θ link

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinThetaE

/-! ### W1164

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.QsHd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QsHd

/-- info: 'TDLean.Constructive.Cx.qeFkd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeFkd

/-- info: 'TDLean.Constructive.Cx.qeFkd_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeFkd_loc

/-- info: 'TDLean.Constructive.Cx.qeDd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeDd

/-- info: 'TDLean.Constructive.Cx.qeDd_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeDd_loc

/-- info: 'TDLean.Constructive.Cx.qeFkd_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeFkd_pt

/-- info: 'TDLean.Constructive.Cx.qed_fac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qed_fac

/-- info: 'TDLean.Constructive.Cx.two_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_re

/-- info: 'TDLean.Constructive.Cx.qd_exp_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_exp_core

/-- info: 'TDLean.Constructive.Cx.twe_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_norm

/-- info: 'TDLean.Constructive.Cx.twePhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twePhi

/-- info: 'TDLean.Constructive.Cx.tweL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tweL

/-- info: 'TDLean.Constructive.Cx.twe_phi_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_phi_re

/-- info: 'TDLean.Constructive.Cx.twe_phiL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_phiL

/-- info: 'TDLean.Constructive.Cx.twe_int_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_int_dom

/-- info: 'TDLean.Constructive.Cx.twe_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_dom

/-- info: 'TDLean.Constructive.Cx.twe_domF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_domF

/-- info: 'TDLean.Constructive.Cx.twe_domD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_domD

/-- info: 'TDLean.Constructive.Cx.twe_domR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_domR

/-- info: 'TDLean.Constructive.Cx.tweP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tweP

/-- info: 'TDLean.Constructive.Cx.twePD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twePD

/-- info: 'TDLean.Constructive.Cx.tweLn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tweLn

/-- info: 'TDLean.Constructive.Cx.tweK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tweK

/-- info: 'TDLean.Constructive.Cx.twe_L0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_L0

/-- info: 'TDLean.Constructive.Cx.twe_Lle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_Lle

/-- info: 'TDLean.Constructive.Cx.twe_cn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_cn

/-- info: 'TDLean.Constructive.Cx.twe_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_bound

/-- info: 'TDLean.Constructive.Cx.twe_boundD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_boundD

/-- info: 'TDLean.Constructive.Cx.twe_remP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twe_remP

/-- info: 'TDLean.Constructive.Cx.tweDom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tweDom

/-- info: 'TDLean.Constructive.Cx.twE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twE

/-- info: 'TDLean.Constructive.Cx.twED' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twED

/-- info: 'TDLean.Constructive.Cx.twE_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twE_hasDeriv

/-- info: 'TDLean.Constructive.Cx.twE_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twE_holo

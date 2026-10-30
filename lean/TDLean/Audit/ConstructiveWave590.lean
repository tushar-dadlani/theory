/-
  TDLean.Audit.ConstructiveWave590 -- axiom guards for: Riemann-Siegel RS6a-b: box arithmetic for the certificate and the boxes of the terms (W590).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRSBox
import TDLean.Constructive.CxRSTerm

/-! ### Riemann-Siegel RS6a-b: box arithmetic for the certificate and the boxes of the terms (W590)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ivMulR_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivMulR_spec

/-- info: 'TDLean.Constructive.Cx.inZB_mulR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_mulR

/-- info: 'TDLean.Constructive.Cx.inZB_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_neg

/-- info: 'TDLean.Constructive.Cx.expBox_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expBox_spec

/-- info: 'TDLean.Constructive.Cx.expBoxN_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expBoxN_spec

/-- info: 'TDLean.Constructive.Cx.expBoxS_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expBoxS_spec

/-- info: 'TDLean.Constructive.Cx.inv_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_in

/-- info: 'TDLean.Constructive.Cx.lam_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_box

/-- info: 'TDLean.Constructive.Cx.elam_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elam_box

/-- info: 'TDLean.Constructive.Cx.invlam_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invlam_box

/-- info: 'TDLean.Constructive.Cx.mexp_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mexp_re

/-- info: 'TDLean.Constructive.Cx.mexp_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mexp_im

/-- info: 'TDLean.Constructive.Cx.main_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.main_box

/-- info: 'TDLean.Constructive.Cx.Tint_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tint_main

/-- info: 'TDLean.Constructive.Cx.kum_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kum_chain

/-- info: 'TDLean.Constructive.Cx.term_kum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_kum

/-- info: 'TDLean.Constructive.Cx.asy_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.asy_chain

/-- info: 'TDLean.Constructive.Cx.term_asy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_asy


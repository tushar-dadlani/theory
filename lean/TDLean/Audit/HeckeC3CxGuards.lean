/-
  TDLean.Audit.HeckeC3CxGuards -- axiom guards for route C step C3-8: the `Cx → CxQ` transfer layer and
  `InvOrbitCx` (`HeckeC3Cx`), torsion indexing / `σ` / `hXσ` parametric in `EllCM` (`HeckeC3CxSig`), and the
  `Cx`-level assembly `sixteen_dvd_birch_cx` (`HeckeC3CxBirch`).
-/
import TDLean.Millennium.HeckeC3CxBirch

open TDLean.Millennium.HeckeC3Cx

/-- info: 'TDLean.Millennium.HeckeC3Cx.mk_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mk_eq_iff

/-- info: 'TDLean.Millennium.HeckeC3Cx.eqv_of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eqv_of_eq

/-- info: 'TDLean.Millennium.HeckeC3Cx.mk_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mk_inv

/-- info: 'TDLean.Millennium.HeckeC3Cx.inv_of_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_of_mk

/-- info: 'TDLean.Millennium.HeckeC3Cx.mk_cq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mk_cq_eq

/-- info: 'TDLean.Millennium.HeckeC3Cx.mk_cq_mul_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mk_cq_mul_den

/-- info: 'TDLean.Millennium.HeckeC3Cx.mk_cq_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mk_cq_mul

/-- info: 'TDLean.Millennium.HeckeC3Cx.mk_qinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mk_qinv

/-- info: 'TDLean.Millennium.HeckeC3Cx.InvOrbitCx.step_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InvOrbitCx.step_q

/-- info: 'TDLean.Millennium.HeckeC3Cx.InvOrbitCx.hm_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InvOrbitCx.hm_q

/-- info: 'TDLean.Millennium.HeckeC3Cx.InvOrbitCx.toQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InvOrbitCx.toQ

/-- info: 'TDLean.Millennium.HeckeC3Cx.orbitOfEll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbitOfEll

/-- info: 'TDLean.Millennium.HeckeC3Cx.natmod_dvd_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms natmod_dvd_mul

/-- info: 'TDLean.Millennium.HeckeC3Cx.dlU_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dlU_sig

/-- info: 'TDLean.Millennium.HeckeC3Cx.dlV_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dlV_sig

/-- info: 'TDLean.Millennium.HeckeC3Cx.wq_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wq_sig

/-- info: 'TDLean.Millennium.HeckeC3Cx.wpt_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wpt_sig

/-- info: 'TDLean.Millennium.HeckeC3Cx.ellX_sig_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ellX_sig_v

/-- info: 'TDLean.Millennium.HeckeC3Cx.not_dvd_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_dvd_r

/-- info: 'TDLean.Millennium.HeckeC3Cx.not_dvd_pr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_dvd_pr

/-- info: 'TDLean.Millennium.HeckeC3Cx.mulmod_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms mulmod_ne

/-- info: 'TDLean.Millennium.HeckeC3Cx.sig_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sig_ne

/-- info: 'TDLean.Millennium.HeckeC3Cx.hXsig_of_ell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hXsig_of_ell

/-- info: 'TDLean.Millennium.HeckeC3Cx.sixteen_dvd_birch_cx_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sixteen_dvd_birch_cx_gen

/-- info: 'TDLean.Millennium.HeckeC3Cx.sixteen_dvd_birch_cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sixteen_dvd_birch_cx

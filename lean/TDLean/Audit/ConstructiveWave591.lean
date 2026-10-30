/-
  TDLean.Audit.ConstructiveWave591 -- axiom guards for: Riemann-Siegel RS6c: the tail of the series and the kernel certificate for the sign of Xi (W591).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRSCert
import TDLean.Constructive.CxRSTail

/-! ### Riemann-Siegel RS6c: the tail of the series and the kernel certificate for the sign of Xi (W591)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Tint_crude' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tint_crude

/-- info: 'TDLean.Constructive.Cx.lamRS_re_ge_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamRS_re_ge_rho

/-- info: 'TDLean.Constructive.Cx.rho_sq_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho_sq_grow

/-- info: 'TDLean.Constructive.Cx.Tser_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tser_tail

/-- info: 'TDLean.Constructive.Cx.exp_wY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_wY

/-- info: 'TDLean.Constructive.Cx.exp_wmY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_wmY

/-- info: 'TDLean.Constructive.Cx.RXi_rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_rs

/-- info: 'TDLean.Constructive.Cx.rs_xi_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_xi_nonneg

/-- info: 'TDLean.Constructive.Cx.rs_xi_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_xi_nonpos

/-- info: 'TDLean.Constructive.Cx.rsBI_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsBI_spec

/-- info: 'TDLean.Constructive.Cx.lnat_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_in

/-- info: 'TDLean.Constructive.Cx.invs_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invs_spec

/-- info: 'TDLean.Constructive.Cx.rsTerm_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsTerm_spec

/-- info: 'TDLean.Constructive.Cx.tail_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_spec

/-- info: 'TDLean.Constructive.Cx.S_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S_box

/-- info: 'TDLean.Constructive.Cx.rs_xi_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_xi_sign


/-
  TDLean.Audit.ConstructiveWave1401 -- axiom guards for: W1401: Lambda(s, chi_5) as a polynomial on discs, and half-plane tiles.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLamPoly

/-! ### W1401: Lambda(s, chi_5) as a polynomial on discs, and half-plane tiles

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.TLk_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TLk_factor

/-- info: 'TDLean.Constructive.Cx.ballsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ballsL

/-- info: 'TDLean.Constructive.Cx.chkK_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chkK_spec

/-- info: 'TDLean.Constructive.Cx.Tk_eq_Ssum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tk_eq_Ssum

/-- info: 'TDLean.Constructive.Cx.Ssum_splitK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ssum_splitK

/-- info: 'TDLean.Constructive.Cx.mom_certK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_certK

/-- info: 'TDLean.Constructive.Cx.tail_boundK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_boundK

/-- info: 'TDLean.Constructive.Cx.mom_errK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_errK

/-- info: 'TDLean.Constructive.Cx.I_modelK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I_modelK

/-- info: 'TDLean.Constructive.Cx.prat_polyK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prat_polyK

/-- info: 'TDLean.Constructive.Cx.I_tabL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I_tabL

/-- info: 'TDLean.Constructive.Cx.I2_tabL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I2_tabL

/-- info: 'TDLean.Constructive.Cx.lamE_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE_split

/-- info: 'TDLean.Constructive.Cx.lam_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_model

/-- info: 'TDLean.Constructive.Cx.re_rot_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_rot_low

/-- info: 'TDLean.Constructive.Cx.lam_tile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_tile

/-- info: 'TDLean.Constructive.Cx.lam_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_half


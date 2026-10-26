/-
  TDLean.Audit.ConstructiveWave479 -- axiom guards for: Selberg A1-A2: multiplicative functions and the local data of zeta^(-1/2).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMulFun
import TDLean.Constructive.CxMulLoc

/-! ### Selberg A1-A2: multiplicative functions and the local data of zeta^(-1/2)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.conv_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_div

/-- info: 'TDLean.Constructive.Cx.conv_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_range

/-- info: 'TDLean.Constructive.Cx.aLoc_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aLoc_sq

/-- info: 'TDLean.Constructive.Cx.cat_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cat_le

/-- info: 'TDLean.Constructive.Cx.mulN_div_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulN_div_exp

/-- info: 'TDLean.Constructive.Cx.cconv_restr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cconv_restr

/-- info: 'TDLean.Constructive.Cx.mulN_cMu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulN_cMu

/-- info: 'TDLean.Constructive.Cx.mulN_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulN_abs_le


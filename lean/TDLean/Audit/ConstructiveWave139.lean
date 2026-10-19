/-
  TDLean.Audit.ConstructiveWave139 -- axiom guards for: Constructive ladder --
  Gaussian scaling and the Gaussian integral `∫ e^{−πu²} = 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTheta1

/-- info: 'TDLean.Constructive.Cx.gx_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gx_sq

/-- info: 'TDLean.Constructive.Cx.gG_scale_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_scale_pt

/-- info: 'TDLean.Constructive.Cx.gA_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_scale

/-- info: 'TDLean.Constructive.Cx.dLim_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_re_ge

/-- info: 'TDLean.Constructive.Cx.dsum_im_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_im_zero

/-- info: 'TDLean.Constructive.Cx.dLim_im_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_im_zero

/-- info: 'TDLean.Constructive.Cx.gF_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gF_real

/-- info: 'TDLean.Constructive.Cx.gG_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_real

/-- info: 'TDLean.Constructive.Cx.gG_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_re_nonneg

/-- info: 'TDLean.Constructive.Cx.gG_im_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_im_zero

/-- info: 'TDLean.Constructive.Cx.gG_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_zero

/-- info: 'TDLean.Constructive.Cx.dsum_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_re_nonneg

/-- info: 'TDLean.Constructive.Cx.gC00' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gC00

/-- info: 'TDLean.Constructive.Cx.gA_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_one

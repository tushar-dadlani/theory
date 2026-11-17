/-
  TDLean.Audit.ConstructiveWave821 -- axiom guards for: decay of e^{imz}/z⁴ on horizontal lines (lineK4_tdecay); Move 7 stage 2, partial

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLineK4

/-! ### W821

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.r2_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.r2_eqv

/-- info: 'TDLean.Constructive.Cx.kern_inv_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_inv_bd

/-- info: 'TDLean.Constructive.Cx.cIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cIm

/-- info: 'TDLean.Constructive.Cx.eIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eIm

/-- info: 'TDLean.Constructive.Cx.PhiK4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PhiK4

/-- info: 'TDLean.Constructive.Cx.norm_cIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cIm

/-- info: 'TDLean.Constructive.Cx.phiEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phiEnt

/-- info: 'TDLean.Constructive.Cx.re_cIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_cIm

/-- info: 'TDLean.Constructive.Cx.eIm_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eIm_bd

/-- info: 'TDLean.Constructive.Cx.kmul_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kmul_far

/-- info: 'TDLean.Constructive.Cx.lineK4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineK4

/-- info: 'TDLean.Constructive.Cx.abs_y0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_y0

/-- info: 'TDLean.Constructive.Cx.line_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_far

/-- info: 'TDLean.Constructive.Cx.q_far_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_far_n

/-- info: 'TDLean.Constructive.Cx.qbd_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qbd_mul

/-- info: 'TDLean.Constructive.Cx.k4_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_le

/-- info: 'TDLean.Constructive.Cx.KdK4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.KdK4

/-- info: 'TDLean.Constructive.Cx.lineK4_tdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineK4_tdecay

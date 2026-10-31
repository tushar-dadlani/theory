/-
  TDLean.Audit.ConstructiveWave607 -- axiom guards for: log |F| along a horizontal side and its derivative (W607).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSideLog

/-! ### log |F| along a horizontal side and its derivative (W607)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.ucOn_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ucOn_add

/-- info: 'TDLean.Constructive.R.ucOn_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ucOn_mul

/-- info: 'TDLean.Constructive.R.ucOn_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ucOn_lin

/-- info: 'TDLean.Constructive.R.HasDerivIQ.half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivIQ.half

/-- info: 'TDLean.Constructive.R.HasDerivIQ.congr_fn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivIQ.congr_fn

/-- info: 'TDLean.Constructive.Cx.normSq_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_low

/-- info: 'TDLean.Constructive.Cx.normSq_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_lip

/-- info: 'TDLean.Constructive.Cx.sideUs_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUs_ucOn

/-- info: 'TDLean.Constructive.Cx.sideUs_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUs_deriv


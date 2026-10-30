/-
  TDLean.Audit.ConstructiveWave602 -- axiom guards for: The second derivative on inner rectangles and the vanishing first moment of a zero-free function (W602).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDeriv2
import TDLean.Constructive.CxMomentZero

/-! ### The second derivative on inner rectangles and the vanishing first moment of a zero-free function (W602)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.DS_DB'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DS_DB'

/-- info: 'TDLean.Constructive.Cx.D8_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_self

/-- info: 'TDLean.Constructive.Cx.deriv2_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv2_rect

/-- info: 'TDLean.Constructive.Cx.G2r_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G2r_bd

/-- info: 'TDLean.Constructive.Cx.holoR_deriv2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holoR_deriv2

/-- info: 'TDLean.Constructive.Cx.subc0_hasDerivOnD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.subc0_hasDerivOnD

/-- info: 'TDLean.Constructive.Cx.in_rB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_rB

/-- info: 'TDLean.Constructive.Cx.mom_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_hasDeriv

/-- info: 'TDLean.Constructive.Cx.wF1_eq_mom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF1_eq_mom

/-- info: 'TDLean.Constructive.Cx.wind1_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_zero


/-
  TDLean.Audit.ConstructiveWave790 -- axiom guards for: ξ on the right at every height, from below (W790): for `1 ≤ Re w ≤ X`, `|Im w| ≤ k` (`Re s ≥ 2`),
  `e^{−(4k+10X+2)} ≤ |π^{−w}Γ(w)|²` from Stirling's formula in absolute form (`Cx.gam_right_nsq`) and
  `1 ≤ e^{4k + 10X + 291}·|ξ(w)|²` (`Cx.xi_strip_right_lowE`, `Cx.xi_strip_right_low`; `xiLowA = 4`,
  `xiLowB X = 10X + 291`). An unconditional tool in the half-plane `Re s ≥ 2`, where ζ has no zeros for an
  elementary reason; it says nothing about the critical strip

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiGrowLow

/-! ### W790

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.one_le_expK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_expK

/-- info: 'TDLean.Constructive.Cx.one_le_expK_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_expK_mono

/-- info: 'TDLean.Constructive.Cx.nsq_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_poly

/-- info: 'TDLean.Constructive.Cx.stir_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stir_c1

/-- info: 'TDLean.Constructive.Cx.low_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_arith

/-- info: 'TDLean.Constructive.Cx.piHalf_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piHalf_le2

/-- info: 'TDLean.Constructive.Cx.gam_right_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_right_nsq

/-- info: 'TDLean.Constructive.Cx.xiLowA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiLowA

/-- info: 'TDLean.Constructive.Cx.xiLowB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiLowB

/-- info: 'TDLean.Constructive.Cx.xi_strip_right_lowE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_strip_right_lowE

/-- info: 'TDLean.Constructive.Cx.xi_strip_right_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_strip_right_low

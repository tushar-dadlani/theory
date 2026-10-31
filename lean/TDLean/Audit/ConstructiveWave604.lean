/-
  TDLean.Audit.ConstructiveWave604 -- axiom guards for: Winding number zero gives a uniform lower bound on the rectangle (W604).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindZeroLow

/-! ### Winding number zero gives a uniform lower bound on the rectangle (W604)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.low_sub2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_sub2

/-- info: 'TDLean.Constructive.Cx.low_sub1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_sub1

/-- info: 'TDLean.Constructive.Cx.ntri3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntri3

/-- info: 'TDLean.Constructive.Cx.side_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_lo

/-- info: 'TDLean.Constructive.Cx.side_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_hi

/-- info: 'TDLean.Constructive.Cx.abs_clamp_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_clamp_zero

/-- info: 'TDLean.Constructive.Cx.normSq_pow_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_pow_low

/-- info: 'TDLean.Constructive.Cx.normSq_sclK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_sclK

/-- info: 'TDLean.Constructive.Cx.ctr_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ctr_bd

/-- info: 'TDLean.Constructive.Cx.low_of_centres' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_of_centres

/-- info: 'TDLean.Constructive.Cx.herr_e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.herr_e

/-- info: 'TDLean.Constructive.Cx.wind_zero_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind_zero_low


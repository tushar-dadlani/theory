/-
  TDLean.Audit.ConstructiveWave439 -- axiom guards for: W439 budget for holomorphic models.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHoloBudget

/-! ### W439 budget for holomorphic models

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hb_hB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_hB

/-- info: 'TDLean.Constructive.Cx.hb_hlam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_hlam

/-- info: 'TDLean.Constructive.Cx.hb_hdom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_hdom

/-- info: 'TDLean.Constructive.Cx.hb_hE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_hE

/-- info: 'TDLean.Constructive.Cx.hb_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_N

/-- info: 'TDLean.Constructive.Cx.hb_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_lin

/-- info: 'TDLean.Constructive.Cx.hb_hK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_hK

/-- info: 'TDLean.Constructive.Cx.hb_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_err

/-- info: 'TDLean.Constructive.Cx.hbA_dbl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hbA_dbl


/-
  TDLean.Audit.ConstructiveWave559 -- axiom guards for: Selberg F11: lower bound for the integral of |Re F_K|.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLowFK

/-! ### Selberg F11: lower bound for the integral of |Re F_K|

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.kap0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kap0

/-- info: 'TDLean.Constructive.Cx.zhE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zhE

/-- info: 'TDLean.Constructive.Cx.kap0_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kap0_nonneg

/-- info: 'TDLean.Constructive.Cx.zhE_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zhE_nonneg

/-- info: 'TDLean.Constructive.Cx.low_FK_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_FK_pt

/-- info: 'TDLean.Constructive.Cx.low_FK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_FK


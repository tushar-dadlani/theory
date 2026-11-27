/-
  TDLean.Audit.ConstructiveWave1404 -- axiom guards for: W1404: the explicit formula for L(s, chi_5) over all its zeros up to height 16.75.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLamExpl5

/-! ### W1404: the explicit formula for L(s, chi_5) over all its zeros up to height 16.75

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.chi5_mulmod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi5_mulmod

/-- info: 'TDLean.Constructive.Cx.chi5_cm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi5_cm

/-- info: 'TDLean.Constructive.Cx.zsL5_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsL5_zero

/-- info: 'TDLean.Constructive.Cx.zsL5_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsL5_apart

/-- info: 'TDLean.Constructive.Cx.zsL5_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsL5_all

/-- info: 'TDLean.Constructive.Cx.lam_bdlowC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_bdlowC

/-- info: 'TDLean.Constructive.Cx.lam_countC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_countC

/-- info: 'TDLean.Constructive.Cx.lam5_zero_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_zero_side

/-- info: 'TDLean.Constructive.Cx.lam5_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_comb

/-- info: 'TDLean.Constructive.Cx.lam5_explicitC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_explicitC

/-- info: 'TDLean.Constructive.Cx.lam5_explicit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_explicit


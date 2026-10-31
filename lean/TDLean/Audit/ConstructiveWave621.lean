/-
  TDLean.Audit.ConstructiveWave621 -- axiom guards for: zeta exponentially close to one far right (W621).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaExp

/-! ### zeta exponentially close to one far right (W621)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rpow2_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow2_inv

/-- info: 'TDLean.Constructive.Cx.npow_near1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_near1

/-- info: 'TDLean.Constructive.Cx.tele_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tele_step

/-- info: 'TDLean.Constructive.Cx.zsum_near1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsum_near1

/-- info: 'TDLean.Constructive.Cx.le_of_le_add_allR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_le_add_allR

/-- info: 'TDLean.Constructive.Cx.zeta_near_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_near_exp

/-- info: 'TDLean.Constructive.Cx.zetaC_near_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_near_exp


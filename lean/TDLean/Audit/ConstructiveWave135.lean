/-
  TDLean.Audit.ConstructiveWave135 -- axiom guards for: Constructive ladder --
  series on [0, 1] and the periodization.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPoisson

/-! ### Constructive ladder -- periodization

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uc_sum01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_sum01

/-- info: 'TDLean.Constructive.Cx.int01_sum01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_sum01

/-- info: 'TDLean.Constructive.Cx.left_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_refl

/-- info: 'TDLean.Constructive.Cx.pterm_LInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pterm_LInt

/-- info: 'TDLean.Constructive.Cx.phi_shiftR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_shiftR

/-- info: 'TDLean.Constructive.Cx.phi_shiftL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_shiftL

/-- info: 'TDLean.Constructive.Cx.locuc_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_mul

/-- info: 'TDLean.Constructive.Cx.coefF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coefF

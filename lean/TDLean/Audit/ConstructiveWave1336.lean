/-
  TDLean.Audit.ConstructiveWave1336 -- axiom guards for: W1336: twisted Poisson part 2, periodizations are periodic (perH_per), the shifted Gaussian periodization and its Fourier coefficients (coefS, int_FKS); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTwP2

/-! ### W1336: twisted Poisson part 2, periodizations are periodic (perH_per), the shifted Gaussian periodization and its Fourier coefficients (coefS, int_FKS); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.perH_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perH_zero

/-- info: 'TDLean.Constructive.Cx.perH_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perH_one

/-- info: 'TDLean.Constructive.Cx.perH_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perH_per

/-- info: 'TDLean.Constructive.Cx.gphi_ld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gphi_ld

/-- info: 'TDLean.Constructive.Cx.phi_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_phase

/-- info: 'TDLean.Constructive.Cx.gGs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gGs

/-- info: 'TDLean.Constructive.Cx.gPerS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPerS

/-- info: 'TDLean.Constructive.Cx.gPerS_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPerS_uc

/-- info: 'TDLean.Constructive.Cx.gPerS_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPerS_per

/-- info: 'TDLean.Constructive.Cx.coefS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coefS

/-- info: 'TDLean.Constructive.Cx.gPhiS_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPhiS_uc

/-- info: 'TDLean.Constructive.Cx.int_FKS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_FKS


/-
  TDLean.Audit.ConstructiveWave73 -- axiom guards for: Constructive ladder --
  integrals of complex-valued functions over `[0, 1]`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIntegral

/-! ### Constructive ladder -- linearity of integrals; `∫₀¹ g` for `g : R → Cx`; bounds; FTC

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sumR_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR_add

/-- info: 'TDLean.Constructive.R.sumR_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR_neg

/-- info: 'TDLean.Constructive.R.sumR_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR_smul

/-- info: 'TDLean.Constructive.R.IsIntegralOn_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.IsIntegralOn_congr

/-- info: 'TDLean.Constructive.R.IsIntegralOn_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.IsIntegralOn_add

/-- info: 'TDLean.Constructive.R.IsIntegralOn_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.IsIntegralOn_neg

/-- info: 'TDLean.Constructive.R.IsIntegralOn_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.IsIntegralOn_smul

/-- info: 'TDLean.Constructive.Cx.reUC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reUC

/-- info: 'TDLean.Constructive.Cx.imUC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.imUC

/-- info: 'TDLean.Constructive.Cx.int01_of_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_of_spec

/-- info: 'TDLean.Constructive.Cx.int01_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_congr

/-- info: 'TDLean.Constructive.Cx.int01_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_add

/-- info: 'TDLean.Constructive.Cx.int01_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_neg

/-- info: 'TDLean.Constructive.Cx.int01_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_cmul

/-- info: 'TDLean.Constructive.Cx.int01_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_bound

/-- info: 'TDLean.Constructive.Cx.int01_ftc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_ftc

/-
  TDLean.Audit.ConstructiveWave96 -- axiom guards for: Constructive ladder --
  explicit bounds of Newman's function; interval integrals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanBd
import TDLean.Constructive.CxIntervalInt

/-! ### Constructive ladder -- sup bounds of g; integrals over [a,b] with FTC and additivity

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gTheta_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTheta_bd

/-- info: 'TDLean.Constructive.Cx.gPsi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPsi_bd

/-- info: 'TDLean.Constructive.Cx.intI_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_congr

/-- info: 'TDLean.Constructive.Cx.intI_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_add

/-- info: 'TDLean.Constructive.Cx.intI_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_neg

/-- info: 'TDLean.Constructive.Cx.intI_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_cmul

/-- info: 'TDLean.Constructive.Cx.intI_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_bound

/-- info: 'TDLean.Constructive.Cx.intI_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_split

/-- info: 'TDLean.Constructive.Cx.intI_ftc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_ftc

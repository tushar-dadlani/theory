/-
  TDLean.Audit.ConstructiveWave623 -- axiom guards for: from interval integrals to a derivative and the weighted bound (W623).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIntDeriv

/-! ### from interval integrals to a derivative and the weighted bound (W623)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.ucOn_constR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.ucOn_constR

/-- info: 'TDLean.Constructive.Cx.R.hasDerivIQ_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.hasDerivIQ_cmul

/-- info: 'TDLean.Constructive.Cx.R.integral_constR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_constR

/-- info: 'TDLean.Constructive.Cx.abs_sub_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_sub_between

/-- info: 'TDLean.Constructive.Cx.R.hasDerivIQ_of_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.hasDerivIQ_of_int

/-- info: 'TDLean.Constructive.Cx.R.integral_lin_ibp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_lin_ibp

/-- info: 'TDLean.Constructive.Cx.R.integral_lin_weight_bd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_lin_weight_bd


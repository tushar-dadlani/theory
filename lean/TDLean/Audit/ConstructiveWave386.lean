/-
  TDLean.Audit.ConstructiveWave386 -- axiom guards for: Constructive ladder -- W386: the logarithm of G is bounded by the logarithm of the bound of G.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogBC

/-! ### Constructive ladder -- W386: the logarithm of G is bounded by the logarithm of the bound of G

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.clampQ_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampQ_lip

/-- info: 'TDLean.Constructive.Cx.sqP_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sqP_lip

/-- info: 'TDLean.Constructive.Cx.sqP_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sqP_fix

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgS_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgS_resp

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgT_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgT_lip

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgT_bd

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgT_eq

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgT_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgT_hasDeriv

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgT_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgT_re_le

/-- info: 'TDLean.Constructive.Cx.LogHyp.log_bc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.log_bc


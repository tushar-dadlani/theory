/-
  TDLean.Audit.ConstructiveWave658 -- axiom guards for: the log-integral lemma, ∫ log(|x − q| + ρ) ≥ −2 (W658).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogIntBd

/-! ### the log-integral lemma (W658)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.int_lnAbs_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_lnAbs_ge

/-- info: 'TDLean.Constructive.Cx.int_lnR_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_lnR_ge

/-- info: 'TDLean.Constructive.Cx.int_lnL_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_lnL_ge

/-- info: 'TDLean.Constructive.Cx.lnR_derivIQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnR_derivIQ

/-- info: 'TDLean.Constructive.Cx.ylog_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ylog_lo

/-- info: 'TDLean.Constructive.Cx.R.ucOn_logC_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.ucOn_logC_comp

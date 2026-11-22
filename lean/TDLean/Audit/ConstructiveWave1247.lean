/-
  TDLean.Audit.ConstructiveWave1247 -- axiom guards for: three moment conditions do not make the archimedean form positive at a = 1 (arch_mom_neg); Move 20 axis B

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBudMom

/-! ### W1247

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.buMomC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buMomC

/-- info: 'TDLean.Constructive.Cx.buMomC_odd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buMomC_odd

/-- info: 'TDLean.Constructive.Cx.buMomC_mom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buMomC_mom

/-- info: 'TDLean.Constructive.Cx.budC5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budC5

/-- info: 'TDLean.Constructive.Cx.buNlC5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buNlC5

/-- info: 'TDLean.Constructive.Cx.buNhC5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buNhC5

/-- info: 'TDLean.Constructive.Cx.buKC5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buKC5

/-- info: 'TDLean.Constructive.Cx.buRhoC5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buRhoC5

/-- info: 'TDLean.Constructive.Cx.buRC5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buRC5

/-- info: 'TDLean.Constructive.Cx.buGC5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.buGC5

/-- info: 'TDLean.Constructive.Cx.arch_mom_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch_mom_neg

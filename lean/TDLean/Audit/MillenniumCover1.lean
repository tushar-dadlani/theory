/-
  TDLean.Audit.MillenniumCover1 -- axiom guards for TDLean.Millennium.CoqCover1
  (unnamed Coq results, phase 2). Tier L1 or below (propext, Classical.choice, Quot.sound).
-/
import TDLean.Millennium.CoqCover1

/-- info: 'TDLean.Millennium.CoqCover1.birchSD_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqCover1.birchSD_facts

/-- info: 'TDLean.Millennium.CoqCover1.eulerZeta_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqCover1.eulerZeta_facts

/-- info: 'TDLean.Millennium.CoqCover1.hodgeConjecture_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqCover1.hodgeConjecture_facts

/-- info: 'TDLean.Millennium.CoqCover1.poincare_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqCover1.poincare_facts

/-- info: 'TDLean.Millennium.CoqCover1.isContradiction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqCover1.isContradiction_iff

/-- info: 'TDLean.Millennium.CoqCover1.riemannContradictions_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqCover1.riemannContradictions_facts

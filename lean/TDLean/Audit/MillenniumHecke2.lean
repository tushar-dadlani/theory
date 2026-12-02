/-
  TDLean.Audit.MillenniumHecke2 -- axiom guards for the pq lifting identities in reciprocity form
  (`Millennium/BSDHecke3`).
-/
import TDLean.Millennium.BSDHecke3

/-- info: 'TDLean.Millennium.BSD.MCx.chiP_mod3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chiP_mod3

/-- info: 'TDLean.Millennium.BSD.MCx.chiP_recip3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chiP_recip3

/-- info: 'TDLean.Millennium.BSD.MCx.QN_eq'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.QN_eq'

/-- info: 'TDLean.Millennium.BSD.MCx.Cpp_eq'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cpp_eq'

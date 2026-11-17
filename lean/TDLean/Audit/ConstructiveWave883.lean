/-
  TDLean.Audit.ConstructiveWave883 -- axiom guards for: ζ(3,¼), ζ(4,¼) and S = Σ(1/(n+1) − 1/(n+¼)) enclosed to about 10⁻¹⁵ (hurQ1_in, hurQ2_in, digS_in); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQuarterConst

/-! ### W883

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.hqT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.hqT

/-- info: 'TDLean.Constructive.hq_crude_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.hq_crude_nat

/-- info: 'TDLean.Constructive.hq_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.hq_nonneg

/-- info: 'TDLean.Constructive.hq_crude' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.hq_crude

/-- info: 'TDLean.Constructive.hqS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.hqS

/-- info: 'TDLean.Constructive.hurQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.hurQ

/-- info: 'TDLean.Constructive.sqT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sqT

/-- info: 'TDLean.Constructive.sq_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sq_term

/-- info: 'TDLean.Constructive.sq_crude' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sq_crude

/-- info: 'TDLean.Constructive.sqS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sqS

/-- info: 'TDLean.Constructive.digS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.digS

/-- info: 'TDLean.Constructive.pUZ3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pUZ3

/-- info: 'TDLean.Constructive.cUZ3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUZ3

/-- info: 'TDLean.Constructive.cUZ3_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUZ3_step

/-- info: 'TDLean.Constructive.cUZ3_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUZ3_nn

/-- info: 'TDLean.Constructive.pLZ3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pLZ3

/-- info: 'TDLean.Constructive.cLZ3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLZ3

/-- info: 'TDLean.Constructive.cLZ3_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLZ3_step

/-- info: 'TDLean.Constructive.cLZ3_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLZ3_small

/-- info: 'TDLean.Constructive.hurQ1_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.hurQ1_in

/-- info: 'TDLean.Constructive.pUZ4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pUZ4

/-- info: 'TDLean.Constructive.cUZ4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUZ4

/-- info: 'TDLean.Constructive.cUZ4_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUZ4_step

/-- info: 'TDLean.Constructive.cUZ4_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUZ4_nn

/-- info: 'TDLean.Constructive.pLZ4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pLZ4

/-- info: 'TDLean.Constructive.cLZ4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLZ4

/-- info: 'TDLean.Constructive.cLZ4_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLZ4_step

/-- info: 'TDLean.Constructive.cLZ4_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLZ4_small

/-- info: 'TDLean.Constructive.hurQ2_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.hurQ2_in

/-- info: 'TDLean.Constructive.pUS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pUS

/-- info: 'TDLean.Constructive.cUS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUS

/-- info: 'TDLean.Constructive.cUS_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUS_step

/-- info: 'TDLean.Constructive.cUS_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cUS_nn

/-- info: 'TDLean.Constructive.pLS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pLS

/-- info: 'TDLean.Constructive.cLS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLS

/-- info: 'TDLean.Constructive.cLS_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLS_step

/-- info: 'TDLean.Constructive.cLS_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cLS_small

/-- info: 'TDLean.Constructive.sqS_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sqS_in

/-- info: 'TDLean.Constructive.digS_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.digS_in

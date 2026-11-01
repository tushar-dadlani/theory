/-
  TDLean.Audit.OneWave1 -- axiom guards for: three definitions of one, threaded up the tower.

  Unlike the other roll-call files, these guards pin each theorem's axiom set EXACTLY: the axiom-free
  one has none, the quotient one exactly `[Quot.sound]`, the propositional one exactly `[propext]`.
-/
import TDLean.PureReal.OneBridge

/-! ### Three definitions of one

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.one_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.one_mul

/-- info: 'TDLean.PureReal.QQ.two_halves' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QQ.two_halves

/-- info: 'TDLean.PureReal.QQ.one_mul' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QQ.one_mul

/-- info: 'TDLean.PureReal.Q.isOne_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.isOne_eq

/-- info: 'TDLean.PureReal.Q.isOne_symm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.isOne_symm

/-- info: 'TDLean.Constructive.PureBridge.one_thread_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.one_thread_R

/-- info: 'TDLean.Constructive.PureBridge.one_thread_Cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.one_thread_Cx

/-- info: 'TDLean.Constructive.PureBridge.QQ.toQQc_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.QQ.toQQc_one

/-- info: 'TDLean.Constructive.PureBridge.QQ.toQQc_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.QQ.toQQc_mul

/-- info: 'TDLean.Constructive.PureBridge.QQ.two_halves_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.QQ.two_halves_c

/-- info: 'TDLean.Constructive.PureBridge.QQc.one_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.QQc.one_mul

/-- info: 'TDLean.Constructive.PureBridge.QQ.one_mul_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.QQ.one_mul_c

/-- info: 'TDLean.Constructive.PureBridge.isOne_thread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.isOne_thread

/-- info: 'TDLean.Constructive.PureBridge.isOne_threadR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.isOne_threadR

/-- info: 'TDLean.Constructive.PureBridge.three_ones' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.three_ones

/-- info: 'TDLean.Constructive.PureBridge.cq_one_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.cq_one_mul

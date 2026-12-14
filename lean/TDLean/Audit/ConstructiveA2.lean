/-
  TDLean.Audit.ConstructiveA2 -- axiom guards for: choice-free enumerations, pigeonhole and CRT
  (Core.ListDecideFun, Core.PigeonholeChoiceFree, NumberTheory.CRTChoiceFree).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.ListDecideFun
import TDLean.Core.PigeonholeChoiceFree
import TDLean.NumberTheory.CRTChoiceFree

/-! ### Choice-free enumerations, pigeonhole and CRT (step 3, A2)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.ListDecide.mem_funList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ListDecide.mem_funList

/-- info: 'TDLean.Core.PigeonholeChoiceFree.exists_lt_eq_of_lt' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.PigeonholeChoiceFree.exists_lt_eq_of_lt

/-- info: 'TDLean.Core.PigeonholeChoiceFree.not_forall_exists_lt' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.PigeonholeChoiceFree.not_forall_exists_lt

/-- info: 'TDLean.Core.PigeonholeChoiceFree.lt_of_forall_exists_lt' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.PigeonholeChoiceFree.lt_of_forall_exists_lt

/-- info: 'TDLean.Core.PigeonholeChoiceFree.exists_lt_eq_of_finite' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.PigeonholeChoiceFree.exists_lt_eq_of_finite

/-- info: 'TDLean.NumberTheory.CRTChoiceFree.exists_crt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CRTChoiceFree.exists_crt

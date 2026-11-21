/-
  TDLean.Audit.ConstructiveWave1121 -- axiom guards for: a lower bound for the weight factor (qlb_s4, qlb_u4); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftU

/-! ### W1121

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qlb_zs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_zs

/-- info: 'TDLean.Constructive.Cx.qlb_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_four

/-- info: 'TDLean.Constructive.Cx.qlb_hat_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_hat_alg

/-- info: 'TDLean.Constructive.Cx.qlb_hat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_hat

/-- info: 'TDLean.Constructive.Cx.qlb_s4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_s4

/-- info: 'TDLean.Constructive.Cx.qlb_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_mul

/-- info: 'TDLean.Constructive.Cx.qlb_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_exp

/-- info: 'TDLean.Constructive.Cx.qlb_one_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_one_sub

/-- info: 'TDLean.Constructive.Cx.qlb_kappa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_kappa

/-- info: 'TDLean.Constructive.Cx.qlbK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlbK

/-- info: 'TDLean.Constructive.Cx.qlb_u4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_u4_alg

/-- info: 'TDLean.Constructive.Cx.qlb_u4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlb_u4

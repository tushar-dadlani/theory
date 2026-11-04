/-
  TDLean.Audit.ConstructiveWave724 -- axiom guards for: per-root integrals (sharp Turing sides 7) (W724).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOuterInt

/-! ### W724

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bernR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bernR

/-- info: 'TDLean.Constructive.Cx.pw_negE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_negE

/-- info: 'TDLean.Constructive.Cx.pw_two_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_two_mul

/-- info: 'TDLean.Constructive.Cx.lc_diff_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_diff_re

/-- info: 'TDLean.Constructive.Cx.lc_zero_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_zero_re

/-- info: 'TDLean.Constructive.Cx.dD_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dD_succ

/-- info: 'TDLean.Constructive.Cx.negb_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negb_eqv

/-- info: 'TDLean.Constructive.Cx.even_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.even_term

/-- info: 'TDLean.Constructive.Cx.outer_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.outer_D

/-- info: 'TDLean.Constructive.Cx.cx_sub4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cx_sub4

/-- info: 'TDLean.Constructive.Cx.esum_subE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_subE

/-- info: 'TDLean.Constructive.Cx.cx_subdist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cx_subdist

/-- info: 'TDLean.Constructive.Cx.outer_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.outer_int

/-- info: 'TDLean.Constructive.Cx.sumIn_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumIn_ucOn

/-- info: 'TDLean.Constructive.Cx.int_sumIn_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_sumIn_ge

/-- info: 'TDLean.Constructive.Cx.ucOn_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucOn_id

/-- info: 'TDLean.Constructive.Cx.pw_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_ucOn

/-- info: 'TDLean.Constructive.Cx.rpP_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpP_ucOn

/-- info: 'TDLean.Constructive.Cx.rpP_ucOn'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpP_ucOn'

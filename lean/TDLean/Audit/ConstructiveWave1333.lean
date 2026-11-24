/-
  TDLean.Audit.ConstructiveWave1333 -- axiom guards for: W1333: the Euler product for completely multiplicative coefficient data with a rate (lch_euler), and L(s, a) apart from 0 on Re s > 1 (lch_lower); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLchEuler

/-! ### W1333: the Euler product for completely multiplicative coefficient data with a rate (lch_euler), and L(s, a) apart from 0 on Re s > 1 (lch_lower); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.LchCM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LchCM

/-- info: 'TDLean.Constructive.Cx.wza' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wza

/-- info: 'TDLean.Constructive.Cx.Za' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Za

/-- info: 'TDLean.Constructive.Cx.Za_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Za_zero

/-- info: 'TDLean.Constructive.Cx.lchT_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchT_mul

/-- info: 'TDLean.Constructive.Cx.blockA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blockA

/-- info: 'TDLean.Constructive.Cx.esumA_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esumA_reindex

/-- info: 'TDLean.Constructive.Cx.ZaSieve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZaSieve

/-- info: 'TDLean.Constructive.Cx.eulerA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulerA

/-- info: 'TDLean.Constructive.Cx.lch_euler_sieve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_euler_sieve

/-- info: 'TDLean.Constructive.Cx.lch_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_euler

/-- info: 'TDLean.Constructive.Cx.eulerA_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulerA_bd

/-- info: 'TDLean.Constructive.Cx.lch_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_lower


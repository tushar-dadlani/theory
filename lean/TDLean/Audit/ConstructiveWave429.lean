/-
  TDLean.Audit.ConstructiveWave429 -- axiom guards for: W429: eta-prime holomorphic on MDom.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEtaDM

/-! ### W429: eta-prime holomorphic on MDom

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.q_mcov' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_mcov

/-- info: 'TDLean.Constructive.Cx.q_mcov2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_mcov2

/-- info: 'TDLean.Constructive.Cx.mcover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcover

/-- info: 'TDLean.Constructive.Cx.q_d8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_d8

/-- info: 'TDLean.Constructive.Cx.mem_d8sh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_d8sh

/-- info: 'TDLean.Constructive.Cx.etaD_holoM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.etaD_holoM


/-
  TDLean.Audit.ConstructiveWave634 -- axiom guards for: the algebra of the Turing bound in moment form (W634).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringAlg

/-! ### the algebra of the Turing bound in moment form (W634)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tm_step2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_step2

/-- info: 'TDLean.Constructive.Cx.tm_step3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_step3

/-- info: 'TDLean.Constructive.Cx.tm_step4a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_step4a

/-- info: 'TDLean.Constructive.Cx.tm_step4b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_step4b

/-- info: 'TDLean.Constructive.Cx.turing_moment_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_alg

/-- info: 'TDLean.Constructive.Cx.tm_rest_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_rest_alg

/-- info: 'TDLean.Constructive.Cx.turing_moment_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_bd


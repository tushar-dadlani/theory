/-
  TDLean.Audit.ConstructiveWave640 -- axiom guards for: Turing's bound for listed zeros (W640).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringList

/-! ### Turing's bound for listed zeros (W640)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sumZ_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumZ_im

/-- info: 'TDLean.Constructive.Cx.c2pi_mul_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2pi_mul_re

/-- info: 'TDLean.Constructive.Cx.moment_list_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.moment_list_re

/-- info: 'TDLean.Constructive.Cx.turing_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_list

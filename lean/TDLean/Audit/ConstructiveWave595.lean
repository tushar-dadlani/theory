/-
  TDLean.Audit.ConstructiveWave595 -- axiom guards for: Towards Turing's method: sign brackets and the discrete Turing lemma (W595).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuring
import TDLean.Constructive.CxZeroBrackets

/-! ### Towards Turing's method: sign brackets and the discrete Turing lemma (W595)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeros_of_brackets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeros_of_brackets

/-- info: 'TDLean.Constructive.Cx.brackets_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.brackets_distinct

/-- info: 'TDLean.Constructive.Cx.turSum_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turSum_ge

/-- info: 'TDLean.Constructive.Cx.turSum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turSum_le

/-- info: 'TDLean.Constructive.Cx.turing_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_upper

/-- info: 'TDLean.Constructive.Cx.turing_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_lower

/-- info: 'TDLean.Constructive.Cx.turing_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_exact


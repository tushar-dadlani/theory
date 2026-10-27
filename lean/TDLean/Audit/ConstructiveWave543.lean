/-
  TDLean.Audit.ConstructiveWave543 -- axiom guards for: W543: a gap between int|Re g| and |int Re g| forces both signs; a good window contains a zero (Selberg C1).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSignSplit

/-! ### W543: a gap between int|Re g| and |int Re g| forces both signs; a good window contains a zero (Selberg C1)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wsign_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsign_pos

/-- info: 'TDLean.Constructive.Cx.wsign_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsign_neg

/-- info: 'TDLean.Constructive.Cx.pt_slt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_slt

/-- info: 'TDLean.Constructive.Cx.window_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.window_zero


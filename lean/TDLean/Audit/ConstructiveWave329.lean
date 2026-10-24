/-
  TDLean.Audit.ConstructiveWave329 -- axiom guards for: Constructive ladder -- W329: EF9e, the explicit formula for psi_1 with a remainder built box by box.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFBlocks5

/-! ### Constructive ladder -- W329: EF9e, the explicit formula for psi_1 with a remainder built box by box

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.in_conj_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_conj_sym

/-- info: 'TDLean.Constructive.Cx.hlf_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hlf_sym

/-- info: 'TDLean.Constructive.Cx.top_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_piece

/-- info: 'TDLean.Constructive.Cx.bot_of_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bot_of_top

/-- info: 'TDLean.Constructive.Cx.psi1_explicit_bx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_explicit_bx

/-
  TDLean.Audit.ConstructiveWave356 -- axiom guards for: Constructive ladder -- W356: EF11o, the residue formula on any HLine box.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFThinBox

/-! ### Constructive ladder -- W356: EF11o, the residue formula on any HLine box

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_box_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_box_g

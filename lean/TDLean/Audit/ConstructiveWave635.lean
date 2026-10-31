/-
  TDLean.Audit.ConstructiveWave635 -- axiom guards for: the Stirling logarithm at any indices and the bottom side of G (W635).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamBot

/-! ### the Stirling logarithm at any indices and the bottom side of G (W635)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Sx_eqv_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Sx_eqv_gen

/-- info: 'TDLean.Constructive.Cx.Lxi_eqv_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxi_eqv_gen

/-- info: 'TDLean.Constructive.Cx.vp_hp_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_hp_eqv

/-- info: 'TDLean.Constructive.Cx.gbot_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gbot_im

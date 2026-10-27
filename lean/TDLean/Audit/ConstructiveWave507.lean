/-
  TDLean.Audit.ConstructiveWave507 -- axiom guards for: Selberg D7 — spacing sums of the off-diagonal.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpace

/-! ### Selberg D7 — spacing sums of the off-diagonal

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fS_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fS_all

/-- info: 'TDLean.Constructive.Cx.sum_invd_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_invd_le

/-- info: 'TDLean.Constructive.Cx.spacing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spacing

/-- info: 'TDLean.Constructive.Cx.spacing_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spacing_sum


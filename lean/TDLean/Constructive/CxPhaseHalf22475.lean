/-
  TDLean.Constructive.CxPhaseHalf22475 -- **the certified phase `B(899/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `289.211052007135`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx

-- Synchronous elaboration: with `Elab.async` each `decide +kernel` theorem is slower by ~0.3 s per
-- preceding theorem in the file (quadratic); see W575.
set_option Elab.async false
set_option linter.style.longLine false


abbrev t22475p : Q := ⟨899, 4, by decide⟩

/-- The phase datum at `t = 899/4`. -/
def ph22475 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨808205, 64, by decide⟩, ⟨2854179544201350878183735, 302231454903657293676544, by decide⟩, ⟨2854179544201351482646645, 302231454903657293676544, by decide⟩, ⟨2, 899, by decide⟩, dy 2689485706762171396955, 111⟩

theorem ph22475_ok : phOK t22475p ph22475 && decide (Q.Le ⟨1446047, 5000, by decide⟩ (phBox t22475p ph22475).1) && decide (Q.Le (phBox t22475p ph22475).2 ⟨2892127, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(899/4) ∈ [289.20940, 289.21270]`.** -/
theorem phase_half22475 : R.Le (R.ofQ ⟨1446047, 5000, by decide⟩) (phE (R.ofQ t22475p)).im ∧ R.Le (phE (R.ofQ t22475p)).im (R.ofQ ⟨2892127, 10000, by decide⟩) := by
  have h := ph22475_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

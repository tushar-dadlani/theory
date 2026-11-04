/-
  TDLean.Constructive.CxPhaseHalf2135 -- **the certified phase `B(427/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `269.233034184752`.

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


abbrev t2135p : Q := ⟨427, 2, by decide⟩

/-- The phase datum at `t = 427/2`. -/
def ph2135 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨91165, 8, by decide⟩, ⟨5646278845899963562575179, 604462909807314587353088, by decide⟩, ⟨5646278845899964771500999, 604462909807314587353088, by decide⟩, ⟨1, 427, by decide⟩, dy 2831202832476180022511, 105⟩

theorem ph2135_ok : phOK t2135p ph2135 && decide (Q.Le ⟨2692313, 10000, by decide⟩ (phBox t2135p ph2135).1) && decide (Q.Le (phBox t2135p ph2135).2 ⟨673087, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(427/2) ∈ [269.23130, 269.23480]`.** -/
theorem phase_half2135 : R.Le (R.ofQ ⟨2692313, 10000, by decide⟩) (phE (R.ofQ t2135p)).im ∧ R.Le (phE (R.ofQ t2135p)).im (R.ofQ ⟨673087, 2500, by decide⟩) := by
  have h := ph2135_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

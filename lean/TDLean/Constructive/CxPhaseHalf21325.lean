/-
  TDLean.Constructive.CxPhaseHalf21325 -- **the certified phase `B(853/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `268.792388457124`.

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


abbrev t21325p : Q := ⟨853, 4, by decide⟩

/-- The phase datum at `t = 853/4`. -/
def ph21325 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨727613, 64, by decide⟩, dy 11289724840435642293045027, dy 11289724840435644710896667, ⟨2, 853, by decide⟩, ⟨44289405197913666775, 18889465931478580854784, by decide⟩, 105⟩

theorem ph21325_ok : phOK t21325p ph21325 && decide (Q.Le ⟨2687907, 10000, by decide⟩ (phBox t21325p ph21325).1) && decide (Q.Le (phBox t21325p ph21325).2 ⟨2687941, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(853/4) ∈ [268.79070, 268.79410]`.** -/
theorem phase_half21325 : R.Le (R.ofQ ⟨2687907, 10000, by decide⟩) (phE (R.ofQ t21325p)).im ∧ R.Le (phE (R.ofQ t21325p)).im (R.ofQ ⟨2687941, 10000, by decide⟩) := by
  have h := ph21325_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

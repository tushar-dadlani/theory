/-
  TDLean.Constructive.CxPhaseHalf10525 -- **the certified phase `B(421/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `95.305613874160`.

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


abbrev t10525p : Q := ⟨421, 4, by decide⟩

/-- The phase datum at `t = 421/4`. -/
def ph10525 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨177245, 64, by decide⟩, ⟨4791217922424397852776063, 604462909807314587353088, by decide⟩, dy 9582435844848798123403767, ⟨2, 421, by decide⟩, dy 5743072329381059884177, 51⟩

theorem ph10525_ok : phOK t10525p ph10525 && decide (Q.Le ⟨476511, 5000, by decide⟩ (phBox t10525p ph10525).1) && decide (Q.Le (phBox t10525p ph10525).2 ⟨95309, 1000, by decide⟩) = true := by
  decide +kernel

/-- **`B(421/4) ∈ [95.30220, 95.30900]`.** -/
theorem phase_half10525 : R.Le (R.ofQ ⟨476511, 5000, by decide⟩) (phE (R.ofQ t10525p)).im ∧ R.Le (phE (R.ofQ t10525p)).im (R.ofQ ⟨95309, 1000, by decide⟩) := by
  have h := ph10525_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxPhaseHalf845 -- **the certified phase `B(169/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `67.161966094047`.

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


abbrev t845p : Q := ⟨169, 2, by decide⟩

/-- The phase datum at `t = 169/2`. -/
def ph845 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨14281, 8, by decide⟩, dy 9051522250581175271624665, ⟨4525761125290588844738153, 604462909807314587353088, by decide⟩, ⟨1, 169, by decide⟩, ⟨3576661865759094459943, 604462909807314587353088, by decide⟩, 41⟩

theorem ph845_ok : phOK t845p ph845 && decide (Q.Le ⟨335789, 5000, by decide⟩ (phBox t845p ph845).1) && decide (Q.Le (phBox t845p ph845).2 ⟨671661, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(169/2) ∈ [67.15780, 67.16610]`.** -/
theorem phase_half845 : R.Le (R.ofQ ⟨335789, 5000, by decide⟩) (phE (R.ofQ t845p)).im ∧ R.Le (phE (R.ofQ t845p)).im (R.ofQ ⟨671661, 10000, by decide⟩) := by
  have h := ph845_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

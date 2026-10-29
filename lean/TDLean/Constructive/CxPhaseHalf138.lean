/-
  TDLean.Constructive.CxPhaseHalf138 -- **the certified phase `B(138)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `143.775646300619`.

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


abbrev t138p : Q := ⟨138, 1, by decide⟩

/-- The phase datum at `t = 138`. -/
def ph138 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨76177, 16, by decide⟩, ⟨1279682152859286870013241, 151115727451828646838272, by decide⟩, ⟨159960269107410896530587, 18889465931478580854784, by decide⟩, ⟨1, 276, by decide⟩, dy 4380146846379436651513, 68⟩

theorem ph138_ok : phOK t138p ph138 && decide (Q.Le ⟨1437731, 10000, by decide⟩ (phBox t138p ph138).1) && decide (Q.Le (phBox t138p ph138).2 ⟨718891, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(138) ∈ [143.77310, 143.77820]`.** -/
theorem phase_half138 : R.Le (R.ofQ ⟨1437731, 10000, by decide⟩) (phE (R.ofQ t138p)).im ∧ R.Le (phE (R.ofQ t138p)).im (R.ofQ ⟨718891, 5000, by decide⟩) := by
  have h := ph138_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

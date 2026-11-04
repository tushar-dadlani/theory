/-
  TDLean.Constructive.CxPhaseHalf2055 -- **the certified phase `B(411/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `255.205924738353`.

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


abbrev t2055p : Q := ⟨411, 2, by decide⟩

/-- The phase datum at `t = 411/2`. -/
def ph2055 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨84461, 8, by decide⟩, ⟨1400027316595912907165635, 151115727451828646838272, by decide⟩, ⟨700013658297956604698545, 75557863725914323419136, by decide⟩, ⟨1, 411, by decide⟩, ⟨183838721721240215095, 75557863725914323419136, by decide⟩, 101⟩

theorem ph2055_ok : phOK t2055p ph2055 && decide (Q.Le ⟨2552041, 10000, by decide⟩ (phBox t2055p ph2055).1) && decide (Q.Le (phBox t2055p ph2055).2 ⟨2552077, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(411/2) ∈ [255.20410, 255.20770]`.** -/
theorem phase_half2055 : R.Le (R.ofQ ⟨2552041, 10000, by decide⟩) (phE (R.ofQ t2055p)).im ∧ R.Le (phE (R.ofQ t2055p)).im (R.ofQ ⟨2552077, 10000, by decide⟩) := by
  have h := ph2055_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxPhaseHalf11175 -- **the certified phase `B(447/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `104.563861718425`.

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


abbrev t11175p : Q := ⟨447, 4, by decide⟩

/-- The phase datum at `t = 447/4`. -/
def ph11175 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨199813, 64, by decide⟩, dy 9727324362633711361675785, dy 9727324362633713779527425, ⟨2, 447, by decide⟩, ⟨676128496924987433389, 151115727451828646838272, by decide⟩, 54⟩

theorem ph11175_ok : phOK t11175p ph11175 && decide (Q.Le ⟨1045607, 10000, by decide⟩ (phBox t11175p ph11175).1) && decide (Q.Le (phBox t11175p ph11175).2 ⟨1045671, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(447/4) ∈ [104.56070, 104.56710]`.** -/
theorem phase_half11175 : R.Le (R.ofQ ⟨1045607, 10000, by decide⟩) (phE (R.ofQ t11175p)).im ∧ R.Le (phE (R.ofQ t11175p)).im (R.ofQ ⟨1045671, 10000, by decide⟩) := by
  have h := ph11175_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

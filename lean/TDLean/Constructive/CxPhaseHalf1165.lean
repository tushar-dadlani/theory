/-
  TDLean.Constructive.CxPhaseHalf1165 -- **the certified phase `B(233/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `111.449737883073`.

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


abbrev t1165p : Q := ⟨233, 2, by decide⟩

/-- The phase datum at `t = 233/2`. -/
def ph1165 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨27145, 8, by decide⟩, dy 9827970435100786543809289, dy 9827970435100788961660929, ⟨1, 233, by decide⟩, dy 5188490973893652090919, 57⟩

theorem ph1165_ok : phOK t1165p ph1165 && decide (Q.Le ⟨1114467, 10000, by decide⟩ (phBox t1165p ph1165).1) && decide (Q.Le (phBox t1165p ph1165).2 ⟨69658, 625, by decide⟩) = true := by
  decide +kernel

/-- **`B(233/2) ∈ [111.44670, 111.45280]`.** -/
theorem phase_half1165 : R.Le (R.ofQ ⟨1114467, 10000, by decide⟩) (phE (R.ofQ t1165p)).im ∧ R.Le (phE (R.ofQ t1165p)).im (R.ofQ ⟨69658, 625, by decide⟩) := by
  have h := ph1165_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

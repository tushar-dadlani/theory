/-
  TDLean.Constructive.CxPhaseHalf1215 -- **the certified phase `B(243/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `118.802603797568`.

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


abbrev t1215p : Q := ⟨243, 2, by decide⟩

/-- The phase datum at `t = 243/2`. -/
def ph1215 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨29525, 8, by decide⟩, ⟨4964786997385763743696479, 604462909807314587353088, by decide⟩, dy 9929573994771529905244599, ⟨1, 243, by decide⟩, ⟨1243743822286353182029, 302231454903657293676544, by decide⟩, 59⟩

theorem ph1215_ok : phOK t1215p ph1215 && decide (Q.Le ⟨1187997, 10000, by decide⟩ (phBox t1215p ph1215).1) && decide (Q.Le (phBox t1215p ph1215).2 ⟨148507, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(243/2) ∈ [118.79970, 118.80560]`.** -/
theorem phase_half1215 : R.Le (R.ofQ ⟨1187997, 10000, by decide⟩) (phE (R.ofQ t1215p)).im ∧ R.Le (phE (R.ofQ t1215p)).im (R.ofQ ⟨148507, 1250, by decide⟩) := by
  have h := ph1215_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

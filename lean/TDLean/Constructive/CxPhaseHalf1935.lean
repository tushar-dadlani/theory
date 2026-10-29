/-
  TDLean.Constructive.CxPhaseHalf1935 -- **the certified phase `B(387/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `234.459263064386`.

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


abbrev t1935p : Q := ⟨387, 2, by decide⟩

/-- The phase datum at `t = 387/2`. -/
def ph1935 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨74885, 8, by decide⟩, dy 11054740889687440334291971, dy 11054740889687442752143611, ⟨1, 387, by decide⟩, dy 3123832374625304908231, 95⟩

theorem ph1935_ok : phOK t1935p ph1935 && decide (Q.Le ⟨1172287, 5000, by decide⟩ (phBox t1935p ph1935).1) && decide (Q.Le (phBox t1935p ph1935).2 ⟨586153, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(387/2) ∈ [234.45740, 234.46120]`.** -/
theorem phase_half1935 : R.Le (R.ofQ ⟨1172287, 5000, by decide⟩) (phE (R.ofQ t1935p)).im ∧ R.Le (phE (R.ofQ t1935p)).im (R.ofQ ⟨586153, 2500, by decide⟩) := by
  have h := ph1935_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

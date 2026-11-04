/-
  TDLean.Constructive.CxPhaseHalf2315 -- **the certified phase `B(463/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `301.333960775823`.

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


abbrev t2315p : Q := ⟨463, 2, by decide⟩

/-- The phase datum at `t = 463/2`. -/
def ph2315 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨107185, 8, by decide⟩, ⟨2872066241206240525063525, 302231454903657293676544, by decide⟩, ⟨2872066241206241129526435, 302231454903657293676544, by decide⟩, ⟨1, 463, by decide⟩, dy 2611066824620387214775, 114⟩

theorem ph2315_ok : phOK t2315p ph2315 && decide (Q.Le ⟨753331, 2500, by decide⟩ (phBox t2315p ph2315).1) && decide (Q.Le (phBox t2315p ph2315).2 ⟨753339, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(463/2) ∈ [301.33240, 301.33560]`.** -/
theorem phase_half2315 : R.Le (R.ofQ ⟨753331, 2500, by decide⟩) (phE (R.ofQ t2315p)).im ∧ R.Le (phE (R.ofQ t2315p)).im (R.ofQ ⟨753339, 2500, by decide⟩) := by
  have h := ph2315_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

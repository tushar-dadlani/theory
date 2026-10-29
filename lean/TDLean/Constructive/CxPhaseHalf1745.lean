/-
  TDLean.Constructive.CxPhaseHalf1745 -- **the certified phase `B(349/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `202.381535077529`.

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


abbrev t1745p : Q := ⟨349, 2, by decide⟩

/-- The phase datum at `t = 349/2`. -/
def ph1745 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨60901, 8, by decide⟩, dy 10804851076791443325821447, dy 10804851076791445743673087, ⟨1, 349, by decide⟩, ⟨865990337505952715305, 302231454903657293676544, by decide⟩, 86⟩

theorem ph1745_ok : phOK t1745p ph1745 && decide (Q.Le ⟨404759, 2000, by decide⟩ (phBox t1745p ph1745).1) && decide (Q.Le (phBox t1745p ph1745).2 ⟨505959, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(349/2) ∈ [202.37950, 202.38360]`.** -/
theorem phase_half1745 : R.Le (R.ofQ ⟨404759, 2000, by decide⟩) (phE (R.ofQ t1745p)).im ∧ R.Le (phE (R.ofQ t1745p)).im (R.ofQ ⟨505959, 2500, by decide⟩) := by
  have h := ph1745_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

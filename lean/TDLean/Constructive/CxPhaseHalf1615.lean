/-
  TDLean.Constructive.CxPhaseHalf1615 -- **the certified phase `B(323/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `181.023679062145`.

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


abbrev t1615p : Q := ⟨323, 2, by decide⟩

/-- The phase datum at `t = 323/2`. -/
def ph1615 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨52165, 8, by decide⟩, dy 10617663634686799181624211, dy 10617663634686801599475851, ⟨1, 323, by decide⟩, dy 3742792436822313514401, 79⟩

theorem ph1615_ok : phOK t1615p ph1615 && decide (Q.Le ⟨905107, 5000, by decide⟩ (phBox t1615p ph1615).1) && decide (Q.Le (phBox t1615p ph1615).2 ⟨1810259, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(323/2) ∈ [181.02140, 181.02590]`.** -/
theorem phase_half1615 : R.Le (R.ofQ ⟨905107, 5000, by decide⟩) (phE (R.ofQ t1615p)).im ∧ R.Le (phE (R.ofQ t1615p)).im (R.ofQ ⟨1810259, 10000, by decide⟩) := by
  have h := ph1615_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxPhaseHalf176 -- **the certified phase `B(176)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `204.877775975202`.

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


abbrev t176p : Q := ⟨176, 1, by decide⟩

/-- The phase datum at `t = 176`. -/
def ph176 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨123905, 16, by decide⟩, ⟨5412772956591903186852345, 604462909807314587353088, by decide⟩, dy 10825545913183808791556331, ⟨1, 352, by decide⟩, dy 3434439111681431616175, 87⟩

theorem ph176_ok : phOK t176p ph176 && decide (Q.Le ⟨2048757, 10000, by decide⟩ (phBox t176p ph176).1) && decide (Q.Le (phBox t176p ph176).2 ⟨1024399, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(176) ∈ [204.87570, 204.87980]`.** -/
theorem phase_half176 : R.Le (R.ofQ ⟨2048757, 10000, by decide⟩) (phE (R.ofQ t176p)).im ∧ R.Le (phE (R.ofQ t176p)).im (R.ofQ ⟨1024399, 5000, by decide⟩) := by
  have h := ph176_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

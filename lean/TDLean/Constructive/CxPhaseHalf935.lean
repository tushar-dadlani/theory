/-
  TDLean.Constructive.CxPhaseHalf935 -- **the certified phase `B(187/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `79.088250535731`.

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


abbrev t935p : Q := ⟨187, 2, by decide⟩

/-- The phase datum at `t = 187/2`. -/
def ph935 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨17485, 8, by decide⟩, dy 9296225021623898481595973, dy 9296225021623900899447613, ⟨1, 187, by decide⟩, ⟨1616195582922907161399, 302231454903657293676544, by decide⟩, 45⟩

theorem ph935_ok : phOK t935p ph935 && decide (Q.Le ⟨197711, 2500, by decide⟩ (phBox t935p ph935).1) && decide (Q.Le (phBox t935p ph935).2 ⟨790921, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(187/2) ∈ [79.08440, 79.09210]`.** -/
theorem phase_half935 : R.Le (R.ofQ ⟨197711, 2500, by decide⟩) (phE (R.ofQ t935p)).im ∧ R.Le (phE (R.ofQ t935p)).im (R.ofQ ⟨790921, 10000, by decide⟩) := by
  have h := ph935_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

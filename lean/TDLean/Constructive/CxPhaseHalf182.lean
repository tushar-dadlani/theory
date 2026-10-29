/-
  TDLean.Constructive.CxPhaseHalf182 -- **the certified phase `B(182)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `214.926126615796`.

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


abbrev t182p : Q := ⟨182, 1, by decide⟩

/-- The phase datum at `t = 182`. -/
def ph182 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨132497, 16, by decide⟩, ⟨170415596505845544812235, 18889465931478580854784, by decide⟩, ⟨1363324772046764660729335, 151115727451828646838272, by decide⟩, ⟨1, 364, by decide⟩, dy 3321216423664200627693, 90⟩

theorem ph182_ok : phOK t182p ph182 && decide (Q.Le ⟨2149241, 10000, by decide⟩ (phBox t182p ph182).1) && decide (Q.Le (phBox t182p ph182).2 ⟨2149281, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(182) ∈ [214.92410, 214.92810]`.** -/
theorem phase_half182 : R.Le (R.ofQ ⟨2149241, 10000, by decide⟩) (phE (R.ofQ t182p)).im ∧ R.Le (phE (R.ofQ t182p)).im (R.ofQ ⟨2149281, 10000, by decide⟩) := by
  have h := ph182_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

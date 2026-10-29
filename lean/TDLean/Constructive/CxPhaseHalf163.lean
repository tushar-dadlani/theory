/-
  TDLean.Constructive.CxPhaseHalf163 -- **the certified phase `B(163)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `183.462111674230`.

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


abbrev t163p : Q := ⟨163, 1, by decide⟩

/-- The phase datum at `t = 163`. -/
def ph163 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨106277, 16, by decide⟩, dy 10640016601389220954709345, dy 10640016601389223372560985, ⟨1, 326, by decide⟩, dy 3708349778697710185839, 80⟩

theorem ph163_ok : phOK t163p ph163 && decide (Q.Le ⟨1834599, 10000, by decide⟩ (phBox t163p ph163).1) && decide (Q.Le (phBox t163p ph163).2 ⟨1834643, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(163) ∈ [183.45990, 183.46430]`.** -/
theorem phase_half163 : R.Le (R.ofQ ⟨1834599, 10000, by decide⟩) (phE (R.ofQ t163p)).im ∧ R.Le (phE (R.ofQ t163p)).im (R.ofQ ⟨1834643, 10000, by decide⟩) := by
  have h := ph163_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

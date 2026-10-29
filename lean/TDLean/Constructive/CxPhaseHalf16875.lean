/-
  TDLean.Constructive.CxPhaseHalf16875 -- **the certified phase `B(675/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `192.872831120209`.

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


abbrev t16875p : Q := ⟨675, 4, by decide⟩

/-- The phase datum at `t = 675/4`. -/
def ph16875 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨455629, 64, by decide⟩, ⟨1340479778974466408598463, 151115727451828646838272, by decide⟩, dy 10723838231795733686639345, ⟨2, 675, by decide⟩, dy 3581991946231371834943, 83⟩

theorem ph16875_ok : phOK t16875p ph16875 && decide (Q.Le ⟨1928707, 10000, by decide⟩ (phBox t16875p ph16875).1) && decide (Q.Le (phBox t16875p ph16875).2 ⟨1543, 8, by decide⟩) = true := by
  decide +kernel

/-- **`B(675/4) ∈ [192.87070, 192.87500]`.** -/
theorem phase_half16875 : R.Le (R.ofQ ⟨1928707, 10000, by decide⟩) (phE (R.ofQ t16875p)).im ∧ R.Le (phE (R.ofQ t16875p)).im (R.ofQ ⟨1543, 8, by decide⟩) := by
  have h := ph16875_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

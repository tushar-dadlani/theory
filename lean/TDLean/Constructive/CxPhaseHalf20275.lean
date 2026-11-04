/-
  TDLean.Constructive.CxPhaseHalf20275 -- **the certified phase `B(811/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `250.419771220505`.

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


abbrev t20275p : Q := ⟨811, 4, by decide⟩

/-- The phase datum at `t = 811/4`. -/
def ph20275 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨657725, 64, by decide⟩, ⟨87247223489032152615483, 9444732965739290427392, by decide⟩, ⟨1395955575824514744079183, 151115727451828646838272, by decide⟩, ⟨2, 811, by decide⟩, ⟨745328834085524113459, 302231454903657293676544, by decide⟩, 100⟩

theorem ph20275_ok : phOK t20275p ph20275 && decide (Q.Le ⟨125209, 500, by decide⟩ (phBox t20275p ph20275).1) && decide (Q.Le (phBox t20275p ph20275).2 ⟨313027, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(811/4) ∈ [250.41800, 250.42160]`.** -/
theorem phase_half20275 : R.Le (R.ofQ ⟨125209, 500, by decide⟩) (phE (R.ofQ t20275p)).im ∧ R.Le (phE (R.ofQ t20275p)).im (R.ofQ ⟨313027, 1250, by decide⟩) := by
  have h := ph20275_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

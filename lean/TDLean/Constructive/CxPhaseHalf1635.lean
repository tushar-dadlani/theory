/-
  TDLean.Constructive.CxPhaseHalf1635 -- **the certified phase `B(327/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `184.276459484232`.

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


abbrev t1635p : Q := ⟨327, 2, by decide⟩

/-- The phase datum at `t = 327/2`. -/
def ph1635 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨53465, 8, by decide⟩, dy 10647421902609343403035747, dy 10647421902609345820887387, ⟨1, 327, by decide⟩, dy 3697009330309023478071, 80⟩

theorem ph1635_ok : phOK t1635p ph1635 && decide (Q.Le ⟨921371, 5000, by decide⟩ (phBox t1635p ph1635).1) && decide (Q.Le (phBox t1635p ph1635).2 ⟨1842787, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(327/2) ∈ [184.27420, 184.27870]`.** -/
theorem phase_half1635 : R.Le (R.ofQ ⟨921371, 5000, by decide⟩) (phE (R.ofQ t1635p)).im ∧ R.Le (phE (R.ofQ t1635p)).im (R.ofQ ⟨1842787, 10000, by decide⟩) := by
  have h := ph1635_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

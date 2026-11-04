/-
  TDLean.Constructive.CxPhaseHalf2205 -- **the certified phase `B(441/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `281.629925546387`.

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


abbrev t2205p : Q := ⟨441, 2, by decide⟩

/-- The phase datum at `t = 441/2`. -/
def ph2205 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨97241, 8, by decide⟩, ⟨2842639814024958002984825, 302231454903657293676544, by decide⟩, dy 11370559256099834429790941, ⟨1, 441, by decide⟩, dy 2741323690626543783099, 109⟩

theorem ph2205_ok : phOK t2205p ph2205 && decide (Q.Le ⟨2816283, 10000, by decide⟩ (phBox t2205p ph2205).1) && decide (Q.Le (phBox t2205p ph2205).2 ⟨704079, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(441/2) ∈ [281.62830, 281.63160]`.** -/
theorem phase_half2205 : R.Le (R.ofQ ⟨2816283, 10000, by decide⟩) (phE (R.ofQ t2205p)).im ∧ R.Le (phE (R.ofQ t2205p)).im (R.ofQ ⟨704079, 2500, by decide⟩) := by
  have h := ph2205_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

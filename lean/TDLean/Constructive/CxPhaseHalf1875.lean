/-
  TDLean.Constructive.CxPhaseHalf1875 -- **the certified phase `B(375/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `224.224092696891`.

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


abbrev t1875p : Q := ⟨375, 2, by decide⟩

/-- The phase datum at `t = 375/2`. -/
def ph1875 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨70313, 8, by decide⟩, dy 10978582310770367553506255, dy 10978582310770369971357895, ⟨1, 375, by decide⟩, ⟨1611897272033217187547, 604462909807314587353088, by decide⟩, 92⟩

theorem ph1875_ok : phOK t1875p ph1875 && decide (Q.Le ⟨2242221, 10000, by decide⟩ (phBox t1875p ph1875).1) && decide (Q.Le (phBox t1875p ph1875).2 ⟨112113, 500, by decide⟩) = true := by
  decide +kernel

/-- **`B(375/2) ∈ [224.22210, 224.22600]`.** -/
theorem phase_half1875 : R.Le (R.ofQ ⟨2242221, 10000, by decide⟩) (phE (R.ofQ t1875p)).im ∧ R.Le (phE (R.ofQ t1875p)).im (R.ofQ ⟨112113, 500, by decide⟩) := by
  have h := ph1875_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

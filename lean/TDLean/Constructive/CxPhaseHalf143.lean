/-
  TDLean.Constructive.CxPhaseHalf143 -- **the certified phase `B(143)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `151.543792916194`.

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


abbrev t143p : Q := ⟨143, 1, by decide⟩

/-- The phase datum at `t = 143`. -/
def ph143 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨81797, 16, by decide⟩, ⟨2580877439361666923405653, 302231454903657293676544, by decide⟩, dy 10323509757446670111474253, ⟨1, 286, by decide⟩, dy 4226996129586625138049, 70⟩

theorem ph143_ok : phOK t143p ph143 && decide (Q.Le ⟨1515413, 10000, by decide⟩ (phBox t143p ph143).1) && decide (Q.Le (phBox t143p ph143).2 ⟨1515463, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(143) ∈ [151.54130, 151.54630]`.** -/
theorem phase_half143 : R.Le (R.ofQ ⟨1515413, 10000, by decide⟩) (phE (R.ofQ t143p)).im ∧ R.Le (phE (R.ofQ t143p)).im (R.ofQ ⟨1515463, 10000, by decide⟩) := by
  have h := ph143_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

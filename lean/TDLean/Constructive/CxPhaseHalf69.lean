/-
  TDLean.Constructive.CxPhaseHalf69 -- **the certified phase `B(69)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `47.779933871600`.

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


abbrev t69p : Q := ⟨69, 1, by decide⟩

/-- The phase datum at `t = 69`. -/
def ph69 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨19045, 16, by decide⟩, ⟨4280788892533987923799591, 604462909807314587353088, by decide⟩, ⟨4280788892533989132725411, 604462909807314587353088, by decide⟩, ⟨1, 138, by decide⟩, ⟨136877792126244604897, 18889465931478580854784, by decide⟩, 33⟩

theorem ph69_ok : phOK t69p ph69 && decide (Q.Le ⟨119437, 2500, by decide⟩ (phBox t69p ph69).1) && decide (Q.Le (phBox t69p ph69).2 ⟨477851, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(69) ∈ [47.77480, 47.78510]`.** -/
theorem phase_half69 : R.Le (R.ofQ ⟨119437, 2500, by decide⟩) (phE (R.ofQ t69p)).im ∧ R.Le (phE (R.ofQ t69p)).im (R.ofQ ⟨477851, 10000, by decide⟩) := by
  have h := ph69_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

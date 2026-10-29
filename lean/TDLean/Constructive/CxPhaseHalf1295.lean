/-
  TDLean.Constructive.CxPhaseHalf1295 -- **the certified phase `B(259/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `130.779545790139`.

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


abbrev t1295p : Q := ⟨259, 2, by decide⟩

/-- The phase datum at `t = 259/2`. -/
def ph1295 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨33541, 8, by decide⟩, dy 10083749766154337537776521, dy 10083749766154339955628161, ⟨1, 259, by decide⟩, ⟨1166911015805591693663, 302231454903657293676544, by decide⟩, 63⟩

theorem ph1295_ok : phOK t1295p ph1295 && decide (Q.Le ⟨163471, 1250, by decide⟩ (phBox t1295p ph1295).1) && decide (Q.Le (phBox t1295p ph1295).2 ⟨1307823, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(259/2) ∈ [130.77680, 130.78230]`.** -/
theorem phase_half1295 : R.Le (R.ofQ ⟨163471, 1250, by decide⟩) (phE (R.ofQ t1295p)).im ∧ R.Le (phE (R.ofQ t1295p)).im (R.ofQ ⟨1307823, 10000, by decide⟩) := by
  have h := ph1295_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

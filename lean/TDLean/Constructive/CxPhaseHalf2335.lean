/-
  TDLean.Constructive.CxPhaseHalf2335 -- **the certified phase `B(467/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `304.944963913907`.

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


abbrev t2335p : Q := ⟨467, 2, by decide⟩

/-- The phase datum at `t = 467/2`. -/
def ph2335 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨109045, 8, by decide⟩, ⟨719316482541561523068547, 75557863725914323419136, by decide⟩, ⟨1438632965083123348368549, 151115727451828646838272, by decide⟩, ⟨1, 467, by decide⟩, dy 2588702295211229621823, 115⟩

theorem ph2335_ok : phOK t2335p ph2335 && decide (Q.Le ⟨1524717, 5000, by decide⟩ (phBox t2335p ph2335).1) && decide (Q.Le (phBox t2335p ph2335).2 ⟨1524733, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(467/2) ∈ [304.94340, 304.94660]`.** -/
theorem phase_half2335 : R.Le (R.ofQ ⟨1524717, 5000, by decide⟩) (phE (R.ofQ t2335p)).im ∧ R.Le (phE (R.ofQ t2335p)).im (R.ofQ ⟨1524733, 5000, by decide⟩) := by
  have h := ph2335_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

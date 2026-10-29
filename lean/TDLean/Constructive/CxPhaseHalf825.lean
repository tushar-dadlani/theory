/-
  TDLean.Constructive.CxPhaseHalf825 -- **the certified phase `B(165/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `64.575074224026`.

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


abbrev t825p : Q := ⟨165, 2, by decide⟩

/-- The phase datum at `t = 165/2`. -/
def ph825 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨13613, 8, by decide⟩, ⟨4496804472285504632797149, 604462909807314587353088, by decide⟩, ⟨4496804472285505841722969, 604462909807314587353088, by decide⟩, ⟨1, 165, by decide⟩, ⟨457920840256780465299, 75557863725914323419136, by decide⟩, 40⟩

theorem ph825_ok : phOK t825p ph825 && decide (Q.Le ⟨161427, 2500, by decide⟩ (phBox t825p ph825).1) && decide (Q.Le (phBox t825p ph825).2 ⟨645793, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(165/2) ∈ [64.57080, 64.57930]`.** -/
theorem phase_half825 : R.Le (R.ofQ ⟨161427, 2500, by decide⟩) (phE (R.ofQ t825p)).im ∧ R.Le (phE (R.ofQ t825p)).im (R.ofQ ⟨645793, 10000, by decide⟩) := by
  have h := ph825_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

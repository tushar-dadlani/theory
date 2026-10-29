/-
  TDLean.Constructive.CxPhaseHalf84 -- **the certified phase `B(84)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `66.513001792630`.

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


abbrev t84p : Q := ⟨84, 1, by decide⟩

/-- The phase datum at `t = 84`. -/
def ph84 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨28225, 16, by decide⟩, ⟨4518586722980563228282879, 604462909807314587353088, by decide⟩, ⟨4518586722980564437208699, 604462909807314587353088, by decide⟩, ⟨1, 168, by decide⟩, ⟨3597951018351542609167, 604462909807314587353088, by decide⟩, 41⟩

theorem ph84_ok : phOK t84p ph84 && decide (Q.Le ⟨41568, 625, by decide⟩ (phBox t84p ph84).1) && decide (Q.Le (phBox t84p ph84).2 ⟨166293, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(84) ∈ [66.50880, 66.51720]`.** -/
theorem phase_half84 : R.Le (R.ofQ ⟨41568, 625, by decide⟩) (phE (R.ofQ t84p)).im ∧ R.Le (phE (R.ofQ t84p)).im (R.ofQ ⟨166293, 2500, by decide⟩) := by
  have h := ph84_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

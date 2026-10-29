/-
  TDLean.Constructive.CxPhaseHalf121 -- **the certified phase `B(121)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `118.062615985626`.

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


abbrev t121p : Q := ⟨121, 1, by decide⟩

/-- The phase datum at `t = 121`. -/
def ph121 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨58565, 16, by decide⟩, ⟨1239950453495756235362427, 151115727451828646838272, by decide⟩, ⟨619975226747878268796941, 75557863725914323419136, by decide⟩, ⟨1, 242, by decide⟩, dy 4995532804738762224651, 59⟩

theorem ph121_ok : phOK t121p ph121 && decide (Q.Le ⟨1180597, 10000, by decide⟩ (phBox t121p ph121).1) && decide (Q.Le (phBox t121p ph121).2 ⟨73791, 625, by decide⟩) = true := by
  decide +kernel

/-- **`B(121) ∈ [118.05970, 118.06560]`.** -/
theorem phase_half121 : R.Le (R.ofQ ⟨1180597, 10000, by decide⟩) (phE (R.ofQ t121p)).im ∧ R.Le (phE (R.ofQ t121p)).im (R.ofQ ⟨73791, 625, by decide⟩) := by
  have h := ph121_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxPhaseHalf21 -- **the certified phase `B(21)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `1.786003920849`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t21p : Q := ⟨21, 1, by decide⟩

/-- The phase datum at `t = 21`. -/
def ph21 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨1765, 16, by decide⟩, ⟨355372603618210827732135, 75557863725914323419136, by decide⟩, dy 5685961657891375661565801, ⟨1, 42, by decide⟩, dy 28778510791733390560239, 9⟩

theorem ph21_ok : phOK t21p ph21 && decide (Q.Le ⟨4421, 2500, by decide⟩ (phBox t21p ph21).1) && decide (Q.Le (phBox t21p ph21).2 ⟨18037, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(21) ∈ [1.76840, 1.80370]`.** -/
theorem phase_half21 : R.Le (R.ofQ ⟨4421, 2500, by decide⟩) (phE (R.ofQ t21p)).im ∧ R.Le (phE (R.ofQ t21p)).im (R.ofQ ⟨18037, 10000, by decide⟩) := by
  have h := ph21_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

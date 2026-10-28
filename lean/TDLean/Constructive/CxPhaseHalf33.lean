/-
  TDLean.Constructive.CxPhaseHalf33 -- **the certified phase `B(33)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `10.480385397746`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t33p : Q := ⟨33, 1, by decide⟩

/-- The phase datum at `t = 33`. -/
def ph33 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨4357, 16, by decide⟩, dy 6778386991653794079539117, dy 6778386991653796497390757, ⟨1, 66, by decide⟩, dy 18315656393359405493675, 15⟩

theorem ph33_ok : phOK t33p ph33 && decide (Q.Le ⟨20939, 2000, by decide⟩ (phBox t33p ph33).1) && decide (Q.Le (phBox t33p ph33).2 ⟨104913, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(33) ∈ [10.46950, 10.49130]`.** -/
theorem phase_half33 : R.Le (R.ofQ ⟨20939, 2000, by decide⟩) (phE (R.ofQ t33p)).im ∧ R.Le (phE (R.ofQ t33p)).im (R.ofQ ⟨104913, 10000, by decide⟩) := by
  have h := ph33_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

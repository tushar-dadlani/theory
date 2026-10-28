/-
  TDLean.Constructive.CxPhaseHalf32 -- **the certified phase `B(32)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `9.658901119323`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t32p : Q := ⟨32, 1, by decide⟩

/-- The phase datum at `t = 32`. -/
def ph32 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨4097, 16, by decide⟩, dy 6704003298858254043977983, ⟨838000412357282057728703, 151115727451828646838272, by decide⟩, ⟨1, 64, by decide⟩, ⟨9443964463973246138319, 604462909807314587353088, by decide⟩, 15⟩

theorem ph32_ok : phOK t32p ph32 && decide (Q.Le ⟨1206, 125, by decide⟩ (phBox t32p ph32).1) && decide (Q.Le (phBox t32p ph32).2 ⟨48349, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(32) ∈ [9.64800, 9.66980]`.** -/
theorem phase_half32 : R.Le (R.ofQ ⟨1206, 125, by decide⟩) (phE (R.ofQ t32p)).im ∧ R.Le (phE (R.ofQ t32p)).im (R.ofQ ⟨48349, 5000, by decide⟩) := by
  have h := ph32_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

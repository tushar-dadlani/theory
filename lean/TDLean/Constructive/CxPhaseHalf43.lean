/-
  TDLean.Constructive.CxPhaseHalf43 -- **the certified phase `B(43)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `19.463106713770`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t43p : Q := ⟨43, 1, by decide⟩

/-- The phase datum at `t = 43`. -/
def ph43 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨7397, 16, by decide⟩, dy 7418260264114582745941455, ⟨927282533014323145474137, 151115727451828646838272, by decide⟩, ⟨1, 86, by decide⟩, dy 14056643470519541339349, 20⟩

theorem ph43_ok : phOK t43p ph43 && decide (Q.Le ⟨48637, 2500, by decide⟩ (phBox t43p ph43).1) && decide (Q.Le (phBox t43p ph43).2 ⟨97357, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(43) ∈ [19.45480, 19.47140]`.** -/
theorem phase_half43 : R.Le (R.ofQ ⟨48637, 2500, by decide⟩) (phE (R.ofQ t43p)).im ∧ R.Le (phE (R.ofQ t43p)).im (R.ofQ ⟨97357, 5000, by decide⟩) := by
  have h := ph43_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

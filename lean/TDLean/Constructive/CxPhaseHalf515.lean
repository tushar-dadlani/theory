/-
  TDLean.Constructive.CxPhaseHalf515 -- **the certified phase `B(103/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `28.031338649004`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t515p : Q := ⟨103, 2, by decide⟩

/-- The phase datum at `t = 103/2`. -/
def ph515 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨5305, 8, by decide⟩, dy 7854346935569344990885309, ⟨3927173467784673704368475, 604462909807314587353088, by decide⟩, ⟨1, 103, by decide⟩, dy 11736775121148678801701, 24⟩

theorem ph515_ok : phOK t515p ph515 && decide (Q.Le ⟨70061, 2500, by decide⟩ (phBox t515p ph515).1) && decide (Q.Le (phBox t515p ph515).2 ⟨280383, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(103/2) ∈ [28.02440, 28.03830]`.** -/
theorem phase_half515 : R.Le (R.ofQ ⟨70061, 2500, by decide⟩) (phE (R.ofQ t515p)).im ∧ R.Le (phE (R.ofQ t515p)).im (R.ofQ ⟨280383, 10000, by decide⟩) := by
  have h := ph515_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

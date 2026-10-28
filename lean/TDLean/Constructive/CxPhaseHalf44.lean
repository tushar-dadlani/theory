/-
  TDLean.Constructive.CxPhaseHalf44 -- **the certified phase `B(44)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `20.430438553154`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t44p : Q := ⟨44, 1, by decide⟩

/-- The phase datum at `t = 44`. -/
def ph44 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨7745, 16, by decide⟩, dy 7473838163989689141600735, ⟨934229770498711444931547, 151115727451828646838272, by decide⟩, ⟨1, 88, by decide⟩, ⟨3434300529971099921463, 302231454903657293676544, by decide⟩, 21⟩

theorem ph44_ok : phOK t44p ph44 && decide (Q.Le ⟨8169, 400, by decide⟩ (phBox t44p ph44).1) && decide (Q.Le (phBox t44p ph44).2 ⟨204383, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(44) ∈ [20.42250, 20.43830]`.** -/
theorem phase_half44 : R.Le (R.ofQ ⟨8169, 400, by decide⟩) (phE (R.ofQ t44p)).im ∧ R.Le (phE (R.ofQ t44p)).im (R.ofQ ⟨204383, 10000, by decide⟩) := by
  have h := ph44_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

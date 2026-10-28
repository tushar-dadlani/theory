/-
  TDLean.Constructive.CxPhaseHalf30 -- **the certified phase `B(30)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `8.063354972057`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx

/-- A dyadic rational `n/2^80`. -/
abbrev dyq (n : Int) : Q := ⟨n, 1208925819614629174706176, by decide⟩


/-- The phase datum at `t = 30`. -/
abbrev t30p : Q := ⟨30, 1, by decide⟩

def ph30 : PhaseD := ⟨dyq 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨3601, 16, by decide⟩, ⟨1636999845986437398478043, 302231454903657293676544, by decide⟩, ⟨1636999845986438002940953, 302231454903657293676544, by decide⟩, ⟨1, 60, by decide⟩, ⟨10073449172427506164823, 604462909807314587353088, by decide⟩, 14⟩

theorem ph30_ok : phOK t30p ph30 && decide (Q.Le ⟨40259, 5000, by decide⟩ (phBox t30p ph30).1) && decide (Q.Le (phBox t30p ph30).2 ⟨80749, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(30) ∈ [8.05180, 8.07490]`.** -/
theorem phase_half30 : R.Le (R.ofQ ⟨40259, 5000, by decide⟩) (phE (R.ofQ t30p)).im ∧ R.Le (phE (R.ofQ t30p)).im (R.ofQ ⟨80749, 10000, by decide⟩) := by
  have h := ph30_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

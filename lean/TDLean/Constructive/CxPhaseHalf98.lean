/-
  TDLean.Constructive.CxPhaseHalf98 -- **the certified phase `B(98)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `85.216644365040`.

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


abbrev t98p : Q := ⟨98, 1, by decide⟩

/-- The phase datum at `t = 98`. -/
def ph98 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨38417, 16, by decide⟩, ⟨1176234444536737122271257, 151115727451828646838272, by decide⟩, dy 9409875556293899396021697, ⟨1, 196, by decide⟩, ⟨3083967678575156468899, 604462909807314587353088, by decide⟩, 48⟩

theorem ph98_ok : phOK t98p ph98 && decide (Q.Le ⟨852131, 10000, by decide⟩ (phBox t98p ph98).1) && decide (Q.Le (phBox t98p ph98).2 ⟨426101, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(98) ∈ [85.21310, 85.22020]`.** -/
theorem phase_half98 : R.Le (R.ofQ ⟨852131, 10000, by decide⟩) (phE (R.ofQ t98p)).im ∧ R.Le (phE (R.ofQ t98p)).im (R.ofQ ⟨426101, 5000, by decide⟩) := by
  have h := ph98_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

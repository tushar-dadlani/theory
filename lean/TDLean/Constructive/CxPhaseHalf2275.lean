/-
  TDLean.Constructive.CxPhaseHalf2275 -- **the certified phase `B(455/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `294.137948405491`.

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


abbrev t2275p : Q := ⟨455, 2, by decide⟩

/-- The phase datum at `t = 455/2`. -/
def ph2275 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨103513, 8, by decide⟩, ⟨2861530723248785024741611, 302231454903657293676544, by decide⟩, ⟨2861530723248785629204521, 302231454903657293676544, by decide⟩, ⟨1, 455, by decide⟩, dy 2656975545307484488725, 112⟩

theorem ph2275_ok : phOK t2275p ph2275 && decide (Q.Le ⟨2941363, 10000, by decide⟩ (phBox t2275p ph2275).1) && decide (Q.Le (phBox t2275p ph2275).2 ⟨735349, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(455/2) ∈ [294.13630, 294.13960]`.** -/
theorem phase_half2275 : R.Le (R.ofQ ⟨2941363, 10000, by decide⟩) (phE (R.ofQ t2275p)).im ∧ R.Le (phE (R.ofQ t2275p)).im (R.ofQ ⟨735349, 2500, by decide⟩) := by
  have h := ph2275_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

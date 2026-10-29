/-
  TDLean.Constructive.CxPhaseHalf66 -- **the certified phase `B(66)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `44.218805059351`.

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


abbrev t66p : Q := ⟨66, 1, by decide⟩

/-- The phase datum at `t = 66`. -/
def ph66 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨17425, 16, by decide⟩, dy 8454105919873262038768343, dy 8454105919873264456619983, ⟨1, 132, by decide⟩, ⟨2289588433357342800323, 302231454903657293676544, by decide⟩, 32⟩

theorem ph66_ok : phOK t66p ph66 && decide (Q.Le ⟨88427, 2000, by decide⟩ (phBox t66p ph66).1) && decide (Q.Le (phBox t66p ph66).2 ⟨442241, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(66) ∈ [44.21350, 44.22410]`.** -/
theorem phase_half66 : R.Le (R.ofQ ⟨88427, 2000, by decide⟩) (phE (R.ofQ t66p)).im ∧ R.Le (phE (R.ofQ t66p)).im (R.ofQ ⟨442241, 10000, by decide⟩) := by
  have h := ph66_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

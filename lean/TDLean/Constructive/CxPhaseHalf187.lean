/-
  TDLean.Constructive.CxPhaseHalf187 -- **the certified phase `B(187)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `223.375453555941`.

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


abbrev t187p : Q := ⟨187, 1, by decide⟩

/-- The phase datum at `t = 187`. -/
def ph187 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨139877, 16, by decide⟩, dy 10972126140312774673144093, dy 10972126140312777090995733, ⟨1, 374, by decide⟩, dy 3232414274546745693631, 92⟩

theorem ph187_ok : phOK t187p ph187 && decide (Q.Le ⟨446747, 2000, by decide⟩ (phBox t187p ph187).1) && decide (Q.Le (phBox t187p ph187).2 ⟨1116887, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(187) ∈ [223.37350, 223.37740]`.** -/
theorem phase_half187 : R.Le (R.ofQ ⟨446747, 2000, by decide⟩) (phE (R.ofQ t187p)).im ∧ R.Le (phE (R.ofQ t187p)).im (R.ofQ ⟨1116887, 5000, by decide⟩) := by
  have h := ph187_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxPhaseHalf1825 -- **the certified phase `B(365/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `215.767999291017`.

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


abbrev t1825p : Q := ⟨365, 2, by decide⟩

/-- The phase datum at `t = 365/2`. -/
def ph1825 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨66613, 8, by decide⟩, dy 10913231468438257261097063, dy 10913231468438259678948703, ⟨1, 365, by decide⟩, ⟨1656058623090513992955, 604462909807314587353088, by decide⟩, 90⟩

theorem ph1825_ok : phOK t1825p ph1825 && decide (Q.Le ⟨107883, 500, by decide⟩ (phBox t1825p ph1825).1) && decide (Q.Le (phBox t1825p ph1825).2 ⟨21577, 100, by decide⟩) = true := by
  decide +kernel

/-- **`B(365/2) ∈ [215.76600, 215.77000]`.** -/
theorem phase_half1825 : R.Le (R.ofQ ⟨107883, 500, by decide⟩) (phE (R.ofQ t1825p)).im ∧ R.Le (phE (R.ofQ t1825p)).im (R.ofQ ⟨21577, 100, by decide⟩) := by
  have h := ph1825_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

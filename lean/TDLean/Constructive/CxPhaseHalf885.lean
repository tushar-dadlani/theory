/-
  TDLean.Constructive.CxPhaseHalf885 -- **the certified phase `B(177/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `72.406222274072`.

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


abbrev t885p : Q := ⟨177, 2, by decide⟩

/-- The phase datum at `t = 177/2`. -/
def ph885 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨15665, 8, by decide⟩, dy 9163346609771447240141857, dy 9163346609771449657993497, ⟨1, 177, by decide⟩, ⟨213438022099065492937, 37778931862957161709568, by decide⟩, 43⟩

theorem ph885_ok : phOK t885p ph885 && decide (Q.Le ⟨362011, 5000, by decide⟩ (phBox t885p ph885).1) && decide (Q.Le (phBox t885p ph885).2 ⟨362051, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(177/2) ∈ [72.40220, 72.41020]`.** -/
theorem phase_half885 : R.Le (R.ofQ ⟨362011, 5000, by decide⟩) (phE (R.ofQ t885p)).im ∧ R.Le (phE (R.ofQ t885p)).im (R.ofQ ⟨362051, 5000, by decide⟩) := by
  have h := ph885_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

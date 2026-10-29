/-
  TDLean.Constructive.CxPhaseHalf156 -- **the certified phase `B(156)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `172.142860222111`.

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


abbrev t156p : Q := ⟨156, 1, by decide⟩

/-- The phase datum at `t = 156`. -/
def ph156 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨97345, 16, by decide⟩, dy 10533887997301968758112167, dy 10533887997301971175963807, ⟨1, 312, by decide⟩, dy 3874748974156713240557, 77⟩

theorem ph156_ok : phOK t156p ph156 && decide (Q.Le ⟨860703, 5000, by decide⟩ (phBox t156p ph156).1) && decide (Q.Le (phBox t156p ph156).2 ⟨430363, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(156) ∈ [172.14060, 172.14520]`.** -/
theorem phase_half156 : R.Le (R.ofQ ⟨860703, 5000, by decide⟩) (phE (R.ofQ t156p)).im ∧ R.Le (phE (R.ofQ t156p)).im (R.ofQ ⟨430363, 2500, by decide⟩) := by
  have h := ph156_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

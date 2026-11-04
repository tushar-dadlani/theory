/-
  TDLean.Constructive.CxPhaseHalf21925 -- **the certified phase `B(877/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `279.407942400621`.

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


abbrev t21925p : Q := ⟨877, 4, by decide⟩

/-- The phase datum at `t = 877/4`. -/
def ph21925 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨769133, 64, by decide⟩, ⟨5678406843376660558555583, 604462909807314587353088, by decide⟩, ⟨5678406843376661767481403, 604462909807314587353088, by decide⟩, ⟨2, 877, by decide⟩, ⟨689238155001414215907, 302231454903657293676544, by decide⟩, 108⟩

theorem ph21925_ok : phOK t21925p ph21925 && decide (Q.Le ⟨2794063, 10000, by decide⟩ (phBox t21925p ph21925).1) && decide (Q.Le (phBox t21925p ph21925).2 ⟨174631, 625, by decide⟩) = true := by
  decide +kernel

/-- **`B(877/4) ∈ [279.40630, 279.40960]`.** -/
theorem phase_half21925 : R.Le (R.ofQ ⟨2794063, 10000, by decide⟩) (phE (R.ofQ t21925p)).im ∧ R.Le (phE (R.ofQ t21925p)).im (R.ofQ ⟨174631, 625, by decide⟩) := by
  have h := ph21925_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive

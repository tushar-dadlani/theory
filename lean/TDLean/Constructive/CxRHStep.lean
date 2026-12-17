/-
  TDLean.Constructive.CxRHStep -- **The target as an inductive step, and as windows.**

  `Cx.Loc n` (W751) is RH up to height `n`. This file states the two reformulations of the thesis:

  * `Cx.loc_mono`: `Loc (n+1) → Loc n`; `Cx.rh_iff_step_base : RiemannHypothesis ↔ Loc 0 ∧ ∀ n, Loc n → Loc (n+1)`
    (induction on the height). With the unconditional base `Cx.loc0` (`CxRHStepBase`, from `Cx.loc7`),
    `Cx.rh_iff_step : RiemannHypothesis ↔ ∀ n, Loc n → Loc (n+1)`: RH is exactly the inductive step.
  * `Cx.Win n`: **RH on the window** `n − 1 ≤ |Im s| ≤ n + 1` (windows overlap by `1`, so a point is placed in a window
    by cotransitivity, with no decision on reals). `Cx.loc_succ_iff : Loc (n+1) ↔ Loc n ∧ Win n` and
    **`Cx.rh_iff_windows : RiemannHypothesis ↔ ∀ n, Win n`** (no base needed: `Win 0` covers `|Im s| ≤ 1`).

  A window statement is a rate statement (ζ apart from `0` with an index), the form every certificate in the library
  proves: the window checker `Cx.chkW_sound` (W747) gives it on its windows, the target's tests `Cx.rh_iff_halts` give
  it through the boxes. A concrete Boolean checker that is complete for every window would need simple zeros (its hole
  discs; cf. `Cx.gd_simple`), so the certificate here is the rate itself.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHGood
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Monotonicity and the step -/

theorem st_mq_le (n : Nat) : R.Le (R.ofQ (mq n)) (R.ofQ (mq (n + 1))) :=
  R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.le_succ n)))

/-- **RH up to height `n+1` gives RH up to height `n`.** -/
theorem loc_mono {n : Nat} (h : Loc (n + 1)) : Loc n := fun j S s hs hS m him hm =>
  h j S s hs hS m (R.le_trans him (st_mq_le n)) hm

/-- **RH is RH at height `0` plus the inductive step.** -/
theorem rh_iff_step_base : RiemannHypothesis ↔ Loc 0 ∧ ∀ n, Loc n → Loc (n + 1) := by
  constructor
  · intro h; exact ⟨loc_of_rh h 0, fun n _ => loc_of_rh h (n + 1)⟩
  · intro ⟨h0, hs⟩
    refine rh_of_loc (fun n => ?_)
    induction n with
    | zero => exact h0
    | succ n ih => exact hs n ih

/-! ## Windows -/

/-- **RH on the window** `n − 1 ≤ |Im s| ≤ n + 1`. -/
def Win (n : Nat) : Prop :=
  ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (R.ofQ (mq n + -(mq 1))) (R.abs s.im) → R.Le (R.abs s.im) (R.ofQ (mq (n + 1))) →
      R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
        ∃ k, R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S s hs hS))

theorem st_q (n : Nat) : Q.Lt ((mq n + -(mq 1)) + (invSucc 3 + invSucc 3)) (mq n) := by
  unfold Q.Lt; simp only [add_num, add_den, neg_num, neg_den]; unfold mq ofInt invSucc; push_cast; iring_nf; omega

/-- **RH up to `n+1` is RH up to `n` plus the window at `n`.** -/
theorem loc_succ_iff (n : Nat) : Loc (n + 1) ↔ Loc n ∧ Win n := by
  constructor
  · intro h; exact ⟨loc_mono h, fun j S s hs hS m _ hhi hm => h j S s hs hS m hhi hm⟩
  · intro ⟨hL, hW⟩ j S s hs hS m him hm
    cases (ltQ (a := mq n + -(mq 1)) (b := mq n) 3 (st_q n)).cotrans (R.abs s.im) with
    | inl h => exact hW j S s hs hS m (R.le_of_lt h) him hm
    | inr h => exact hL j S s hs hS m (R.le_of_lt h) hm

theorem st_win0_lo (s : Cx) : R.Le (R.ofQ (mq 0 + -(mq 1))) (R.abs s.im) :=
  R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.abs_nonneg _)

/-- **`Win 0` contains `Loc 0`.** -/
theorem loc0_of_win0 (h : Win 0) : Loc 0 := fun j S s hs hS m him hm =>
  h j S s hs hS m (st_win0_lo s) (R.le_trans him (st_mq_le 0)) hm

/-- **RH is RH on every window.** -/
theorem rh_iff_windows : RiemannHypothesis ↔ ∀ n, Win n := by
  constructor
  · intro h n j S s hs hS m _ _ hm; exact h j S s hs hS m hm
  · intro hW
    refine rh_of_loc (fun n => ?_)
    induction n with
    | zero => exact loc0_of_win0 (hW 0)
    | succ n ih => exact (loc_succ_iff n).2 ⟨ih, hW n⟩

end Cx

end TDLean.Constructive

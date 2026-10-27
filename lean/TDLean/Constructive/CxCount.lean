/-
  TDLean.Constructive.CxCount -- **C2 (Selberg): sliding windows and the counting inequality**.

  Windows are sums of `m = m′+1` consecutive cells: `a_k = Σ_{j≤m′} c_{k+j}`. For nonnegative cells each cell of the
  middle range lies in `m` windows and no cell in more: **`m·Σ_{l≤K′−m′} c_{m′+l} ≤ Σ_{k≤K′} a_k`** (`Cx.win_lo`) and
  **`Σ_{k≤K′} Σ_{j≤m′} q_{k+j} ≤ m·Σ_{l≤K′+m′} q_l`** (`Cx.win_hi`). With a Boolean "good" test `ι`, bad windows having
  `a_k ≤ b_k + τ` and every window `2νa_k ≤ ν²h + A_k`: **`2ν(Σa − Σb − (K′+1)τ) ≤ ν²h·#good + ΣA`** (`Cx.cnt_lb`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSignSplit

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- A shifted block of a nonnegative sum is at most the sum up to its end. -/
theorem sub_le_s {f : Nat → R} (hf : ∀ k, R.Le (R.ofQ 0) (f k)) (s L : Nat) :
    R.Le (R.sumR (fun l => f (s + l)) L) (R.sumR f (s + L)) := by
  cases s with
  | zero => exact R.le_of_eqv (by simp only [Nat.zero_add]; exact R.eqv_refl _)
  | succ s' =>
    have e := R.sumR_split f s' L
    rw [show s' + (L + 1) = s' + 1 + L by omega] at e
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.sumR (fun l => f (s' + 1 + l)) L] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
      fun _ => by qfm)) (R.add_le_add (sumR_nonneg' hf s') (R.le_refl _))

/-- Prefix sums of a nonnegative sequence increase. -/
theorem pre_mono {f : Nat → R} (hf : ∀ k, R.Le (R.ofQ 0) (f k)) {a b : Nat} (hab : a ≤ b) :
    R.Le (R.sumR f a) (R.sumR f b) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  cases d with
  | zero => exact R.le_refl _
  | succ d' =>
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.sumR_split f a d')))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.sumR f a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by qfm))
      (R.add_le_add (R.le_refl _) (sumR_nonneg' (fun j => hf _) d'))

/-- **Each middle cell lies in `m` windows.** -/
theorem win_lo {c : Nat → R} (hc : ∀ j, R.Le (R.ofQ 0) (c j)) (m' K' : Nat) (hK : m' ≤ K') :
    R.Le (R.ofQ (mq (m' + 1)) * R.sumR (fun l => c (m' + l)) (K' - m'))
      (R.sumR (fun k => R.sumR (fun j => c (k + j)) m') K') := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (sumR_swap _ m' K')))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.sumR_constR _ m'))) (R.sumR_le fun j hj => ?_)
  have h1 := sub_le_s (f := fun k => c (k + j)) (fun k => hc _) (m' - j) (K' - m')
  have h2 := pre_mono (f := fun k => c (k + j)) (fun k => hc _) (show m' - j + (K' - m') ≤ K' by omega)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h1 h2)
  exact R.sumR_congr fun l _ => by rw [show m' - j + l + j = m' + l by omega]; exact R.eqv_refl _

/-- **No cell lies in more than `m` windows.** -/
theorem win_hi {q : Nat → R} (hq : ∀ j, R.Le (R.ofQ 0) (q j)) (m' K' : Nat) :
    R.Le (R.sumR (fun k => R.sumR (fun j => q (k + j)) m') K') (R.ofQ (mq (m' + 1)) * R.sumR q (K' + m')) := by
  refine R.le_trans (R.le_of_eqv (sumR_swap _ m' K')) ?_
  refine R.le_trans (R.sumR_le (c := fun _ => R.sumR q (K' + m')) fun j hj => ?_) (R.le_of_eqv (R.sumR_constR _ m'))
  have h1 := sub_le_s hq j K'
  have h2 := pre_mono hq (show j + K' ≤ K' + m' by omega)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h1 h2)
  exact R.sumR_congr fun l _ => by rw [Nat.add_comm l j]; exact R.eqv_refl _

/-- The real indicator of a Boolean test. -/
def indR (ι : Nat → Bool) (k : Nat) : R := if ι k then R.ofQ 1 else R.ofQ 0

theorem indR_nonneg (ι : Nat → Bool) (k : Nat) : R.Le (R.ofQ 0) (indR ι k) := by
  unfold indR; cases ι k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact R.ofQ_le (by decide)

theorem sumF_eq (a b : Nat → R) (ν τ : R) : ∀ K', R.Eqv
    (R.sumR (fun k => R.ofQ 2 * ν * a k + -(R.ofQ 2 * ν * b k) + -(R.ofQ 2 * ν * τ)) K')
    (R.ofQ 2 * ν * (R.sumR a K' + -R.sumR b K' + -(R.ofQ (mq (K' + 1)) * τ)))
  | 0 => RE.eqv [ν, τ, a 0, b 0] (e1 := .add (.add (.mul (.mul (.const 2) (.var 0)) (.var 2)) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 3))))
        (.neg (.mul (.mul (.const 2) (.var 0)) (.var 1))))
      (e2 := .mul (.mul (.const 2) (.var 0)) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.const (mq (0 + 1))) (.var 1)))))
      fun _ => by qfm
  | K' + 1 => by
    refine R.eqv_trans (R.add_respects (sumF_eq a b ν τ K') (R.eqv_refl _)) ?_
    exact RE.eqv [ν, τ, R.sumR a K', R.sumR b K', a (K' + 1), b (K' + 1)]
      (e1 := .add (.mul (.mul (.const 2) (.var 0)) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.const (mq (K' + 1))) (.var 1)))))
        (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 4)) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 5))))
          (.neg (.mul (.mul (.const 2) (.var 0)) (.var 1)))))
      (e2 := .mul (.mul (.const 2) (.var 0)) (.add (.add (.add (.var 2) (.var 4)) (.neg (.add (.var 3) (.var 5))))
        (.neg (.mul (.const (mq (K' + 1 + 1))) (.var 1))))) fun _ => by qfm

theorem sumG_eq (ι : Nat → Bool) (A : Nat → R) (c : R) : ∀ K', R.Eqv
    (R.sumR (fun k => c * indR ι k + A k) K') (c * R.sumR (indR ι) K' + R.sumR A K')
  | 0 => R.eqv_refl _
  | K' + 1 => by
    refine R.eqv_trans (R.add_respects (sumG_eq ι A c K') (R.eqv_refl _)) ?_
    exact RE.eqv [c, R.sumR (indR ι) K', R.sumR A K', indR ι (K' + 1), A (K' + 1)]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.var 2)) (.add (.mul (.var 0) (.var 3)) (.var 4)))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.var 3))) (.add (.var 2) (.var 4))) fun _ => by qfm

/-- **The counting inequality**: `2ν(Σa − Σb − (K′+1)τ) ≤ ν²h·#good + ΣA`. -/
theorem cnt_lb {a b A : Nat → R} {ι : Nat → Bool} {τ ν h : R} (hν : R.Le (R.ofQ 0) ν) (hτ : R.Le (R.ofQ 0) τ)
    (hb : ∀ k, R.Le (R.ofQ 0) (b k)) (hA : ∀ k, R.Le (R.ofQ 0) (A k))
    (hbad : ∀ k, ι k = false → R.Le (a k) (b k + τ)) (hwin : ∀ k, R.Le (R.ofQ 2 * ν * a k) (ν * ν * h + A k)) (K' : Nat) :
    R.Le (R.ofQ 2 * ν * (R.sumR a K' + -R.sumR b K' + -(R.ofQ (mq (K' + 1)) * τ)))
      (ν * ν * h * R.sumR (indR ι) K' + R.sumR A K') := by
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (sumF_eq a b ν τ K'))) (R.le_trans (R.sumR_le fun k _ => ?_) (R.le_of_eqv (sumG_eq ι A _ K')))
  have h2ν : R.Le (R.ofQ 0) (R.ofQ 2 * ν) := R.mul_nonneg (R.ofQ_le (by decide)) hν
  have hbt : R.Le (R.ofQ 0) (R.ofQ 2 * ν * b k + R.ofQ 2 * ν * τ) := R.add_nonneg' (R.mul_nonneg h2ν (hb k)) (R.mul_nonneg h2ν hτ)
  have hF : R.Le (R.ofQ 2 * ν * a k + -(R.ofQ 2 * ν * b k) + -(R.ofQ 2 * ν * τ)) (R.ofQ 2 * ν * a k) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ 2 * ν * a k, R.ofQ 2 * ν * b k, R.ofQ 2 * ν * τ]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (e2 := .add (.var 0) (.neg (.add (.var 1) (.var 2)))) fun _ => by qfm))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hbt)) (R.le_of_eqv (RE.eqv [R.ofQ 2 * ν * a k]
        (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun _ => by qfm)))
  cases hk : ι k with
  | true =>
    have e : R.Eqv (indR ι k) (R.ofQ 1) := by unfold indR; rw [hk]; exact R.eqv_refl _
    have e2 : R.Eqv (ν * ν * h + A k) (ν * ν * h * indR ι k + A k) :=
      R.eqv_trans (RE.eqv [ν * ν * h, A k] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.const 1)) (.var 1)) fun _ => by qfm)
        (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm e)) (R.eqv_refl _))
    exact R.le_trans hF (R.le_trans (hwin k) (R.le_of_eqv e2))
  | false =>
    have e : R.Eqv (indR ι k) (R.ofQ 0) := by unfold indR; rw [hk]; exact R.eqv_refl _
    have e2 : R.Eqv (A k) (ν * ν * h * indR ι k + A k) :=
      R.eqv_trans (RE.eqv [ν * ν * h, A k] (e1 := .var 1) (e2 := .add (.mul (.var 0) (.const 0)) (.var 1)) fun _ => by qfm)
        (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm e)) (R.eqv_refl _))
    have hl := R.mul_le_mul_left' h2ν (hbad k hk)
    refine R.le_trans ?_ (R.le_trans (hA k) (R.le_of_eqv e2))
    refine R.le_trans (R.add_le_add (R.add_le_add hl (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [ν, b k, τ] (e1 := .add (.add (.mul (.mul (.const 2) (.var 0)) (.add (.var 1) (.var 2))) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 1))))
      (.neg (.mul (.mul (.const 2) (.var 0)) (.var 2)))) (e2 := .const 0) fun _ => by qfm

end Cx

end TDLean.Constructive

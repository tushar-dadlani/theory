/-
  TDLean.Constructive.CxCoefLow -- **a large value forces a large coefficient, found by search**:
  if `|V| ≥ 1/(K+1)` and `V` is within `1/(2K+2)` of `Σ_{n ≤ D} aₙ uⁿ` with `|u| ≤ 1`, then some
  `n ≤ D` has `|aₙ| ≥ 1/(8(K+1)(D+1))`, and a decidable search on rational approximations finds one
  (`Cx.coef_low`). The search (`Cx.firstIdx`) succeeds whenever some index qualifies.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFinDiff
import TDLean.Constructive.CxTaylor
import TDLean.Constructive.CxDirMul
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Bounded search -/

/-- The first `n ≤ D` with `p n`, else `D`. -/
def firstIdx (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | D + 1 => if p (firstIdx p D) then firstIdx p D else D + 1

theorem firstIdx_le (p : Nat → Bool) : ∀ D, firstIdx p D ≤ D
  | 0 => Nat.le_refl _
  | D + 1 => by
    unfold firstIdx; split
    · exact Nat.le_succ_of_le (firstIdx_le p D)
    · exact Nat.le_refl _

theorem firstIdx_spec (p : Nat → Bool) : ∀ D, (∃ n, n ≤ D ∧ p n = true) → p (firstIdx p D) = true
  | 0, ⟨n, hn, h⟩ => by
    have : n = 0 := by omega
    subst this; exact h
  | D + 1, ⟨n, hn, h⟩ => by
    unfold firstIdx; split
    · assumption
    · rename_i hf
      by_cases hD : n ≤ D
      · exact absurd (firstIdx_spec p D ⟨n, hD, h⟩) hf
      · have : n = D + 1 := by omega
        subst this; exact h

theorem ex_of_not_all (p : Nat → Bool) : ∀ D, ((∀ n, n ≤ D → p n = false) → False) → ∃ n, n ≤ D ∧ p n = true
  | 0, h => by
    cases hp : p 0 with
    | false => exact (h fun n hn => by rw [show n = 0 by omega]; exact hp).elim
    | true => exact ⟨0, Nat.le_refl _, hp⟩
  | D + 1, h => by
    cases hp : p (D + 1)
    · obtain ⟨n, hn, hn'⟩ := ex_of_not_all p D fun hall => h fun n hn => by
        by_cases hD : n ≤ D
        · exact hall n hD
        · have : n = D + 1 := by omega
          subst this; exact hp
      exact ⟨n, Nat.le_succ_of_le hn, hn'⟩
    · exact ⟨D + 1, Nat.le_refl _, hp⟩

/-! ## A large value forces a large coefficient -/

/-- The precision `P` with `P + 1 = 8(K+1)(D+1)`. -/
abbrev cP (K D : Nat) : Nat := 8 * K * (D + 1) + 8 * D + 7

/-- The index found. -/
def cIdx (a : Nat → Cx) (K D : Nat) : Nat :=
  firstIdx (fun n => decide (Q.Le (invSucc (cP K D) + invSucc (cP K D)) ((norm (a n)).seq (cP K D)))) D

theorem R.fsum_const (c : R) : ∀ n, R.Eqv (R.fsum (fun _ => c) n) (R.ofQ (mq n) * c)
  | 0 => RE.eqv [c] (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qr2
  | n + 1 => R.eqv_trans (R.add_respects (R.fsum_const c n) (R.eqv_refl _)) (RE.eqv [c]
      (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq (n + 1))) (.var 0))
      fun v => by qr2)

theorem cP_eqv (K D : Nat) : Q.Eqv (mq (D + 1) * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))
    (mq 3 * invSucc (8 * K + 7)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem cK_contra (K : Nat) : ¬ Q.Le (invSucc K) (invSucc (2 * K + 1) + mq 3 * invSucc (8 * K + 7)) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  intro h
  iring_nf at h
  have h2 : (0 : Int) ≤ (K : Int) ^ 2 := by
    have := Int.natCast_nonneg (K ^ 2); push_cast at this; exact this
  generalize (K : Int) ^ 2 = X at h h2
  omega

theorem fsum_le_const {f : Nat → R} {c : R} : ∀ M, (∀ i, i < M → R.Le (f i) c) →
    R.Le (R.fsum f M) (R.ofQ (mq M) * c)
  | 0, _ => R.le_of_eqv (RE.eqv [c] (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qr2)
  | M + 1, h => R.le_trans (R.add_le_add (fsum_le_const M fun i hi => h i (by omega)) (h M (by omega)))
      (R.le_of_eqv (RE.eqv [c] (e1 := .add (.mul (.const (mq M)) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq (M + 1))) (.var 0)) fun v => by qr2))

theorem norm_split_le (V P : Cx) : R.Le (norm V) (norm P + norm (V + -P)) :=
  R.le_trans (R.le_of_eqv (norm_respects (⟨RE.eqv [V.re, P.re] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring,
    RE.eqv [V.im, P.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring⟩ :
      Eqv V (P + (V + -P))))) (norm_add_le _ _)

/-- **A large value forces a large coefficient.** -/
theorem coef_low {a : Nat → Cx} {u V : Cx} {K D : Nat} (hu : R.Le (norm u) (R.ofQ 1))
    (hV : R.Le (R.ofQ (invSucc K)) (norm V))
    (hrep : R.Le (norm (V + -esum (fun n => pow u n * a n) (D + 1))) (R.ofQ (invSucc (2 * K + 1)))) :
    cIdx a K D ≤ D ∧ R.Le (R.ofQ (invSucc (cP K D))) (norm (a (cIdx a K D))) := by
  refine ⟨firstIdx_le _ D, ?_⟩
  have hsp := firstIdx_spec (fun n => decide (Q.Le (invSucc (cP K D) + invSucc (cP K D))
    ((norm (a n)).seq (cP K D)))) D (ex_of_not_all _ D fun hall => ?_)
  · have hq : Q.Le (invSucc (cP K D) + invSucc (cP K D)) ((norm (a (cIdx a K D))).seq (cP K D)) :=
      of_decide_eq_true hsp
    have hs := R.abs_sub_seq (norm (a (cIdx a K D))) (cP K D)
    refine R.le_trans ?_ (hi_of_abs hs)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (cP K D)))
      (e2 := .add (.const (invSucc (cP K D) + invSucc (cP K D))) (.neg (.const (invSucc (cP K D)))))
      fun v => by simp only [RE.ev]; generalize invSucc (cP K D) = x; unfold Q.Eqv
                  simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)))
      (R.add_le_add (R.ofQ_le hq) (R.le_refl _))
  · -- every coefficient is `≤ 3/(P+1)`, so the sum is too small
    have hsmall : ∀ n, n ≤ D → R.Le (norm (pow u n * a n)) (R.ofQ (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D))) := by
      intro n hn
      have hf := hall n hn
      have hnq : ¬ Q.Le (invSucc (cP K D) + invSucc (cP K D)) ((norm (a n)).seq (cP K D)) := of_decide_eq_false hf
      have hlt := Q.le_of_lt (Q.lt_of_not_le hnq)
      have ha := R.le_trans (aux_le (lo_of_abs (R.abs_sub_seq (norm (a n)) (cP K D))))
        (R.add_le_add (R.ofQ_le hlt) (R.le_refl _))
      refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (norm_pow_le_one hu n) (norm_nonneg _))
        (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 1)) ha) (R.le_of_eqv ?_)))
      exact RE.eqv [] (e1 := .mul (.const (mq 1)) (.add (.const (invSucc (cP K D) + invSucc (cP K D)))
        (.const (invSucc (cP K D))))) (e2 := .const (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))
        fun v => by simp only [RE.ev]; generalize invSucc (cP K D) = x; unfold Q.Eqv mq ofInt
                    simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)
    have hsum : R.Le (norm (esum (fun n => pow u n * a n) (D + 1)))
        (R.ofQ (mq (D + 1) * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))) := by
      refine R.le_trans (esum_norm_le _ _) ?_
      refine R.le_trans (fsum_le_const (D + 1) fun i hi => hsmall i (by omega)) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .mul (.const (mq (D + 1))) (.const (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D))))
        (e2 := .const (mq (D + 1) * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))) fun _ => Q.eqv_refl _
    have hV' := R.le_trans hV (R.le_trans (norm_split_le V (esum (fun n => pow u n * a n) (D + 1)))
      (R.add_le_add hsum hrep))
    refine cK_contra K (R.ofQ_le_reflect (R.le_trans hV' (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (mq (D + 1) * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D))))
      (.const (invSucc (2 * K + 1)))) (e2 := .const (invSucc (2 * K + 1) + mq 3 * invSucc (8 * K + 7)))
      fun _ => by simp only [RE.ev]; exact Q.eqv_trans (Q.add_comm _ _) (Q.add_respects (Q.eqv_refl _) (cP_eqv K D))

end Cx

end TDLean.Constructive

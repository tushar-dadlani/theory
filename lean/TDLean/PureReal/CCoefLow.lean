/-
  TDLean.PureReal.CCoefLow -- **H94: a large value forces a large coefficient, found by search, with no axioms at
  all** (the parts of `TDLean.Constructive.CxCoefLow` the RH chain uses): if `|V| ≥ 1/(K+1)` and `V` is within
  `1/(2K+2)` of `Σ_{n ≤ D} aₙ uⁿ` with `|u| ≤ 1`, then some `n ≤ D` has `|aₙ| ≥ 1/(8(K+1)(D+1))`, and a decidable
  search on rational approximations finds one (**`C.coef_low`**). The search (`C.firstIdx`) succeeds whenever some
  index qualifies.
  Changed from the original: `C.firstIdx` branches with `cond` instead of `if … = true`, so its lemmas are proved
  by `cases` on the Boolean without `split`.

  Guards: `TDLean/Audit/PureRealWave134.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFinDiff
import TDLean.PureReal.CTaylor
import TDLean.PureReal.CDirMul

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Bounded search -/

/-- The first `n ≤ D` with `p n`, else `D`. -/
def firstIdx (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | D + 1 => cond (p (firstIdx p D)) (firstIdx p D) (D + 1)

theorem firstIdx_le (p : Nat → Bool) : ∀ D, firstIdx p D ≤ D
  | 0 => Nat.le_refl _
  | D + 1 => by
    show cond (p (firstIdx p D)) (firstIdx p D) (D + 1) ≤ D + 1
    cases p (firstIdx p D) with
    | true => exact Nat.le_succ_of_le (firstIdx_le p D)
    | false => exact Nat.le_refl _

theorem le_zero_eq {n : Nat} (h : n ≤ 0) : n = 0 := by
  cases n with
  | zero => rfl
  | succ m => exact absurd h (Nat.not_succ_le_zero m)

theorem eq_succ_of {n D : Nat} (hn : n ≤ D + 1) (hD : ¬ n ≤ D) : n = D + 1 :=
  Nat.le_antisymm hn (Nat.lt_of_not_le hD)

theorem firstIdx_spec (p : Nat → Bool) : ∀ D, (∃ n, n ≤ D ∧ p n = true) → p (firstIdx p D) = true
  | 0, ⟨n, hn, h⟩ => by
    have e := le_zero_eq hn
    subst e; exact h
  | D + 1, ⟨n, hn, h⟩ => by
    show p (cond (p (firstIdx p D)) (firstIdx p D) (D + 1)) = true
    cases hf : p (firstIdx p D) with
    | true => exact hf
    | false =>
      match Nat.decLe n D with
      | isTrue hD => exact absurd (firstIdx_spec p D ⟨n, hD, h⟩) (fun e => Bool.noConfusion (hf.symm.trans e))
      | isFalse hD =>
        have e := eq_succ_of hn hD
        subst e; exact h

theorem ex_of_not_all (p : Nat → Bool) : ∀ D, ((∀ n, n ≤ D → p n = false) → False) → ∃ n, n ≤ D ∧ p n = true
  | 0, h => by
    cases hp : p 0 with
    | false => exact (h fun n hn => by have e := le_zero_eq hn; subst e; exact hp).elim
    | true => exact ⟨0, Nat.le_refl _, hp⟩
  | D + 1, h => by
    cases hp : p (D + 1) with
    | false =>
      obtain ⟨n, hn, hn'⟩ := ex_of_not_all p D fun hall => h fun n hn =>
        match Nat.decLe n D with
        | isTrue hD => hall n hD
        | isFalse hD => by
          have e := eq_succ_of hn hD
          subst e; exact hp
      exact ⟨n, Nat.le_succ_of_le hn, hn'⟩
    | true => exact ⟨D + 1, Nat.le_refl _, hp⟩

/-! ## A large value forces a large coefficient -/

/-- The precision `P` with `P + 1 = 8(K+1)(D+1)`. -/
abbrev cP (K D : Nat) : Nat := 8 * K * (D + 1) + 8 * D + 7

/-- The index found. -/
def cIdx (a : Nat → C) (K D : Nat) : Nat :=
  firstIdx (fun n => decide (Q.Le (invSucc (cP K D) + invSucc (cP K D)) ((n1 (a n)).seq (cP K D)))) D

theorem cP_eqv (K D : Nat) : Q.Eqv (qn (D + 1) * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))
    (qn 3 * invSucc (8 * K + 7)) := by
  show Q.Eqv (qn (D + 1) * (invSucc (8 * K * (D + 1) + 8 * D + 7) + invSucc (8 * K * (D + 1) + 8 * D + 7) +
    invSucc (8 * K * (D + 1) + 8 * D + 7))) (qn 3 * invSucc (8 * K + 7))
  pring

theorem cK_lt (K : Nat) : Q.Lt (Q.frac 7 (8 * K + 7)) (invSucc K) := by
  show Z.Lt (7 * Z.ofNat (K + 1)) (1 * Z.ofNat (8 * K + 7 + 1))
  exact Z.lt_of_sum (A := 0) (B := Z.ofNat (K + 1)) (Z.ofNat_succ_pos K) (by pring)

theorem cK_contra (K : Nat) : ¬ Q.Le (invSucc K) (invSucc (2 * K + 1) + qn 3 * invSucc (8 * K + 7)) := fun h =>
  Q.not_lt_of_le (Q.le_trans h (Q.le_of_eqv (show Q.Eqv (invSucc (2 * K + 1) + qn 3 * invSucc (8 * K + 7))
    (Q.frac 7 (8 * K + 7)) by pring))) (cK_lt K)

theorem fsum_le_const {f : Nat → R} {c : R} : ∀ M, (∀ i, i < M → R.Le (f i) c) →
    R.Le (R.fsum f M) (R.ofQ (qn M) * c)
  | 0, _ => R.le_of_eqv (RE.eqv [c] (e1 := .const 0) (e2 := .mul (.const (qn 0)) (.var 0)) fun v => by
      show Q.Eqv 0 (qn 0 * v 0)
      generalize v 0 = x; pring)
  | M + 1, h => R.le_trans (R.add_le_add (fsum_le_const M fun i hi => h i (Nat.lt_succ_of_lt hi)) (h M (Nat.lt_succ_self M)))
      (R.le_of_eqv (RE.eqv [c] (e1 := .add (.mul (.const (qn M)) (.var 0)) (.var 0))
        (e2 := .mul (.const (qn (M + 1))) (.var 0)) fun v => by
          show Q.Eqv (qn M * v 0 + v 0) (qn (M + 1) * v 0)
          generalize v 0 = x; pring))

def split_algL : CE := .var 0
def split_algR : CE := .add (.var 1) (.add (.var 0) (.neg (.var 1)))

theorem norm_split_le (V P : C) : R.Le (n1 V) (n1 P + n1 (V + -P)) := by
  have e : Eqv (split_algL.toC [V, P]) (split_algR.toC [V, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact R.le_trans (R.le_of_eqv (n1_respects (e : Eqv V (P + (V + -P))))) (n1_add_le _ _)

/-- **A large value forces a large coefficient.** -/
theorem coef_low {a : Nat → C} {u V : C} {K D : Nat} (hu : R.Le (n1 u) (R.ofQ 1))
    (hV : R.Le (R.ofQ (invSucc K)) (n1 V))
    (hrep : R.Le (n1 (V + -esum (fun n => pow u n * a n) (D + 1))) (R.ofQ (invSucc (2 * K + 1)))) :
    cIdx a K D ≤ D ∧ R.Le (R.ofQ (invSucc (cP K D))) (n1 (a (cIdx a K D))) := by
  refine ⟨firstIdx_le _ D, ?_⟩
  have hsp := firstIdx_spec (fun n => decide (Q.Le (invSucc (cP K D) + invSucc (cP K D))
    ((n1 (a n)).seq (cP K D)))) D (ex_of_not_all _ D fun hall => ?_)
  · have hq : Q.Le (invSucc (cP K D) + invSucc (cP K D)) ((n1 (a (cIdx a K D))).seq (cP K D)) :=
      of_decide_eq_true hsp
    have hs := R.abs_sub_seq (n1 (a (cIdx a K D))) (cP K D)
    refine R.le_trans ?_ (hi_of_abs hs)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (cP K D)))
      (e2 := .add (.const (invSucc (cP K D) + invSucc (cP K D))) (.neg (.const (invSucc (cP K D)))))
      fun _ => by
        show Q.Eqv (invSucc (cP K D)) (invSucc (cP K D) + invSucc (cP K D) + -invSucc (cP K D))
        generalize invSucc (cP K D) = x; pring))
      (R.add_le_add (R.ofQ_le hq) (R.le_refl _))
  · -- every coefficient is `≤ 3/(P+1)`, so the sum is too small
    have hsmall : ∀ n, n ≤ D → R.Le (n1 (pow u n * a n)) (R.ofQ (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D))) := by
      intro n hn
      have hf := hall n hn
      have hnq : ¬ Q.Le (invSucc (cP K D) + invSucc (cP K D)) ((n1 (a n)).seq (cP K D)) := of_decide_eq_false hf
      have hlt := Q.le_of_lt (Q.lt_of_not_le hnq)
      have ha := R.le_trans (aux_le (lo_of_abs (R.abs_sub_seq (n1 (a n)) (cP K D))))
        (R.add_le_add (R.ofQ_le hlt) (R.le_refl _))
      refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (norm_pow_le_one hu n) (n1_nonneg _))
        (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 1)) ha) (R.le_of_eqv ?_)))
      exact RE.eqv [] (e1 := .mul (.const (qn 1)) (.add (.const (invSucc (cP K D) + invSucc (cP K D)))
        (.const (invSucc (cP K D))))) (e2 := .const (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))
        fun _ => by
          show Q.Eqv (qn 1 * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))
            (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D))
          generalize invSucc (cP K D) = x; pring
    have hsum : R.Le (n1 (esum (fun n => pow u n * a n) (D + 1)))
        (R.ofQ (qn (D + 1) * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))) := by
      refine R.le_trans (esum_n1_le _ _) ?_
      refine R.le_trans (fsum_le_const (D + 1) fun i hi => hsmall i (Nat.le_of_lt_succ hi)) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .mul (.const (qn (D + 1))) (.const (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D))))
        (e2 := .const (qn (D + 1) * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D)))) fun _ => Q.eqv_refl' _
    have hV' := R.le_trans hV (R.le_trans (norm_split_le V (esum (fun n => pow u n * a n) (D + 1)))
      (R.add_le_add hsum hrep))
    refine cK_contra K (R.le_of_ofQ_le (R.le_trans hV' (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (qn (D + 1) * (invSucc (cP K D) + invSucc (cP K D) + invSucc (cP K D))))
      (.const (invSucc (2 * K + 1)))) (e2 := .const (invSucc (2 * K + 1) + qn 3 * invSucc (8 * K + 7)))
      fun _ => Q.eqv_trans' (Q.add_comm _ _) (Q.add_respects (Q.eqv_refl' _) (cP_eqv K D))

end C

end TDLean.PureReal

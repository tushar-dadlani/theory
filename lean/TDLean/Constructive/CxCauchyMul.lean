/-
  TDLean.Constructive.CxCauchyMul -- **the Cauchy product of two dominated series**, with an explicit rate.

  `c_n = Σ_{d + e = n} a_d b_e` (`Cx.aconv`). As for the Dirichlet product (`CxDirMul`): the square
  `Σ_{d,e ≤ N} a_d b_e` splits along the diagonal `d + e ≤ N`; the part below it is exactly `Σ_{n ≤ N} c_n`
  (`Cx.tri_collapseA`), and above it `(d+1)(e+1) ≥ d + e + 1 > N + 1`, so the hyperbola estimate of `CxDirMul`
  applies verbatim (`Cx.out_boundA`). Hence `Cx.cmul_finite` and **`(Σ a)(Σ b) = Σ c`** (`Cx.cmul_lim`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDirMul
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The Cauchy product** `c_n = Σ_{d + e = n} a_d b_e`. -/
def aconv (a b : Nat → Cx) (n : Nat) : Cx :=
  esum (fun d => esum (fun e => cond (decide (d + e = n)) (a d * b e)
    (ofR (R.ofQ 0))) (n + 1)) (n + 1)

theorem cond_splitA (P : Prop) [Decidable P] (x : Cx) :
    Eqv x (cond (decide P) x (ofR (R.ofQ 0)) + cond (decide ¬P) x (ofR (R.ofQ 0))) := by
  by_cases h : P
  · rw [decide_eq_true h, decide_eq_false (fun h' => h' h)]; exact add_zero' _
  · rw [decide_eq_false h, decide_eq_true h]; exact eqv_symm (zero_add' _)

/-- The square splits along the hyperbola `(d+1)(e+1) ≤ N+1`. -/
theorem rect_splitA (F : Nat → Nat → Cx) (N : Nat) :
    Eqv (esum (fun d => esum (fun e => F d e) (N + 1)) (N + 1))
      (esum (fun d => esum (fun e => cond (decide (d + e ≤ N)) (F d e)
          (ofR (R.ofQ 0))) (N + 1)) (N + 1) +
        esum (fun d => esum (fun e => cond (decide ¬(d + e ≤ N)) (F d e)
          (ofR (R.ofQ 0))) (N + 1)) (N + 1)) :=
  eqv_trans (esum_congr (fun _ _ => eqv_trans (esum_congr (fun _ _ => cond_splitA _ _) _
    (Nat.le_refl _)) (esum_plus _ _ _)) _ (Nat.le_refl _)) (esum_plus _ _ _)

theorem hyp_term_zeroA (F : Nat → Nat → Cx) {n d e : Nat} (h : n < d + e) :
    Eqv (cond (decide (d + e = n)) (F d e) (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) := by
  rw [decide_eq_false (by omega)]; exact eqv_refl _

/-- The inner double sum of `c_n` may run over the whole square `d, e ≤ N` for `n ≤ N`. -/
theorem aconv_extend (F : Nat → Nat → Cx) {n N : Nat} (hn : n < N + 1) :
    Eqv (esum (fun d => esum (fun e => cond (decide (d + e = n)) (F d e)
        (ofR (R.ofQ 0))) (n + 1)) (n + 1))
      (esum (fun d => esum (fun e => cond (decide (d + e = n)) (F d e)
        (ofR (R.ofQ 0))) (N + 1)) (N + 1)) := by
  have hin : ∀ d, Eqv (esum (fun e => cond (decide (d + e = n)) (F d e)
      (ofR (R.ofQ 0))) (N + 1)) (esum (fun e => cond (decide (d + e = n)) (F d e)
      (ofR (R.ofQ 0))) (n + 1)) := fun d =>
    esum_tail' (fun e he => hyp_term_zeroA F (by
      omega)) (by omega)
  refine eqv_trans (esum_congr (fun d _ => eqv_symm (hin d)) _ (Nat.le_refl _))
    (eqv_symm (esum_tail' (fun d hd => esum_zero (fun e _ => hyp_term_zeroA F (by
      omega)) _ (Nat.le_refl _)) (by omega)))

theorem hyp_singleA (x : Cx) (d e N : Nat) :
    Eqv (esum (fun n => cond (decide (d + e = n)) x (ofR (R.ofQ 0))) (N + 1))
      (cond (decide (d + e ≤ N)) x (ofR (R.ofQ 0))) := by
  by_cases h : d + e ≤ N
  · rw [decide_eq_true h]
    refine eqv_trans (esum_single (q := d + e) _ (by omega) (fun i _ hne => by
      rw [decide_eq_false (by omega)]; exact eqv_refl _)) ?_
    rw [decide_eq_true (by omega)]; exact eqv_refl _
  · rw [decide_eq_false h]
    exact esum_zero (fun i hi => by rw [decide_eq_false (by omega)]; exact eqv_refl _) _
      (Nat.le_refl _)

/-- **Below the diagonal**: `Σ_{n ≤ N} c_n = Σ_{d, e ≤ N, (d+1)(e+1) ≤ N+1} a_d b_e`. -/
theorem tri_collapseA (F : Nat → Nat → Cx) (N : Nat) :
    Eqv (esum (fun n => esum (fun d => esum (fun e => cond (decide (d + e = n))
        (F d e) (ofR (R.ofQ 0))) (n + 1)) (n + 1)) (N + 1))
      (esum (fun d => esum (fun e => cond (decide (d + e ≤ N)) (F d e)
        (ofR (R.ofQ 0))) (N + 1)) (N + 1)) := by
  refine eqv_trans (esum_congr (fun n hn => aconv_extend F hn) _ (Nat.le_refl _)) ?_
  refine eqv_trans (esum_swap (fun n d => esum (fun e => cond (decide (d + e = n))
    (F d e) (ofR (R.ofQ 0))) (N + 1)) (N + 1) (N + 1)) ?_
  refine esum_congr (fun d _ => ?_) _ (Nat.le_refl _)
  refine eqv_trans (esum_swap (fun n e => cond (decide (d + e = n))
    (F d e) (ofR (R.ofQ 0))) (N + 1) (N + 1)) ?_
  exact esum_congr (fun e _ => hyp_singleA (F d e) d e N) _ (Nat.le_refl _)

/-- One term above the hyperbola: `‖a_d b_e‖ ≤ (N+1)^{−η} · Ka (d+1)^{−1−η} · Kb (e+1)^{−1−η}`. -/
theorem out_termA {a b : Nat → Cx} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j)
    (N d e : Nat) :
    R.Le (norm (cond (decide ¬(d + e ≤ N)) (a d * b e) (ofR (R.ofQ 0))))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N *
        ((R.ofQ (mq Ka) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d) *
          (R.ofQ (mq Kb) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e))) := by
  have hη := R.ofQ_le (invSucc_nonneg (2 * j + 1))
  have hA := R.ofQ_mul_nonneg (ofInt_nonneg Ka)
    (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d)
  have hB := R.ofQ_mul_nonneg (ofInt_nonneg Kb)
    (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e)
  have h0 := R.mul_nonneg (R.rpow_nonneg (R.ofQ (invSucc (2 * j + 1))) N) (R.mul_nonneg hA hB)
  by_cases hP : d + e ≤ N
  · rw [decide_eq_false (fun h => h hP)]; exact R.le_trans norm_zero_le' h0
  · rw [decide_eq_true hP]
    have hm := R.rpow_mono_n hη (show N ≤ d + e + d * e by
      have : (d + 1) * (e + 1) = d + e + d * e + 1 := by iring
      omega)
    have hab : R.Le (norm (a d * b e))
        ((R.ofQ (mq Ka) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) *
        (R.ofQ (mq Kb) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) e)) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (ha d) (norm_nonneg _))
        (R.mul_le_mul_left' (R.ofQ_mul_nonneg (ofInt_nonneg Ka) (R.rpow_nonneg _ d)) (hb e)))
    refine R.le_trans hab (R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.eqv_refl _)
      (R.rpow_split j d)) (R.mul_respects (R.eqv_refl _) (R.rpow_split j e))) ?_)
    have hde := R.rpow_mul_nat (R.ofQ (invSucc (2 * j + 1))) d e
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d = pd at hA ⊢
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e = pe at hB ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) d = qd at hde ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) e = qe at hde ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) (d + e + d * e) = qde at hde hm
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N = qN at hm h0 ⊢
    refine R.le_of_eqv_of_le (RE.eqv [pd, pe, qd, qe]
      (e1 := .mul (.mul (.const (mq Ka)) (.mul (.var 0) (.var 2)))
        (.mul (.const (mq Kb)) (.mul (.var 1) (.var 3))))
      (e2 := .mul (.mul (.var 2) (.var 3)) (.mul (.mul (.const (mq Ka)) (.var 0))
        (.mul (.const (mq Kb)) (.var 1)))) fun v => by qring)
      (R.le_of_eqv_of_le (R.mul_respects hde (R.eqv_refl _))
        (R.mul_le_mul_nonneg hm (R.mul_nonneg hA hB)))

/-- **Above the diagonal**: the part of the square with `d + e > N` is at most
  `(N+1)^{−η} · Ka (2j+3) · Kb (2j+3)`. -/
theorem out_boundA {a b : Nat → Cx} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j)
    (N : Nat) :
    R.Le (norm (esum (fun d => esum (fun e => cond (decide ¬(d + e ≤ N))
        (a d * b e) (ofR (R.ofQ 0))) (N + 1)) (N + 1)))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N *
        ((R.ofQ (mq Ka) * R.ofQ (mq (2 * j + 1 + 2))) *
          (R.ofQ (mq Kb) * R.ofQ (mq (2 * j + 1 + 2))))) := by
  have h1 := R.le_trans (esum_norm_le _ _) (R.fsum_le (fun d => R.le_trans (esum_norm_le _ _)
    (R.fsum_le (fun e => out_termA ha hb N d e) (N + 1))) (N + 1))
  refine R.le_trans h1 (R.le_of_eqv_of_le (R.eqv_trans (R.fsum_congr (fun d _ =>
    R.eqv_symm (R.fsum_smul _ _ _)) _ (Nat.le_refl _)) (R.eqv_symm (R.fsum_smul _ _ _))) ?_)
  refine R.mul_le_mul_left' (R.rpow_nonneg _ N)
    (R.le_of_eqv_of_le (R.eqv_symm (R.fsum_prod _ _ _ _)) ?_)
  have hS := R.rpow_sum_le' (2 * j + 1) N
  have hS0 := R.fsum_nonneg (fun n => R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n)
    (N + 1)
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (R.fsum_smul _ _ _))
    (R.eqv_symm (R.fsum_smul _ _ _))) ?_
  generalize R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) (N + 1) = S
    at hS hS0 ⊢
  exact R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg _) hS)
    (R.ofQ_mul_nonneg (ofInt_nonneg _) hS0)) (R.mul_le_mul_left'
      (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_le_mul_ofQ (ofInt_nonneg _) hS))

/-- **The finite Cauchy product**:
  `‖(Σ_{≤N} a)(Σ_{≤N} b) − Σ_{≤N} c‖ ≤ (N+1)^{−η} · Ka (2j+3) · Kb (2j+3)`. -/
theorem cmul_finite {a b : Nat → Cx} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j)
    (N : Nat) :
    R.Le (norm (esum a (N + 1) * esum b (N + 1) + -esum (aconv a b) (N + 1)))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N *
        ((R.ofQ (mq Ka) * R.ofQ (mq (2 * j + 1 + 2))) *
          (R.ofQ (mq Kb) * R.ofQ (mq (2 * j + 1 + 2))))) := by
  have hR := eqv_trans (esum_prod a b (N + 1) (N + 1)) (rect_splitA (fun d e => a d * b e) N)
  have hT := tri_collapseA (fun d e => a d * b e) N
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects hR (neg_respects hT))
    (addsub_alg _ _)))) (out_boundA ha hb N)

/-- **`(Σ a)(Σ b) = Σ c`** for the Cauchy product `c`, when `c` has a bound too. -/
theorem cmul_lim {a b : Nat → Cx} {Ka Kb j Kc jc : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j)
    (hc : DBound (aconv a b) Kc jc) :
    Eqv ((dSeq a Ka j ha).lim * (dSeq b Kb j hb).lim) (dSeq (aconv a b) Kc jc hc).lim := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2 * (Kb + Kb * (j + 1) + 2) +
    2 * (Ka + Ka * (j + 1)) + Ka * (2 * j + 1 + 2) * (Kb * (2 * j + 1 + 2)) + 2) fun k => ?_)
  obtain ⟨N, h1, h2, h3, h4⟩ : ∃ N, dμ Ka j k ≤ N ∧ dμ Kb j k ≤ N ∧ dμ Kc jc k ≤ N ∧
      (k + 1) ^ (2 * j + 1 + 1) ≤ N + 1 :=
    ⟨dμ Ka j k + dμ Kb j k + dμ Kc jc k + (k + 1) ^ (2 * j + 1 + 1), by omega, by omega, by omega,
      by omega⟩
  have eA : R.Le (norm (dsum a N + -(dSeq a Ka j ha).lim)) (R.ofQ (invSucc k + invSucc k)) :=
    (dSeq a Ka j ha).lim_spec k N h1
  have eB : R.Le (norm (dsum b N + -(dSeq b Kb j hb).lim)) (R.ofQ (invSucc k + invSucc k)) :=
    (dSeq b Kb j hb).lim_spec k N h2
  have eC : R.Le (norm (dsum (aconv a b) N + -(dSeq (aconv a b) Kc jc hc).lim))
      (R.ofQ (invSucc k + invSucc k)) :=
    (dSeq (aconv a b) Kc jc hc).lim_spec k N h3
  have eF := R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (dsum_esum a N)
    (dsum_esum b N)) (neg_respects (dsum_esum (aconv a b) N)))) (cmul_finite ha hb N)
  have hr := R.rpow_small (2 * j + 1) k N h4
  refine dmul_bound eA eB eC (dlim_norm_le hb) (dsum_norm_le ha N) eF (R.le_trans
    (R.mul_le_mul_nonneg hr (R.mul_nonneg (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.ofQ_le
      (ofInt_nonneg _))) (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.ofQ_le (ofInt_nonneg _)))))
    (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (invSucc k)) (.mul (.mul (.const (mq Ka))
    (.const (mq (2 * j + 1 + 2)))) (.mul (.const (mq Kb)) (.const (mq (2 * j + 1 + 2))))))
    (e2 := .mul (.const (mq (Ka * (2 * j + 1 + 2) * (Kb * (2 * j + 1 + 2))))) (.const (invSucc k)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive

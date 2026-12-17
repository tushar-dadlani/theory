/-
  TDLean.Constructive.CxSegZero -- **H1 (Hardy): the identity principle from a sequence on a real segment**.

  A power series `Σ aₙhⁿ` with `‖aₙ‖ ≤ C(m+1)ⁿ` whose partial sums are small at every point `h = 1/(M+1)`
  (`M ≥ M₀`), uniformly with an error `K/(N+1)` after `N` terms, has **all coefficients zero** (`Cx.coef_zero`):
  if `a_j = 0` for `j < k`, then `hᵏaₖ` is the partial sum minus a tail `≤ 2C qᵏ⁺¹` (`q = (m+1)h ≤ 1/2`), so
  `‖aₖ‖ ≤ (M+1)ᵏK/(N+1) + 2C(m+1)ᵏ⁺¹/(M+1)`, which is as small as we like.  With `Cx.taylor_rep`: **a holomorphic
  function vanishing at the points `z₀ + 1/(M+1)` vanishes on the disc `‖z − z₀‖ ≤ 1/(4m+4)`** (`Cx.seg_zero`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPdil
import TDLean.Constructive.CxHurBox
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Coef
variable {a : Nat → Cx} {C m : Nat} (hb : ∀ n, R.Le (norm (a n)) (R.pw (R.ofQ (mq (m + 1))) n * R.ofQ (mq C)))

/-- The terms `hⁿaₙ`. -/
abbrev sT (a : Nat → Cx) (h : Q) (n : Nat) : Cx := pow (ofR (R.ofQ h)) n * a n

theorem norm_pow_ofQ {h : Q} (hh : Q.Le 0 h) (n : Nat) (x : Cx) :
    R.Eqv (norm (pow (ofR (R.ofQ h)) n * x)) (R.pw (R.ofQ h) n * norm x) :=
  R.eqv_trans (norm_respects (mul_respects (pow_ofQ' h n) (eqv_refl _))) (R.eqv_trans (norm_ofR_mulE _ _)
    (R.mul_respects (R.abs_of_nonneg (R.pw_nonneg (R.ofQ_le hh) n)) (R.eqv_refl _)))

include hb in
theorem sT_bd {h : Q} (hh : Q.Le 0 h) (n : Nat) :
    R.Le (norm (sT a h n)) (R.pw (R.ofQ (h * mq (m + 1))) n * R.ofQ (mq C)) := by
  refine R.le_trans (R.le_of_eqv (norm_pow_ofQ hh n _)) (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg (R.ofQ_le hh) n) (hb n))
    (R.le_of_eqv ?_))
  refine R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects ?_ (R.eqv_refl _))
  exact R.eqv_trans (R.eqv_symm (R.pw_mul _ _ n)) (R.pw_respects (R.eqv_symm (ofQ_mulE _ _)) n)

theorem esum_low {k : Nat} (hz : ∀ j, j < k → Eqv (a j) (ofR (R.ofQ 0))) (h : Q) :
    ∀ N, N ≤ k → Eqv (esum (sT a h) N) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | N + 1, hN => eqv_trans (add_respects (esum_low hz h N (by omega))
      (eqv_trans (mul_respects (eqv_refl _) (hz N (by omega))) (mul_zero_eqv _))) (pi1 _)

theorem esum_k1 {k : Nat} (hz : ∀ j, j < k → Eqv (a j) (ofR (R.ofQ 0))) (h : Q) :
    Eqv (esum (sT a h) (k + 1)) (sT a h k) :=
  eqv_trans (add_respects (esum_low hz h k (Nat.le_refl _)) (eqv_refl _)) (pi1 _)

include hb in
/-- **The tail** `‖Σ_{k<n<N} hⁿaₙ‖ ≤ C(2qᵏ⁺¹ − 2q^N)`, `q = h(m+1) ≤ 1/2`. -/
theorem tail_bd {h : Q} (hh : Q.Le 0 h) (hq : Q.Le (h * mq (m + 1)) (invSucc 1)) (k : Nat) : ∀ d,
    R.Le (norm (esum (sT a h) (k + 1 + d) + -esum (sT a h) (k + 1)))
      (R.ofQ (mq C) * ((R.pw (R.ofQ (h * mq (m + 1))) (k + 1) + R.pw (R.ofQ (h * mq (m + 1))) (k + 1)) +
        -(R.pw (R.ofQ (h * mq (m + 1))) (k + 1 + d) + R.pw (R.ofQ (h * mq (m + 1))) (k + 1 + d))))
  | 0 => R.le_of_eqv (R.eqv_trans (norm_zero_eqv (sub_self_zero _)) (RE.eqv [R.pw (R.ofQ (h * mq (m + 1))) (k + 1)]
      (e1 := .const 0) (e2 := .mul (.const (mq C)) (.add (.add (.var 0) (.var 0)) (.neg (.add (.var 0) (.var 0)))))
      fun v => by simp only [RE.ev]; qeq))
  | d + 1 => by
    have ih := tail_bd hh hq k d
    have ht := sT_bd hb hh (k + 1 + d)
    have hP := R.pw_nonneg (R.ofQ_le (Q.mul_nonneg hh (ofInt_nonneg (m + 1)))) (k + 1 + d)
    have hX : R.Le (R.ofQ 0) (R.pw (R.ofQ (h * mq (m + 1))) (k + 1 + d) * R.ofQ (mq C)) := R.mul_nonneg hP (R.ofQ_le (ofInt_nonneg _))
    have hXq := R.mul_le_mul_left' hX (R.ofQ_le hq)
    have e : Eqv (esum (sT a h) (k + 1 + (d + 1)) + -esum (sT a h) (k + 1))
        ((esum (sT a h) (k + 1 + d) + -esum (sT a h) (k + 1)) + sT a h (k + 1 + d)) :=
      ⟨RE.eqv [(esum (sT a h) (k + 1 + d)).re, (sT a h (k + 1 + d)).re, (esum (sT a h) (k + 1)).re]
          (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qrc,
       RE.eqv [(esum (sT a h) (k + 1 + d)).im, (sT a h (k + 1 + d)).im, (esum (sT a h) (k + 1)).im]
          (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qrc⟩
    refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih ht) ?_))
    have k1 := R.sub_nonneg hXq
    have k2 := R.add_nn k1 k1
    refine R.le_of_sub_nonneg (R.le_trans k2 (R.le_of_eqv ?_))
    exact RE.eqv [R.ofQ (mq C), R.pw (R.ofQ (h * mq (m + 1))) (k + 1), R.pw (R.ofQ (h * mq (m + 1))) (k + 1 + d), R.ofQ (h * mq (m + 1))]
      (e1 := .add (.add (.mul (.mul (.var 2) (.var 0)) (.const (invSucc 1))) (.neg (.mul (.mul (.var 2) (.var 0)) (.var 3))))
        (.add (.mul (.mul (.var 2) (.var 0)) (.const (invSucc 1))) (.neg (.mul (.mul (.var 2) (.var 0)) (.var 3)))))
      (e2 := .add (.mul (.var 0) (.add (.add (.var 1) (.var 1)) (.neg (.add (.mul (.var 2) (.var 3)) (.mul (.var 2) (.var 3))))))
        (.neg (.add (.mul (.var 0) (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 2) (.var 2))))) (.mul (.var 2) (.var 0)))))
      fun v => by simp only [RE.ev]; qeq

end Coef

theorem q_left {P K N i : Nat} (h : P * K * (i + 1) ≤ N + 1) : Q.Le (mq P * (mq K * invSucc N)) (invSucc i) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have h' := Int.ofNat_le.mpr h
  push_cast at h'
  have e1 : (P : Int) * ((K : Int) * 1) * ((i : Int) + 1) = (P : Int) * K * ((i : Int) + 1) := by iring
  have e2 : (1 : Int) * (1 * (1 * ((N : Int) + 1))) = (N : Int) + 1 := by iring
  rw [e1, e2]; exact h'

theorem q_right {P C Mk M i : Nat} (hP : 1 ≤ P) (h : 2 * C * Mk * (i + 1) ≤ M + 1) :
    Q.Le (mq P * (mq C * ((invSucc (P * (M + 1) - 1) + invSucc (P * (M + 1) - 1)) * mq Mk))) (invSucc i) := by
  have hPM : 1 ≤ P * (M + 1) := Nat.mul_pos hP (Nat.succ_pos _)
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast
  rw [Int.natCast_sub hPM]; push_cast
  have h' := Int.ofNat_le.mpr h
  push_cast at h'
  have hp : (0 : Int) ≤ (P : Int) * ((M : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
  have hP' : (0 : Int) ≤ (P : Int) := by omega
  have key : (P : Int) * (P * (M + 1)) * (2 * C * Mk * (i + 1)) ≤ (P : Int) * (P * (M + 1)) * ((M : Int) + 1) :=
    Int.mul_le_mul_of_nonneg_left h' (Int.mul_nonneg hP' hp)
  have e1 : (P : Int) * ((C : Int) * ((1 * ((P : Int) * ((M : Int) + 1) - 1 + 1) + 1 * ((P : Int) * ((M : Int) + 1) - 1 + 1)) * (Mk : Int))) * ((i : Int) + 1)
      = (P : Int) * (P * (M + 1)) * (2 * C * Mk * (i + 1)) := by iring
  have e2 : (1 : Int) * (1 * (1 * ((((P : Int) * ((M : Int) + 1) - 1 + 1) * ((P : Int) * ((M : Int) + 1) - 1 + 1)) * 1)))
      = (P : Int) * (P * (M + 1)) * ((M : Int) + 1) := by iring
  rw [e1, e2]; exact key

section Main

theorem pw_one_eqv1 : ∀ k, R.Eqv (R.pw (R.ofQ 1) k) (R.ofQ 1)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.mul_respects (pw_one_eqv1 n) (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const 1) (.const 1))
      (e2 := .const 1) fun _ => by simp only [RE.ev]; decide)

theorem xnx_alg (X Y : Cx) : Eqv (X + -(X + -Y)) Y :=
  ⟨RE.eqv [X.re, Y.re] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1) fun v => by qrc,
   RE.eqv [X.im, Y.im] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1) fun v => by qrc⟩
variable {a : Nat → Cx} {C m : Nat} (hb : ∀ n, R.Le (norm (a n)) (R.pw (R.ofQ (mq (m + 1))) n * R.ofQ (mq C)))

include hb in
/-- **One coefficient at a time**: if the earlier ones vanish, so does `aₖ`. -/
theorem coef_step {M0 K : Nat} {e : Nat → Q} (he : ∀ N, Q.Le (e N) (mq K * invSucc N))
    (hseg : ∀ M N, M0 ≤ M → R.Le (norm (esum (sT a (invSucc M)) N)) (R.ofQ (e N))) {k : Nat}
    (hz : ∀ j, j < k → Eqv (a j) (ofR (R.ofQ 0))) : Eqv (a k) (ofR (R.ofQ 0)) := by
  refine eqv_zero_of_norm (R.le_of_le_add_small (c := 2) fun i => ?_)
  generalize hM : M0 + 2 * m + 1 + 2 * C * (m + 1) ^ (k + 1) * (i + 1) = M
  generalize hP : (M + 1) ^ k = P
  have hq : Q.Le (invSucc M * mq (m + 1)) (invSucc 1) := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
  have hs := hseg M (k + 1 + P * K * (i + 1)) (by omega)
  have ht := tail_bd hb (invSucc_nonneg M) hq k (P * K * (i + 1))
  have hk1 := esum_k1 hz (invSucc M)
  have hPN := R.pw_nonneg (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg M) (ofInt_nonneg (m + 1)))) (k + 1 + P * K * (i + 1))
  -- `‖hᵏaₖ‖ ≤ e_N + 2C qᵏ⁺¹`
  have h1 : R.Le (norm (sT a (invSucc M) k)) (R.ofQ (e (k + 1 + P * K * (i + 1))) +
      R.ofQ (mq C) * (R.pw (R.ofQ (invSucc M * mq (m + 1))) (k + 1) + R.pw (R.ofQ (invSucc M * mq (m + 1))) (k + 1))) := by
    have e1 : Eqv (sT a (invSucc M) k) (esum (sT a (invSucc M)) (k + 1 + P * K * (i + 1)) +
        -(esum (sT a (invSucc M)) (k + 1 + P * K * (i + 1)) + -esum (sT a (invSucc M)) (k + 1))) :=
      eqv_trans (eqv_symm hk1) (eqv_symm (xnx_alg _ _))
    refine R.le_trans (R.le_of_eqv (norm_respects e1)) (R.le_trans (norm_add_le _ _) (R.add_le_add hs
      (R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans ht (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_)))))
    exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.add_nn hPN hPN))) (R.le_of_eqv (RE.eqv
      [R.pw (R.ofQ (invSucc M * mq (m + 1))) (k + 1)] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.const 0)))
      (e2 := .add (.var 0) (.var 0)) fun v => by simp only [RE.ev]; qeq))
  -- multiply by `(M+1)ᵏ`
  have hinv : R.Eqv (R.pw (R.ofQ (mq (M + 1))) k * R.pw (R.ofQ (invSucc M)) k) (R.ofQ 1) := by
    refine R.eqv_trans (R.eqv_symm (R.pw_mul _ _ k)) (R.eqv_trans (R.pw_respects (R.eqv_trans (ofQ_mulE _ _)
      (R.ofQ_eqv (show Q.Eqv (mq (M + 1) * invSucc M) 1 by unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))) k) ?_)
    exact pw_one_eqv1 k
  have hak : R.Eqv (norm (a k)) (R.pw (R.ofQ (mq (M + 1))) k * norm (sT a (invSucc M) k)) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (norm_pow_ofQ (invSucc_nonneg M) k _))
      (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.eqv_trans (R.mul_respects hinv (R.eqv_refl _))
        (RE.eqv [norm (a k)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq))))
  have hPw : R.Eqv (R.pw (R.ofQ (mq (M + 1))) k) (R.ofQ (mq P)) := by rw [← hP]; exact R.eqv_symm (mq_pow _ k)
  have hQ1 : R.Eqv (R.pw (R.ofQ (invSucc M * mq (m + 1))) (k + 1))
      (R.ofQ (invSucc (P * (M + 1) - 1)) * R.ofQ (mq ((m + 1) ^ (k + 1)))) := by
    refine R.eqv_trans (R.pw_respects (R.eqv_symm (ofQ_mulE _ _)) _) (R.eqv_trans (R.pw_mul _ _ _) (R.mul_respects ?_
      (R.eqv_symm (mq_pow _ _))))
    rw [show P * (M + 1) = (M + 1) ^ (k + 1) by rw [← hP, Nat.pow_succ]]; exact inv_pow M (k + 1)
  have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.pow_pos (Nat.succ_pos _)
  have ql := q_left (P := P) (K := K) (N := k + 1 + P * K * (i + 1)) (i := i) (by omega)
  have qr := q_right (P := P) (C := C) (Mk := (m + 1) ^ (k + 1)) (M := M) (i := i) hP1 (by omega)
  refine R.le_trans (R.le_of_eqv hak) (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) k) h1) ?_)
  refine R.le_trans (R.le_of_eqv (R.mul_respects hPw (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.add_respects hQ1 hQ1))))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add (R.ofQ_le (he _)) (R.le_refl _))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq P)) (.add (.const (mq K * invSucc (k + 1 + P * K * (i + 1))))
      (.mul (.const (mq C)) (.add (.mul (.const (invSucc (P * (M + 1) - 1))) (.const (mq ((m + 1) ^ (k + 1)))))
        (.mul (.const (invSucc (P * (M + 1) - 1))) (.const (mq ((m + 1) ^ (k + 1)))))))))
      (e2 := .add (.const (mq P * (mq K * invSucc (k + 1 + P * K * (i + 1)))))
        (.const (mq P * (mq C * ((invSucc (P * (M + 1) - 1) + invSucc (P * (M + 1) - 1)) * mq ((m + 1) ^ (k + 1)))))))
      fun v => by simp only [RE.ev]; qeq)) ?_
  refine R.le_trans (R.add_le_add (R.ofQ_le ql) (R.ofQ_le qr)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc i)) (.const (invSucc i))) (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc i)))
    fun v => by simp only [RE.ev]; qeq))

include hb in
/-- **All coefficients vanish.** -/
theorem coef_zero_seq {M0 K : Nat} {e : Nat → Q} (he : ∀ N, Q.Le (e N) (mq K * invSucc N))
    (hseg : ∀ M N, M0 ≤ M → R.Le (norm (esum (sT a (invSucc M)) N)) (R.ofQ (e N))) :
    ∀ k, Eqv (a k) (ofR (R.ofQ 0)) := by
  have key : ∀ k, ∀ j, j < k → Eqv (a j) (ofR (R.ofQ 0)) := by
    intro k
    induction k with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ n ih =>
      intro j hj
      rcases Nat.lt_or_ge j n with h | h
      · exact ih j h
      · rw [show j = n by omega]; exact coef_step hb he hseg ih
  exact fun k => key (k + 1) k (Nat.lt_succ_self k)

end Main

/-! ## The identity principle from a sequence on a segment -/

theorem cR_le2 (m BS N : Nat) : Q.Le (cR m BS N + cR m BS N) (mq (2 * (BS * (2 * (2 * m + 1 + 1)) * 16)) * invSucc N) := by
  have h := qpw_half_le N
  refine Q.le_of_eqv_of_le (a := mq (2 * (BS * (2 * (2 * m + 1 + 1)) * 16)) * TDLean.Constructive.qpw (invSucc 1) N) ?_
    (Q.mul_le_mul_left' (ofInt_nonneg _) h)
  unfold cR Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

section Seg
variable {F F' : Cx → Cx} {z0 : Cx} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **The identity principle from a sequence**: a holomorphic function vanishing at `z₀ + 1/(M+1)` for all large `M`
  vanishes on `‖z − z₀‖ ≤ 1/(4m+4)`. -/
theorem seg_zero {M0 : Nat} (hvan : ∀ M, M0 ≤ M → Eqv (F (z0 + ofR (R.ofQ (invSucc M)))) (ofR (R.ofQ 0)))
    {z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) : Eqv (F z) (ofR (R.ofQ 0)) := by
  have hb : ∀ n, R.Le (norm (tcoef hFuc hFB n)) (R.pw (R.ofQ (mq (m + 1))) n * R.ofQ (mq (2 * (BS * 2)))) := fun n =>
    R.le_trans (tcoef_bound hFuc hFB n) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mulE _ _))
      (R.mul_respects (R.eqv_symm (pw_ofQc _ n)) (R.eqv_refl _))))
  have hseg : ∀ M N, M0 + (4 * m + 3) ≤ M → R.Le (norm (esum (sT (tcoef hFuc hFB) (invSucc M)) N))
      (R.ofQ (cR m BS N + cR m BS N)) := fun M N hM => by
    have hz4 : R.Le (norm (z0 + ofR (R.ofQ (invSucc M)) + -z0)) (R.ofQ (invSucc (4 * m + 3))) := by
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (zr_sub z0 _)) (R.eqv_trans (norm_ofR _)
        (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))))) (R.ofQ_le (invSucc_anti (by omega)))
    have tr := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N
    have e1 : Eqv (esum (fun n => pow (z0 + ofR (R.ofQ (invSucc M)) + -z0) n * tcoef hFuc hFB n) N)
        (esum (sT (tcoef hFuc hFB) (invSucc M)) N) :=
      esum_congr (n := N) (fun t _ => mul_respects (pow_respects (zr_sub z0 _) t) (eqv_refl _)) N (Nat.le_refl _)
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects (show Eqv _ _ from
      eqv_trans (eqv_symm (pi1 _)) (add_respects (eqv_symm (hvan M (by omega))) (neg_respects (eqv_symm e1))))))) tr
  have hall := coef_zero_seq hb (fun N => cR_le2 m BS N) hseg
  refine eqv_zero_of_norm (R.le_of_le_add_small (c := 2 * (BS * (2 * (2 * m + 1 + 1)) * 16)) fun N => ?_)
  have tr := taylor_rep hz hF hFe hF'e hBF hBF' hFuc hFB N
  have e0 : Eqv (esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N) (ofR (R.ofQ 0)) := by
    refine eqv_trans (esum_congr (n := N) (g := fun _ => ofR (R.ofQ 0)) (fun t _ => eqv_trans (mul_respects (eqv_refl _)
      (hall t)) (mul_zero_eqv _)) N (Nat.le_refl _)) ?_
    clear tr
    induction N with
    | zero => exact eqv_refl _
    | succ n ih => exact eqv_trans (add_respects ih (eqv_refl _)) (pi1 _)
  refine R.le_trans (R.le_of_eqv (norm_respects (sub_zero_alg (F z) _ e0))) (R.le_trans tr ?_)
  exact R.le_trans (R.ofQ_le (cR_le2 m BS N)) (R.le_of_eqv (RE.eqv [] (e1 := .const _) (e2 := .add (.const 0) (.const _))
    fun _ => by simp only [RE.ev]; qeq))

end Seg

end Cx

end TDLean.Constructive

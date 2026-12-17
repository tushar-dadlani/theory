/-
  TDLean.Constructive.CxTailSum -- **the steps telescope**.

  `F_k(s) = (Σ_{p ≤ k+1} log p · p^{−s} − θ(k+1)(k+2)^{−s})/s + (k+2)^{1−s}/(s−1)`
  (`Cx.Fk`); each step integral is a difference: **`T_m = F_m − F_{m−1}`** (`Cx.tcl_step`), by
  summation by parts (`θ(k+2) = θ(k+1) + [k+2 prime] log(k+2)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTailBound
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem fstep_alg (D T C X1 X2 I Y1 Y2 J : Cx) :
    Eqv (((D + C * X1) + -((T + C) * X2)) * I + Y2 * J + -((D + -(T * X1)) * I + Y1 * J))
      (-((T + C) * I) * (X2 + -X1) + J * (Y2 + -Y1)) :=
  ⟨RE.eqv [D.re, D.im, T.re, T.im, C.re, C.im, X1.re, X1.im, X2.re, X2.im, I.re, I.im, Y1.re,
      Y1.im, Y2.re, Y2.im, J.re, J.im]
    (e1 := (.add (.add (.add (.mul (.add (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.neg (.add (.mul (.add (.var 2) (.var 4)) (.var 8)) (.neg (.mul (.add
      (.var 3) (.var 5)) (.var 9)))))) (.var 10)) (.neg (.mul (.add (.add (.var 1) (.add (.mul
      (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.neg (.add (.mul (.add (.var 2) (.var 4))
      (.var 9)) (.mul (.add (.var 3) (.var 5)) (.var 8))))) (.var 11)))) (.add (.mul (.var 14)
      (.var 16)) (.neg (.mul (.var 15) (.var 17))))) (.neg (.add (.add (.mul (.add (.var 0) (.neg
      (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) (.var 10)) (.neg (.mul
      (.add (.var 1) (.neg (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))) (.var 11))))
      (.add (.mul (.var 12) (.var 16)) (.neg (.mul (.var 13) (.var 17))))))))
    (e2 := (.add (.add (.mul (.neg (.add (.mul (.add (.var 2) (.var 4)) (.var 10)) (.neg (.mul
      (.add (.var 3) (.var 5)) (.var 11))))) (.add (.var 8) (.neg (.var 6)))) (.neg (.mul (.neg
      (.add (.mul (.add (.var 2) (.var 4)) (.var 11)) (.mul (.add (.var 3) (.var 5)) (.var 10))))
      (.add (.var 9) (.neg (.var 7)))))) (.add (.mul (.var 16) (.add (.var 14) (.neg (.var 12))))
      (.neg (.mul (.var 17) (.add (.var 15) (.neg (.var 13))))))))
    fun v => by qring,
  RE.eqv [D.re, D.im, T.re, T.im, C.re, C.im, X1.re, X1.im, X2.re, X2.im, I.re, I.im, Y1.re,
      Y1.im, Y2.re, Y2.im, J.re, J.im]
    (e1 := (.add (.add (.add (.mul (.add (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.neg (.add (.mul (.add (.var 2) (.var 4)) (.var 8)) (.neg (.mul (.add
      (.var 3) (.var 5)) (.var 9)))))) (.var 11)) (.mul (.add (.add (.var 1) (.add (.mul (.var 4)
      (.var 7)) (.mul (.var 5) (.var 6)))) (.neg (.add (.mul (.add (.var 2) (.var 4)) (.var 9))
      (.mul (.add (.var 3) (.var 5)) (.var 8))))) (.var 10))) (.add (.mul (.var 14) (.var 17))
      (.mul (.var 15) (.var 16)))) (.neg (.add (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var
      2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) (.var 11)) (.mul (.add (.var 1) (.neg (.add
      (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))) (.var 10))) (.add (.mul (.var 12) (.var
      17)) (.mul (.var 13) (.var 16)))))))
    (e2 := (.add (.add (.mul (.neg (.add (.mul (.add (.var 2) (.var 4)) (.var 10)) (.neg (.mul
      (.add (.var 3) (.var 5)) (.var 11))))) (.add (.var 9) (.neg (.var 7)))) (.mul (.neg (.add
      (.mul (.add (.var 2) (.var 4)) (.var 11)) (.mul (.add (.var 3) (.var 5)) (.var 10)))) (.add
      (.var 8) (.neg (.var 6))))) (.add (.mul (.var 16) (.add (.var 15) (.neg (.var 13)))) (.mul
      (.var 17) (.add (.var 14) (.neg (.var 12)))))))
    fun v => by qring⟩

/-- **`F_k`**: the partial integral `∫₁^{k+2}` up to the pole term. -/
def Fk (s : Cx) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) (k : Nat) : Cx :=
  (dsum (wl isPrimeB s) k + -(ofR (R.theta (k + 1)) * npow s (k + 1))) * inv s a +
    npow (s + -ofR (R.ofQ 1)) (k + 1) * inv (s + -ofR (R.ofQ 1)) b

theorem ofR_add' (x y : R) : Eqv (ofR (x + y)) (ofR x + ofR y) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide⟩

/-- **The steps telescope**: `T_{k+1} = F_{k+1} − F_k`. -/
theorem tcl_step (s : Cx) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) (k : Nat) :
    Eqv (Fk s a b (k + 1) + -Fk s a b k) (tcl s (k + 1) a b) := by
  unfold Fk tcl
  change Eqv (((dsum (wl isPrimeB s) k + wl isPrimeB s (k + 1)) +
      -(ofR (R.theta (k + 1) + cond (isPrimeB (k + 1 + 1)) (R.lnat (k + 1)) (R.ofQ 0)) *
        npow s (k + 1 + 1))) * inv s a +
      npow (s + -ofR (R.ofQ 1)) (k + 1 + 1) * inv (s + -ofR (R.ofQ 1)) b +
    -((dsum (wl isPrimeB s) k + -(ofR (R.theta (k + 1)) * npow s (k + 1))) * inv s a +
      npow (s + -ofR (R.ofQ 1)) (k + 1) * inv (s + -ofR (R.ofQ 1)) b))
    (-(ofR (R.theta (k + 1) + cond (isPrimeB (k + 1 + 1)) (R.lnat (k + 1)) (R.ofQ 0)) *
      inv s a) * (npow s (k + 1 + 1) + -npow s (k + 1)) + inv (s + -ofR (R.ofQ 1)) b *
        (npow (s + -ofR (R.ofQ 1)) (k + 1 + 1) + -npow (s + -ofR (R.ofQ 1)) (k + 1)))
  unfold wl
  generalize hc : isPrimeB (k + 1 + 1) = c
  have hW : Eqv (cond c (ofR (R.lnat (k + 1)) * npow s (k + 1)) (ofR (R.ofQ 0)))
      (ofR (cond c (R.lnat (k + 1)) (R.ofQ 0)) * npow s (k + 1)) := by
    cases c
    · exact eqv_symm (zero_mul_eqv _)
    · exact eqv_refl _
  have e1 := ofR_add' (R.theta (k + 1)) (cond c (R.lnat (k + 1)) (R.ofQ 0))
  refine eqv_trans (add_respects (add_respects (mul_respects (add_respects (add_respects
    (eqv_refl _) hW) (neg_respects (mul_respects e1 (eqv_refl _)))) (eqv_refl _)) (eqv_refl _))
    (eqv_refl _)) (eqv_trans (fstep_alg _ _ _ _ _ _ _ _ _) ?_)
  exact add_respects (mul_respects (neg_respects (mul_respects (eqv_symm e1) (eqv_refl _)))
    (eqv_refl _)) (eqv_refl _)

/-! ## The comparison with `∫ u^{−1−x}` -/

/-- **`x (j+2)^{−1−x} ≤ (j+1)^{−x} − (j+2)^{−x}`** for `x ≥ 0`. -/
theorem rpow_cmp {x : R} (hx : R.Le (R.ofQ 0) x) (j : Nat) :
    R.Le (x * R.rpowNeg (R.ofQ 1 + x) (j + 1)) (R.rpowNeg x j + -R.rpowNeg x (j + 1)) := by
  have hg := R.lnat_gap j
  have hl0 : R.Le (R.ofQ 0) (x * (R.lnat (j + 1) + -R.lnat j)) :=
    R.mul_nonneg hx (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hg)
  have hA := R.one_add_le_exp hl0
  have eA : R.Eqv (R.rpowNeg x j)
      (R.exp (-(x * R.lnat (j + 1))) * R.exp (x * (R.lnat (j + 1) + -R.lnat j))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [x, R.lnat j, R.lnat (j + 1)]
      (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
      fun v => by qring)) (R.exp_add _ _)
  have eL : R.Eqv (x * R.rpowNeg (R.ofQ 1 + x) (j + 1))
      (R.exp (-(x * R.lnat (j + 1))) * (x * R.ofQ (invSucc (j + 1)))) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_respects (RE.eqv
      [x, R.lnat (j + 1)] (e1 := .neg (.mul (.add (.const 1) (.var 0)) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) fun v => by qringc))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat (j + 1))))))
      (RE.eqv [x, R.exp (-(x * R.lnat (j + 1)))] (e1 := .mul (.var 0) (.mul (.var 1)
        (.const (invSucc (j + 1))))) (e2 := .mul (.var 1) (.mul (.var 0)
          (.const (invSucc (j + 1))))) fun v => by qring)
  have hE := R.exp_nonneg (-(x * R.lnat (j + 1)))
  have s1 : R.Le (x * (R.lnat (j + 1) + -R.lnat j))
      (R.exp (x * (R.lnat (j + 1) + -R.lnat j)) + -R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv [x * (R.lnat (j + 1) + -R.lnat j)] (e1 := .var 0)
      (e2 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) fun v => by qringc))
      (R.add_le_add hA (R.le_refl _))
  have s2 : R.Eqv (R.exp (-(x * R.lnat (j + 1))) * (R.exp (x * (R.lnat (j + 1) + -R.lnat j)) +
      -R.ofQ 1)) (R.rpowNeg x j + -R.rpowNeg x (j + 1)) :=
    R.eqv_trans (RE.eqv [R.exp (-(x * R.lnat (j + 1))), R.exp (x * (R.lnat (j + 1) + -R.lnat j))]
      (e1 := .mul (.var 0) (.add (.var 1) (.neg (.const 1))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 0))) fun v => by qringc)
      (R.add_respects (R.eqv_symm eA) (R.eqv_refl _))
  exact R.le_of_eqv_of_le eL (R.le_trans (R.mul_le_mul_left' hE (R.le_trans
    (R.mul_le_mul_left' hx hg) s1)) (R.le_of_eqv s2))

theorem sub3_alg (A B C : Cx) : Eqv (A + -C) ((A + -B) + (B + -C)) :=
  ⟨RE.eqv [A.re, B.re, C.re] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qring,
   RE.eqv [A.im, B.im, C.im] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qring⟩

/-- **The tail of the steps**: `x ‖F_{M+d} − F_M‖ ≤ 24 ((M+1)^{−x} − (M+d+1)^{−x})` for
  `Re s = 1 + x`, `x ≥ 0`, `M ≥ 1`. -/
theorem Fk_tail (s : Cx) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) {x : R}
    (hx : R.Le (R.ofQ 0) x) (hsx : R.Eqv s.re (R.ofQ 1 + x)) {M : Nat} (hM : 1 ≤ M) :
    ∀ d, R.Le (x * norm (Fk s a b (M + d) + -Fk s a b M))
      (R.ofQ (mq 24) * (R.rpowNeg x M + -R.rpowNeg x (M + d)))
  | 0 => R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
      (norm_zero_eqv (sub_self_zero _))) (RE.eqv [x] (e1 := .mul (.var 0) (.const 0))
        (e2 := .const 0) fun v => by qr2))) (R.le_of_eqv (RE.eqv [R.rpowNeg x M]
          (e1 := .const 0) (e2 := .mul (.const (mq 24)) (.add (.var 0) (.neg (.var 0))))
          fun v => by qr2))
  | d + 1 => by
    have ih := Fk_tail s a b hx hsx hM d
    have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add (R.ofQ_le (by
          unfold Q.Le; decide)) hx)) (R.le_of_eqv (R.eqv_symm hsx))
    have hT := tcl_bound s (m := M + d + 1) (by omega) a b hs0
    have hc := rpow_cmp hx (M + d)
    have hst := tcl_step s a b (M + d)
    have hr : R.Eqv (R.rpowNeg s.re (M + d + 1)) (R.rpowNeg (R.ofQ 1 + x) (M + d + 1)) :=
      R.exp_respects (R.neg_respects (R.mul_respects hsx (R.eqv_refl _)))
    refine R.le_trans (R.mul_le_mul_left' hx (R.le_of_eqv_of_le (norm_respects (sub3_alg _
      (Fk s a b (M + d)) _)) (norm_add_le _ _))) ?_
    have hT' : R.Le (x * norm (Fk s a b (M + d + 1) + -Fk s a b (M + d)))
        (R.ofQ (mq 24) * (R.rpowNeg x (M + d) + -R.rpowNeg x (M + d + 1))) :=
      R.le_trans (R.mul_le_mul_left' hx (R.le_of_eqv_of_le (norm_respects hst) (R.le_trans hT
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv hr))))) (R.le_trans
          (R.le_of_eqv (RE.eqv [x, R.rpowNeg (R.ofQ 1 + x) (M + d + 1)]
            (e1 := .mul (.var 0) (.mul (.const (mq 24)) (.var 1)))
            (e2 := .mul (.const (mq 24)) (.mul (.var 0) (.var 1))) fun v => by qring))
          (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hc))
    refine R.le_trans (R.le_of_eqv (RE.eqv [x, norm (Fk s a b (M + d + 1) + -Fk s a b (M + d)),
      norm (Fk s a b (M + d) + -Fk s a b M)]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qring))
      (R.le_trans (R.add_le_add hT' ih) (R.le_of_eqv ?_))
    exact RE.eqv [R.rpowNeg x M, R.rpowNeg x (M + d), R.rpowNeg x (M + d + 1)]
      (e1 := .add (.mul (.const (mq 24)) (.add (.var 1) (.neg (.var 2))))
        (.mul (.const (mq 24)) (.add (.var 0) (.neg (.var 1)))))
      (e2 := .mul (.const (mq 24)) (.add (.var 0) (.neg (.var 2)))) fun v => by qring

/-! ## The limit `F_K → Φ(s)/s` -/

theorem tlim_alg (D P T X I Y J : Cx) :
    Eqv ((D + -(T * X)) * I + Y * J + -(P * I)) ((D + -P) * I + -(T * X) * I + Y * J) :=
  ⟨RE.eqv [D.re, D.im, P.re, P.im, T.re, T.im, X.re, X.im, I.re, I.im, Y.re, Y.im, J.re, J.im]
    (e1 := (.add (.add (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7)))))) (.var 8)) (.neg (.mul (.add (.var 1) (.neg (.add (.mul (.var 4) (.var
      7)) (.mul (.var 5) (.var 6))))) (.var 9)))) (.add (.mul (.var 10) (.var 12)) (.neg (.mul
      (.var 11) (.var 13))))) (.neg (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var
      9)))))))
    (e2 := (.add (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 8)) (.neg (.mul (.add
      (.var 1) (.neg (.var 3))) (.var 9)))) (.add (.mul (.neg (.add (.mul (.var 4) (.var 6)) (.neg
      (.mul (.var 5) (.var 7))))) (.var 8)) (.neg (.mul (.neg (.add (.mul (.var 4) (.var 7)) (.mul
      (.var 5) (.var 6)))) (.var 9))))) (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11)
      (.var 13))))))
    fun v => by qring,
  RE.eqv [D.re, D.im, P.re, P.im, T.re, T.im, X.re, X.im, I.re, I.im, Y.re, Y.im, J.re, J.im]
    (e1 := (.add (.add (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7)))))) (.var 9)) (.mul (.add (.var 1) (.neg (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6))))) (.var 8))) (.add (.mul (.var 10) (.var 13)) (.mul (.var 11)
      (.var 12)))) (.neg (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))))
    (e2 := (.add (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 9)) (.mul (.add (.var 1)
      (.neg (.var 3))) (.var 8))) (.add (.mul (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.var 9)) (.mul (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))) (.var 8)))) (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12)))))
    fun v => by qring⟩

theorem x_ge {j : Nat} {s : Cx} (h0 : ZHalf j s) : R.Le (R.ofQ (invSucc j)) (s.re + -R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.add (.const 1) (.const (invSucc j))) (.neg (.const 1))) fun v => by qringc))
    (R.add_le_add h0 (R.le_refl _))

theorem rpow_le_small {x : R} {j : Nat} (hx : R.Le (R.ofQ (invSucc j)) x) {k N : Nat}
    (hN : (k + 1) ^ (j + 1) ≤ N + 1) : R.Le (R.rpowNeg x N) (R.ofQ (invSucc k)) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (R.mul_le_mul_nonneg hx (R.lnat_nonneg N))))
    (R.rpow_small j k N hN)

/-- The constant of the convergence `F_K → Φ(s)/s`. -/
abbrev Cf (ka kb : Nat) : Nat := 2 * (2 * (ka + 1)) + 8 * (2 * (ka + 1)) + 2 * (2 * (kb + 1))

/-- **`F_K → Φ(s)/s`** with an explicit rate, on `Re s ≥ 1 + 1/(j+1)`. -/
theorem Fk_lim (s : Cx) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) {j : Nat}
    (h0 : ZHalf j s) (k K : Nat) (hK1 : dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ K)
    (hK2 : (k + 1) ^ (j + 1) ≤ K + 1 + 1) :
    R.Le (norm (Fk s a b K + -(Ls isPrimeB j s h0 * inv s a)))
      (R.ofQ (mq (Cf a.k b.k) * invSucc k)) := by
  have hx := x_ge h0
  have hsx : R.Eqv s.re ((s.re + -R.ofQ 1) + R.ofQ 1) :=
    RE.eqv [s.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1))
      fun v => by qringc
  have hI := norm_inv_le s a
  have hJ := norm_inv_le (s + -ofR (R.ofQ 1)) b
  have h1 := Ls_spec isPrimeB h0 k K hK1
  have hsm := rpow_le_small hx hK2
  have h2 : R.Le (norm (ofR (R.theta (K + 1)) * npow s (K + 1))) (R.ofQ (mq 8 * invSucc k)) := by
    have e3 : R.Eqv (R.rpowNeg s.re (K + 1)) (R.rpowNeg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1)) :=
      R.exp_respects (R.neg_respects (R.mul_respects hsx (R.eqv_refl _)))
    have e4 := rpow_shift (s.re + -R.ofQ 1) (K + 1)
    have hy := R.rpow_nonneg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1)
    have A : R.Le (norm (ofR (R.theta (K + 1)) * npow s (K + 1)))
        (R.ofQ (mq (4 * (K + 1))) * (R.ofQ (mq 2) *
          R.rpowNeg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1))) :=
      R.le_trans (norm_mul_le_of (thn_bd K)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (R.le_trans (norm_npow_le s (K + 1)) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_of_eqv e3))))
    have E1 : R.Eqv (R.ofQ (mq (4 * (K + 1))) * (R.ofQ (mq 2) *
          R.rpowNeg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1)))
        (R.ofQ (mq (8 * (K + 1))) * R.rpowNeg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1)) :=
      RE.eqv [R.rpowNeg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1)]
        (e1 := .mul (.const (mq (4 * (K + 1)))) (.mul (.const (mq 2)) (.var 0)))
        (e2 := .mul (.const (mq (8 * (K + 1)))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
            ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)
    have Ql : Q.Le (mq (8 * (K + 1))) (mq (8 * (K + 1 + 1))) := by
      unfold Q.Le mq ofInt; simp only; push_cast; omega
    have E2 : R.Eqv (R.ofQ (mq (8 * (K + 1 + 1))) * R.rpowNeg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1))
        (R.ofQ (mq 8) * (R.ofQ (mq (K + 1 + 1)) *
          R.rpowNeg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1))) :=
      RE.eqv [R.rpowNeg ((s.re + -R.ofQ 1) + R.ofQ 1) (K + 1)]
        (e1 := .mul (.const (mq (8 * (K + 1 + 1)))) (.var 0))
        (e2 := .mul (.const (mq 8)) (.mul (.const (mq (K + 1 + 1))) (.var 0))) fun v => by
          simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
            ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)
    exact R.le_trans A (R.le_trans (R.le_of_eqv E1) (R.le_trans (R.mul_le_mul_nonneg
      (R.ofQ_le Ql) hy) (R.le_trans (R.le_of_eqv E2) (R.le_trans (R.mul_le_mul_ofQ
        (ofInt_nonneg _) (R.le_of_eqv e4)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hsm)
          (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 8)) (.const (invSucc k)))
            (e2 := .const (mq 8 * invSucc k)) fun _ => Q.eqv_refl _)))))))
  have h3 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (K + 1))) (R.ofQ (mq 2 * invSucc k)) :=
    R.le_trans (norm_npow_le _ _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hsm)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (invSucc k)))
        (e2 := .const (mq 2 * invSucc k)) fun _ => Q.eqv_refl _)))
  refine R.le_of_eqv_of_le (norm_respects (tlim_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_mul_le_of h1) (R.mul_le_mul_ofQ (add_nonneg (invSucc_nonneg _)
        (invSucc_nonneg _)) hI))
      (R.le_trans (norm_mul_le_of (R.le_of_eqv_of_le (norm_neg _) h2)) (R.mul_le_mul_ofQ
        (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) hI))))
      (R.le_trans (norm_mul_le_of h3) (R.mul_le_mul_ofQ (Q.mul_nonneg (ofInt_nonneg _)
        (invSucc_nonneg _)) hJ))) (R.le_of_eqv ?_)))
  exact RE.eqv []
    (e1 := .add (.add (.mul (.const (invSucc k + invSucc k)) (.const (mq (2 * (a.k + 1)))))
      (.mul (.const (mq 8 * invSucc k)) (.const (mq (2 * (a.k + 1))))))
      (.mul (.const (mq 2 * invSucc k)) (.const (mq (2 * (b.k + 1))))))
    (e2 := .const (mq (Cf a.k b.k) * invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The tail bound**: `x ‖Φ(s)/s − F_M‖ ≤ 24 (M+1)^{−x}`, `x = Re s − 1 ∈ (0, X]`. -/
theorem tail_bound (s : Cx) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) {j : Nat}
    (h0 : ZHalf j s) {X : Nat} (hX : R.Le (s.re + -R.ofQ 1) (R.ofQ (mq X))) {M : Nat}
    (hM : 1 ≤ M) :
    R.Le ((s.re + -R.ofQ 1) * norm (Ls isPrimeB j s h0 * inv s a + -Fk s a b M))
      (R.ofQ (mq 24) * R.rpowNeg (s.re + -R.ofQ 1) M) := by
  have hx0 : R.Le (R.ofQ 0) (s.re + -R.ofQ 1) := R.le_trans (R.ofQ_le (invSucc_nonneg j))
    (x_ge h0)
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  obtain ⟨k, hk⟩ : ∃ k, k = X * Cf a.k b.k * (n + 1) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = dμ (2 * (8 * j + 8)) (2 * j + 1) k + (k + 1) ^ (j + 1) := ⟨_, rfl⟩
  have hl := Fk_lim s a b h0 k (M + d) (by omega) (by omega)
  have ht := Fk_tail s a b hx0 (RE.eqv [s.re] (e1 := .var 0)
    (e2 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) fun v => by qring) hM d
  have hsplit : R.Le (norm (Ls isPrimeB j s h0 * inv s a + -Fk s a b M))
      (norm (Fk s a b (M + d) + -(Ls isPrimeB j s h0 * inv s a)) +
        norm (Fk s a b (M + d) + -Fk s a b M)) :=
    R.le_of_eqv_of_le (norm_respects (sub3_alg _ (Fk s a b (M + d)) _)) (R.le_trans
      (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_sub_comm _ _)) (R.le_refl _)))
  have hsmall : R.Le ((s.re + -R.ofQ 1) * norm (Fk s a b (M + d) +
      -(Ls isPrimeB j s h0 * inv s a))) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc n)) :=
    R.le_trans (rmul_le2 hX hl (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_trans
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq X)) (.const (mq (Cf a.k b.k) * invSucc k)))
        (e2 := .const (ofInt ((X * Cf a.k b.k : Nat) : Int) * invSucc k)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
            Int.natCast_mul]; first | iring | (push_cast; iring))) (R.ofQ_le (Q.le_trans (ofInt_mul_invSucc_le
              (by rw [hk]; omega)) (Q.le_of_eqv (Q.eqv_symm (one_mul' _))))))
  have hr0 := R.rpow_nonneg (s.re + -R.ofQ 1) (M + d)
  have hdist : R.Eqv ((s.re + -R.ofQ 1) * (norm (Fk s a b (M + d) +
        -(Ls isPrimeB j s h0 * inv s a)) + norm (Fk s a b (M + d) + -Fk s a b M)))
      ((s.re + -R.ofQ 1) * norm (Fk s a b (M + d) + -Fk s a b M) +
        (s.re + -R.ofQ 1) * norm (Fk s a b (M + d) + -(Ls isPrimeB j s h0 * inv s a))) :=
    RE.eqv [s.re + -R.ofQ 1, norm (Fk s a b (M + d) + -(Ls isPrimeB j s h0 * inv s a)),
      norm (Fk s a b (M + d) + -Fk s a b M)]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 1))) fun v => by qring
  have hdrop : R.Le (R.rpowNeg (s.re + -R.ofQ 1) M + -R.rpowNeg (s.re + -R.ofQ 1) (M + d))
      (R.rpowNeg (s.re + -R.ofQ 1) M) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hr0)) (R.le_of_eqv (RE.eqv
      [R.rpowNeg (s.re + -R.ofQ 1) M] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qr2))
  exact R.le_trans (R.mul_le_mul_left' hx0 hsplit) (R.le_trans (R.le_of_eqv hdist)
    (R.add_le_add (R.le_trans ht (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hdrop)) hsmall))

end Cx

end TDLean.Constructive

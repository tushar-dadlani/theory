/-
  TDLean.Constructive.CxPsi1B -- **W299b: pointwise facts for the `ψ₁` identity**.

  On the line `s = c + it` (`Cx.pz`), with `X = N+1` and the factor `g(s) = X · X^s/(s(s+1)) · i` (`Cx.gfac`):
  * `lamT_g`: `Λ(d+1)(d+1)^{−s} · g(s) = Λ(d+1) X · e^{sℓ_d}/(s(s+1)) · i` (the `d`-th term of `Cx.JK`);
  * `dsum_g`: `(Σ_{d≤K} Λ(d+1)(d+1)^{−s}) · g(s) = JK_K`;
  * `gfac_bd`: `‖g(s)‖ ≤ 4X·X^c`;
  * `lam_sum_bd`: `Σ_{d≤K} Λ(d+1)(d+1)^{−c} ≤ 2(8j+8)(2j+3)` for `c = 1 + 1/(j+1)`, every `K`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsi1A

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The point `c + it` of the vertical side. -/
abbrev pz (c : Q) (T : Nat) (t : R) : Cx := vp c (-mq (T + 2)) (mq (T + 2)) t

/-- `g(s) = X · X^s · 1/(s(s+1)) · i`. -/
def gfac (N : Nat) (c : Q) (T : Nat) (t : R) : Cx :=
  ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz c T t) * pk (pz c T t) * cI

theorem prearr_alg (a n x e k i : Cx) : Eqv ((a * n) * (((x * e) * k) * i)) ((a * x) * (((n * e) * k) * i)) :=
  ⟨RE.eqv [a.re, a.im, n.re, n.im, x.re, x.im, e.re, e.im, k.re, k.im, i.re, i.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul
      (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg
      (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 10)) (.neg
      (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9))
      (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 11)))))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul
      (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add
      (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul
      (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul
      (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 10)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul
      (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg
      (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 9)))) (.var 10)) (.neg
      (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9))
      (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8))) (.var 11)))))
      (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.add (.mul
      (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg (.mul (.add
      (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul
      (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9)) (.mul (.add (.mul
      (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8))) (.var 10)))))))
    fun v => by qr2,
  RE.eqv [a.re, a.im, n.re, n.im, x.re, x.im, e.re, e.im, k.re, k.im, i.re, i.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul
      (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg
      (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 11)) (.mul
      (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul
      (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 10)))) (.mul (.add
      (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.add (.mul (.var
      4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4)
      (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add
      (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var
      4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 11)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul
      (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg
      (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 9)))) (.var 11)) (.mul
      (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9)) (.mul
      (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8))) (.var 10)))) (.mul (.add
      (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.add (.mul (.add (.mul (.var
      2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 2)
      (.var 7)) (.mul (.var 3) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add
      (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var
      2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8))) (.var 11)))))))
    fun v => by qr2⟩

theorem prdist_alg (f g h : Cx) : Eqv ((f + g) * h) (f * h + g * h) :=
  ⟨RE.eqv [f.re, f.im, g.re, g.im, h.re, h.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3))
      (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var
      2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
    fun v => by qr2,
  RE.eqv [f.re, f.im, g.re, g.im, h.re, h.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3)) (.var
      4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2)
      (.var 5)) (.mul (.var 3) (.var 4)))))
    fun v => by qr2⟩

theorem ofR_mulR (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) := by
  constructor
  · change R.Eqv (a * b + -(R.ofQ 0 * R.ofQ 0)) (a * b)
    exact RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qr2
  · change R.Eqv (a * R.ofQ 0 + R.ofQ 0 * b) (R.ofQ 0)
    exact RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))
      (e2 := .const 0) fun v => by qr2

theorem exp_lin_alg (z : Cx) (a b : R) : Eqv (-(z * ofR a) + z * ofR b) (z * ofR (b + -a)) := by
  constructor
  · change R.Eqv (-(z.re * a + -(z.im * R.ofQ 0)) + (z.re * b + -(z.im * R.ofQ 0)))
      (z.re * (b + -a) + -(z.im * R.ofQ 0))
    exact RE.eqv [z.re, z.im, a, b] (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 2)))) (.neg (.mul (.var 1) (.const 0)))) fun v => by qr2
  · change R.Eqv (-(z.re * R.ofQ 0 + z.im * a) + (z.re * R.ofQ 0 + z.im * b))
      (z.re * R.ofQ 0 + z.im * (b + -a))
    exact RE.eqv [z.re, z.im, a, b] (e1 := .add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3))))
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 3) (.neg (.var 2))))) fun v => by qr2

/-- `(d+1)^{−s} X^s = e^{sℓ_d}`. -/
theorem npow_ePow (z : Cx) (N d : Nat) : Eqv (npow z d * ePow (R.lnat N) z) (ePow (ℓd N d) z) := by
  unfold npow ePow ℓd
  exact eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (exp_lin_alg z _ _))

/-- **The `d`-th term**: `Λ(d+1)(d+1)^{−s} g(s) = Λ(d+1) X e^{sℓ_d}/(s(s+1)) i`. -/
theorem lamT_g (N : Nat) (c : Q) (T d : Nat) (t : R) :
    Eqv (lamT (pz c T t) d * gfac N c T t) (ofR (wt N d) * pI (ℓd N d) c T t) := by
  unfold lamT gfac pI
  exact eqv_trans (prearr_alg _ _ _ _ _ _) (mul_respects (ofR_mulR _ _)
    (mul_respects (mul_respects (npow_ePow _ N d) (eqv_refl _)) (eqv_refl _)))

/-- **The partial sums**: `(Σ_{d≤K} Λ(d+1)(d+1)^{−s}) g(s) = JK_K`. -/
theorem dsum_g (N : Nat) (c : Q) (T : Nat) (t : R) :
    ∀ K, Eqv (dsum (lamT (pz c T t)) K * gfac N c T t) (JK N c T K t)
  | 0 => lamT_g N c T 0 t
  | K + 1 => eqv_trans (prdist_alg _ _ _) (add_respects (dsum_g N c T t K) (lamT_g N c T (K + 1) t))

/-! ### The size of `g` on the line -/

theorem gfac_bd (N : Nat) {c : Q} (hc : Q.Lt 1 c) (T : Nat) (t : R) :
    R.Le (norm (gfac N c T t)) (R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * R.exp (R.ofQ c * R.lnat N)) *
      (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))) * R.ofQ (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide))))) := by
  have k0 : R.Le (norm (kern 0 0 (0 + 1) (pz c T t))) (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)))) :=
    kern_bd_far (Nat.le_refl 1) (Or.inl (farLo (show Q.Le (0 + mq 1) c from Q.le_trans
      (show Q.Le (0 + mq 1) 1 by unfold Q.Le mq ofInt; decide) (Q.le_of_lt hc)) (R.le_refl _)))
  have k1 : R.Le (norm (kern (-1) 0 (0 + 1) (pz c T t))) (R.ofQ (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide)))) :=
    kern_bd_far (by decide) (Or.inl (farLo (show Q.Le (-1 + mq 2) c from Q.le_trans
      (show Q.Le (-1 + mq 2) 1 by unfold Q.Le mq ofInt; decide) (Q.le_of_lt hc)) (R.le_refl _)))
  have hX : R.Le (norm (ofR (R.ofQ (mq (N + 1))))) (R.ofQ (mq (N + 1))) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
  have hE : R.Le (norm (ePow (R.lnat N) (pz c T t))) (R.ofQ (mq 2) * R.exp (R.ofQ c * R.lnat N)) :=
    ePow_bd (R.le_refl _)
  have hk : R.Le (norm (pk (pz c T t))) (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))) *
      R.ofQ (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 k0 k1 (R.ofQ_le (by decide)) (norm_nonneg _))
  unfold gfac
  refine R.le_trans (norm_mul_cI _) (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _)
    (rmul_le2 hX hE (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) hk
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    (norm_nonneg _)))

/-! ### `Σ Λ(n) n^{−c}` is bounded -/

theorem rpow0 (x : R) : R.Eqv (R.rpowNeg x 0) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) R.lnat_zero))
    (RE.eqv [x] (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0) fun v => by qr2))) R.exp_zero

/-- `Σ_{d≤K} (d+1)^{−1−δ} + (j+1)(K+1)^{−δ} ≤ 1 + (j+1)`, `δ = 1/(j+1)`. -/
theorem rpow_sum (j : Nat) : ∀ K, R.Le (rs (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) K +
    R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) K) (R.ofQ (1 + mq (j + 1)))
  | 0 => by
    refine R.le_of_eqv (R.eqv_trans (R.add_respects (rpow0 _) (R.mul_respects (R.eqv_refl _) (rpow0 _))) ?_)
    exact RE.eqv [] (e1 := .add (.const 1) (.mul (.const (mq (j + 1))) (.const 1))) (e2 := .const (1 + mq (j + 1)))
      fun v => by qr2
  | K + 1 => by
    have ih := rpow_sum j K
    have tl := R.rpow_tele' j K
    refine R.le_trans ?_ ih
    change R.Le ((rs (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) K + R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (K + 1)) +
      R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) (K + 1)) _
    refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) tl) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [rs (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) K, R.rpowNeg (R.ofQ (invSucc j)) K,
        R.rpowNeg (R.ofQ (invSucc j)) (K + 1)]
      (e1 := .add (.add (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 2)))))
        (.mul (.const (mq (j + 1))) (.var 2)))
      (e2 := .add (.var 0) (.mul (.const (mq (j + 1))) (.var 1))) fun v => by qr2

theorem rs_mono {f g : Nat → R} (h : ∀ d, R.Le (f d) (g d)) : ∀ K, R.Le (rs f K) (rs g K)
  | 0 => h 0
  | K + 1 => R.add_le_add (rs_mono h K) (h _)

theorem rs_cmul (a : R) (f : Nat → R) : ∀ K, R.Eqv (rs (fun d => a * f d) K) (a * rs f K)
  | 0 => R.eqv_refl _
  | K + 1 => R.eqv_trans (R.add_respects (rs_cmul a f K) (R.eqv_refl _))
      (RE.eqv [a, rs f K, f (K + 1)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qr2)

theorem npow_real (c : Q) (d : Nat) : Eqv (npow (ofR (R.ofQ c)) d) (ofR (R.rpowNeg (R.ofQ c) d)) := by
  have e : Eqv (-(ofR (R.ofQ c) * ofR (R.lnat d))) (ofR (-(R.ofQ c * R.lnat d))) :=
    eqv_trans (neg_respects (ofR_mulR (R.ofQ c) (R.lnat d))) ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0))
      (e2 := .const 0) fun v => by qr2⟩
  exact eqv_trans (exp_respects e) (exp_ofR (-(R.ofQ c * R.lnat d)))

theorem norm_ofR_nonneg {x : R} (h : R.Le (R.ofQ 0) x) : R.Eqv (norm (ofR x)) x :=
  R.eqv_trans (norm_ofR x) (R.abs_of_nonneg h)

/-- `‖Λ(d+1)(d+1)^{−c}‖` at the real point `c`. -/
theorem norm_lamT_real (c : Q) (d : Nat) :
    R.Eqv (norm (lamT (ofR (R.ofQ c)) d)) (R.vonM (d + 1) * R.rpowNeg (R.ofQ c) d) := by
  have e1 : Eqv (lamT (ofR (R.ofQ c)) d) (ofR (R.vonM (d + 1) * R.rpowNeg (R.ofQ c) d)) :=
    eqv_trans (mul_respects (eqv_refl (ofR (R.vonM (d + 1)))) (npow_real c d)) (ofR_mulR _ _)
  exact R.eqv_trans (norm_respects e1) (norm_ofR_nonneg (R.mul_nonneg (R.vonM_nonneg _) (R.rpow_nonneg _ _)))

/-- **`Σ_{d≤K} Λ(d+1)(d+1)^{−c} ≤ 2(8j+8)(2j+3)`** for `c = 1 + 1/(j+1)`. -/
theorem lam_sum_bd (j : Nat) (K : Nat) :
    R.Le (rs (fun d => R.vonM (d + 1) * R.rpowNeg (R.ofQ (1 + invSucc j)) d) K)
      (R.ofQ (mq (2 * (8 * j + 8)) * (1 + mq (2 * j + 1 + 1)))) := by
  have hs : ZHalf j (ofR (R.ofQ (1 + invSucc j))) := R.le_of_eqv (RE.eqv []
    (e1 := .add (.const 1) (.const (invSucc j))) (e2 := .const (1 + invSucc j)) fun _ => Q.eqv_refl _)
  have hb := lamT_bound hs
  have h1 : ∀ d, R.Le (R.vonM (d + 1) * R.rpowNeg (R.ofQ (1 + invSucc j)) d)
      (R.ofQ (mq (2 * (8 * j + 8))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d) :=
    fun d => R.le_of_eqv_of_le (R.eqv_symm (norm_lamT_real (1 + invSucc j) d)) (hb d)
  refine R.le_trans (rs_mono h1 K) (R.le_trans (R.le_of_eqv (rs_cmul (R.ofQ (mq (2 * (8 * j + 8))))
    (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) K)) ?_)
  have h2 := rpow_sum (2 * j + 1) K
  have h3 : R.Le (rs (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) K) (R.ofQ (1 + mq (2 * j + 1 + 1))) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [rs (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) K]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _)
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)))) h2
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h3) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (2 * (8 * j + 8)))) (.const (1 + mq (2 * j + 1 + 1))))
    (e2 := .const (mq (2 * (8 * j + 8)) * (1 + mq (2 * j + 1 + 1)))) fun _ => Q.eqv_refl _))

end Cx

end TDLean.Constructive

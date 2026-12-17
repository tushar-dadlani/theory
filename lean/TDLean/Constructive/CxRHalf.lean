/-
  TDLean.Constructive.CxRHalf -- `R(s) = Σ_p log p · p^{−2s}/(1 − p^{−s})` on `Re s > 1/2`.

  * `log 2 ≥ 1/2` (from the log gap) and `e^{−1/4} ≤ 4/5` (from `1 + x ≤ e^x`) give
    **`p^{−σ} ≤ 4/5` for `σ ≥ 1/2`** (`R.rpow_le_45`), so **`1 − p^{−s}` is apart from `0` on
    `Re s ≥ 1/2`** with rate `1/5` (`Cx.apartHalf`) and `‖(1 − p^{−s})^{−1}‖ ≤ 10`.
  * `p^{−s} p^{−s} = p^{−2s}` (`Cx.npow_sq`), and `Re (2s) ≥ 1 + 1/(j+1)` on
    `Re s ≥ 1/2 + 1/(j+1)` (`Cx.zhalf_double`), so the terms are bounded like those of `ζ'(2s)`:
    **`R(s)` converges on `Re s ≥ 1/2 + 1/(j+1)`** (`Cx.Rh`), with an explicit modulus.
  * Inverses are unique (`Cx.inv_unique`), so **`Rh = Rs` on `Re s > 1`** (`Cx.Rh_eq_Rs`), and
    hence also `Rh = P₂` there: path B's prime-power part continues to `Re s > 1/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPrimePowers
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## `p^{−σ} ≤ 4/5` for `σ ≥ 1/2` -/

theorem R.lnat_one_ge : R.Le (R.ofQ (invSucc 1)) (R.lnat 1) :=
  R.le_trans (R.lnat_gap 0) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.neg_respects R.lnat_zero)) (RE.eqv [R.lnat 1] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .var 0) fun v => by qringc)))

/-- `e^{−1/4} ≤ 4/5`. -/
theorem R.exp_neg_quarter : R.Le (R.exp (-R.ofQ (invSucc 3))) (R.ofQ (rad 4)) := by
  have h1 := R.one_add_le_exp (R.ofQ_le (invSucc_nonneg 3))
  have hm := R.exp_mul_exp_neg (R.ofQ (invSucc 3))
  have hy := R.exp_nonneg (-R.ofQ (invSucc 3))
  generalize R.exp (-R.ofQ (invSucc 3)) = y at hm hy ⊢
  generalize R.exp (R.ofQ (invSucc 3)) = E at h1 hm
  have h2 : R.Le ((R.ofQ 1 + R.ofQ (invSucc 3)) * y) (R.ofQ 1) :=
    R.le_of_le_of_eqv (R.mul_le_mul_nonneg h1 hy) hm
  refine R.le_of_eqv_of_le (RE.eqv [y] (e1 := .var 0)
    (e2 := .mul (.const (rad 4)) (.mul (.add (.const 1) (.const (invSucc 3))) (.var 0)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
      rad, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    (R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le rad; decide) h2) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (rad 4)) (.const 1)) (e2 := .const (rad 4)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv rad; decide)))

/-- **`(n+1)^{−σ} ≤ 4/5`** for `σ ≥ 1/2`, `n ≥ 1`. -/
theorem R.rpow_le_45 {σ : R} (hσ : R.Le (R.ofQ (invSucc 1)) σ) {n : Nat} (hn : 1 ≤ n) :
    R.Le (R.rpowNeg σ n) (R.ofQ (rad 4)) := by
  have hL0 := R.lnat_nonneg n
  have h1 : R.Le (R.ofQ (invSucc 3)) (σ * R.lnat n) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 3))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide)
      (R.mul_le_mul_ofQ (invSucc_nonneg 1) (R.le_trans R.lnat_one_ge (R.lnat_le hn))))
      (R.mul_le_mul_nonneg hσ hL0)
  exact R.le_trans (R.exp_mono (R.neg_le_neg h1)) R.exp_neg_quarter

namespace Cx

theorem npow2_alg (s L : Cx) : Eqv (-(s * L) + -(s * L)) (-((s + s) * L)) :=
  ⟨RE.eqv [s.re, s.im, L.re, L.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg
      (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))))
    (e2 := (.neg (.add (.mul (.add (.var 0) (.var 0)) (.var 2)) (.neg (.mul (.add (.var 1) (.var
      1)) (.var 3))))))
    fun v => by qring,
  RE.eqv [s.re, s.im, L.re, L.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul
      (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
    (e2 := (.neg (.add (.mul (.add (.var 0) (.var 0)) (.var 3)) (.mul (.add (.var 1) (.var 1))
      (.var 2)))))
    fun v => by qring⟩

theorem uniq_alg (u v z : Cx) :
    Eqv (u + -v) (u * (ofR (R.ofQ 1) + -(z * v)) + v * (z * u + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [u.re, u.im, v.re, v.im, z.re, z.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.const 1) (.neg (.add (.mul (.var 4) (.var 2)) (.neg
      (.mul (.var 5) (.var 3))))))) (.neg (.mul (.var 1) (.add (.const 0) (.neg (.add (.mul (.var
      4) (.var 3)) (.mul (.var 5) (.var 2)))))))) (.add (.mul (.var 2) (.add (.add (.mul (.var 4)
      (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.neg (.const 1)))) (.neg (.mul (.var 3) (.add
      (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.neg (.const 0))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [u.re, u.im, v.re, v.im, z.re, z.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.const 0) (.neg (.add (.mul (.var 4) (.var 3)) (.mul
      (.var 5) (.var 2)))))) (.mul (.var 1) (.add (.const 1) (.neg (.add (.mul (.var 4) (.var 2))
      (.neg (.mul (.var 5) (.var 3)))))))) (.add (.mul (.var 2) (.add (.add (.mul (.var 4) (.var
      1)) (.mul (.var 5) (.var 0))) (.neg (.const 0)))) (.mul (.var 3) (.add (.add (.mul (.var 4)
      (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.neg (.const 1)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- **Inverses are unique.** -/
theorem inv_unique {z u v : Cx} (hu : Eqv (z * u) (ofR (R.ofQ 1)))
    (hv : Eqv (z * v) (ofR (R.ofQ 1))) : Eqv u v :=
  eqv_of_norm_sub (R.le_of_eqv (norm_zero_eqv (eqv_trans (uniq_alg u v z) (eqv_trans
    (add_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects (eqv_refl _)
      (neg_respects hv)) (sub_self_zero _))) (mul_zero_eqv _)) (eqv_trans (mul_respects
        (eqv_refl _) (eqv_trans (add_respects hu (eqv_refl _)) (sub_self_zero _)))
          (mul_zero_eqv _))) (zero_add' _)))))

/-- **`p^{−s} p^{−s} = p^{−2s}`.** -/
theorem npow_sq (s : Cx) (n : Nat) : Eqv (npow s n * npow s n) (npow (s + s) n) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (npow2_alg _ _))

/-- **`1 − (n+1)^{−s}` is apart from `0`** for `n ≥ 1`, `Re s ≥ 1/2`: `‖1 − (n+1)^{−s}‖ ≥ 1/5`. -/
def apartHalf {s : Cx} (hσ : R.Le (R.ofQ (invSucc 1)) s.re) {n : Nat} (hn : 1 ≤ n) :
    Apart0 (ofR (R.ofQ 1) + -npow s n) where
  k := 4
  bound := by
    have h1 := R.le_trans (R.le_abs_self' (npow s n).re) (R.le_trans (npow_re_abs s n)
      (R.rpow_le_45 hσ hn))
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le (ofR (R.ofQ 1) + -npow s n)))
    change R.Le (R.ofQ (invSucc 4)) (R.ofQ 1 + -(npow s n).re)
    generalize (npow s n).re = x at h1 ⊢
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 4))
      (e2 := .add (.const 1) (.neg (.const (rad 4)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))

/-- `(1 − (n+1)^{−s})^{−1}` on `Re s ≥ 1/2`, as data. -/
def uh {s : Cx} (hσ : R.Le (R.ofQ (invSucc 1)) s.re) (n : Nat) (hn : 1 ≤ n) : Cx :=
  inv (ofR (R.ofQ 1) + -npow s n) (apartHalf hσ hn)

theorem uh_norm {s : Cx} (hσ : R.Le (R.ofQ (invSucc 1)) s.re) (n : Nat) (hn : 1 ≤ n) :
    R.Le (norm (uh hσ n hn)) (R.ofQ (mq 10)) :=
  norm_inv_le _ _

/-- `Re s ≥ 1/2 + 1/(j+1)`. -/
abbrev RHalf (j : Nat) (s : Cx) : Prop := R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc j)) s.re

theorem half_le_re {j : Nat} {s : Cx} (hs : RHalf j s) : R.Le (R.ofQ (invSucc 1)) s.re :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 1))
    (e2 := .add (.const (invSucc 1)) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; decide)
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg j)))) hs

/-- `Re (2s) ≥ 1 + 1/(j+1)` on `Re s ≥ 1/2 + 1/(j+1)`. -/
theorem zhalf_double {j : Nat} {s : Cx} (hs : RHalf j s) : ZHalf j (s + s) :=
  R.le_trans (R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc j)))
    (e2 := .add (.add (.const 1) (.const (invSucc j))) (.const 0)) fun v => by qringc)
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg j)))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const 1) (.const (invSucc j))) (.const (invSucc j)))
      (e2 := .add (.add (.const (invSucc 1)) (.const (invSucc j)))
        (.add (.const (invSucc 1)) (.const (invSucc j)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, invSucc,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))
    (R.add_le_add hs hs)

theorem rhalf_of_zhalf {j : Nat} {s : Cx} (hs : ZHalf j s) : RHalf j s :=
  R.le_trans (R.add_le_add (R.ofQ_le (by unfold Q.Le invSucc; decide)) (R.le_refl _)) hs

/-! ## The series on `Re s > 1/2` -/

/-- The term `[p = m+1 prime] log p · p^{−2s} (1 − p^{−s})^{−1}` on `Re s ≥ 1/2`. -/
def rTh (s : Cx) (hσ : R.Le (R.ofQ (invSucc 1)) s.re) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | m + 1 => cond (isPrimeB (m + 1 + 1))
      (((ofR (R.lnat (m + 1)) * npow s (m + 1)) * npow s (m + 1)) * uh hσ (m + 1) (Nat.succ_pos m))
      (ofR (R.ofQ 0))

theorem rTh_le {j : Nat} {s : Cx} (hs : RHalf j s) (n : Nat) :
    R.Le (norm (rTh s (half_le_re hs) n)) (norm (gterm (s + s) n) * R.ofQ (mq 10)) := by
  have hz := R.mul_nonneg (norm_nonneg (gterm (s + s) n)) (R.ofQ_le (ofInt_nonneg 10))
  cases n with
  | zero => exact norm_zero_le_any _ hz
  | succ m =>
    change R.Le (norm (cond (isPrimeB (m + 1 + 1)) (((ofR (R.lnat (m + 1)) * npow s (m + 1)) *
      npow s (m + 1)) * uh (half_le_re hs) (m + 1) (Nat.succ_pos m)) (ofR (R.ofQ 0)))) _
    cases isPrimeB (m + 1 + 1) with
    | false => exact norm_zero_le_any _ hz
    | true =>
      have he : Eqv ((ofR (R.lnat (m + 1)) * npow s (m + 1)) * npow s (m + 1))
          (ofR (R.lnat (m + 1)) * npow (s + s) (m + 1)) :=
        eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) (npow_sq s (m + 1)))
      exact R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _)
        (uh_norm _ _ _)) (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans (norm_respects he)
          (gterm_norm_eqv (s + s) _))) (R.ofQ_le (ofInt_nonneg 10))))

theorem rTh_bound {j : Nat} {s : Cx} (hs : RHalf j s) :
    DBound (rTh s (half_le_re hs)) (10 * (2 * (8 * j + 8))) (2 * j + 1) := fun n =>
  R.le_trans (rTh_le hs n) (R.le_trans (R.mul_le_mul_nonneg (gterm_bound (zhalf_double hs) n)
    (R.ofQ_le (ofInt_nonneg 10))) (R.le_of_eqv (RE.eqv
      [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n]
      (e1 := .mul (.mul (.const (mq (2 * (8 * j + 8)))) (.var 0)) (.const (mq 10)))
      (e2 := .mul (.const (mq (10 * (2 * (8 * j + 8))))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
          ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))

/-- **`R(s) = Σ_p log p · p^{−2s}/(1 − p^{−s})`** on `Re s ≥ 1/2 + 1/(j+1)`. -/
def Rh (j : Nat) (s : Cx) (hs : RHalf j s) : Cx :=
  (dSeq (rTh s (half_le_re hs)) (10 * (2 * (8 * j + 8))) (2 * j + 1) (rTh_bound hs)).lim

theorem rTh_eq_rT {j : Nat} {s : Cx} (hs : ZHalf j s) (n : Nat) :
    Eqv (rTh s (half_le_re (rhalf_of_zhalf hs)) n) (rT s (one_le_re hs) n) := by
  cases n with
  | zero => exact eqv_refl _
  | succ m =>
    exact cond_congr0 _ (fun _ => mul_respects (eqv_refl _) (inv_unique (mul_inv _ _)
      (mul_inv _ _)))

/-- **`Rh = Rs` on `Re s > 1`**: the continuation agrees with path A's `R`. -/
theorem Rh_eq_Rs {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (Rh j s (rhalf_of_zhalf hs)) (Rs j s hs) :=
  CauchySeq.lim_eqv _ _ (dsum_respects (rTh_eq_rT hs))

/-- **`Rh = P₂` on `Re s > 1`**: path B's prime-power part continues to `Re s > 1/2`. -/
theorem Rh_eq_P2 {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (Rh j s (rhalf_of_zhalf hs)) (P2 j s hs) :=
  eqv_trans (Rh_eq_Rs hs) (eqv_symm (P2_eq_R hs))

end Cx

end TDLean.Constructive

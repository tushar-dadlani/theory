/-
  TDLean.Constructive.CxXiFarZeta -- **`|Re ζ′/ζ(s)| ≤ 33/10000` for `Re s ≥ 8`** (unconditional tool).

  For `Re s ≥ 8` the Dirichlet series of `ζ′` is bounded term by term, with no cancellation:
  `|Re ζ′(s)|, |Im ζ′(s)| ≤ Σ_{n ≥ 2} log n · n^{−8}`, and `ζ(s)` is within `1/32` of `1`.

  * `Cx.far8_npow_im`: `|Im (n+1)^{−s}| ≤ (n+1)^{−Re s}` (the real part is `Cx.npow_re_abs`).
  * `Cx.far8_rpow`: `(n+1)^{−σ} ≤ (n+1)^{−8}` for `σ ≥ 8`, a rational.
  * `Cx.far8_sum`: `Σ_{n ≤ N} log(n+1) (n+1)^{−σ} ≤ 317/100000` (three terms, then a telescoping tail:
    `log(n+2) (n+2)^{−8} ≤ (1/3125) · 1/((n+1)(n+2))` for `n ≥ 3`; the value of the series at `σ = 8` is
    `0.0029019…`).
  * `Cx.zetaD_re_far8`, `Cx.zetaD_im_far8`: `|Re ζ′(s)|, |Im ζ′(s)| ≤ 317/100000` for `Re s ≥ 8`.
  * `Cx.inv_norm_near32`: `‖1/Z‖ ≤ 32/31` when `‖Z − 1‖ ≤ 1/32`.
  * `Cx.aZ_far8`: `ζ(s)` is apart from `0` for `Re s ≥ 8`, as data.
  * **`Cx.zeta_logd_far8`**: `|Re (ζ′/ζ)(s)| ≤ 33/10000` for `Re s ≥ 8`, at every height, for the continuation
    `Cx.zetaC` and its derivative `Cx.zetaCD` with any parameters.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDigammaLow
import TDLean.Constructive.CxLogdFE
import TDLean.Constructive.CxZetaExp
import TDLean.Core.Ring

namespace TDLean.Constructive
open Q
set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-! ## The terms of `ζ′`, part by part -/

/-- **`|Im (n+1)^{−s}| ≤ (n+1)^{−Re s}`.** -/
theorem far8_npow_im (s : Cx) (n : Nat) : R.Le (R.abs (npow s n).im) (R.rpowNeg s.re n) := by
  have ea : R.Eqv (-(s * ofR (R.lnat n))).re (-(s.re * R.lnat n)) :=
    RE.eqv [s.re, s.im, R.lnat n] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc
  change R.Le (R.abs (R.exp (-(s * ofR (R.lnat n))).re * R.sin (-(s * ofR (R.lnat n))).im)) _
  exact R.le_trans (R.abs_mul_le_self (R.exp_nonneg _) (R.abs_sin_le_one _)) (R.le_of_eqv (R.exp_respects ea))

/-- `|Re (log(n+1) (n+1)^{−s})| ≤ log(n+1) (n+1)^{−Re s}`. -/
theorem far8_gterm_re (s : Cx) (n : Nat) : R.Le (R.abs (gterm s n).re) (R.lnat n * R.rpowNeg s.re n) := by
  have e : R.Eqv (gterm s n).re (-(R.lnat n * (npow s n).re)) :=
    RE.eqv [R.lnat n, (npow s n).re, (npow s n).im]
      (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects e) (R.eqv_trans (R.abs_neg_eqv _)
    (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.lnat_nonneg n)) (R.eqv_refl _))))) ?_
  exact R.mul_le_mul_left' (R.lnat_nonneg n) (npow_re_abs s n)

/-- `|Im (log(n+1) (n+1)^{−s})| ≤ log(n+1) (n+1)^{−Re s}`. -/
theorem far8_gterm_im (s : Cx) (n : Nat) : R.Le (R.abs (gterm s n).im) (R.lnat n * R.rpowNeg s.re n) := by
  have e : R.Eqv (gterm s n).im (-(R.lnat n * (npow s n).im)) :=
    RE.eqv [R.lnat n, (npow s n).re, (npow s n).im]
      (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects e) (R.eqv_trans (R.abs_neg_eqv _)
    (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.lnat_nonneg n)) (R.eqv_refl _))))) ?_
  exact R.mul_le_mul_left' (R.lnat_nonneg n) (far8_npow_im s n)

/-! ## `(n+1)^{−σ} ≤ (n+1)^{−8}` and the terms -/

/-- `1/(n+1)^8`. -/
def far8_q (n : Nat) : Q :=
  invSucc (n * n + 2 * n) * invSucc (n * n + 2 * n) * (invSucc (n * n + 2 * n) * invSucc (n * n + 2 * n))

/-- **`(n+1)^{−σ} ≤ 1/(n+1)^8`** for `σ ≥ 8`. -/
theorem far8_rpow {σ : R} (h8 : R.Le (R.ofQ (mq 8)) σ) (n : Nat) : R.Le (R.rpowNeg σ n) (R.ofQ (far8_q n)) := by
  have h2 := rpow2_inv n
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (n * n + 2 * n))) := R.ofQ_le (invSucc_nonneg _)
  unfold far8_q
  generalize invSucc (n * n + 2 * n) = i at h2 h0 ⊢
  have h4 : R.Le (R.rpowNeg (R.ofQ (mq 2) + R.ofQ (mq 2)) n) (R.ofQ i * R.ofQ i) :=
    R.le_of_eqv_of_le (rpow_splitR _ _ n) (rmul_le2 h2 h2 h0 (rpow_nonneg' _ n))
  have h8' : R.Le (R.rpowNeg ((R.ofQ (mq 2) + R.ofQ (mq 2)) + (R.ofQ (mq 2) + R.ofQ (mq 2))) n)
      ((R.ofQ i * R.ofQ i) * (R.ofQ i * R.ofQ i)) :=
    R.le_of_eqv_of_le (rpow_splitR _ _ n) (rmul_le2 h4 h4 (R.mul_nonneg h0 h0) (rpow_nonneg' _ n))
  have hσ : R.Le ((R.ofQ (mq 2) + R.ofQ (mq 2)) + (R.ofQ (mq 2) + R.ofQ (mq 2))) σ :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.const (mq 2)) (.const (mq 2))) (.add (.const (mq 2)) (.const (mq 2))))
      (e2 := .const (mq 8)) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide) h8
  refine R.le_trans (R.rpow_anti hσ n) (R.le_trans h8' (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const i) (.const i)) (.mul (.const i) (.const i)))
    (e2 := .const (i * i * (i * i))) fun _ => Q.eqv_refl _

/-- One term: `log(n+1) (n+1)^{−σ} ≤ l/(n+1)^8` when `log(n+1) ≤ l`. -/
theorem far8_term {σ : R} (h8 : R.Le (R.ofQ (mq 8)) σ) {n : Nat} {l : Q} (hl : R.Le (R.lnat n) (R.ofQ l)) :
    R.Le (R.lnat n * R.rpowNeg σ n) (R.ofQ (l * far8_q n)) :=
  R.le_trans (rmul_le2 hl (far8_rpow h8 n) (R.le_trans (R.lnat_nonneg n) hl) (rpow_nonneg' σ n))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const l) (.const (far8_q n))) (e2 := .const (l * far8_q n)) fun _ => Q.eqv_refl _))

/-- An upper bound of `log 2`. -/
def far8L2 : Q := ⟨7, 10, by decide⟩

/-- `log 2 ≤ 7/10`. -/
theorem far8_lnat1 : R.Le (R.lnat 1) (R.ofQ far8L2) :=
  lnat_hi (K := kE far8L2) (by decide +kernel) (by decide +kernel)

/-- `a/(m+1)^4 ≤ 1/((u+1)(v+1))` from the inequality of naturals. -/
theorem far8_q_le {a m u v : Nat} (h : a * ((u + 1) * (v + 1)) ≤ (m + 1) * (m + 1) * ((m + 1) * (m + 1))) :
    Q.Le (mq a * (invSucc m * invSucc m * (invSucc m * invSucc m))) (invSucc u * invSucc v) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  have h' := Int.ofNat_le.2 h
  push_cast at h' ⊢
  simp only [Int.one_mul, Int.mul_one] at h' ⊢
  exact h'

/-- The tail terms: `log(N+2) (N+2)^{−σ} ≤ (1/3125) · 1/((N+1)(N+2))` for `N ≥ 3` and `σ ≥ 8`. -/
theorem far8_tail {σ : R} (h8 : R.Le (R.ofQ (mq 8)) σ) {N : Nat} (hN : 3 ≤ N) :
    R.Le (R.lnat (N + 1) * R.rpowNeg σ (N + 1)) (R.ofQ (invSucc 3124 * invSucc (N * N + 3 * N + 1))) := by
  refine R.le_trans (far8_term h8 (R.lnat_le_nat (N + 1))) (R.ofQ_le (far8_q_le ?_))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact Nat.le.intro (k := (k + 5) * (k ^ 7 + 35 * k ^ 6 + 525 * k ^ 5 + 4375 * k ^ 4 + 21875 * k ^ 3
    + 62500 * k ^ 2 + 84375 * k + 28125)) (by iring)

/-! ## The series `Σ log(n+1) (n+1)^{−σ}`, `σ ≥ 8` -/

/-- The first three terms, minus three quarters of the tail constant. -/
def far8G : Q := ⟨285, 100000, by decide⟩
/-- The bound of the series: `0.00317` (the value at `σ = 8` is `0.0029019…`). -/
def far8B : Q := ⟨317, 100000, by decide⟩

/-- The partial sums, with the telescoping tail. -/
theorem far8_sum {σ : R} (h8 : R.Le (R.ofQ (mq 8)) σ) :
    ∀ k, R.Le (R.sumR (fun n => R.lnat n * R.rpowNeg σ n) (k + 3))
      (R.ofQ far8G + R.ofQ (invSucc 3124) * R.ofQ (1 - invSucc (k + 3)))
  | 0 => by
    have t0 : R.Le (R.lnat 0 * R.rpowNeg σ 0) (R.ofQ 0) :=
      R.le_of_eqv (R.eqv_trans (R.mul_respects R.lnat_zero (R.eqv_refl _))
        (RE.eqv [R.rpowNeg σ 0] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qringc))
    have t1 := far8_term h8 far8_lnat1
    have t2 := far8_term h8 (R.lnat_le_nat 2)
    have t3 := far8_term h8 (R.lnat_le_nat 3)
    show R.Le (((R.lnat 0 * R.rpowNeg σ 0 + R.lnat 1 * R.rpowNeg σ 1) + R.lnat 2 * R.rpowNeg σ 2)
      + R.lnat 3 * R.rpowNeg σ 3) _
    refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add t0 t1) t2) t3) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.add (.const 0) (.const (far8L2 * far8_q 1)))
        (.const (mq 2 * far8_q 2))) (.const (mq 3 * far8_q 3)))
      (e2 := .const (0 + far8L2 * far8_q 1 + mq 2 * far8_q 2 + mq 3 * far8_q 3)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.ofQ_le (q := far8G + invSucc 3124 * (1 - invSucc (0 + 3))) (by decide)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .const (far8G + invSucc 3124 * (1 - invSucc (0 + 3))))
      (e2 := .add (.const far8G) (.mul (.const (invSucc 3124)) (.const (1 - invSucc (0 + 3))))) fun _ => Q.eqv_refl _
  | k + 1 => by
    have ih := far8_sum h8 k
    have t := far8_tail h8 (N := k + 3) (Nat.le_add_left 3 k)
    show R.Le (R.sumR (fun n => R.lnat n * R.rpowNeg σ n) (k + 3) + R.lnat (k + 3 + 1) * R.rpowNeg σ (k + 3 + 1)) _
    refine R.le_trans (R.add_le_add ih t) (R.le_of_eqv ?_)
    refine R.eqv_trans (RE.eqv [] (e1 := .add (.add (.const far8G) (.mul (.const (invSucc 3124))
        (.const (1 - invSucc (k + 3))))) (.const (invSucc 3124 * invSucc ((k + 3) * (k + 3) + 3 * (k + 3) + 1))))
      (e2 := .add (.const far8G) (.mul (.const (invSucc 3124))
        (.const ((1 - invSucc (k + 3)) + invSucc ((k + 3) * (k + 3) + 3 * (k + 3) + 1))))) fun v => by qring) ?_
    exact R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (tele_step (k + 3))))

/-- **`Σ_{n ≤ N+3} log(n+1) (n+1)^{−σ} ≤ 317/100000`** for `σ ≥ 8`. -/
theorem far8_sum_le {σ : R} (h8 : R.Le (R.ofQ (mq 8)) σ) (N : Nat) :
    R.Le (R.sumR (fun n => R.lnat n * R.rpowNeg σ n) (N + 3)) (R.ofQ far8B) := by
  have h1 : Q.Le (1 - invSucc (N + 3)) 1 := by
    show Q.Le (Q.add 1 (Q.neg (invSucc _))) 1
    unfold Q.Le Q.add Q.neg invSucc
    simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_trans (far8_sum h8 N) (R.le_trans (R.add_le_add (R.le_refl _)
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le h1))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const far8G) (.mul (.const (invSucc 3124)) (.const 1))) (e2 := .const far8B)
    fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide

/-! ## `ζ′(s)` for `Re s ≥ 8` -/

/-- `|Re Σ_{n ≤ N} (ζ′ terms)| ≤ Σ_{n ≤ N} log(n+1) (n+1)^{−Re s}`. -/
theorem far8_dsum_re (s : Cx) (N : Nat) :
    R.Le (R.abs (dsum (gterm s) N).re) (R.sumR (fun n => R.lnat n * R.rpowNeg s.re n) N) := by
  have h1 : R.Le (R.abs (R.sumR (fun i => (gterm s i).re) N)) (R.sumR (fun i => R.abs (gterm s i).re) N) :=
    R.abs_sumR_le (fun i => (gterm s i).re) N
  have h2 : R.Le (R.sumR (fun i => R.abs (gterm s i).re) N) (R.sumR (fun n => R.lnat n * R.rpowNeg s.re n) N) :=
    R.sumR_le fun i _ => far8_gterm_re s i
  exact R.le_of_eqv_of_le (R.abs_respects (dsum_re (gterm s) N)) (R.le_trans h1 h2)

/-- The same for the imaginary part. -/
theorem far8_dsum_im (s : Cx) (N : Nat) :
    R.Le (R.abs (dsum (gterm s) N).im) (R.sumR (fun n => R.lnat n * R.rpowNeg s.re n) N) := by
  have h1 : R.Le (R.abs (R.sumR (fun i => (gterm s i).im) N)) (R.sumR (fun i => R.abs (gterm s i).im) N) :=
    R.abs_sumR_le (fun i => (gterm s i).im) N
  have h2 : R.Le (R.sumR (fun i => R.abs (gterm s i).im) N) (R.sumR (fun n => R.lnat n * R.rpowNeg s.re n) N) :=
    R.sumR_le fun i _ => far8_gterm_im s i
  exact R.le_of_eqv_of_le (R.abs_respects (dsum_im (gterm s) N)) (R.le_trans h1 h2)

/-- `|x| ≤ |y| + |y − x|`. -/
theorem far8_abs_near (x y : R) : R.Le (R.abs x) (R.abs y + R.abs (y + -x)) := by
  have e : R.Eqv x (y + -(y + -x)) :=
    RE.eqv [x, y] (e1 := .var 0) (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0))))) fun v => by qring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv _))))

/-- `1/(4i+4) + 1/(4i+4) ≤ 1/(i+1)`. -/
theorem far8_inv4 (i : Nat) : Q.Le (invSucc (4 * i + 3) + invSucc (4 * i + 3)) (invSucc i) :=
  Q.le_trans (Q.le_of_eqv (Q.eqv_symm (inv2_eqv i))) (invSucc_anti (by omega))

/-- **`|Re ζ′(s)| ≤ 317/100000` for `Re s ≥ 8`.** -/
theorem zetaD_re_far8 {s : Cx} (hs : ZHalf 0 s) (h8 : R.Le (R.ofQ (mq 8)) s.re) :
    R.Le (R.abs (zetaD 0 s hs).re) (R.ofQ far8B) := by
  refine le_of_le_add_allR fun i => ?_
  have hN := zetaD_spec hs (4 * i + 3) (dμ (2 * (8 * 0 + 8)) (2 * 0 + 1) (4 * i + 3) + 3) (Nat.le_add_right _ 3)
  exact R.le_trans (far8_abs_near _ _) (R.add_le_add
    (R.le_trans (far8_dsum_re s _) (far8_sum_le h8 _)) (R.le_trans (re_sub_near hN) (R.ofQ_le (far8_inv4 i))))

/-- **`|Im ζ′(s)| ≤ 317/100000` for `Re s ≥ 8`.** -/
theorem zetaD_im_far8 {s : Cx} (hs : ZHalf 0 s) (h8 : R.Le (R.ofQ (mq 8)) s.re) :
    R.Le (R.abs (zetaD 0 s hs).im) (R.ofQ far8B) := by
  refine le_of_le_add_allR fun i => ?_
  have hN := zetaD_spec hs (4 * i + 3) (dμ (2 * (8 * 0 + 8)) (2 * 0 + 1) (4 * i + 3) + 3) (Nat.le_add_right _ 3)
  exact R.le_trans (far8_abs_near _ _) (R.add_le_add
    (R.le_trans (far8_dsum_im s _) (far8_sum_le h8 _)) (R.le_trans (im_sub_near hN) (R.ofQ_le (far8_inv4 i))))

/-! ## `ζ(s)` for `Re s ≥ 8` -/

/-- `Re s ≥ 8` is in the half-plane of the Dirichlet series. -/
theorem far8_zhalf {s : Cx} (h8 : R.Le (R.ofQ (mq 8)) s.re) : ZHalf 0 s :=
  R.le_trans (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide))) h8

/-- `2^{3−σ} ≤ 1/32` for `σ ≥ 8`. -/
theorem far8_zNc {σ : R} (h8 : R.Le (R.ofQ (mq 8)) σ) : R.Le (zNc σ) (R.ofQ (invSucc 31)) := by
  have h2 : R.Le (R.rpowNeg (R.ofQ (mq 2)) 1) (R.ofQ (invSucc 3)) := rpow2_inv 1
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3)) := R.ofQ_le (invSucc_nonneg _)
  have h4 : R.Le (R.rpowNeg (R.ofQ (mq 2) + R.ofQ (mq 2)) 1) (R.ofQ (invSucc 3) * R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le (rpow_splitR _ _ 1) (rmul_le2 h2 h2 h0 (rpow_nonneg' _ 1))
  have h6 : R.Le (R.rpowNeg ((R.ofQ (mq 2) + R.ofQ (mq 2)) + R.ofQ (mq 2)) 1)
      ((R.ofQ (invSucc 3) * R.ofQ (invSucc 3)) * R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le (rpow_splitR _ _ 1) (rmul_le2 h4 h2 (R.mul_nonneg h0 h0) (rpow_nonneg' _ 1))
  have hσ : R.Le ((R.ofQ (mq 2) + R.ofQ (mq 2)) + R.ofQ (mq 2)) (σ + -R.ofQ (mq 2)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.const (mq 2)) (.const (mq 2))) (.const (mq 2)))
      (e2 := .add (.const (mq 8)) (.neg (.const (mq 2)))) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)
      (R.add_le_add h8 (R.le_refl _))
  show R.Le (R.ofQ (mq 2) * R.rpowNeg (σ + -R.ofQ (mq 2)) 1) _
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans (R.rpow_anti hσ 1) h6))
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (invSucc 3)) (.const (invSucc 3)))
    (.const (invSucc 3)))) (e2 := .const (invSucc 31)) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide

/-- `x ≤ 1 + x/32 ⇒ x ≤ 32/31`. -/
theorem far8_self_bd {x : R} (h : R.Le x (R.ofQ 1 + R.ofQ (invSucc 31) * x)) :
    R.Le x (R.ofQ (mq 32 * invSucc 30)) := by
  have hc : Q.Eqv ((mq 32 * invSucc 30) * (1 + -(invSucc 31))) 1 := by unfold Q.Eqv; decide
  have hd : Q.Le 0 (mq 32 * invSucc 30) := by decide
  generalize mq 32 * invSucc 30 = d at hc hd ⊢
  generalize invSucc 31 = c at h hc
  have h1 : R.Le (x + -(R.ofQ c * x)) (R.ofQ 1) :=
    R.le_trans (R.add_le_add h (R.le_refl (-(R.ofQ c * x)))) (R.le_of_eqv
      (RE.eqv [x] (e1 := .add (.add (.const 1) (.mul (.const c) (.var 0))) (.neg (.mul (.const c) (.var 0))))
        (e2 := .const 1) fun v => by qringc))
  have e1 : R.Eqv x (R.ofQ d * (x + -(R.ofQ c * x))) :=
    R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv (Q.eqv_symm hc)) (R.eqv_refl _))
        (RE.eqv [x] (e1 := .mul (.const (d * (1 + -c))) (.var 0))
          (e2 := .mul (.const d) (.add (.var 0) (.neg (.mul (.const c) (.var 0))))) fun v => by qringc))
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hd) h1) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const d) (.const 1)) (e2 := .const d) fun v => by qringc

/-- **`‖U‖ ≤ 32/31`** when `Z·U = 1` and `‖Z − 1‖ ≤ 1/32`. -/
theorem inv_norm_near32 {Z U : Cx} (hZU : Eqv (Z * U) (ofR (R.ofQ 1)))
    (hZ : R.Le (norm (Z + -ofR (R.ofQ 1))) (R.ofQ (invSucc 31))) :
    R.Le (norm U) (R.ofQ (mq 32 * invSucc 30)) := by
  have ere : R.Eqv U.re ((Z * U + -((Z + -ofR (R.ofQ 1)) * U)).re) :=
    RE.eqv [Z.re, Z.im, U.re, U.im] (e1 := .var 2)
      (e2 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2))
          (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 3)))))) fun v => by qringc
  have eim : R.Eqv U.im ((Z * U + -((Z + -ofR (R.ofQ 1)) * U)).im) :=
    RE.eqv [Z.re, Z.im, U.re, U.im] (e1 := .var 3)
      (e2 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 3))
          (.mul (.add (.var 1) (.neg (.const 0))) (.var 2))))) fun v => by qringc
  have e : Eqv U (Z * U + -((Z + -ofR (R.ofQ 1)) * U)) := ⟨ere, eim⟩
  have e' : Eqv U (ofR (R.ofQ 1) + -((Z + -ofR (R.ofQ 1)) * U)) :=
    eqv_trans e (add_respects hZU (eqv_refl _))
  have h1 : R.Le (norm ((Z + -ofR (R.ofQ 1)) * U)) (R.ofQ (invSucc 31) * norm U) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hZ (norm_nonneg U))
  refine far8_self_bd ?_
  exact R.le_of_eqv_of_le (norm_respects e') (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_of_eqv norm_ofR_one) (R.le_of_eqv_of_le (norm_neg _) h1)))

/-- `ζ(s)` is apart from `0` for `Re s ≥ 8`, as data. -/
def aZ_far8 {j S k : Nat} {s : Cx} (hC : CDom j S k s) (h8 : R.Le (R.ofQ (mq 8)) s.re) :
    Apart0 (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩) :=
  (apartOneAdd (zetaC_near hC (far8_zhalf h8) (R.le_trans (R.ofQ_le (by decide)) h8))).congr
    ⟨RE.eqv [(zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩).re] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1))))
        (e2 := .var 0) fun v => by qringc,
      RE.eqv [(zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩).im] (e1 := .add (.const 0) (.add (.var 0) (.neg (.const 0))))
        (e2 := .var 0) fun v => by qringc⟩

/-! ## The logarithmic derivative -/

/-- `|Re (D·U)| ≤ b·‖U‖` when `|Re D|, |Im D| ≤ b`. -/
theorem far8_mul_re {D U : Cx} {b : Q} (h1 : R.Le (R.abs D.re) (R.ofQ b)) (h2 : R.Le (R.abs D.im) (R.ofQ b)) :
    R.Le (R.abs (D * U).re) (R.ofQ b * norm U) := by
  show R.Le (R.abs (D.re * U.re + -(D.im * U.im))) (R.ofQ b * (R.abs U.re + R.abs U.im))
  have a1 : R.Le (R.abs (D.re * U.re)) (R.ofQ b * R.abs U.re) :=
    R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.mul_le_mul_nonneg h1 (R.abs_nonneg _))
  have a2 : R.Le (R.abs (-(D.im * U.im))) (R.ofQ b * R.abs U.im) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _))
      (R.mul_le_mul_nonneg h2 (R.abs_nonneg _))
  exact R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add a1 a2) (R.le_of_eqv
    (RE.eqv [R.abs U.re, R.abs U.im] (e1 := .add (.mul (.const b) (.var 0)) (.mul (.const b) (.var 1)))
      (e2 := .mul (.const b) (.add (.var 0) (.var 1))) fun v => by qring)))

/-- The bound of `|Re ζ′/ζ(s)|` for `Re s ≥ 8`: `0.0033` (the value at `s = 8` is `0.0028903…`). -/
def far8Z : Q := ⟨33, 10000, by decide⟩

/-- **`|Re (ζ′/ζ)(s)| ≤ 33/10000` for `Re s ≥ 8`**, at every height. -/
theorem zeta_logd_far8 {j S k : Nat} {s : Cx} (hC : CDom j S k s) (h8 : R.Le (R.ofQ (mq 8)) s.re)
    (aZ : Apart0 (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩)) :
    R.Le (R.abs (zetaCD j S k s hC * inv _ aZ).re) (R.ofQ far8Z) := by
  have hs : ZHalf 0 s := far8_zhalf h8
  have eD : Eqv (zetaD 0 s hs) (zetaCD j S k s hC) := zetaD_eq_zetaCD hs hC
  have dre : R.Le (R.abs (zetaCD j S k s hC).re) (R.ofQ far8B) :=
    R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm eD.1)) (zetaD_re_far8 hs h8)
  have dim : R.Le (R.abs (zetaCD j S k s hC).im) (R.ofQ far8B) :=
    R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm eD.2)) (zetaD_im_far8 hs h8)
  have hU : R.Le (norm (inv _ aZ)) (R.ofQ (mq 32 * invSucc 30)) :=
    inv_norm_near32 (mul_inv _ aZ)
      (R.le_trans (zetaC_near_exp hC hs (R.le_trans (R.ofQ_le (by decide)) h8)) (far8_zNc h8))
  refine R.le_trans (far8_mul_re dre dim) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hU) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const far8B) (.const (mq 32 * invSucc 30)))
    (e2 := .const (far8B * (mq 32 * invSucc 30))) fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide))

end Cx
end TDLean.Constructive

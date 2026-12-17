/-
  TDLean.Constructive.CxSeries -- limits in `ℂ`, and power series.

  * **`Cx.CauchySeq`**: complex numbers `zᵢ` with a modulus `μ` (`‖zᵢ − zⱼ‖ ≤ 1/(k+1)` from
    `μ k` on); **`Cx.CauchySeq.lim`** takes the limit part by part, within `2/(k+1)` from `μ k` on.
  * **`Cx.psum a z = Σ aₙ zⁿ`** for coefficients with `‖aₙ‖ ≤ B/n!` (series of `exp` type, convergent
    on all of `ℂ`): the partial sums satisfy `‖S_L − S_K‖ ≤ B Mᴷ/K!` for `‖z‖ ≤ M`, `2M ≤ K ≤ L`
    (the tail bound of `exp`), which gives the modulus; `M` is taken from the bounds of `z`.
  * `psum` respects equality, and the partial sums approximate it.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ExpInjWide
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Limits in `ℂ` -/

/-- **A Cauchy sequence in `ℂ`**, with its modulus as data. -/
structure CauchySeq where
  zs : Nat → Cx
  μ : Nat → Nat
  cauchy : ∀ k i j, μ k ≤ i → μ k ≤ j → R.Le (norm (zs i + -zs j)) (R.ofQ (invSucc k))

namespace CauchySeq

def reSeq (s : CauchySeq) : TDLean.Constructive.CauchySeq where
  xs i := (s.zs i).re
  μ := s.μ
  cauchy k i j hi hj :=
    R.near_of_le (R.le_trans (abs_re_le (s.zs i + -s.zs j)) (s.cauchy k i j hi hj))

def imSeq (s : CauchySeq) : TDLean.Constructive.CauchySeq where
  xs i := (s.zs i).im
  μ := s.μ
  cauchy k i j hi hj :=
    R.near_of_le (R.le_trans (abs_im_le (s.zs i + -s.zs j)) (s.cauchy k i j hi hj))

/-- **The limit**, part by part. -/
def lim (s : CauchySeq) : Cx := ⟨s.reSeq.lim, s.imSeq.lim⟩

/-- **The limit is the limit**: from `μ k` on, `‖zᵢ − lim‖ ≤ 2/(k+1)`. -/
theorem lim_spec (s : CauchySeq) (k i : Nat) (hi : s.μ k ≤ i) :
    R.Le (norm (s.zs i + -s.lim)) (R.ofQ (invSucc k + invSucc k)) :=
  R.le_trans (R.add_le_add (R.le_of_near (s.reSeq.lim_spec k i hi))
    (R.le_of_near (s.imSeq.lim_spec k i hi))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc k)) (.const (invSucc k)))
      (e2 := .const (invSucc k + invSucc k)) fun _ => Q.eqv_refl _))

end CauchySeq

/-- `‖z‖ ≤ 0` gives `z = 0`. -/
theorem eqv_zero_of_norm {z : Cx} (h : R.Le (norm z) (R.ofQ 0)) : Eqv z (ofR (R.ofQ 0)) :=
  ⟨R.eqv_zero_of_abs_le (R.le_trans (abs_re_le z) h),
    R.eqv_zero_of_abs_le (R.le_trans (abs_im_le z) h)⟩

/-- `‖z − w‖ ≤ 0` gives `z = w`. -/
theorem eqv_of_norm_sub {z w : Cx} (h : R.Le (norm (z + -w)) (R.ofQ 0)) : Eqv z w := by
  have e := eqv_zero_of_norm h
  exact ⟨R.eqv_trans (RE.eqv [z.re, w.re] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
      (R.eqv_trans (R.add_respects e.1 (R.eqv_refl _)) (RE.eqv [w.re]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact Q.zero_add_eqv _)),
    R.eqv_trans (RE.eqv [z.im, w.im] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
      (R.eqv_trans (R.add_respects e.2 (R.eqv_refl _)) (RE.eqv [w.im]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact Q.zero_add_eqv _))⟩

theorem sub_split_eqv (a b c : Cx) : Eqv (a + -c) ((a + -b) + (b + -c)) :=
  ⟨RE.eqv [a.re, b.re, c.re] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring,
    RE.eqv [a.im, b.im, c.im] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring⟩

theorem norm_sub_comm (a b : Cx) : R.Eqv (norm (a + -b)) (norm (b + -a)) :=
  R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects
    ⟨RE.eqv [a.re, b.re] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring,
    RE.eqv [a.im, b.im] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring⟩)

/-- **Limits of equal sequences are equal.** -/
theorem CauchySeq.lim_eqv (s t : CauchySeq) (h : ∀ i, Eqv (s.zs i) (t.zs i)) :
    Eqv s.lim t.lim := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4) fun k => ?_)
  have a := s.lim_spec k (s.μ k + t.μ k) (Nat.le_add_right _ _)
  have b := t.lim_spec k (s.μ k + t.μ k) (Nat.le_add_left _ _)
  refine R.le_of_eqv_of_le (norm_respects (sub_split_eqv _ (s.zs (s.μ k + t.μ k)) _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le
      (norm_sub_comm _ _) a) (R.le_of_eqv_of_le (norm_respects (add_respects
        (h _) (eqv_refl _))) b)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((4 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-! ## Power series -/

/-- `zⁿ`. -/
def pow (z : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | n + 1 => pow z n * z

/-- The partial sums `Σ_{n ≤ N} aₙ zⁿ`. -/
def psumN (a : Nat → Cx) (z : Cx) : Nat → Cx
  | 0 => a 0 * pow z 0
  | N + 1 => psumN a z N + a (N + 1) * pow z (N + 1)

theorem pow_respects {z z' : Cx} (h : Eqv z z') : ∀ n, Eqv (pow z n) (pow z' n)
  | 0 => eqv_refl _
  | n + 1 => mul_respects (pow_respects h n) h

theorem psumN_respects (a : Nat → Cx) {z z' : Cx} (h : Eqv z z') :
    ∀ N, Eqv (psumN a z N) (psumN a z' N)
  | 0 => mul_respects (eqv_refl _) (pow_respects h 0)
  | N + 1 => add_respects (psumN_respects a h N) (mul_respects (eqv_refl _) (pow_respects h _))

/-- **`‖zⁿ‖ ≤ Mⁿ`** for `‖z‖ ≤ M`. -/
theorem pow_bound {z : Cx} {M : Nat} (hz : R.Le (norm z) (R.ofQ (mq M))) :
    ∀ n, R.Le (norm (pow z n)) (R.ofQ (mq (M ^ n)))
  | 0 => R.le_of_eqv_of_le norm_ofR_one (R.ofQ_le (by rw [Nat.pow_zero]; unfold Q.Le; decide))
  | n + 1 => R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (pow_bound hz n)
      (norm_nonneg z)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hz) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (M ^ n))) (.const (mq M))) (e2 := .const (mq (M ^ (n + 1))))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Nat.pow_succ,
            Int.natCast_mul]; iring))))

/-- Coefficients of `exp` type: `‖aₙ‖ ≤ B/n!`. -/
def ExpCoeffs (a : Nat → Cx) (B : Nat) : Prop :=
  ∀ n, R.Le (norm (a n)) (R.ofQ (mq B * tm (mq 1) n))

/-- **The terms**: `‖aₙ zⁿ‖ ≤ B Mⁿ/n!`. -/
theorem term_bound {a : Nat → Cx} {B M : Nat} (hA : ExpCoeffs a B) {z : Cx}
    (hz : R.Le (norm z) (R.ofQ (mq M))) (n : Nat) :
    R.Le (norm (a n * pow z n)) (R.ofQ (mq B * tm (mq M) n)) := by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (hA n) (norm_nonneg _))
    (R.le_trans (R.le_of_eqv_of_le (R.mul_comm _ _) (R.mul_le_mul_nonneg (pow_bound hz n)
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 n))))) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (M ^ n))) (.const (mq B * tm (mq 1) n)))
        (e2 := .const (mq B * tm (mq M) n)) fun v => by
          simp only [RE.ev]
          have k := tm_scale M 1 n
          rw [Nat.mul_one] at k
          refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl _) k)
          generalize tm (mq 1) n = T
          unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring))))

theorem psum_step_eqv (S T t : Cx) : Eqv ((S + t) + -T) ((S + -T) + t) :=
  ⟨RE.eqv [S.re, T.re, t.re] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by qring,
    RE.eqv [S.im, T.im, t.im] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by qring⟩

/-- **The tail**: `‖S_{K+d} − S_K‖ ≤ B (T_{K+d}(M) − T_K(M))`. -/
theorem psum_tail {a : Nat → Cx} {B M : Nat} (hA : ExpCoeffs a B) {z : Cx}
    (hz : R.Le (norm z) (R.ofQ (mq M))) (K : Nat) : ∀ d,
    R.Le (norm (psumN a z (K + d) + -psumN a z K))
      (R.ofQ (mq B * (tay (mq M) (K + d) + -tay (mq M) K)))
  | 0 => by
    rw [Nat.add_zero]
    exact R.le_of_eqv_of_le (norm_zero_eqv ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩)
      (R.ofQ_le (Q.le_of_eqv (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)))
  | d + 1 => by
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (psum_tail hA hz K d) (term_bound hA hz _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (mq B * (tay (mq M) (K + d) + -tay (mq M) K)))
        (.const (mq B * tm (mq M) (K + d + 1))))
      (e2 := .const (mq B * (tay (mq M) (K + (d + 1)) + -tay (mq M) K))) fun v => by
        simp only [RE.ev]
        change Q.Eqv _ (mq B * ((tay (mq M) (K + d) + tm (mq M) (K + d + 1)) + -tay (mq M) K))
        generalize tay (mq M) (K + d) = A; generalize tm (mq M) (K + d + 1) = T
        generalize tay (mq M) K = C
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          Int.natCast_mul]; iring

/-- `‖S_L − S_K‖ ≤ B Mᴷ/K!` for `2M ≤ K ≤ L`. -/
theorem psum_close {a : Nat → Cx} {B M : Nat} (hA : ExpCoeffs a B) {z : Cx}
    (hz : R.Le (norm z) (R.ofQ (mq M))) {K L : Nat} (hK : 2 * M ≤ K) (hKL : K ≤ L) :
    R.Le (norm (psumN a z L + -psumN a z K)) (R.ofQ (mq B * tm (mq M) K)) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = K + d := ⟨L - K, by omega⟩
  refine R.le_trans (psum_tail hA hz K d) (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _)
    (Q.le_trans (le_abs_self _) (tay_close (show Q.Le (Q.abs (mq M)) (mq M) from
      Q.le_of_eqv (Q.abs_of_nonneg (ofInt_nonneg _))) hK (Nat.le_add_right K d)))))

/-- The modulus of the partial sums: `μ k = deg M (B (k+1))`. -/
def psumμ (B M k : Nat) : Nat := deg M (B * (k + 1))

theorem psum_err {B M k K : Nat} (hK : psumμ B M k ≤ K) :
    Q.Le (mq B * tm (mq M) K) (invSucc k) := by
  obtain ⟨d, rfl⟩ : ∃ d, K = psumμ B M k + d := ⟨K - psumμ B M k, by omega⟩
  refine Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (Q.le_trans (tm_anti (le_deg _ _) d)
    (tm_deg_le _ _))) (ofInt_mul_invSucc_le (by omega))

/-- The partial sums as a Cauchy sequence, for `‖z‖ ≤ M`. -/
def psumSeq (a : Nat → Cx) (B M : Nat) (hA : ExpCoeffs a B) (z : Cx)
    (hz : R.Le (norm z) (R.ofQ (mq M))) : CauchySeq where
  zs := psumN a z
  μ := psumμ B M
  cauchy k i j hi hj := by
    cases Nat.decLe j i with
    | isTrue h =>
      exact R.le_trans (psum_close hA hz (Nat.le_trans (le_deg _ _) hj) h) (R.ofQ_le (psum_err hj))
    | isFalse h =>
      exact R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans (psum_close hA hz
        (Nat.le_trans (le_deg _ _) hi) (Nat.le_of_lt (Nat.lt_of_not_le h))) (R.ofQ_le (psum_err hi)))

/-- The bound used for `z`: `bound (re z) + bound (im z)`. -/
def cxM (z : Cx) : Nat := R.bound z.re + R.bound z.im

theorem norm_le_cxM (z : Cx) : R.Le (norm z) (R.ofQ (mq (cxM z))) :=
  R.le_trans (R.add_le_add (R.abs_le_bound z.re) (R.abs_le_bound z.im)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq (R.bound z.re))) (.const (mq (R.bound z.im))))
    (e2 := .const (mq (cxM z))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv cxM; simp only [add_num, add_den, mq, ofInt,
        Int.natCast_mul]; first | iring | (push_cast; iring)))

/-- **`Σ aₙ zⁿ`**, for coefficients of `exp` type, on all of `ℂ`. -/
def psum (a : Nat → Cx) (B : Nat) (hA : ExpCoeffs a B) (z : Cx) : Cx :=
  (psumSeq a B (cxM z) hA z (norm_le_cxM z)).lim

/-- **The partial sums approximate the sum**: `‖S_N − Σ‖ ≤ 2/(k+1)` from `μ k` on. -/
theorem psum_spec {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) (z : Cx) (k N : Nat)
    (hN : psumμ B (cxM z) k ≤ N) :
    R.Le (norm (psumN a z N + -psum a B hA z)) (R.ofQ (invSucc k + invSucc k)) :=
  (psumSeq a B (cxM z) hA z (norm_le_cxM z)).lim_spec k N hN

/-- **`Σ aₙ zⁿ` respects equality.** -/
theorem psum_respects {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) {z z' : Cx}
    (h : Eqv z z') : Eqv (psum a B hA z) (psum a B hA z') :=
  CauchySeq.lim_eqv _ _ (psumN_respects a h)

end Cx

end TDLean.Constructive

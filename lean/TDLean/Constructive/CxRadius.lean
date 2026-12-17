/-
  TDLean.Constructive.CxRadius -- power series with a finite radius on `ℂ`.

  * `rad m = m/(m+1)` and `qpw q n = qⁿ` in `Q`; **the decay** `(m+1+n) (m/(m+1))ⁿ ≤ m+1`
    (`qpw_decay`, by induction: `(m+n+2) m ≤ (m+n+1)(m+1)`), so `(m/(m+1))ᴺ ≤ 1/(j+1)` from
    `N = (m+1)(j+1)` on, an explicit modulus.
  * For `‖aₙ‖ ≤ B` and `‖z‖ ≤ m/(m+1)`: the tail telescopes exactly,
    `‖S_{N+d} − S_N‖ ≤ B (m+1) (rᴺ⁺¹ − rᴺ⁺ᵈ⁺¹)`, so the partial sums are Cauchy with modulus
    `μ k = (m+1)(B(m+1)(k+1) + 1)`, and **`Cx.psumR`** is their limit.
  * **The geometric series**: `(1 − z) · Σ zⁿ = 1` on `‖z‖ ≤ m/(m+1)` (`Cx.geom`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxExpSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## The radius in `Q` -/

/-- `m/(m+1)`. -/
def rad (m : Nat) : Q := ⟨(m : Int), m + 1, Nat.succ_pos m⟩

/-- `qⁿ`. -/
def qpw (q : Q) : Nat → Q
  | 0 => 1
  | n + 1 => qpw q n * q

theorem rad_nonneg (m : Nat) : Q.Le 0 (rad m) := by
  unfold Q.Le; simp only [rad, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  omega

theorem rad_le_one (m : Nat) : Q.Le (rad m) 1 := by
  unfold Q.Le; simp only [rad, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  omega

theorem rad_le_mq1 (m : Nat) : Q.Le (rad m) (mq 1) := by
  unfold Q.Le; simp only [rad, mq, ofInt]; omega

theorem qmul_one (x : Q) : Q.Eqv (x * 1) x := by
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem qpw_nonneg (m : Nat) : ∀ n, Q.Le 0 (qpw (rad m) n)
  | 0 => one_nonneg
  | n + 1 => mul_nonneg (qpw_nonneg m n) (rad_nonneg m)

theorem qpw_anti (m n : Nat) : ∀ d, Q.Le (qpw (rad m) (n + d)) (qpw (rad m) n)
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (qpw_nonneg m (n + d))
      (rad_le_one m)) (qmul_one _)) (qpw_anti m n d)

theorem rad_step (m n : Nat) :
    Q.Le (ofInt ((m + 1 + (n + 1) : Nat) : Int) * rad m) (ofInt ((m + 1 + n : Nat) : Int)) := by
  have h : (m + 1 + (n + 1)) * m ≤ (m + 1 + n) * (m + 1) := by
    rw [show (m + 1 + n) * (m + 1) = (m + 1 + (n + 1)) * m + (n + 1) by iring]
    exact Nat.le_add_right _ _
  have h' := Int.ofNat_le.2 h
  unfold Q.Le; simp only [mul_num, mul_den, ofInt, rad]
  push_cast at h' ⊢
  iring_nf at h' ⊢
  exact h'

/-- **The decay**: `(m+1+n) (m/(m+1))ⁿ ≤ m+1`. -/
theorem qpw_decay (m : Nat) :
    ∀ n, Q.Le (ofInt ((m + 1 + n : Nat) : Int) * qpw (rad m) n) (ofInt ((m + 1 : Nat) : Int))
  | 0 => by
    unfold Q.Le; simp only [qpw, mul_num, mul_den, ofInt, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  | n + 1 => Q.le_of_eqv_of_le (Q.eqv_trans (Q.mul_assoc _ _ _)
      (Q.mul_respects (Q.eqv_refl _) (Q.mul_comm _ _)))
      (Q.le_trans (Q.mul_le_mul (mul_nonneg (ofInt_nonneg _) (rad_nonneg m)) (rad_step m n)
        (qpw_nonneg m n) (Q.le_refl _)) (qpw_decay m n))

/-- `(m/(m+1))ᴺ ≤ 1/(j+1)` for `(m+1)(j+1) ≤ N`. -/
theorem qpw_small (m j N : Nat) (h : (m + 1) * (j + 1) ≤ N) : Q.Le (qpw (rad m) N) (invSucc j) :=
  le_invSucc_of (qpw_nonneg m N) (Nat.succ_pos m) (qpw_decay m N)
    (Nat.le_trans h (Nat.le_add_left _ _))

theorem sub_le_self' {p q : Q} (hq : Q.Le 0 q) : Q.Le (p + -q) p :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right hq) (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)

/-- The modulus: `μ k = (m+1)(B(m+1)(k+1) + 1)`. -/
def radμ (B m k : Nat) : Nat := (m + 1) * (B * (m + 1) * (k + 1) + 1)

theorem rad_err {B m k K : Nat} (hK : radμ B m k ≤ K) :
    Q.Le (ofInt ((B * (m + 1) : Nat) : Int) * qpw (rad m) (K + 1)) (invSucc k) :=
  Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (qpw_small m (B * (m + 1) * (k + 1)) (K + 1)
    (Nat.le_succ_of_le hK))) (ofInt_mul_invSucc_le (Nat.le_succ _))

namespace Cx

/-! ## Identities -/

theorem geo_base (z : Cx) :
    Eqv ((ofR (R.ofQ 1) + -z) * (ofR (R.ofQ 1) * ofR (R.ofQ 1)))
      (ofR (R.ofQ 1) + -(ofR (R.ofQ 1) * z)) :=
  ⟨RE.eqv [z.re, z.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.add (.mul (.const 1) (.const 1)) (.neg
      (.mul (.const 0) (.const 0))))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.add (.mul
      (.const 1) (.const 0)) (.mul (.const 0) (.const 1)))))))
    (e2 := (.add (.const 1) (.neg (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var
      1)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [z.re, z.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.add (.mul (.const 1) (.const 0)) (.mul
      (.const 0) (.const 1)))) (.mul (.add (.const 0) (.neg (.var 1))) (.add (.mul (.const 1)
      (.const 1)) (.neg (.mul (.const 0) (.const 0)))))))
    (e2 := (.add (.const 0) (.neg (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem geo_step (z S P : Cx) :
    Eqv ((ofR (R.ofQ 1) + -z) * (S + ofR (R.ofQ 1) * (P * z)))
      ((ofR (R.ofQ 1) + -z) * S + (P * z + -(P * z * z))) :=
  ⟨RE.eqv [z.re, z.im, S.re, S.im, P.re, P.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.add (.var 2) (.add (.mul (.const 1)
      (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.const 0)
      (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))))) (.neg (.mul (.add (.const 0)
      (.neg (.var 1))) (.add (.var 3) (.add (.mul (.const 1) (.add (.mul (.var 4) (.var 1)) (.mul
      (.var 5) (.var 0)))) (.mul (.const 0) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5)
      (.var 1)))))))))))
    (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)) (.neg (.mul (.add (.const
      0) (.neg (.var 1))) (.var 3)))) (.add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5)
      (.var 1)))) (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var
      1)))) (.var 0)) (.neg (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var
      1))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [z.re, z.im, S.re, S.im, P.re, P.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.add (.var 3) (.add (.mul (.const 1)
      (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.const 0) (.add (.mul (.var
      4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))) (.mul (.add (.const 0) (.neg (.var 1)))
      (.add (.var 2) (.add (.mul (.const 1) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5)
      (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var
      0))))))))))
    (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 3)) (.mul (.add (.const 0)
      (.neg (.var 1))) (.var 2))) (.add (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))
      (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var 1))
      (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 0)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem geo_alg (W z : Cx) :
    Eqv ((ofR (R.ofQ 1) + -W) + (W + -(W * z))) (ofR (R.ofQ 1) + -(W * z)) :=
  ⟨RE.eqv [W.re, W.im, z.re, z.im]
    (e1 := (.add (.add (.const 1) (.neg (.var 0))) (.add (.var 0) (.neg (.add (.mul (.var 0) (.var
      2)) (.neg (.mul (.var 1) (.var 3))))))))
    (e2 := (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [W.re, W.im, z.re, z.im]
    (e1 := (.add (.add (.const 0) (.neg (.var 1))) (.add (.var 1) (.neg (.add (.mul (.var 0) (.var
      3)) (.mul (.var 1) (.var 2)))))))
    (e2 := (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem geo_split (z L S : Cx) :
    Eqv ((ofR (R.ofQ 1) + -z) * L + -ofR (R.ofQ 1))
      ((ofR (R.ofQ 1) + -z) * -(S + -L) + ((ofR (R.ofQ 1) + -z) * S + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [z.re, z.im, L.re, L.im, S.re, S.im]
    (e1 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)) (.neg (.mul (.add (.const
      0) (.neg (.var 1))) (.var 3)))) (.neg (.const 1))))
    (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.add (.var 4) (.neg (.var
      2))))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.add (.var 5) (.neg (.var
      3))))))) (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 4)) (.neg (.mul (.add
      (.const 0) (.neg (.var 1))) (.var 5)))) (.neg (.const 1)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [z.re, z.im, L.re, L.im, S.re, S.im]
    (e1 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 3)) (.mul (.add (.const 0)
      (.neg (.var 1))) (.var 2))) (.neg (.const 0))))
    (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.add (.var 5) (.neg (.var
      3))))) (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.add (.var 4) (.neg (.var 2))))))
      (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 5)) (.mul (.add (.const 0) (.neg
      (.var 1))) (.var 4))) (.neg (.const 0)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem geo_drop (W : Cx) : Eqv ((ofR (R.ofQ 1) + -W) + -ofR (R.ofQ 1)) (-W) :=
  ⟨RE.eqv [W.re, W.im]
    (e1 := (.add (.add (.const 1) (.neg (.var 0))) (.neg (.const 1))))
    (e2 := (.neg (.var 0)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [W.re, W.im]
    (e1 := (.add (.add (.const 0) (.neg (.var 1))) (.neg (.const 0))))
    (e2 := (.neg (.var 1)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-! ## Series with radius `1` -/

/-- Bounded coefficients: `‖aₙ‖ ≤ B`, so radius at least `1`. -/
def RadCoeffs (a : Nat → Cx) (B : Nat) : Prop := ∀ n, R.Le (norm (a n)) (R.ofQ (mq B))

theorem qpw_nonneg' {q : Q} (hq : Q.Le 0 q) : ∀ n, Q.Le 0 (qpw q n)
  | 0 => one_nonneg
  | n + 1 => mul_nonneg (qpw_nonneg' hq n) hq

/-- **`‖zⁿ‖ ≤ qⁿ`** for `‖z‖ ≤ q`. -/
theorem pow_bound_q {q : Q} (hq : Q.Le 0 q) {z : Cx} (hz : R.Le (norm z) (R.ofQ q)) :
    ∀ n, R.Le (norm (pow z n)) (R.ofQ (qpw q n))
  | 0 => R.le_of_le_of_eqv (R.le_of_eqv norm_ofR_one) (R.eqv_refl _)
  | n + 1 => R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (pow_bound_q hq hz n)
      (norm_nonneg z)) (R.le_trans (R.mul_le_mul_ofQ (qpw_nonneg' hq n) hz) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (qpw q n)) (.const q)) (e2 := .const (qpw q (n + 1)))
        fun _ => Q.eqv_refl _))))

/-- **`‖zⁿ‖ ≤ rⁿ`** for `‖z‖ ≤ r = m/(m+1)`. -/
theorem pow_bound_rad {m : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (rad m))) :
    ∀ n, R.Le (norm (pow z n)) (R.ofQ (qpw (rad m) n)) :=
  pow_bound_q (rad_nonneg m) hz

theorem term_bound_rad {a : Nat → Cx} {B m : Nat} (hA : RadCoeffs a B) {z : Cx}
    (hz : R.Le (norm z) (R.ofQ (rad m))) (n : Nat) :
    R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n)) :=
  R.le_trans (norm_mul_le_of (hA n)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (pow_bound_rad hz n)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B))
      (.const (qpw (rad m) n))) (e2 := .const (mq B * qpw (rad m) n)) fun _ => Q.eqv_refl _)))

/-- **The tail telescopes**: `‖S_{N+d} − S_N‖ ≤ B (m+1) (rᴺ⁺¹ − rᴺ⁺ᵈ⁺¹)`. -/
theorem rad_tail {a : Nat → Cx} {B m : Nat} {z : Cx}
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n))) (N : Nat) : ∀ d,
    R.Le (norm (psumN a z (N + d) + -psumN a z N))
      (R.ofQ (ofInt ((B * (m + 1) : Nat) : Int) * (qpw (rad m) (N + 1) + -qpw (rad m) (N + d + 1))))
  | 0 => by
    rw [Nat.add_zero]
    exact R.le_of_eqv_of_le (norm_zero_eqv ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩)
      (R.ofQ_le (Q.le_of_eqv (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)))
  | d + 1 => by
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (rad_tail hT N d) (hT _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (ofInt ((B * (m + 1) : Nat) : Int) *
        (qpw (rad m) (N + 1) + -qpw (rad m) (N + d + 1))))
        (.const (mq B * qpw (rad m) (N + d + 1))))
      (e2 := .const (ofInt ((B * (m + 1) : Nat) : Int) *
        (qpw (rad m) (N + 1) + -qpw (rad m) (N + (d + 1) + 1)))) fun v => by
        simp only [RE.ev]
        change Q.Eqv _ (ofInt ((B * (m + 1) : Nat) : Int) *
          (qpw (rad m) (N + 1) + -(qpw (rad m) (N + d + 1) * rad m)))
        generalize qpw (rad m) (N + 1) = p; generalize qpw (rad m) (N + d + 1) = q
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          rad, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem rad_close {a : Nat → Cx} {B m : Nat} {z : Cx}
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n)))
    {N L : Nat} (hNL : N ≤ L) :
    R.Le (norm (psumN a z L + -psumN a z N))
      (R.ofQ (ofInt ((B * (m + 1) : Nat) : Int) * qpw (rad m) (N + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = N + d := ⟨L - N, by omega⟩
  exact R.le_trans (rad_tail hT N d) (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _)
    (sub_le_self' (qpw_nonneg m _))))

/-- The partial sums as a Cauchy sequence, for terms bounded by `B rⁿ`, `r = m/(m+1)`. -/
def radSeq (a : Nat → Cx) (B m : Nat) (z : Cx)
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n))) : CauchySeq where
  zs := psumN a z
  μ := radμ B m
  cauchy k i j hi hj := by
    cases Nat.decLe j i with
    | isTrue h => exact R.le_trans (rad_close hT h) (R.ofQ_le (rad_err hj))
    | isFalse h =>
      exact R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans (rad_close hT
        (Nat.le_of_lt (Nat.lt_of_not_le h))) (R.ofQ_le (rad_err hi)))

/-- **`Σ aₙ zⁿ`** for terms bounded by `B rⁿ`, `r = m/(m+1)`. -/
def psumT (a : Nat → Cx) (B m : Nat) (z : Cx)
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n))) : Cx :=
  (radSeq a B m z hT).lim

theorem psumT_spec {a : Nat → Cx} {B m : Nat} {z : Cx}
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n)))
    (k N : Nat) (hN : radμ B m k ≤ N) :
    R.Le (norm (psumN a z N + -psumT a B m z hT)) (R.ofQ (invSucc k + invSucc k)) :=
  (radSeq a B m z hT).lim_spec k N hN

/-- **The sum does not depend on the bound used**: any two term bounds give the same value. -/
theorem psumT_eqv {a : Nat → Cx} {B B' m m' : Nat} {z z' : Cx}
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n)))
    (hT' : ∀ n, R.Le (norm (a n * pow z' n)) (R.ofQ (mq B' * qpw (rad m') n))) (h : Eqv z z') :
    Eqv (psumT a B m z hT) (psumT a B' m' z' hT') :=
  CauchySeq.lim_eqv _ _ (psumN_respects a h)

/-- **`Σ aₙ zⁿ`** for `‖aₙ‖ ≤ B`, on `‖z‖ ≤ m/(m+1)`. -/
def psumR (a : Nat → Cx) (B m : Nat) (hA : RadCoeffs a B) (z : Cx)
    (hz : R.Le (norm z) (R.ofQ (rad m))) : Cx :=
  psumT a B m z (term_bound_rad hA hz)

theorem psumR_spec {a : Nat → Cx} {B m : Nat} (hA : RadCoeffs a B) {z : Cx}
    (hz : R.Le (norm z) (R.ofQ (rad m))) (k N : Nat) (hN : radμ B m k ≤ N) :
    R.Le (norm (psumN a z N + -psumR a B m hA z hz)) (R.ofQ (invSucc k + invSucc k)) :=
  psumT_spec _ k N hN

/-- **`Σ aₙ zⁿ` respects equality** (and does not depend on the radius proof). -/
theorem psumR_respects {a : Nat → Cx} {B m : Nat} (hA : RadCoeffs a B) {z z' : Cx}
    (hz : R.Le (norm z) (R.ofQ (rad m))) (hz' : R.Le (norm z') (R.ofQ (rad m))) (h : Eqv z z') :
    Eqv (psumR a B m hA z hz) (psumR a B m hA z' hz') :=
  CauchySeq.lim_eqv _ _ (psumN_respects a h)

/-! ## The geometric series -/

theorem geoCoeffs : RadCoeffs (fun _ => ofR (R.ofQ 1)) 1 := fun _ => norm_one_le

theorem geo_partial (z : Cx) : ∀ N,
    Eqv ((ofR (R.ofQ 1) + -z) * psumN (fun _ => ofR (R.ofQ 1)) z N)
      (ofR (R.ofQ 1) + -pow z (N + 1))
  | 0 => geo_base z
  | N + 1 => eqv_trans (geo_step z (psumN (fun _ => ofR (R.ofQ 1)) z N) (pow z N))
      (eqv_trans (add_respects (geo_partial z N) (eqv_refl _)) (geo_alg (pow z (N + 1)) z))

theorem norm_one_sub_le {m : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (rad m))) :
    R.Le (norm (ofR (R.ofQ 1) + -z)) (R.ofQ (mq 2)) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add norm_one_le (R.le_of_eqv_of_le
    (norm_neg z) (R.le_trans hz (R.ofQ_le (rad_le_mq1 m))))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; decide)))

/-- **The geometric series**: `(1 − z) · Σ zⁿ = 1` on `‖z‖ ≤ m/(m+1)`. -/
theorem geom (m : Nat) (z : Cx) (hz : R.Le (norm z) (R.ofQ (rad m))) :
    Eqv ((ofR (R.ofQ 1) + -z) * psumR (fun _ => ofR (R.ofQ 1)) 1 m geoCoeffs z hz)
      (ofR (R.ofQ 1)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 5) fun k => ?_)
  have hs := psumR_spec geoCoeffs hz k (radμ 1 m k + (m + 1) * (k + 1)) (Nat.le_add_right _ _)
  have hp := pow_bound_rad hz (radμ 1 m k + (m + 1) * (k + 1) + 1)
  have hq := qpw_small m k (radμ 1 m k + (m + 1) * (k + 1) + 1)
    (Nat.le_succ_of_le (Nat.le_add_left _ _))
  have hpart := geo_partial z (radμ 1 m k + (m + 1) * (k + 1))
  have h2 := norm_one_sub_le hz
  generalize psumN (fun _ => ofR (R.ofQ 1)) z (radμ 1 m k + (m + 1) * (k + 1)) = S at hs hpart
  generalize psumR (fun _ => ofR (R.ofQ 1)) 1 m geoCoeffs z hz = L at hs ⊢
  generalize pow z (radμ 1 m k + (m + 1) * (k + 1) + 1) = W at hp hpart
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (geo_split z L S) (add_respects (eqv_refl _)
    (eqv_trans (add_respects hpart (eqv_refl _)) (geo_drop W))))) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le_of h2) (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (R.le_of_eqv_of_le (norm_neg _) hs))) (R.le_of_eqv_of_le (norm_neg W)
          (R.le_trans hp (R.ofQ_le hq)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (invSucc k + invSucc k)))
    (.const (invSucc k))) (e2 := .add (.const 0) (.const (ofInt ((5 : Nat) : Int) * invSucc k)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive

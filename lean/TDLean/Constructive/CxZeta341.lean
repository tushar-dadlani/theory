/-
  TDLean.Constructive.CxZeta341 -- the 3–4–1 inequality for `ζ`:
  `|ζ(σ)|⁶ |ζ(σ+it)|⁸ |ζ(σ+2it)|² ≥ 1` (as `normSq`) on `σ ≥ 1 + 1/(j+1)`.

  * **One Euler factor** (`Cx.normSq_euler`): `|1 − p^{−s}|² = 1 − 2r cos θ + r²` with
    `r = p^{−σ}`, `θ = −t log p` (`sin² + cos² = 1`); `r ≤ 1/2` for `σ ≥ 1`, `p ≥ 2`. So the
    per-prime inequality gives `|1−p^{−σ}|⁶ |1−p^{−σ−it}|⁸ |1−p^{−σ−2it}|² ≤ 1`
    (`Cx.prime_341`).
  * **All primes `≤ P`** (`Cx.triple_le_one`): the same for the finite Euler products, by
    induction (`normSq` is multiplicative).
  * **The limit** (`Cx.zeta_341`): `‖E_P ζ − 1‖ ≤ ε_P` (`euler_product`) gives
    `|E_P ζ|² ≥ 1 − 2ε_P`, so the triple product of `E_P ζ` is `≥ (1 − 2ε_P)⁸ ≥ 1 − 16 ε_P`
    (Bernoulli); since the finite Euler triple is `≤ 1`, the `ζ`-triple is `≥ 1 − 16 ε_P` for
    every `P`, hence `≥ 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ThreeFourOne
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `normSq` -/

theorem normSq_nonneg (z : Cx) : R.Le (R.ofQ 0) (normSq z) :=
  R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)

theorem normSq_respects {z w : Cx} (h : Eqv z w) : R.Eqv (normSq z) (normSq w) :=
  R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2)

theorem normSq_one : R.Eqv (normSq (ofR (R.ofQ 1))) (R.ofQ 1) :=
  RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0)))
    (e2 := .const 1) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide

/-! ## One Euler factor -/

/-- **`|1 − e^{W}|² = 1 − 2 e^{Re W} cos (Im W) + e^{2 Re W}`.** -/
theorem normSq_one_sub_exp (W : Cx) :
    R.Eqv (normSq (ofR (R.ofQ 1) + -exp W)) (R.Nq (R.cos W.im) (R.exp W.re)) := by
  have hp := R.pyth W.im
  change R.Eqv ((R.ofQ 1 + -(R.exp W.re * R.cos W.im)) * (R.ofQ 1 + -(R.exp W.re * R.cos W.im)) +
    (R.ofQ 0 + -(R.exp W.re * R.sin W.im)) * (R.ofQ 0 + -(R.exp W.re * R.sin W.im))) _
  unfold R.Nq
  generalize R.exp W.re = E
  generalize R.cos W.im = c at hp ⊢
  generalize R.sin W.im = sn at hp
  refine R.eqv_trans (RE.eqv [E, c, sn]
    (e1 := .add (.mul (.add (.const 1) (.neg (.mul (.var 0) (.var 1))))
      (.add (.const 1) (.neg (.mul (.var 0) (.var 1)))))
      (.mul (.add (.const 0) (.neg (.mul (.var 0) (.var 2))))
        (.add (.const 0) (.neg (.mul (.var 0) (.var 2))))))
    (e2 := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.var 0))))
      (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 2) (.var 2)) (.mul (.var 1) (.var 1)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hp)) ?_
  exact RE.eqv [E, c] (e1 := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1))
    (.var 0)))) (.mul (.mul (.var 0) (.var 0)) (.const 1)))
    (e2 := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.var 0))))
      (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring

/-- **`|1 − (n+1)^{−s}|² = 1 − 2r cos θ + r²`**, `r = (n+1)^{−σ}`, `θ = −t log(n+1)`. -/
theorem normSq_euler (σ τ : R) (n : Nat) :
    R.Eqv (normSq (ofR (R.ofQ 1) + -npow ⟨σ, τ⟩ n))
      (R.Nq (R.cos (-(τ * R.lnat n))) (R.rpowNeg σ n)) := by
  refine R.eqv_trans (normSq_one_sub_exp _) ?_
  unfold R.Nq R.rpowNeg
  have er : R.Eqv (-(⟨σ, τ⟩ * ofR (R.lnat n) : Cx)).re (-(σ * R.lnat n)) :=
    RE.eqv [σ, τ, R.lnat n] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  have ei : R.Eqv (-(⟨σ, τ⟩ * ofR (R.lnat n) : Cx)).im (-(τ * R.lnat n)) :=
    RE.eqv [σ, τ, R.lnat n] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  have hE := R.exp_respects er
  have hc := R.cos_respects ei
  exact R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects
    (R.mul_respects (R.eqv_refl _) hc) hE))) (R.mul_respects hE hE)

/-- `p^{−σ} ≤ 1/2` for `σ ≥ 1`, `p = n + 1 ≥ 2`. -/
theorem rpow_le_half {σ : R} (hσ : R.Le (R.ofQ 1) σ) {n : Nat} (hn : 1 ≤ n) :
    R.Le (R.rpowNeg σ n) (R.ofQ (rad 1)) := by
  have hL0 := R.lnat_nonneg n
  have h1 : R.Le (R.lnat 1) (σ * R.lnat n) := R.le_trans (R.lnat_le hn) (R.le_of_eqv_of_le
    (RE.eqv [R.lnat n] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (one_mul' _)) (R.mul_le_mul_nonneg hσ hL0))
  exact R.le_of_le_of_eqv (R.exp_mono (R.neg_le_neg h1)) (R.eqv_trans (R.exp_neg_lnat 1)
    (R.ofQ_eqv (by unfold Q.Eqv; simp only [invSucc, rad]; decide)))

theorem pw_sq_eqv (x : R) : R.Eqv (R.pw (x * x) 3) (R.pw x 6) :=
  RE.eqv [x] (e1 := .mul (.mul (.mul (.const 1) (.mul (.var 0) (.var 0))) (.mul (.var 0) (.var 0)))
    (.mul (.var 0) (.var 0)))
    (e2 := .mul (.mul (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0))
      (.var 0)) (.var 0)) fun v => by qring

/-- **One prime**: `|1−p^{−σ}|⁶ |1−p^{−σ−it}|⁸ |1−p^{−σ−2it}|² ≤ 1` (as `normSq`), `p = n+1 ≥ 2`. -/
theorem prime_341 {σ : R} (hσ : R.Le (R.ofQ 1) σ) (τ : R) {n : Nat} (hn : 1 ≤ n) :
    R.Le (R.pw (normSq (ofR (R.ofQ 1) + -npow ⟨σ, R.ofQ 0⟩ n)) 3 *
      R.pw (normSq (ofR (R.ofQ 1) + -npow ⟨σ, τ⟩ n)) 4 *
      normSq (ofR (R.ofQ 1) + -npow ⟨σ, τ + τ⟩ n)) (R.ofQ 1) := by
  have hr0 := R.rpow_nonneg σ n
  have hr := rpow_le_half hσ hn
  have e0 : R.Eqv (normSq (ofR (R.ofQ 1) + -npow ⟨σ, R.ofQ 0⟩ n))
      ((R.ofQ 1 + -R.rpowNeg σ n) * (R.ofQ 1 + -R.rpowNeg σ n)) := by
    refine R.eqv_trans (normSq_euler σ (R.ofQ 0) n) ?_
    have hc : R.Eqv (R.cos (-(R.ofQ 0 * R.lnat n))) (R.ofQ 1) := R.eqv_trans (R.cos_respects
      (RE.eqv [R.lnat n] (e1 := .neg (.mul (.const 0) (.var 0))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; simp)) R.cos_zero
    unfold R.Nq
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
      (R.mul_respects (R.mul_respects (R.eqv_refl _) hc) (R.eqv_refl _)))) (R.eqv_refl _)) ?_
    exact RE.eqv [R.rpowNeg σ n] (e1 := .add (.add (.const 1) (.neg (.mul (.mul (.const 2)
      (.const 1)) (.var 0)))) (.mul (.var 0) (.var 0)))
      (e2 := .mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.neg (.var 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring
  have e2 : R.Eqv (normSq (ofR (R.ofQ 1) + -npow ⟨σ, τ + τ⟩ n))
      (R.Nq (R.cos (-(τ * R.lnat n) + -(τ * R.lnat n))) (R.rpowNeg σ n)) := by
    refine R.eqv_trans (normSq_euler σ (τ + τ) n) ?_
    unfold R.Nq
    exact R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects
      (R.mul_respects (R.eqv_refl _) (R.cos_respects (RE.eqv [τ, R.lnat n]
        (e1 := .neg (.mul (.add (.var 0) (.var 0)) (.var 1)))
        (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 1))))
        fun v => by qring))) (R.eqv_refl _)))) (R.eqv_refl _)
  refine R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.eqv_trans (R.pw_respects e0 3)
    (pw_sq_eqv _)) (R.pw_respects (normSq_euler σ τ n) 4)) e2)
    (R.three_four_one_prime (-(τ * R.lnat n)) hr0 hr)

/-! ## All primes `≤ P` -/

/-- `|E_P(σ)|⁶ |E_P(σ+it)|⁸ |E_P(σ+2it)|²` (as `normSq`), `E_P = Π_{p ≤ P} (1 − p^{−s})`. -/
def triple (σ τ : R) (P : Nat) : R :=
  R.pw (normSq (eulerP ⟨σ, R.ofQ 0⟩ P)) 3 * R.pw (normSq (eulerP ⟨σ, τ⟩ P)) 4 *
    normSq (eulerP ⟨σ, τ + τ⟩ P)

theorem eulerP_succ_true {P : Nat} (h : isPrimeB (P + 1) = true) (s : Cx) :
    eulerP s (P + 1) = eulerP s P * (ofR (R.ofQ 1) + -npow s P) := by
  change cond (isPrimeB (P + 1)) _ _ = _; rw [h]; rfl

theorem eulerP_succ_false {P : Nat} (h : isPrimeB (P + 1) = false) (s : Cx) :
    eulerP s (P + 1) = eulerP s P := by
  change cond (isPrimeB (P + 1)) _ _ = _; rw [h]; rfl

theorem triple_nonneg (σ τ : R) (P : Nat) : R.Le (R.ofQ 0) (triple σ τ P) :=
  R.mul_nonneg (R.mul_nonneg (R.pw_nonneg (normSq_nonneg _) 3) (R.pw_nonneg (normSq_nonneg _) 4))
    (normSq_nonneg _)

theorem triple_split (a0 a1 a2 b0 b1 b2 : R) :
    R.Eqv (R.pw (a0 * b0) 3 * R.pw (a1 * b1) 4 * (a2 * b2))
      ((R.pw a0 3 * R.pw a1 4 * a2) * (R.pw b0 3 * R.pw b1 4 * b2)) :=
  RE.eqv [a0, a1, a2, b0, b1, b2]
    (e1 := .mul (.mul (RE.pw (.mul (.var 0) (.var 3)) 3) (RE.pw (.mul (.var 1) (.var 4)) 4))
      (.mul (.var 2) (.var 5)))
    (e2 := .mul (.mul (.mul (RE.pw (.var 0) 3) (RE.pw (.var 1) 4)) (.var 2))
      (.mul (.mul (RE.pw (.var 3) 3) (RE.pw (.var 4) 4)) (.var 5))) fun v => by
      simp only [RE.pw, RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring

/-- **All primes `≤ P`**: `|E_P(σ)|⁶ |E_P(σ+it)|⁸ |E_P(σ+2it)|² ≤ 1` for `σ ≥ 1`. -/
theorem triple_le_one {σ : R} (hσ : R.Le (R.ofQ 1) σ) (τ : R) : ∀ P,
    R.Le (triple σ τ P) (R.ofQ 1)
  | 0 => R.le_of_eqv (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_trans
      (R.pw_respects normSq_one 3) (R.pw_one 3)) (R.eqv_trans (R.pw_respects normSq_one 4)
        (R.pw_one 4))) normSq_one) (RE.eqv [] (e1 := .mul (.mul (.const 1) (.const 1)) (.const 1))
          (e2 := .const 1) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
  | P + 1 => by
    cases h : isPrimeB (P + 1) with
    | false =>
      unfold triple
      rw [eulerP_succ_false h, eulerP_succ_false h, eulerP_succ_false h]
      exact triple_le_one hσ τ P
    | true =>
      have hn : 1 ≤ P := by have := ((isPrimeB_iff _).1 h).1; omega
      unfold triple
      rw [eulerP_succ_true h, eulerP_succ_true h, eulerP_succ_true h]
      refine R.le_of_eqv_of_le (R.eqv_trans (R.mul_respects (R.mul_respects
        (R.pw_respects (normSq_mul _ _) 3) (R.pw_respects (normSq_mul _ _) 4)) (normSq_mul _ _))
        (triple_split _ _ _ _ _ _)) (R.le_trans (R.mul_le_mul_left' (triple_nonneg σ τ P)
          (prime_341 hσ τ hn)) (R.le_of_eqv_of_le (RE.eqv [triple σ τ P]
            (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
              simp only [RE.ev]; exact qmul_one _) (triple_le_one hσ τ P)))

/-! ## Bernoulli, and `|a|² ≥ 1 − 2ε` near `1` -/

theorem _root_.TDLean.Constructive.R.pw_le_pw {x y : R} (hy : R.Le (R.ofQ 0) y) (h : R.Le y x) :
    ∀ n, R.Le (R.pw y n) (R.pw x n)
  | 0 => R.le_refl _
  | n + 1 => R.le_trans (R.mul_le_mul_nonneg (R.pw_le_pw hy h n) hy)
      (R.mul_le_mul_left' (R.pw_nonneg (R.le_trans hy h) n) h)

/-- **Bernoulli**: `1 − nη ≤ (1 − η)ⁿ` for `0 ≤ η ≤ 1`. -/
theorem _root_.TDLean.Constructive.R.bernoulli {η : R} (h0 : R.Le (R.ofQ 0) η)
    (h1 : R.Le η (R.ofQ 1)) : ∀ n, R.Le (R.ofQ 1 + -(R.ofQ (mq n) * η)) (R.pw (R.ofQ 1 + -η) n)
  | 0 => R.le_of_eqv (RE.eqv [η] (e1 := .add (.const 1) (.neg (.mul (.const (mq 0)) (.var 0))))
      (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; simp)
  | n + 1 => by
    have ih := R.bernoulli h0 h1 n
    refine R.le_trans ?_ (R.mul_le_mul_nonneg ih (R.sub_nonneg h1))
    refine R.le_of_eqv_of_le (RE.eqv [η] (e1 := .add (.const 1) (.neg (.mul (.const (mq (n + 1)))
      (.var 0)))) (e2 := .add (.add (.const 1) (.neg (.mul (.const (mq (n + 1))) (.var 0))))
        (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _)
            (R.ofQ_mul_nonneg (ofInt_nonneg n) (R.mul_self_nonneg η))) ?_)
    exact RE.eqv [η] (e1 := .add (.add (.const 1) (.neg (.mul (.const (mq (n + 1))) (.var 0))))
      (.mul (.const (mq n)) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.add (.const 1) (.neg (.mul (.const (mq n)) (.var 0))))
        (.add (.const 1) (.neg (.var 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- `|a|² ≥ 1 − 2ε` for `‖a − 1‖ ≤ ε`. -/
theorem normSq_ge {a : Cx} {e : Q} (h : R.Le (norm (a + -ofR (R.ofQ 1))) (R.ofQ e)) :
    R.Le (R.ofQ 1 + -(R.ofQ 2 * R.ofQ e)) (normSq a) := by
  have hax : R.Le (R.abs (a.re + -R.ofQ 1)) (R.ofQ e) :=
    R.le_trans (abs_re_le (a + -ofR (R.ofQ 1))) h
  have hnx : R.Le (-R.abs (a.re + -R.ofQ 1)) (a.re + -R.ofQ 1) :=
    R.le_of_le_of_eqv (R.neg_le_neg (R.le_of_le_of_eqv (R.le_abs_self' (-(a.re + -R.ofQ 1)))
      (R.abs_neg_eqv _))) (RE.eqv [a.re + -R.ofQ 1] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
        fun v => by qring)
  have hx : R.Le (-R.ofQ e) (a.re + -R.ofQ 1) := R.le_trans (R.neg_le_neg hax) hnx
  refine R.le_trans ?_ (R.le_of_eqv_of_le (RE.eqv [a.re * a.re] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg a.im)))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg ?_)) (R.le_of_eqv_of_le (RE.eqv
    [a.re] (e1 := .add (.const 1) (.neg (.mul (.const 2) (.neg (.add (.var 0) (.neg (.const 1)))))))
    (e2 := .add (.add (.const 1) (.mul (.const 2) (.add (.var 0) (.neg (.const 1)))))
      (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.mul_self_nonneg (a.re + -R.ofQ 1)))
      (RE.eqv [a.re] (e1 := .add (.add (.const 1) (.mul (.const 2) (.add (.var 0)
        (.neg (.const 1))))) (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0)
          (.neg (.const 1))))) (e2 := .mul (.var 0) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; iring)))
  exact R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (R.neg_le_neg hx))
    (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (RE.eqv [R.ofQ e] (e1 := .neg (.neg (.var 0)))
      (e2 := .var 0) fun v => by qring)))

/-! ## The 3–4–1 inequality for `ζ` -/

theorem mul3_le {a b c a' b' c' : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b)
    (hc : R.Le (R.ofQ 0) c) (h1 : R.Le a a') (h2 : R.Le b b') (h3 : R.Le c c') :
    R.Le (a * b * c) (a' * b' * c') :=
  R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_nonneg h1 hb) (R.mul_le_mul_left'
    (R.le_trans ha h1) h2)) hc) (R.mul_le_mul_left' (R.mul_nonneg (R.le_trans ha h1)
      (R.le_trans hb h2)) h3)

theorem prod_lower {x0 x1 x2 L : R} (hL : R.Le (R.ofQ 0) L) (h0 : R.Le L x0) (h1 : R.Le L x1)
    (h2 : R.Le L x2) : R.Le (R.pw L 8) (R.pw x0 3 * R.pw x1 4 * x2) :=
  R.le_of_eqv_of_le (RE.eqv [L] (e1 := RE.pw (.var 0) 8)
    (e2 := .mul (.mul (RE.pw (.var 0) 3) (RE.pw (.var 0) 4)) (.var 0)) fun v => by
      simp only [RE.pw, RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)
    (mul3_le (R.pw_nonneg hL 3) (R.pw_nonneg hL 4) hL (R.pw_le_pw hL h0 3) (R.pw_le_pw hL h1 4) h2)

/-- The arithmetic of the limit: `ε = 2(j+1)/(k'+1)` with `k' = 32(j+1)(k+1)` gives
  `8 · 2ε ≤ 1/(k+1)`. -/
theorem eps_bound (j k : Nat) :
    Q.Le (mq 8 * (2 * (mq (2 * (j + 1)) * invSucc (32 * (j + 1) * (k + 1)))))
      (ofInt ((1 : Nat) : Int) * invSucc k) :=
  Q.le_of_eqv_of_le (show Q.Eqv (ofInt ((32 * (j + 1) : Nat) : Int) *
      invSucc (32 * (j + 1) * (k + 1))) _ by
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    (Q.le_of_le_of_eqv (ofInt_mul_invSucc_le (Nat.le_succ _)) (Q.eqv_symm (one_mul' _)))

/-- **The 3–4–1 inequality**: `|ζ(σ)|⁶ |ζ(σ+it)|⁸ |ζ(σ+2it)|² ≥ 1` (as `normSq`) on
  `σ ≥ 1 + 1/(j+1)`. -/
theorem zeta_341 {j : Nat} {σ : R} (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) σ) (τ : R) :
    R.Le (R.ofQ 1) (R.pw (normSq (zeta j ⟨σ, R.ofQ 0⟩ hσ)) 3 * R.pw (normSq (zeta j ⟨σ, τ⟩ hσ)) 4 *
      normSq (zeta j ⟨σ, τ + τ⟩ hσ)) := by
  have hσ1 : R.Le (R.ofQ 1) σ := R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg j)))) hσ
  refine R.le_of_le_add_small (c := 1) fun k => ?_
  have hsm := R.rpow_small j (32 * (j + 1) * (k + 1)) ((32 * (j + 1) * (k + 1) + 1) ^ (j + 1))
    (Nat.le_succ _)
  have hε : ∀ (s : Cx) (hs : ZHalf j s),
      R.Le (norm (eulerP s ((32 * (j + 1) * (k + 1) + 1) ^ (j + 1) + 1) * zeta j s hs +
        -ofR (R.ofQ 1))) (R.ofQ (mq (2 * (j + 1)) * invSucc (32 * (j + 1) * (k + 1)))) :=
    fun s hs => R.le_trans (euler_product hs _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      hsm) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * (j + 1))))
        (.const (invSucc (32 * (j + 1) * (k + 1)))))
        (e2 := .const (mq (2 * (j + 1)) * invSucc (32 * (j + 1) * (k + 1)))) fun _ =>
          Q.eqv_refl _)))
  have h8 : R.Le (R.ofQ (mq 8) * (R.ofQ 2 * R.ofQ (mq (2 * (j + 1)) *
      invSucc (32 * (j + 1) * (k + 1))))) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc k)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 8)) (.mul (.const 2)
      (.const (mq (2 * (j + 1)) * invSucc (32 * (j + 1) * (k + 1))))))
      (e2 := .const (mq 8 * (2 * (mq (2 * (j + 1)) * invSucc (32 * (j + 1) * (k + 1))))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (eps_bound j k))
  have hη0 : R.Le (R.ofQ 0) (R.ofQ 2 * R.ofQ (mq (2 * (j + 1)) *
      invSucc (32 * (j + 1) * (k + 1)))) :=
    R.ofQ_mul_nonneg (by unfold Q.Le; decide) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
      (invSucc_nonneg _)))
  have hN0 := normSq_ge (hε ⟨σ, R.ofQ 0⟩ hσ)
  have hN1 := normSq_ge (hε ⟨σ, τ⟩ hσ)
  have hN2 := normSq_ge (hε ⟨σ, τ + τ⟩ hσ)
  generalize R.ofQ 2 * R.ofQ (mq (2 * (j + 1)) * invSucc (32 * (j + 1) * (k + 1))) = η
    at h8 hη0 hN0 hN1 hN2
  have hη1 : R.Le η (R.ofQ 1) := R.le_trans (R.le_trans (R.le_of_eqv_of_le (RE.eqv [η]
    (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (one_mul' _)) (R.mul_le_mul_nonneg
        (R.ofQ_le (show Q.Le 1 (mq 8) by unfold Q.Le; simp only [mq, ofInt]; decide)) hη0)) h8)
    (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (one_mul' _)) (invSucc_le_one k)))
  have hprod := prod_lower (R.sub_nonneg hη1) hN0 hN1 hN2
  have hb := R.bernoulli hη0 hη1 8
  have hsplit := R.eqv_trans (R.mul_respects (R.mul_respects
    (R.pw_respects (normSq_mul (eulerP ⟨σ, R.ofQ 0⟩ ((32 * (j + 1) * (k + 1) + 1) ^ (j + 1) + 1))
      (zeta j ⟨σ, R.ofQ 0⟩ hσ)) 3)
    (R.pw_respects (normSq_mul (eulerP ⟨σ, τ⟩ ((32 * (j + 1) * (k + 1) + 1) ^ (j + 1) + 1))
      (zeta j ⟨σ, τ⟩ hσ)) 4))
    (normSq_mul (eulerP ⟨σ, τ + τ⟩ ((32 * (j + 1) * (k + 1) + 1) ^ (j + 1) + 1))
      (zeta j ⟨σ, τ + τ⟩ hσ))) (triple_split _ _ _ _ _ _)
  have hT := triple_le_one hσ1 τ ((32 * (j + 1) * (k + 1) + 1) ^ (j + 1) + 1)
  unfold triple at hT
  have hZ0 : R.Le (R.ofQ 0) (R.pw (normSq (zeta j ⟨σ, R.ofQ 0⟩ hσ)) 3 *
      R.pw (normSq (zeta j ⟨σ, τ⟩ hσ)) 4 * normSq (zeta j ⟨σ, τ + τ⟩ hσ)) :=
    R.mul_nonneg (R.mul_nonneg (R.pw_nonneg (normSq_nonneg _) 3) (R.pw_nonneg (normSq_nonneg _) 4))
      (normSq_nonneg _)
  generalize R.pw (normSq (zeta j ⟨σ, R.ofQ 0⟩ hσ)) 3 * R.pw (normSq (zeta j ⟨σ, τ⟩ hσ)) 4 *
    normSq (zeta j ⟨σ, τ + τ⟩ hσ) = Z at hsplit hZ0 ⊢
  have hTZ := R.le_trans (R.mul_le_mul_nonneg hT hZ0) (R.le_of_eqv (RE.eqv [Z]
    (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; exact one_mul' _))
  have hchain := R.le_trans hb (R.le_trans hprod (R.le_of_eqv_of_le hsplit hTZ))
  refine R.le_of_eqv_of_le (RE.eqv [R.ofQ (mq 8) * η] (e1 := .const 1)
    (e2 := .add (.add (.const 1) (.neg (.var 0))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)
    (R.add_le_add hchain h8)

end Cx

end TDLean.Constructive

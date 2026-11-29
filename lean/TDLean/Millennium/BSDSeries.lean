import TDLean.Millennium.BSDCount
import TDLean.Constructive.CxQSer
import TDLean.Factor.EuclidBridge
import TDLean.Constructive.CxZetaHead
import TDLean.Constructive.CxDBNMonoP
import TDLean.Constructive.CxWindVal
import TDLean.Constructive.CxTermwise

/-!
# `L(E, s)` converges on `Re s > 5/2`, choice-free, in the Constructive reals

* `aN W n = mulN (a_{p_iᵏ}) n`: the coefficients `aₙ` as a multiplicative function, read off the
  factorisation graph of `n` (`TDLean.Factor`, `Cx.mulN`). `BSDSeriesBridge.aN_eq`: it is
  `BSD.an` (classical bridge).
* `apkZ_sq_le_cube`: `a_{pᵏ}² ≤ p^{3k}` at every prime (`(k+1)² pᵏ ≤ p^{3k}` at good `p` by
  `apkZ_good_sq`, `p^{2k} ≤ p^{3k}` at bad `p` by `apkZ_bad_sq`).
* **`aN_sq_le`**: `aₙ² ≤ n³` (`mulN_abs_le` against `mulN cid³ = n³`).
* `norm_aN_le`: `|a_{n+1}| ≤ (n+1)·(n+1)^{1/2}` in `R` (square roots by `dbn_sqrt_le`,
  `rpow_nhalf_sq`).
* **`lT_dbound`**: on `Re s ≥ 5/2 + 1/(j+1)`, `|a_{n+1}(n+1)^{−s}| ≤ 2(n+1)^{−1−1/(j+1)}`: absolute
  convergence, in the tower's `DBound` form.
* **`Lfive`**, `Lfive_spec`: `L(E, s)` as the limit of its partial sums, with the explicit modulus
  `dμ 2 j`.

This is weaker than the classical `BSDConv.L_summable` (`Re s > 3/2`): it uses only
`a_{pᵏ}² ≤ p^{3k}`, no divisor bound and no special treatment of bad primes. Sharpening to
`Re s > 3/2` needs `(k+1)^{2m} ≤ C_p pᵏ` (a divisor bound) and either `|a_p| ≤ 1` at bad primes or a
factorisation of `L` into a finite bad-prime part and a good-prime series.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive.Q

/-! ## 1. `aₙ` as a multiplicative function from the local data `a_{pᵏ}` -/

section Coeff

variable (W : WeierstrassCurve ℤ)

/-- Local data: `a_{p_iᵏ}`, `p_i` the `i`-th prime. -/
def cW (i k : ℕ) : ℤ := apkZ W (nthPrime i) k

/-- **`aₙ = Π_{pᵏ ‖ n} a_{pᵏ}`**, choice-free (`Cx.mulN`, on the factorisation graph of `n`). -/
def aN (n : ℕ) : ℤ := mulN (cW W) n

theorem isPrime_nth (i : ℕ) : IsPrime (nthPrime i) :=
  (TDLean.Factor.EuclidLoop.isPrime_iff _).mpr (nthPrime_prime i)

theorem succ_le_pow {p : ℕ} (hp : 2 ≤ p) : ∀ k : ℕ, ((k : ℤ) + 1) ≤ (p : ℤ) ^ k
  | 0 => Int.le_refl _
  | k + 1 => by
    have ih := succ_le_pow hp k
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ k := Int.le_trans (by omega) ih
    rw [pow_succ]
    have : (p : ℤ) ^ k * 2 ≤ (p : ℤ) ^ k * p :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    push_cast
    omega

/-- **Local bound** `a_{pᵏ}² ≤ p^{3k}` at every prime: `(k+1)² pᵏ ≤ p^{3k}` (good),
`p^{2k} ≤ p^{3k}` (bad). -/
theorem apkZ_sq_le_cube {p : ℕ} (hp : IsPrime p) (k : ℕ) :
    apkZ W p k ^ 2 ≤ ((p : ℤ) ^ k) ^ 3 := by
  have h2 := hp.1
  have hp1 : (1 : ℤ) ≤ (p : ℤ) ^ k := Int.le_trans (by omega) (succ_le_pow h2 k)
  have hq0 : (0 : ℤ) ≤ (p : ℤ) ^ k := Int.le_trans (by decide) hp1
  by_cases hg : (p : ℤ) ∣ W.Δ
  · have h := apkZ_bad_sq W hp hg k
    rw [show (p : ℤ) ^ (2 * k) = (p : ℤ) ^ k * (p : ℤ) ^ k by rw [two_mul, pow_add]] at h
    have : (p : ℤ) ^ k * (p : ℤ) ^ k * 1 ≤ (p : ℤ) ^ k * (p : ℤ) ^ k * (p : ℤ) ^ k :=
      Int.mul_le_mul_of_nonneg_left hp1 (Int.mul_nonneg hq0 hq0)
    rw [show ((p : ℤ) ^ k) ^ 3 = (p : ℤ) ^ k * (p : ℤ) ^ k * (p : ℤ) ^ k by ring]
    rw [Int.mul_one] at this
    exact Int.le_trans h this
  · have h := apkZ_good_sq W hp hg k
    have hs := succ_le_pow h2 k
    have hs0 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
    have hsq : ((k : ℤ) + 1) ^ 2 ≤ ((p : ℤ) ^ k) ^ 2 := by
      rw [sq, sq]; exact Int.mul_le_mul hs hs hs0 hq0
    have : ((k : ℤ) + 1) ^ 2 * (p : ℤ) ^ k ≤ ((p : ℤ) ^ k) ^ 2 * (p : ℤ) ^ k :=
      Int.mul_le_mul_of_nonneg_right hsq hq0
    rw [show ((p : ℤ) ^ k) ^ 3 = ((p : ℤ) ^ k) ^ 2 * (p : ℤ) ^ k by ring]
    exact Int.le_trans h this

/-- **Global bound** `aₙ² ≤ n³` for `n ≥ 1`. -/
theorem aN_sq_le {n : ℕ} (hn : 0 < n) : aN W n ^ 2 ≤ (n : ℤ) ^ 3 := by
  have hc : ∀ i k, -(cid i k * cid i k * cid i k) ≤ cW W i k * cW W i k ∧
      cW W i k * cW W i k ≤ cid i k * cid i k * cid i k := by
    intro i k
    have h := apkZ_sq_le_cube W (isPrime_nth i) k
    have h0 : 0 ≤ cW W i k * cW W i k := sq_nonneg' _
    have e : cid i k * cid i k * cid i k = ((nthPrime i : ℤ) ^ k) ^ 3 := by
      unfold cid; ring
    rw [e]
    have h3 : (0 : ℤ) ≤ ((nthPrime i : ℤ) ^ k) ^ 3 :=
      Int.pow_nonneg (Int.pow_nonneg (by omega))
    refine ⟨Int.le_trans (by omega) h0, ?_⟩
    rw [← sq]; exact h
  have h := mulN_abs_le hc n
  simp only [mulN_mul] at h
  rw [mulN_cid hn] at h
  have e : aN W n ^ 2 = mulN (cW W) n * mulN (cW W) n := by unfold aN; ring
  rw [e, show (n : ℤ) ^ 3 = (n : ℤ) * n * n by ring]
  have : mulN (cW W) n * mulN (cW W) n ≤ ((mulN (cW W) n * mulN (cW W) n).natAbs : ℤ) := by omega
  exact Int.le_trans this h

end Coeff

/-! ## 2. Convergence of `L(E, s)` on `Re s > 5/2`, in the Constructive reals -/

section Series

variable (W : WeierstrassCurve ℤ)

/-- `Re s ≥ 5/2 + 1/(j+1)`. -/
abbrev ZFive (j : ℕ) (s : Cx) : Prop :=
  R.Le (R.ofQ (mq 2) + R.ofQ (invSucc 1) + R.ofQ (invSucc j)) s.re

/-- The terms `a_{n+1} (n+1)^{−s}` of `L(E, s)` (the tower indexes `n+1` by `n`). -/
abbrev lT (s : Cx) (n : ℕ) : Cx := cxInt (aN W (n + 1)) * npow s n

/-- `(n+1) = (n+1)^{−(−1)}`. -/
theorem rpow_neg_one (n : ℕ) : R.Eqv (R.rpowNeg (-R.ofQ (mq 1)) n) (R.ofQ (mq (n + 1))) := by
  unfold R.rpowNeg
  refine R.eqv_trans (R.exp_respects ?_) (R.exp_lnat n)
  exact RE.eqv [R.lnat n] (e1 := .neg (.mul (.neg (.const (mq 1))) (.var 0))) (e2 := .var 0)
    fun _ => by qemS

/-- **`|a_{n+1}| ≤ (n+1)^{3/2}`**, from `aₙ² ≤ n³`. -/
theorem norm_aN_le (n : ℕ) :
    R.Le (norm (cxInt (aN W (n + 1))))
      (R.ofQ (mq (n + 1)) * R.rpowNeg (-R.ofQ (invSucc 1)) n) := by
  have ha := aN_sq_le W (Nat.succ_pos n)
  generalize aN W (n + 1) = a at ha ⊢
  have e1 : R.Eqv (norm (cxInt a)) (R.ofQ (Q.abs (ofInt a))) :=
    R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _)
  refine R.le_of_eqv_of_le e1 (dbn_sqrt_le (R.ofQ_le ?_)
    (R.mul_nonneg (R.ofQ_le ?_) (R.rpow_nonneg _ _)) ?_)
  · exact abs_nonneg _
  · exact ofInt_nonneg (n + 1)
  · -- `|a|² ≤ (n+1)³ = ((n+1)·(n+1)^{1/2})²`
    have h3 : (a.natAbs : ℤ) * a.natAbs ≤
        ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) := by
      have e1 : (a.natAbs : ℤ) * a.natAbs = a ^ 2 := by
        rw [← Int.natCast_mul, Int.natAbs_mul_self, sq]
      have e2 : ((n + 1 : ℕ) : ℤ) ^ 3 =
          ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) := by ring
      rw [e1, ← e2]; exact ha
    have q1 : R.Le (R.ofQ (Q.abs (ofInt a) * Q.abs (ofInt a)))
        (R.ofQ (mq (n + 1) * mq (n + 1) * mq (n + 1))) :=
      R.ofQ_le (show Q.Le (ofInt ((a.natAbs : ℤ) * a.natAbs))
        (ofInt (((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ))) from ofInt_le h3)
    have eA : R.Eqv (R.ofQ (Q.abs (ofInt a)) * R.ofQ (Q.abs (ofInt a)))
        (R.ofQ (Q.abs (ofInt a) * Q.abs (ofInt a))) := R.eqv_symm (ofQ_mulA _ _)
    have eM : R.Eqv (R.ofQ (mq (n + 1) * mq (n + 1) * mq (n + 1)))
        (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) :=
      R.eqv_trans (ofQ_mulA _ _) (R.mul_respects (ofQ_mulA _ _) (R.eqv_refl _))
    have hsq := rpow_nhalf_sq n
    have eR : R.Eqv ((R.ofQ (mq (n + 1)) * R.rpowNeg (-R.ofQ (invSucc 1)) n) *
        (R.ofQ (mq (n + 1)) * R.rpowNeg (-R.ofQ (invSucc 1)) n))
        (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) := by
      refine R.eqv_trans (RE.eqv [R.ofQ (mq (n + 1)), R.rpowNeg (-R.ofQ (invSucc 1)) n]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun _ => by qemS) ?_
      exact R.mul_respects (R.eqv_refl _) hsq
    exact R.le_of_eqv_of_le eA (R.le_of_le_of_eqv q1 (R.eqv_trans eM (R.eqv_symm eR)))

/-- **The terms of `L(E, s)` are dominated by `2 (n+1)^{−1−1/(j+1)}` on `Re s ≥ 5/2 + 1/(j+1)`**:
`|a_{n+1}(n+1)^{−s}| ≤ (n+1)^{3/2} · 2(n+1)^{−σ}`. This is absolute convergence, in the form the
tower's summation (`dSeq`) consumes. -/
theorem lT_dbound {j : ℕ} {s : Cx} (hs : ZFive j s) : DBound (lT W s) 2 j := fun n => by
  set M := R.ofQ (mq (n + 1))
  set H := R.rpowNeg (-R.ofQ (invSucc 1)) n
  set R1 := R.rpowNeg (-R.ofQ (mq 1)) n
  set rs := R.rpowNeg s.re n
  have hMH : R.Le (R.ofQ 0) (M * H) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg (n + 1))) (R.rpow_nonneg _ _)
  have h1 : R.Le (norm (lT W s n)) ((M * H) * (R.ofQ (mq 2) * rs)) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_aN_le W n) (norm_npow_le s n) hMH (norm_nonneg _))
  have eP : R.Eqv ((M * H) * (R.ofQ (mq 2) * rs)) (R.ofQ (mq 2) * ((R1 * H) * rs)) := by
    refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_symm (rpow_neg_one n))
      (R.eqv_refl _)) (R.eqv_refl _)) ?_
    exact RE.eqv [R1, H, rs] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.var 2)))
      (e2 := .mul (.const (mq 2)) (.mul (.mul (.var 0) (.var 1)) (.var 2))) fun _ => by qemS
  have eQ : R.Eqv ((R1 * H) * rs)
      (R.rpowNeg ((-R.ofQ (mq 1) + -R.ofQ (invSucc 1)) + s.re) n) :=
    R.eqv_trans (R.mul_respects (rpow_mul_eqv _ _ n) (R.eqv_refl _)) (rpow_mul_eqv _ _ n)
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) ((-R.ofQ (mq 1) + -R.ofQ (invSucc 1)) + s.re) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) hs)
    exact RE.eqv [] (e1 := .add (.const 1) (.const (invSucc j)))
      (e2 := .add (.add (.neg (.const (mq 1))) (.neg (.const (invSucc 1))))
        (.add (.add (.const (mq 2)) (.const (invSucc 1))) (.const (invSucc j)))) fun _ => by qemS
  exact R.le_trans h1 (R.le_of_eqv_of_le eP (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_of_eqv_of_le eQ (R.rpow_anti hσ n))))

/-- **`L(E, s) = Σ aₙ n^{−s}` on `Re s ≥ 5/2 + 1/(j+1)`**, choice-free: the limit of the partial
sums, with the explicit modulus `dμ 2 j`. -/
def Lfive {j : ℕ} {s : Cx} (hs : ZFive j s) : Cx := dLim (lT W s) (lT_dbound W hs)

/-- The partial sums converge to `Lfive` with an explicit rate. -/
theorem Lfive_spec {j : ℕ} {s : Cx} (hs : ZFive j s) (k N : ℕ) (hN : dμ 2 j k ≤ N) :
    R.Le (norm (dsum (lT W s) N + -Lfive W hs)) (R.ofQ (invSucc k + invSucc k)) :=
  dLim_spec (lT_dbound W hs) k N hN

end Series

end TDLean.Millennium.BSD.CF

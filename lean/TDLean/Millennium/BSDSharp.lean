import TDLean.Millennium.BSDBad
import TDLean.Millennium.BSDSeries

/-!
# `L(E, s)` converges absolutely on `Re s > 3/2`, choice-free, in the Constructive reals

The choice-free counterpart of the classical `BSDConv.L_summable`, from:

* `apkZ_sq_le_all`: `a_{pᵏ}² ≤ (k+1)² pᵏ` at **every** prime (good: Hasse, `apkZ_good_sq`;
  bad: `|a_p| ≤ 1`, `BSDBad.apZ_bad`);
* **a divisor bound** `succ_pow_le_two_pow`: `(k+1)^r ≤ (2r)^r 2ᵏ` (from the integer form
  `(t+1)^r (t − r) ≤ t^{r+1}` of `(1 + 1/t)^r ≤ t/(t − r)`, `succ_pow_mul_le`), hence the local
  bound `(a_{pᵏ}²)^m ≤ p^{k(m+1)}·B_m`, with `B_m = (4m)^{2m}` only at the first `4^m` primes
  (`local_maj`), and **`aN_pow_le`: `(aₙ²)^m ≤ K_m n^{m+1}`**, `K_m = B_m^{4^m}`;
* `2^k`-th powers and roots in `R` (`sqi`, `le_of_sqi_le` by repeated `dbn_sqrt_le`,
  `sqi_rpow`, `rpow_neg_nat`): with `m = 2^t`, comparing `2m`-th powers gives
  `|a_{n+1}| (n+1)^{−σ} ≤ K_m (n+1)^{−1−1/(j+1)}` on `Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`
  (`key_bound`).

**`lT_dbound_sharp`** is absolute convergence in the tower's `DBound` form; **`Lsharp`**,
`Lsharp_spec` give `L(E, s)` as the limit of its partial sums with an explicit modulus. Every
`σ > 3/2` is covered by a choice of `t` and `j`. The coefficients are `BSD.an`
(`BSDSeriesBridge.aN_eq`).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Integer power lemmas (choice-free) -/

theorem pow_le_pow_of_le {a b : ℤ} (h0 : 0 ≤ a) (h : a ≤ b) : ∀ m : ℕ, a ^ m ≤ b ^ m
  | 0 => Int.le_of_eq (by rw [pow_zero, pow_zero])
  | m + 1 => by
    rw [pow_succ, pow_succ]
    exact Int.mul_le_mul (pow_le_pow_of_le h0 h m) h h0 (Int.pow_nonneg (Int.le_trans h0 h))

theorem one_le_pow' {b : ℤ} (h : 1 ≤ b) : ∀ m : ℕ, 1 ≤ b ^ m
  | 0 => Int.le_of_eq (by rw [pow_zero])
  | m + 1 => by
    rw [pow_succ]
    have := Int.mul_le_mul (one_le_pow' h m) h (by decide) (Int.pow_nonneg (by omega))
    rwa [Int.one_mul] at this

theorem pow_le_pow_right' {b : ℤ} (h : 1 ≤ b) {m n : ℕ} (hmn : m ≤ n) : b ^ m ≤ b ^ n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [pow_add]
  have := Int.mul_le_mul_of_nonneg_left (one_le_pow' h d)
    (Int.pow_nonneg (show (0 : ℤ) ≤ b by omega) : 0 ≤ b ^ m)
  rwa [Int.mul_one] at this

/-! ## 2. Polynomial against exponential: `(k+1)^r ≤ (2r)^r 2ᵏ` -/

/-- `(t+1)^r (t − r) ≤ t^{r+1}`, the integer form of `(1 + 1/t)^r ≤ t/(t − r)`. -/
theorem succ_pow_mul_le {t : ℤ} (ht : 0 ≤ t) : ∀ r : ℕ, (t + 1) ^ r * (t - r) ≤ t ^ (r + 1)
  | 0 => Int.le_of_eq (by simp)
  | r + 1 => by
    have ih := succ_pow_mul_le ht r
    have h1 : (t + 1) * (t - (r + 1 : ℕ)) ≤ t * (t - r) := by
      have : t * (t - r) - (t + 1) * (t - (r + 1 : ℕ)) = (r : ℤ) + 1 := by push_cast; ring
      omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1
      (Int.pow_nonneg (show (0 : ℤ) ≤ t + 1 by omega) : 0 ≤ (t + 1) ^ r)
    have h3 := Int.mul_le_mul_of_nonneg_left ih ht
    calc (t + 1) ^ (r + 1) * (t - (r + 1 : ℕ)) = (t + 1) ^ r * ((t + 1) * (t - (r + 1 : ℕ))) := by
          ring
      _ ≤ (t + 1) ^ r * (t * (t - r)) := h2
      _ = t * ((t + 1) ^ r * (t - r)) := by ring
      _ ≤ t * t ^ (r + 1) := h3
      _ = t ^ (r + 1 + 1) := by ring

/-- **`(k+1)^r ≤ (2r)^r 2ᵏ`**: past `k + 1 = 2r` each step multiplies by at most `2`. -/
theorem succ_pow_le_two_pow (r : ℕ) : ∀ k : ℕ, ((k : ℤ) + 1) ^ r ≤ (2 * r : ℤ) ^ r * 2 ^ k := by
  have hB : 1 ≤ (2 * r : ℤ) ^ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; exact Int.le_of_eq (by rw [pow_zero])
    · exact one_le_pow' (by omega) r
  intro k
  induction k with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) + 1 = 1 by rfl, one_pow, pow_zero, Int.mul_one]; exact hB
  | succ k ih =>
    by_cases hk : k + 2 ≤ 2 * r
    · have h1 : ((k + 1 : ℕ) : ℤ) + 1 ≤ 2 * r := by omega
      have h2 := pow_le_pow_of_le (by omega) h1 r
      have h3 := Int.mul_le_mul_of_nonneg_left (one_le_pow' (show (1 : ℤ) ≤ 2 by decide) (k + 1))
        (Int.le_trans (by decide) hB)
      rw [Int.mul_one] at h3
      exact Int.le_trans h2 h3
    · -- `t = k + 1 ≥ 2r`: `(t+1)^r ≤ 2 t^r`
      set t : ℤ := (k : ℤ) + 1
      have ht : 0 < t := by omega
      have hr := succ_pow_mul_le (Int.le_of_lt ht) r
      have h2r : t ≤ 2 * (t - r) := by omega
      have h4 : t * (t + 1) ^ r ≤ t * (2 * t ^ r) := by
        have a1 := Int.mul_le_mul_of_nonneg_right h2r
          (Int.pow_nonneg (show (0 : ℤ) ≤ t + 1 by omega) : 0 ≤ (t + 1) ^ r)
        have a2 : 2 * (t - r) * (t + 1) ^ r ≤ 2 * t ^ (r + 1) := by
          have := Int.mul_le_mul_of_nonneg_left hr (show (0 : ℤ) ≤ 2 by decide)
          rw [show 2 * ((t + 1) ^ r * (t - r)) = 2 * (t - r) * (t + 1) ^ r by ring] at this
          exact this
        have e : t * (2 * t ^ r) = 2 * t ^ (r + 1) := by ring
        rw [e]; exact Int.le_trans a1 a2
      have h5 := Int.le_of_mul_le_mul_left h4 ht
      have e2 : ((k + 1 : ℕ) : ℤ) + 1 = t + 1 := by push_cast; rfl
      rw [e2]
      calc (t + 1) ^ r ≤ 2 * t ^ r := h5
        _ ≤ 2 * ((2 * r : ℤ) ^ r * 2 ^ k) := Int.mul_le_mul_of_nonneg_left ih (by decide)
        _ = (2 * r : ℤ) ^ r * 2 ^ (k + 1) := by ring

/-! ## 3. The divisor bound: `a_n^{2m} ≤ K_m n^{m+1}` -/

section Global

variable (W : WeierstrassCurve ℤ)

/-- **`a_{pᵏ}² ≤ (k+1)² pᵏ` at every prime**, bad ones included (`|a_p| ≤ 1` there). -/
theorem apkZ_sq_le_all {p : ℕ} (hp : IsPrime p) (k : ℕ) :
    apkZ W p k ^ 2 ≤ ((k : ℤ) + 1) ^ 2 * (p : ℤ) ^ k := by
  by_cases hg : (p : ℤ) ∣ W.Δ
  · rw [apkZ_bad W p hg]
    obtain ⟨hl, hr⟩ := apZ_bad hp hg
    have h1 : apZ W p ^ 2 ≤ 1 := by
      rcases (by omega : apZ W p = -1 ∨ apZ W p = 0 ∨ apZ W p = 1) with h | h | h <;>
        rw [h] <;> decide
    have h0 : 0 ≤ apZ W p ^ 2 := by rw [sq]; exact sq_nonneg' _
    have h2 : (apZ W p ^ k) ^ 2 ≤ 1 := by
      rw [show (apZ W p ^ k) ^ 2 = (apZ W p ^ 2) ^ k by ring]
      have := pow_le_pow_of_le h0 h1 k; rwa [one_pow] at this
    have h3 : (1 : ℤ) ≤ ((k : ℤ) + 1) ^ 2 * (p : ℤ) ^ k := by
      have a := one_le_pow' (show (1 : ℤ) ≤ (k : ℤ) + 1 by omega) 2
      have b := one_le_pow' (show (1 : ℤ) ≤ (p : ℤ) by have := hp.1; omega) k
      have := Int.mul_le_mul a b (by decide) (Int.le_trans (by decide) a)
      rwa [Int.one_mul] at this
    exact Int.le_trans h2 h3
  · exact apkZ_good_sq W hp hg k

/-- The constant `B_m = (4m)^{2m}`. -/
def Bm (m : ℕ) : ℤ := (2 * (2 * m : ℕ) : ℤ) ^ (2 * m)

/-- The global constant `K_m = B_m^{4^m}`. -/
def Km (m : ℕ) : ℤ := Bm m ^ (4 ^ m)

theorem one_le_Bm (m : ℕ) : 1 ≤ Bm m := by
  unfold Bm
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; exact Int.le_of_eq (by rw [Nat.mul_zero, pow_zero])
  · exact one_le_pow' (by push_cast; omega) _

theorem lt_nthPrime' : ∀ i, i < nthPrime i
  | 0 => (nthPrime_prime 0).pos
  | i + 1 => Nat.lt_of_le_of_lt (lt_nthPrime' i) (nthPrime_lt_succ i)

/-- Local majorant data: `p_i^{k(m+1)}`, times `B_m` at the first `4^m` primes. -/
def cMaj (m i k : ℕ) : ℤ := cid i k ^ (m + 1) * (if i < 4 ^ m then Bm m else 1)

/-- **Local divisor bound**: `(a_{pᵏ}²)^m ≤ p^{k(m+1)}·(B_m if p is among the first 4^m primes)`. -/
theorem local_maj (m i k : ℕ) : (cW W i k ^ 2) ^ m ≤ cMaj m i k := by
  set p := nthPrime i
  have hp := isPrime_nth i
  have hp2 : 2 ≤ p := hp.1
  have hP0 : (0 : ℤ) ≤ (p : ℤ) ^ k := Int.pow_nonneg (by omega)
  have h1 := apkZ_sq_le_all W hp k
  have hc0 : 0 ≤ cW W i k ^ 2 := by rw [sq]; exact sq_nonneg' _
  -- `(a²)^m ≤ (k+1)^{2m} p^{km}`
  have h2 : (cW W i k ^ 2) ^ m ≤ ((k : ℤ) + 1) ^ (2 * m) * ((p : ℤ) ^ k) ^ m := by
    have := pow_le_pow_of_le hc0 h1 m
    rw [show (((k : ℤ) + 1) ^ 2 * (p : ℤ) ^ k) ^ m = ((k : ℤ) + 1) ^ (2 * m) * ((p : ℤ) ^ k) ^ m
      by rw [mul_pow, ← _root_.pow_mul]] at this
    exact this
  have hpm0 : (0 : ℤ) ≤ ((p : ℤ) ^ k) ^ m := Int.pow_nonneg hP0
  unfold cMaj cid
  rw [show ((p : ℤ) ^ k) ^ (m + 1) = (p : ℤ) ^ k * ((p : ℤ) ^ k) ^ m by ring]
  by_cases hi : i < 4 ^ m
  · rw [if_pos hi]
    have h3 := succ_pow_le_two_pow (2 * m) k
    have h4 : (2 : ℤ) ^ k ≤ (p : ℤ) ^ k := pow_le_pow_of_le (by decide) (by omega) k
    have h5 : ((k : ℤ) + 1) ^ (2 * m) ≤ Bm m * (p : ℤ) ^ k := by
      unfold Bm
      refine Int.le_trans ?_
        (Int.mul_le_mul_of_nonneg_left h4 (Int.le_trans (by decide) (one_le_Bm m)))
      have e : (2 * ((2 * m : ℕ) : ℤ)) = (2 * (2 * m : ℕ) : ℤ) := by push_cast; ring
      rw [← e]; exact h3
    calc (cW W i k ^ 2) ^ m ≤ ((k : ℤ) + 1) ^ (2 * m) * ((p : ℤ) ^ k) ^ m := h2
      _ ≤ Bm m * (p : ℤ) ^ k * ((p : ℤ) ^ k) ^ m := Int.mul_le_mul_of_nonneg_right h5 hpm0
      _ = (p : ℤ) ^ k * ((p : ℤ) ^ k) ^ m * Bm m := by ring
  · rw [if_neg hi, Int.mul_one]
    have hpM : (4 : ℤ) ^ m ≤ p := by
      have := lt_nthPrime' i
      have : ((4 ^ m : ℕ) : ℤ) ≤ (p : ℤ) := by omega
      push_cast at this; exact this
    have h3 : ((k : ℤ) + 1) ^ (2 * m) ≤ (p : ℤ) ^ k := by
      have a := succ_le_pow (show 2 ≤ 2 by decide) k
      have b := pow_le_pow_of_le (by omega) a (2 * m)
      have c : (((2 : ℕ) : ℤ) ^ k) ^ (2 * m) = ((4 : ℤ) ^ m) ^ k := by
        push_cast
        rw [← _root_.pow_mul, show (4 : ℤ) = 2 ^ 2 by rfl, ← _root_.pow_mul, ← _root_.pow_mul]
        ring_nf
      rw [c] at b
      exact Int.le_trans b
        (pow_le_pow_of_le (one_le_pow' (by decide) m |> Int.le_trans (by decide)) hpM k)
    calc (cW W i k ^ 2) ^ m ≤ ((k : ℤ) + 1) ^ (2 * m) * ((p : ℤ) ^ k) ^ m := h2
      _ ≤ (p : ℤ) ^ k * ((p : ℤ) ^ k) ^ m := Int.mul_le_mul_of_nonneg_right h3 hpm0

theorem mulN_pow (c : ℕ → ℕ → ℤ) (n : ℕ) : ∀ m : ℕ, mulN (fun i k => c i k ^ m) n = mulN c n ^ m
  | 0 => by
    rw [pow_zero]
    change zprod (fun i => c i _ ^ 0) n = 1
    rw [zprod_congr n (g := fun _ => 1) fun i _ => pow_zero _]
    exact zprod_one n
  | m + 1 => by
    rw [pow_succ, ← mulN_pow c n m, ← mulN_mul]
    congr 1; funext i k; rw [pow_succ]

theorem zprod_ind_le (B : ℤ) (hB : 1 ≤ B) (M : ℕ) : ∀ n,
    zprod (fun i => if i < M then B else 1) n ≤ B ^ M
  | 0 => one_le_pow' hB M
  | n + 1 => by
    change zprod _ n * (if n < M then B else 1) ≤ B ^ M
    have hle : ∀ n, zprod (fun i => if i < M then B else 1) n = B ^ (min n M) := by
      intro n
      induction n with
      | zero => rw [Nat.zero_min, pow_zero]; rfl
      | succ n ih =>
        change zprod _ n * (if n < M then B else 1) = _
        rw [ih]
        by_cases h : n < M
        · rw [if_pos h, show min (n + 1) M = min n M + 1 by omega, pow_succ]
        · rw [if_neg h, Int.mul_one, show min (n + 1) M = min n M by omega]
    rw [show zprod (fun i => if i < M then B else 1) n * (if n < M then B else 1) =
      zprod (fun i => if i < M then B else 1) (n + 1) from rfl, hle]
    exact pow_le_pow_right' hB (by omega)

/-- **The divisor bound** for any multiplicative function whose local data satisfy the local
bound `(c²)^m ≤ cMaj`: `(f(n)²)^m ≤ K_m n^{m+1}`. -/
theorem mulN_pow_le (c : ℕ → ℕ → ℤ) (m : ℕ) (hc : ∀ i k, (c i k ^ 2) ^ m ≤ cMaj m i k) {n : ℕ}
    (hn : 0 < n) : (mulN c n ^ 2) ^ m ≤ Km m * (n : ℤ) ^ (m + 1) := by
  have hloc : ∀ i k, -(cMaj m i k) ≤ (c i k ^ 2) ^ m ∧ (c i k ^ 2) ^ m ≤ cMaj m i k := by
    intro i k
    have h := hc i k
    have h0 : 0 ≤ (c i k ^ 2) ^ m := Int.pow_nonneg (by rw [sq]; exact sq_nonneg' _)
    exact ⟨by omega, h⟩
  have h := mulN_abs_le hloc n
  have e1 : mulN (fun i k => (c i k ^ 2) ^ m) n = (mulN c n ^ 2) ^ m := by
    rw [mulN_pow (fun i k => c i k ^ 2) n m, mulN_pow c n 2]
  have e2 : mulN (cMaj m) n =
      (n : ℤ) ^ (m + 1) * zprod (fun i => if i < 4 ^ m then Bm m else 1) n := by
    unfold cMaj
    rw [mulN_mul, mulN_pow cid n (m + 1), mulN_cid hn]
    rfl
  rw [e1, e2] at h
  have hz := zprod_ind_le (Bm m) (one_le_Bm m) (4 ^ m) n
  have hn0 : (0 : ℤ) ≤ (n : ℤ) ^ (m + 1) := Int.pow_nonneg (by omega)
  have h3 : (mulN c n ^ 2) ^ m ≤ ((mulN c n ^ 2) ^ m).natAbs := by omega
  calc (mulN c n ^ 2) ^ m ≤ ((mulN c n ^ 2) ^ m).natAbs := h3
    _ ≤ (n : ℤ) ^ (m + 1) * zprod (fun i => if i < 4 ^ m then Bm m else 1) n := h
    _ ≤ (n : ℤ) ^ (m + 1) * Bm m ^ (4 ^ m) := Int.mul_le_mul_of_nonneg_left hz hn0
    _ = Km m * (n : ℤ) ^ (m + 1) := by unfold Km; ring

/-- **The divisor bound**: `(aₙ²)^m ≤ K_m n^{m+1}` for `n ≥ 1`. -/
theorem aN_pow_le (m : ℕ) {n : ℕ} (hn : 0 < n) : (aN W n ^ 2) ^ m ≤ Km m * (n : ℤ) ^ (m + 1) :=
  mulN_pow_le (cW W) m (local_maj W m) hn

end Global

/-! ## 4. Iterated squares in the Constructive reals -/

section Sq

open TDLean.Constructive.Q

/-- `x^{2^k}`, by squaring `k` times. -/
def sqi : ℕ → R → R
  | 0, x => x
  | k + 1, x => sqi k (x * x)

theorem sqi_respects : ∀ k {x y : R}, R.Eqv x y → R.Eqv (sqi k x) (sqi k y)
  | 0, _, _, h => h
  | k + 1, _, _, h => sqi_respects k (R.mul_respects h h)

theorem sqi_nonneg : ∀ k {x : R}, R.Le (R.ofQ 0) x → R.Le (R.ofQ 0) (sqi k x)
  | 0, _, h => h
  | k + 1, _, h => sqi_nonneg k (R.mul_nonneg h h)

theorem sqi_mono : ∀ k {x y : R}, R.Le (R.ofQ 0) x → R.Le x y → R.Le (sqi k x) (sqi k y)
  | 0, _, _, _, h => h
  | k + 1, _, _, h0, h => sqi_mono k (R.mul_nonneg h0 h0) (rmul_le2 h h (R.le_trans h0 h) h0)

/-- **`2^k`-th roots**: `x^{2^k} ≤ y^{2^k}` with `x, y ≥ 0` gives `x ≤ y`. -/
theorem le_of_sqi_le : ∀ k {x y : R}, R.Le (R.ofQ 0) x → R.Le (R.ofQ 0) y →
    R.Le (sqi k x) (sqi k y) → R.Le x y
  | 0, _, _, _, _, h => h
  | k + 1, _, _, hx, hy, h =>
    dbn_sqrt_le hx hy (le_of_sqi_le k (R.mul_nonneg hx hx) (R.mul_nonneg hy hy) h)

theorem sqi_mul : ∀ k (x y : R), R.Eqv (sqi k (x * y)) (sqi k x * sqi k y)
  | 0, _, _ => R.eqv_refl _
  | k + 1, x, y => by
    refine R.eqv_trans (sqi_respects k ?_) (sqi_mul k (x * x) (y * y))
    exact RE.eqv [x, y] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun _ => by qemS

theorem sqi_ofInt : ∀ k (z : ℤ), R.Eqv (sqi k (R.ofQ (ofInt z))) (R.ofQ (ofInt (z ^ (2 ^ k))))
  | 0, z => by rw [pow_zero, pow_one]; exact R.eqv_refl _
  | k + 1, z => by
    refine R.eqv_trans (sqi_respects k (R.eqv_symm (ofQ_mulA _ _))) ?_
    refine R.eqv_trans (sqi_ofInt k (z * z)) ?_
    rw [show (z * z) ^ (2 ^ k) = z ^ (2 ^ (k + 1)) by rw [mul_pow, pow_succ, _root_.pow_mul, sq]]
    exact R.eqv_refl _

theorem sqi_rpow : ∀ k (a : R) (n : ℕ),
    R.Eqv (sqi k (R.rpowNeg a n)) (R.rpowNeg (R.ofQ (ofInt (2 ^ k)) * a) n)
  | 0, a, n => by
    refine rpow_resp ?_ n
    exact RE.eqv [a] (e1 := .var 0) (e2 := .mul (.const (ofInt (2 ^ 0))) (.var 0)) fun _ => by qemS
  | k + 1, a, n => by
    refine R.eqv_trans (sqi_respects k (rpow_mul_eqv a a n)) (R.eqv_trans (sqi_rpow k (a + a) n) ?_)
    refine rpow_resp ?_ n
    exact RE.eqv [a] (e1 := .mul (.const (ofInt (2 ^ k))) (.add (.var 0) (.var 0)))
      (e2 := .mul (.const (ofInt (2 ^ (k + 1)))) (.var 0)) fun _ => by qemS

/-- `(n+1)^c = (n+1)^{−(−c)}` for a natural `c`. -/
theorem rpow_neg_nat (n : ℕ) : ∀ c : ℕ,
    R.Eqv (R.rpowNeg (-R.ofQ (ofInt (c : ℤ))) n) (R.ofQ (ofInt (((n : ℤ) + 1) ^ c)))
  | 0 => by
    unfold R.rpowNeg
    refine R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n]
      (e1 := .neg (.mul (.neg (.const (ofInt ((0 : ℕ) : ℤ)))) (.var 0)))
      (e2 := .const 0) fun _ => by qemS)) ?_
    refine R.eqv_trans R.exp_zero ?_
    rw [pow_zero]; exact R.eqv_refl _
  | c + 1 => by
    have e : R.Eqv (-R.ofQ (ofInt ((c + 1 : ℕ) : ℤ))) (-R.ofQ (ofInt (c : ℤ)) + -R.ofQ (mq 1)) :=
      RE.eqv [] (e1 := .neg (.const (ofInt ((c + 1 : ℕ) : ℤ))))
        (e2 := .add (.neg (.const (ofInt (c : ℤ)))) (.neg (.const (mq 1)))) fun _ => by qemS
    refine R.eqv_trans (rpow_resp e n) (R.eqv_trans (R.eqv_symm (rpow_mul_eqv _ _ n)) ?_)
    refine R.eqv_trans (R.mul_respects (rpow_neg_nat n c) (rpow_neg_one n)) ?_
    refine R.eqv_trans (R.eqv_symm (ofQ_mulA _ _)) ?_
    rw [pow_succ]
    exact R.eqv_refl _

end Sq

/-! ## 5. Convergence of `L(E, s)` on `Re s > 3/2` -/

section Sharp

open TDLean.Constructive.Q

variable (W : WeierstrassCurve ℤ)

/-- `(m + 1)/(2m)` for `m = 2^t`. -/
def hq (t : ℕ) : Q :=
  ⟨((2 ^ t + 1 : ℕ) : ℤ), 2 * 2 ^ t, Nat.mul_pos (by decide) (Nat.two_pow_pos t)⟩

/-- `Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)` (`= (m+1)/(2m) + 1 + 1/(j+1)`, `m = 2^t`). -/
abbrev ZSharp (t j : ℕ) (s : Cx) : Prop :=
  R.Le (R.ofQ (hq t) + R.ofQ 1 + R.ofQ (invSucc j)) s.re

/-- The constant `K_m` as a natural number. -/
def KmN (m : ℕ) : ℕ := ((2 * (2 * m)) ^ (2 * m)) ^ (4 ^ m)

theorem Km_eq (m : ℕ) : Km m = (KmN m : ℤ) := by unfold Km Bm KmN; push_cast; rfl

macro "qhq" : tactic => `(tactic| (simp only [RE.ev, hq]; unfold Q.Eqv; simp only [add_num, add_den,
  neg_num, neg_den, mul_num, mul_den, invSucc, mq, ofInt, show (0 : Q).num = 0 from rfl,
  show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl])
  <;> push_cast <;> ring)

/-- The exponents: `2m·(1 + 1/(j+1)) ≤ −(m+1) + 2m·σ`. -/
theorem exp_cmp (t j : ℕ) {s : Cx} (hs : ZSharp t j s) :
    R.Le (R.ofQ (ofInt (2 ^ (t + 1))) * (R.ofQ 1 + R.ofQ (invSucc j)))
      (-R.ofQ (ofInt ((2 ^ t + 1 : ℕ) : ℤ)) + R.ofQ (ofInt (2 ^ (t + 1))) * s.re) := by
  have h2m : R.Le (R.ofQ 0) (R.ofQ (ofInt (2 ^ (t + 1)))) :=
    R.ofQ_le (ofInt_le (p := 0) (Int.pow_nonneg (by decide)))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' h2m hs))
  exact RE.eqv [] (e1 := .mul (.const (ofInt (2 ^ (t + 1)))) (.add (.const 1) (.const (invSucc j))))
    (e2 := .add (.neg (.const (ofInt ((2 ^ t + 1 : ℕ) : ℤ))))
      (.mul (.const (ofInt (2 ^ (t + 1)))) (.add (.add (.const (hq t)) (.const 1))
        (.const (invSucc j))))) fun _ => by qhq

/-- **`|A(n+1)| (n+1)^{−σ} ≤ K_m (n+1)^{−1−1/(j+1)}`**, by comparing `2m`-th powers. -/
theorem key_bound_gen (A : ℕ → ℤ) (t j : ℕ)
    (hA : ∀ n : ℕ, (A (n + 1) ^ 2) ^ (2 ^ t) ≤ Km (2 ^ t) * ((n + 1 : ℕ) : ℤ) ^ (2 ^ t + 1))
    {s : Cx} (hs : ZSharp t j s) (n : ℕ) :
    R.Le (R.ofQ (ofInt ((A (n + 1)).natAbs : ℤ)) * R.rpowNeg s.re n)
      (R.ofQ (ofInt (Km (2 ^ t))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) := by
  set m := 2 ^ t
  set a := A (n + 1)
  set K := Km m
  have hK1 : 1 ≤ K := one_le_pow' (one_le_Bm m) _
  have hm2 : 2 ^ (t + 1) = 2 * m := by rw [pow_succ]; ring
  -- the integer comparison `|a|^{2m} ≤ K^{2m} N^{m+1}`
  have hint : (a.natAbs : ℤ) ^ (2 ^ (t + 1)) ≤ K ^ (2 ^ (t + 1)) * ((n : ℤ) + 1) ^ (2 ^ t + 1) := by
    have h := hA n
    have e1 : (a.natAbs : ℤ) ^ (2 ^ (t + 1)) = (a ^ 2) ^ m := by
      rw [hm2, _root_.pow_mul, Int.natAbs_sq]
    have hKK : K ≤ K ^ (2 ^ (t + 1)) := by
      have := pow_le_pow_right' hK1 (show 1 ≤ 2 ^ (t + 1) from Nat.one_le_two_pow)
      rwa [pow_one] at this
    have hN : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ (2 ^ t + 1) := Int.pow_nonneg (by omega)
    rw [e1]
    refine Int.le_trans h ?_
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl]
    exact Int.mul_le_mul_of_nonneg_right hKK hN
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (ofInt (a.natAbs : ℤ))) := R.ofQ_le (ofInt_nonneg _)
  have hK0 : R.Le (R.ofQ 0) (R.ofQ (ofInt K)) := R.ofQ_le (ofInt_le (p := 0) (by omega))
  refine le_of_sqi_le (t + 1) (R.mul_nonneg hA0 (R.rpow_nonneg _ _))
    (R.mul_nonneg hK0 (R.rpow_nonneg _ _)) ?_
  -- both sides to the power `2m`
  have eL := R.eqv_trans (sqi_mul (t + 1) _ _) (R.mul_respects (sqi_ofInt (t + 1) (a.natAbs : ℤ))
    (sqi_rpow (t + 1) s.re n))
  have eR := R.eqv_trans (sqi_mul (t + 1) _ _) (R.mul_respects (sqi_ofInt (t + 1) K)
    (sqi_rpow (t + 1) (R.ofQ 1 + R.ofQ (invSucc j)) n))
  refine R.le_of_eqv_of_le eL (R.le_of_le_of_eqv ?_ (R.eqv_symm eR))
  set c2 := R.ofQ (ofInt (2 ^ (t + 1)))
  set N1 := R.ofQ (ofInt (((n : ℤ) + 1) ^ (2 ^ t + 1)))
  have hP0 : R.Le (R.ofQ 0) (R.rpowNeg (c2 * s.re) n) := R.rpow_nonneg _ _
  -- `|a|^{2m} ≤ K^{2m} N^{m+1}`
  have s1 : R.Le (R.ofQ (ofInt ((a.natAbs : ℤ) ^ (2 ^ (t + 1)))))
      (R.ofQ (ofInt (K ^ (2 ^ (t + 1)))) * N1) := by
    have q1 : Q.Le (ofInt ((a.natAbs : ℤ) ^ (2 ^ (t + 1))))
        (ofInt (K ^ (2 ^ (t + 1))) * ofInt (((n : ℤ) + 1) ^ (2 ^ t + 1))) := by
      generalize (a.natAbs : ℤ) ^ (2 ^ (t + 1)) = A at hint ⊢
      generalize K ^ (2 ^ (t + 1)) = K2 at hint ⊢
      generalize ((n : ℤ) + 1) ^ (2 ^ t + 1) = Nn at hint ⊢
      unfold Q.Le; simp only [mul_num, mul_den, ofInt]
      rw [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one]; exact hint
    exact R.le_of_le_of_eqv (R.ofQ_le q1) (ofQ_mulA _ _)
  -- `N^{m+1} (n+1)^{−2mσ} = (n+1)^{−(2mσ − (m+1))} ≤ (n+1)^{−2mτ}`
  have s2 : R.Le (N1 * R.rpowNeg (c2 * s.re) n)
      (R.rpowNeg (c2 * (R.ofQ 1 + R.ofQ (invSucc j))) n) := by
    refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (rpow_neg_nat n (2 ^ t + 1)))
      (R.eqv_refl _)) ?_
    refine R.le_of_eqv_of_le (rpow_mul_eqv _ _ n) (R.rpow_anti (exp_cmp t j hs) n)
  have hKq0 : R.Le (R.ofQ 0) (R.ofQ (ofInt (K ^ (2 ^ (t + 1))))) :=
    R.ofQ_le (ofInt_le (p := 0) (Int.pow_nonneg (by omega)))
  have eA : R.Eqv ((R.ofQ (ofInt (K ^ (2 ^ (t + 1)))) * N1) * R.rpowNeg (c2 * s.re) n)
      (R.ofQ (ofInt (K ^ (2 ^ (t + 1)))) * (N1 * R.rpowNeg (c2 * s.re) n)) :=
    RE.eqv [R.ofQ (ofInt (K ^ (2 ^ (t + 1)))), N1, R.rpowNeg (c2 * s.re) n]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by qemS
  exact R.le_trans (R.mul_le_mul_nonneg s1 hP0)
    (R.le_of_eqv_of_le eA (R.mul_le_mul_left' hKq0 s2))


theorem key_bound (t j : ℕ) {s : Cx} (hs : ZSharp t j s) (n : ℕ) :
    R.Le (R.ofQ (ofInt ((aN W (n + 1)).natAbs : ℤ)) * R.rpowNeg s.re n)
      (R.ofQ (ofInt (Km (2 ^ t))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) :=
  key_bound_gen (aN W) t j (fun n => aN_pow_le W _ (Nat.succ_pos n)) hs n

/-- The `DBound` for any integer coefficients with the divisor bound. -/
theorem dbound_gen (A : ℕ → ℤ) (t j : ℕ)
    (hA : ∀ n : ℕ, (A (n + 1) ^ 2) ^ (2 ^ t) ≤ Km (2 ^ t) * ((n + 1 : ℕ) : ℤ) ^ (2 ^ t + 1))
    {s : Cx} (hs : ZSharp t j s) :
    DBound (fun n => cxInt (A (n + 1)) * npow s n) (2 * KmN (2 ^ t)) j := fun n => by
  set Aq := R.ofQ (ofInt ((A (n + 1)).natAbs : ℤ))
  set rs := R.rpowNeg s.re n
  set rt := R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n
  have hAq : R.Le (norm (cxInt (A (n + 1)))) Aq :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _))
  have hA0 : R.Le (R.ofQ 0) Aq := R.ofQ_le (ofInt_nonneg _)
  have h1 : R.Le (norm (cxInt (A (n + 1)) * npow s n)) (Aq * (R.ofQ (mq 2) * rs)) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hAq (norm_npow_le s n) hA0 (norm_nonneg _))
  have hk := key_bound_gen A t j hA hs n
  rw [Km_eq] at hk
  have e1 : R.Eqv (Aq * (R.ofQ (mq 2) * rs)) (R.ofQ (mq 2) * (Aq * rs)) :=
    RE.eqv [Aq, rs] (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun _ => by qemS
  have e2 : R.Eqv (R.ofQ (mq 2) * (R.ofQ (ofInt (KmN (2 ^ t) : ℤ)) * rt))
      (R.ofQ (mq (2 * KmN (2 ^ t))) * rt) :=
    RE.eqv [rt] (e1 := .mul (.const (mq 2)) (.mul (.const (ofInt (KmN (2 ^ t) : ℤ))) (.var 0)))
      (e2 := .mul (.const (mq (2 * KmN (2 ^ t)))) (.var 0)) fun _ => by qemS
  exact R.le_trans h1 (R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hk) e2))

/-- **The terms of `L(E, s)` are dominated by `2K_m (n+1)^{−1−1/(j+1)}` on
`Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`.** Absolute convergence, in the tower's `DBound` form. -/
theorem lT_dbound_sharp (t j : ℕ) {s : Cx} (hs : ZSharp t j s) :
    DBound (lT W s) (2 * KmN (2 ^ t)) j :=
  dbound_gen (aN W) t j (fun n => aN_pow_le W _ (Nat.succ_pos n)) hs

/-- **`L(E, s)` on `Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`**, choice-free, with explicit modulus. -/
def Lsharp (t j : ℕ) {s : Cx} (hs : ZSharp t j s) : Cx := dLim (lT W s) (lT_dbound_sharp W t j hs)

theorem Lsharp_spec (t j : ℕ) {s : Cx} (hs : ZSharp t j s) (k N : ℕ)
    (hN : dμ (2 * KmN (2 ^ t)) j k ≤ N) :
    R.Le (norm (dsum (lT W s) N + -Lsharp W t j hs)) (R.ofQ (invSucc k + invSucc k)) :=
  dLim_spec (lT_dbound_sharp W t j hs) k N hN

end Sharp

end TDLean.Millennium.BSD.CF

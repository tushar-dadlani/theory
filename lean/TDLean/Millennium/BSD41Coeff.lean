import TDLean.Millennium.BSD41Recip
import TDLean.Millennium.BSD800Coeff

/-!
# BSD (rank 2, `y² = x³ − 1681x`): the coefficients are the `χ₄₁`-twist of those of `y² = x³ − x`

`W41 = y² = x³ − 1681x` (conductor `53792 = 2⁵ · 41²`, `Δ = 2⁶ · 41⁶`) is the quadratic twist of
`W32 = y² = x³ − x` by `χ₄₁ = (·/41)` (substitute `x = 41u`). Choice-free:

* `ap_W41_phi`: `a_p(W41) = −φ(−1681)` (the Jacobsthal sum of `BSDGaussJac`), and `φ(−1681) =
  φ(−1·41²) = (41/p) φ(−1)` (`phi_scale`), so `a_p(W41) = (41/p) a_p(W32)` for `p ∤ 82`;
* **`ap_W41`**: `a_p(W41) = χ₄₁(p) a_p(W32)` at **every** prime `p`, by quadratic reciprocity for
  `41` (`leg_41`), with `p = 2` (`a_2 = 0` for both) and `p = 41` (`a_41(W41) = 0`, `χ₄₁(41) = 0`)
  computed;
* **`apk_W41`**: `a_{pᵏ}(W41) = χ₄₁(p)ᵏ a_{pᵏ}(W32)` (good primes: `χ₄₁(p)² = 1` in the
  recursion; `p = 2, 41`: both bad resp. `χ₄₁(41) = 0`);
* **`aN_W41`**: `aₙ(W41) = χ₄₁(n) aₙ(W32)` for all `n ≥ 1` (`mulN_mul`, and `mulN_chi41`).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph

/-- `y² = x³ − 1681x`, conductor `53792`, the twist of `W32` by `χ₄₁`. -/
def W41 : WeierstrassCurve ℤ := ⟨0, 0, 0, -1681, 0⟩

/-- `Δ(W41) = 2⁶ · 41⁶`. -/
theorem W41_disc : W41.Δ = 304006671424 := by decide

/-! ## 1. `a_p` -/

theorem cntY_W41 (p : ℕ) (x : ℤ) : cntY W41 p x = sqc p (x ^ 3 - 1681 * x) :=
  sumN_congr p fun Y _ => by
    congr 2; simp only [eqnZ, W41]; ring

theorem ap_W41_phi (p : ℕ) : apZ W41 p = -phi p (-1681) := by
  have hc : (cntW W41 p : ℤ) = sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - 1681 * x) : ℤ)) p := by
    rw [sumZ_cast (fun x => sqc p ((x : ℤ) ^ 3 - 1681 * x))]
    exact congrArg _ (sumN_congr p fun x _ => cntY_W41 p x)
  have e : sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - 1681 * x) : ℤ)) p
      = sumZ (fun _ => (1 : ℤ)) p + phi p (-1681) := by
    unfold phi
    rw [← sumZ_add]
    refine sumZ_congr p fun x _ => ?_
    unfold leg
    rw [show (x : ℤ) * ((x : ℤ) ^ 2 + -1681) = (x : ℤ) ^ 3 - 1681 * x by ring]
    ring
  unfold apZ
  rw [hc, e, sumZ_const, Int.mul_one]
  ring

theorem ap_W41_two : apZ W41 2 = 0 := by decide
theorem ap_W41_41 : apZ W41 41 = 0 := by decide +kernel

theorem no_div41 : ∀ d, d < 41 → 2 ≤ d → ¬ d ∣ 41 := by decide

/-- A prime dividing `41` is `41`. -/
theorem eq_41_of_dvd {p : ℕ} (hp : IsPrime p) (h : (p : ℤ) ∣ 41) : p = 41 := by
  have h' : p ∣ 41 := Int.ofNat_dvd.mp h
  have hle : p ≤ 41 := Nat.le_of_dvd (by decide) h'
  by_cases e : p = 41
  · exact e
  · exact absurd h' (no_div41 p (by omega) hp.1)

theorem not_dvd_41 {p : ℕ} (hp : IsPrime p) (h41 : p ≠ 41) : ¬ (p : ℤ) ∣ 41 :=
  fun h => h41 (eq_41_of_dvd hp h)

/-- **`a_p(W41) = χ₄₁(p) a_p(W32)` at every prime `p`.** -/
theorem ap_W41 {p : ℕ} (hp : IsPrime p) : apZ W41 p = chi41 p * apZ W32 p := by
  by_cases h2 : p = 2
  · subst h2; rw [ap_W41_two, ap_W32_two]; rfl
  by_cases h41 : p = 41
  · subst h41; rw [ap_W41_41]; rfl
  have h3 : 3 ≤ p := by have := hp.1; omega
  have e := phi_scale hp h3 (-1) 41 (not_dvd_41 hp h41)
  rw [show (-1 : ℤ) * 41 ^ 2 = -1681 by decide, leg_41 hp h2 h41] at e
  rw [ap_W41_phi, ap_eq_phi hp, e]
  ring

/-! ## 2. `a_{pᵏ}` -/

theorem good_W41 {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h41 : p ≠ 41) : goodZ W41 p = true := by
  rw [goodZ_iff, W41_disc, show (304006671424 : ℤ) = 2 ^ 6 * 41 ^ 6 by decide]
  intro h
  rcases zdvd_mul hp _ _ h with h' | h'
  · exact dvd_two_pow hp (not_dvd_two hp h2) 6 h'
  · exact dvd_two_pow hp (not_dvd_41 hp h41) 6 h'

theorem bad_W41_two : (2 : ℤ) ∣ W41.Δ := ⟨152003335712, by rw [W41_disc]; decide⟩
theorem bad_W41_41 : (41 : ℤ) ∣ W41.Δ := ⟨7414796864, by rw [W41_disc]; decide⟩

/-- **`a_{pᵏ}(W41) = χ₄₁(p)ᵏ a_{pᵏ}(W32)` at every prime `p`.** -/
theorem apk_W41 {p : ℕ} (hp : IsPrime p) (k : ℕ) :
    apkZ W41 p k = chi41 p ^ k * apkZ W32 p k := by
  by_cases h2 : p = 2
  · subst h2
    rw [apkZ_bad W41 2 bad_W41_two, apkZ_bad W32 2 bad_W32_two, ap_W41 hp, mul_pow]
  by_cases h41 : p = 41
  · subst h41
    rw [apkZ_bad W41 41 bad_W41_41, ap_W41_41]
    cases k with
    | zero => rfl
    | succ k => rw [show chi41 41 = 0 from rfl, zero_pow (Nat.succ_ne_zero k),
        Int.zero_mul]
  have g1 := good_W41 hp h2 h41
  have g2 := good_W32 hp h2
  have hm : p % 41 ≠ 0 := by
    intro h
    rcases hp.2 41 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · exact absurd h' (by decide)
    · exact h41 h'.symm
  have hχ := chi41_sq hm
  have ha := ap_W41 hp
  have hrec : ∀ (W : WeierstrassCurve ℤ), goodZ W p = true → ∀ k,
      apkZ W p (k + 2) = apZ W p * apkZ W p (k + 1) - p * apkZ W p k := fun W hg k => by
    change apZ W p * apkZ W p (k + 1) - (if goodZ W p then (p : ℤ) else 0) * apkZ W p k = _
    rw [hg]; rfl
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [pow_zero]; rfl
    | 1, _ => change apZ W41 p = chi41 p ^ 1 * apZ W32 p; rw [pow_one]; exact ha
    | k + 2, ih =>
      rw [hrec W41 g1, hrec W32 g2, ih (k + 1) (by omega), ih k (by omega), ha]
      linear_combination (chi41 p ^ k * p * apkZ W32 p k) * hχ

/-! ## 3. `aₙ` -/

theorem zprod_chi41 (f : ℕ → ℕ) : ∀ n, zprod (fun i => chi41 (f i)) n = chi41 (prodTo f n)
  | 0 => rfl
  | n + 1 => by
    show zprod _ n * chi41 (f n) = chi41 (prodTo f n * f n)
    rw [zprod_chi41 f n, chi41_mul]

/-- The multiplicative function with local data `χ₄₁(p)ᵏ` is `χ₄₁`. -/
theorem mulN_chi41 {n : ℕ} (hn : 0 < n) :
    mulN (fun i k => chi41 (nthPrime i) ^ k) n = chi41 n := by
  unfold mulN mulV
  have h := zprod_chi41 (fun i => nthPrime i ^ FactorGraph.exp (ofNat n) i) n
  simp only [chi41_pow] at h
  rw [h, ← eval_eq (ofNat_stage hn), eval_ofNat n hn]

/-- **`aₙ(W41) = χ₄₁(n) aₙ(W32)` for every `n ≥ 1`**: the coefficients of
`L(y² = x³ − 1681x, s)` are the `χ₄₁`-twist of those of `L(y² = x³ − x, s)`. -/
theorem aN_W41 {n : ℕ} (hn : 0 < n) : aN W41 n = chi41 n * aN W32 n := by
  have hc : cW W41 = fun i k => chi41 (nthPrime i) ^ k * cW W32 i k :=
    funext fun i => funext fun k => apk_W41 (isPrime_nth i) k
  unfold aN
  rw [hc, mulN_mul, mulN_chi41 hn]

end TDLean.Millennium.BSD.CF

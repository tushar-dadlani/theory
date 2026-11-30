import TDLean.Millennium.BSD800Recip
import TDLean.Millennium.BSDSeries

/-!
# BSD (rank 1, `y² = x³ − 25x`): the coefficients are the `χ₅`-twist of those of `y² = x³ − x`

`W800 = y² = x³ − 25x` (Cremona 800, `Δ = 2⁶5⁶`) is the quadratic twist of `W32 = y² = x³ − x` by
`χ₅ = (·/5)`. Choice-free:

* `ap_W800_phi`: `a_p(W800) = −φ(−25)` (the Jacobsthal sum of `BSDGaussJac`), and `φ(−25) =
  φ(−1·5²) = (5/p) φ(−1)` (`phi_scale`), so `a_p(W800) = (5/p) a_p(W32)` for `p ∤ 10`;
* **`ap_W800`**: `a_p(W800) = χ₅(p) a_p(W32)` at **every** prime `p`, by quadratic reciprocity for
  `5` (`leg_five`), with `p = 2` (`a_2 = 0` for both) and `p = 5` (`a_5(W800) = 0`, `χ₅(5) = 0`)
  computed;
* **`apk_W800`**: `a_{pᵏ}(W800) = χ₅(p)ᵏ a_{pᵏ}(W32)` (good primes: `χ₅(p)² = 1` in the
  recursion; `p = 2, 5`: both bad resp. `χ₅(5) = 0`);
* **`aN_W800`**: `aₙ(W800) = χ₅(n) aₙ(W32)` for all `n ≥ 1` (`mulN_mul`, and `mulN_chi5`:
  the multiplicative function with local data `χ₅(p)ᵏ` is `χ₅`).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph

/-- `y² = x³ − 25x`, Cremona 800, the twist of `W32` by `χ₅`. -/
def W800 : WeierstrassCurve ℤ := ⟨0, 0, 0, -25, 0⟩

theorem W800_disc : W800.Δ = 1000000 := by decide

theorem W32_disc' : W32.Δ = 64 := by decide

/-! ## 1. `a_p` -/

theorem cntY_W800 (p : ℕ) (x : ℤ) : cntY W800 p x = sqc p (x ^ 3 - 25 * x) :=
  sumN_congr p fun Y _ => by
    congr 2; simp only [eqnZ, W800]; ring

theorem ap_W800_phi (p : ℕ) : apZ W800 p = -phi p (-25) := by
  have hc : (cntW W800 p : ℤ) = sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - 25 * x) : ℤ)) p := by
    rw [sumZ_cast (fun x => sqc p ((x : ℤ) ^ 3 - 25 * x))]
    exact congrArg _ (sumN_congr p fun x _ => cntY_W800 p x)
  have e : sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - 25 * x) : ℤ)) p
      = sumZ (fun _ => (1 : ℤ)) p + phi p (-25) := by
    unfold phi
    rw [← sumZ_add]
    refine sumZ_congr p fun x _ => ?_
    unfold leg
    rw [show (x : ℤ) * ((x : ℤ) ^ 2 + -25) = (x : ℤ) ^ 3 - 25 * x by ring]
    ring
  unfold apZ
  rw [hc, e, sumZ_const, Int.mul_one]
  ring

theorem ap_W800_two : apZ W800 2 = 0 := by decide
theorem ap_W32_two : apZ W32 2 = 0 := by decide
theorem ap_W800_five : apZ W800 5 = 0 := by decide

/-- A prime dividing `5` is `5`. -/
theorem eq_five_of_dvd {p : ℕ} (hp : IsPrime p) (h : (p : ℤ) ∣ 5) : p = 5 := by
  have h' : p ∣ 5 := Int.ofNat_dvd.mp h
  have hle : p ≤ 5 := Nat.le_of_dvd (by decide) h'
  have h2 := hp.1
  match p, hle, h2, h' with
  | 2, _, _, h' => exact absurd h' (by decide)
  | 3, _, _, h' => exact absurd h' (by decide)
  | 4, _, _, h' => exact absurd h' (by decide)
  | 5, _, _, _ => rfl

theorem not_dvd_five {p : ℕ} (hp : IsPrime p) (h5 : p ≠ 5) : ¬ (p : ℤ) ∣ 5 :=
  fun h => h5 (eq_five_of_dvd hp h)

/-- **`a_p(W800) = χ₅(p) a_p(W32)` at every prime `p`.** -/
theorem ap_W800 {p : ℕ} (hp : IsPrime p) : apZ W800 p = chi5 p * apZ W32 p := by
  by_cases h2 : p = 2
  · subst h2; rw [ap_W800_two, ap_W32_two]; rfl
  by_cases h5 : p = 5
  · subst h5; rw [ap_W800_five]; rfl
  have h3 : 3 ≤ p := by have := hp.1; omega
  have e := phi_scale hp h3 (-1) 5 (not_dvd_five hp h5)
  rw [show (-1 : ℤ) * 5 ^ 2 = -25 by decide, leg_five hp h2 h5] at e
  rw [ap_W800_phi, ap_eq_phi hp, e]
  ring

/-! ## 2. `a_{pᵏ}` -/

theorem dvd_two_pow {p : ℕ} (hp : IsPrime p) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    ∀ n : ℕ, ¬ (p : ℤ) ∣ b ^ n
  | 0 => fun h => by
    have := Int.le_of_dvd (by decide) (show (p : ℤ) ∣ 1 by rwa [pow_zero] at h)
    have := hp.1; omega
  | n + 1 => fun h => by
    rw [pow_succ] at h
    rcases zdvd_mul hp _ _ h with h' | h'
    · exact dvd_two_pow hp hb n h'
    · exact hb h'

theorem not_dvd_two {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := fun h => by
  have := Int.le_of_dvd (by decide) h
  have := hp.1; omega

theorem good_W32 {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) : goodZ W32 p = true := by
  rw [goodZ_iff, W32_disc', show (64 : ℤ) = 2 ^ 6 by decide]
  exact dvd_two_pow hp (not_dvd_two hp h2) 6

theorem good_W800 {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h5 : p ≠ 5) : goodZ W800 p = true := by
  rw [goodZ_iff, W800_disc, show (1000000 : ℤ) = 2 ^ 6 * 5 ^ 6 by decide]
  intro h
  rcases zdvd_mul hp _ _ h with h' | h'
  · exact dvd_two_pow hp (not_dvd_two hp h2) 6 h'
  · exact dvd_two_pow hp (not_dvd_five hp h5) 6 h'

theorem bad_W800_two : (2 : ℤ) ∣ W800.Δ := ⟨500000, by rw [W800_disc]; decide⟩
theorem bad_W32_two : (2 : ℤ) ∣ W32.Δ := ⟨32, by rw [W32_disc']; decide⟩
theorem bad_W800_five : (5 : ℤ) ∣ W800.Δ := ⟨200000, by rw [W800_disc]; decide⟩

/-- **`a_{pᵏ}(W800) = χ₅(p)ᵏ a_{pᵏ}(W32)` at every prime `p`.** -/
theorem apk_W800 {p : ℕ} (hp : IsPrime p) (k : ℕ) :
    apkZ W800 p k = chi5 p ^ k * apkZ W32 p k := by
  by_cases h2 : p = 2
  · subst h2
    rw [apkZ_bad W800 2 bad_W800_two, apkZ_bad W32 2 bad_W32_two, ap_W800 hp, mul_pow]
  by_cases h5 : p = 5
  · subst h5
    rw [apkZ_bad W800 5 bad_W800_five, ap_W800_five]
    cases k with
    | zero => rfl
    | succ k => rw [show chi5 5 = 0 from rfl, zero_pow (Nat.succ_ne_zero k),
        Int.zero_mul]
  have g1 := good_W800 hp h2 h5
  have g2 := good_W32 hp h2
  have hm : p % 5 ≠ 0 := by
    intro h
    rcases hp.2 5 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · exact absurd h' (by decide)
    · exact h5 h'.symm
  have hχ := chi5_sq hm
  have ha := ap_W800 hp
  have hrec : ∀ (W : WeierstrassCurve ℤ), goodZ W p = true → ∀ k,
      apkZ W p (k + 2) = apZ W p * apkZ W p (k + 1) - p * apkZ W p k := fun W hg k => by
    change apZ W p * apkZ W p (k + 1) - (if goodZ W p then (p : ℤ) else 0) * apkZ W p k = _
    rw [hg]; rfl
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [pow_zero]; rfl
    | 1, _ => change apZ W800 p = chi5 p ^ 1 * apZ W32 p; rw [pow_one]; exact ha
    | k + 2, ih =>
      rw [hrec W800 g1, hrec W32 g2, ih (k + 1) (by omega), ih k (by omega), ha]
      linear_combination (chi5 p ^ k * p * apkZ W32 p k) * hχ

/-! ## 3. `aₙ` -/

theorem zprod_chi5 (f : ℕ → ℕ) : ∀ n, zprod (fun i => chi5 (f i)) n = chi5 (prodTo f n)
  | 0 => rfl
  | n + 1 => by
    show zprod _ n * chi5 (f n) = chi5 (prodTo f n * f n)
    rw [zprod_chi5 f n, chi5_mul]

/-- The multiplicative function with local data `χ₅(p)ᵏ` is `χ₅`. -/
theorem mulN_chi5 {n : ℕ} (hn : 0 < n) : mulN (fun i k => chi5 (nthPrime i) ^ k) n = chi5 n := by
  unfold mulN mulV
  have h := zprod_chi5 (fun i => nthPrime i ^ FactorGraph.exp (ofNat n) i) n
  simp only [chi5_pow] at h
  rw [h, ← eval_eq (ofNat_stage hn), eval_ofNat n hn]

/-- **`aₙ(W800) = χ₅(n) aₙ(W32)` for every `n ≥ 1`**: the coefficients of `L(y² = x³ − 25x, s)` are
the `χ₅`-twist of those of `L(y² = x³ − x, s)`. -/
theorem aN_W800 {n : ℕ} (hn : 0 < n) : aN W800 n = chi5 n * aN W32 n := by
  have hc : cW W800 = fun i k => chi5 (nthPrime i) ^ k * cW W32 i k :=
    funext fun i => funext fun k => apk_W800 (isPrime_nth i) k
  unfold aN
  rw [hc, mulN_mul, mulN_chi5 hn]

end TDLean.Millennium.BSD.CF


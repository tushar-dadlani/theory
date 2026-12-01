import TDLean.Millennium.BSDpRecip
import TDLean.Millennium.BSD800Coeff

/-!
# BSD family `E_p : y² = x³ − p²x`: the coefficients are the `χ_p`-twist of those of `y² = x³ − x`,
uniform in the odd prime `p`, choice-free

`Wp p = y² = x³ − p²x` (`Δ = 2⁶ p⁶`) is the quadratic twist of `W32 = y² = x³ − x` by
`χ_p = (·/p)`. For every odd prime `p`, symbolically in `p` (no tables):

* `ap_Wp_phi`: `a_q(Wp) = −φ(−p²)` (the Jacobsthal sum of `BSDGaussJac`), and `φ(−p²) = (p/q) φ(−1)`
  (`phi_scale`), so `a_q(Wp) = (p/q) a_q(W32)` for `q ∤ 2p`;
* **`ap_Wp`**: `a_q(Wp) = (q/p) a_q(W32)` at **every** prime `q`: for `q ≡ 3 (mod 4)` both sides
  vanish (`ap_W32_three`), for `q ≡ 1 (mod 4)` quadratic reciprocity `legP_recip`; `q = 2`
  (`a_2 = 0` for both) and `q = p` (`a_p(Wp) = φ(0) = 0`, `(p/p) = 0`);
* `apk_Wp`: `a_{qᵏ}(Wp) = (q/p)ᵏ a_{qᵏ}(W32)`;
* **`aN_Wp`**: `aₙ(Wp) = (n/p) aₙ(W32)` for all `n ≥ 1`, and **`aN_Wp_chiP`**: the same with the
  constructive Euler-criterion symbol `Cx.chiP p (n % p)`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph

/-- `y² = x³ − p²x`, the twist of `W32` by `χ_p`. -/
def Wp (p : ℕ) : WeierstrassCurve ℤ := ⟨0, 0, 0, -((p : ℤ) * p), 0⟩

/-- `Δ(Wp) = 2⁶ p⁶`. -/
theorem Wp_disc (p : ℕ) : (Wp p).Δ = 2 ^ 6 * (p : ℤ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Wp]
  ring

/-! ## 1. `a_q` -/

theorem cntY_Wp (p q : ℕ) (x : ℤ) : cntY (Wp p) q x = sqc q (x ^ 3 - (p : ℤ) ^ 2 * x) :=
  sumN_congr q fun Y _ => by
    congr 2; simp only [eqnZ, Wp]; ring

theorem ap_Wp_phi (p q : ℕ) : apZ (Wp p) q = -phi q (-1 * (p : ℤ) ^ 2) := by
  have hc : (cntW (Wp p) q : ℤ) = sumZ (fun x => (sqc q ((x : ℤ) ^ 3 - (p : ℤ) ^ 2 * x) : ℤ)) q := by
    rw [sumZ_cast (fun x => sqc q ((x : ℤ) ^ 3 - (p : ℤ) ^ 2 * x))]
    exact congrArg _ (sumN_congr q fun x _ => cntY_Wp p q x)
  have e : sumZ (fun x => (sqc q ((x : ℤ) ^ 3 - (p : ℤ) ^ 2 * x) : ℤ)) q
      = sumZ (fun _ => (1 : ℤ)) q + phi q (-1 * (p : ℤ) ^ 2) := by
    unfold phi
    rw [← sumZ_add]
    refine sumZ_congr q fun x _ => ?_
    unfold leg
    rw [show (x : ℤ) * ((x : ℤ) ^ 2 + -1 * (p : ℤ) ^ 2) = (x : ℤ) ^ 3 - (p : ℤ) ^ 2 * x by ring]
    ring
  unfold apZ
  rw [hc, e, sumZ_const, Int.mul_one]
  ring

theorem isPrime_twoP : IsPrime 2 := ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  rcases Nat.lt_or_ge d 2 with h | h
  · rcases Nat.lt_or_ge d 1 with h' | h'
    · have : d = 0 := by omega
      subst this; exact absurd hd (by decide)
    · exact Or.inl (by omega)
  · exact Or.inr (by omega)⟩

/-- `a_2(Wp) = 0` for odd `p`. -/
theorem ap_Wp_two {p : ℕ} (hodd : p % 2 = 1) : apZ (Wp p) 2 = 0 := by
  rw [ap_Wp_phi]
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  show -(sumZ _ 0 + leg 2 ((0 : ℕ) * (((0 : ℕ) : ℤ) ^ 2 + -1 * (p : ℤ) ^ 2))
    + leg 2 ((1 : ℕ) * (((1 : ℕ) : ℤ) ^ 2 + -1 * (p : ℤ) ^ 2))) = 0
  rw [leg_dvd isPrime_twoP ⟨0, by push_cast; ring⟩,
    leg_dvd isPrime_twoP ⟨-2 * (k : ℤ) * (k + 1), by rw [hk]; push_cast; ring⟩]
  rfl

/-- `a_p(Wp) = 0` (additive reduction at `p`). -/
theorem ap_Wp_self {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) : apZ (Wp p) p = 0 := by
  rw [ap_Wp_phi, phi_congr p (c' := 0) ⟨-(p : ℤ), by ring⟩, phi_zero hp h3]
  rfl

/-- **`a_q(Wp) = (q/p) a_q(W32)` at every prime `q`.** -/
theorem ap_Wp {p q : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hq : IsPrime q) :
    apZ (Wp p) q = leg p (q : ℤ) * apZ W32 q := by
  by_cases h2 : q = 2
  · subst h2; rw [ap_Wp_two (prime_odd hp h3), ap_W32_two, Int.mul_zero]
  by_cases hpq : q = p
  · subst hpq; rw [ap_Wp_self hp h3, leg_dvd hp ⟨1, by ring⟩, Int.zero_mul]
  have hq3 : 3 ≤ q := by have := hq.1; omega
  have hnd : ¬ (q : ℤ) ∣ (p : ℤ) := fun h => hpq (eq_of_dvd_primeP hp hq h)
  have e := phi_scale hq hq3 (-1) p hnd
  rw [ap_Wp_phi, e, ap_eq_phi hq]
  have hodd := prime_odd hq hq3
  by_cases h4 : q % 4 = 1
  · rw [legP_recip hp hq h3 h4 (Ne.symm hpq)]
    ring
  · have h43 : q % 4 = 3 := by omega
    have z := ap_W32_three hq h43
    rw [ap_eq_phi hq] at z
    have z' : phi q (-1) = 0 := by omega
    rw [z']
    ring

/-! ## 2. `a_{qᵏ}` -/

theorem good_Wp {p q : ℕ} (hq : IsPrime q) (h2 : q ≠ 2) (hpq : ¬ (q : ℤ) ∣ (p : ℤ)) :
    goodZ (Wp p) q = true := by
  rw [goodZ_iff, Wp_disc]
  intro h
  rcases zdvd_mul hq _ _ h with h' | h'
  · exact dvd_two_pow hq (not_dvd_two hq h2) 6 h'
  · exact dvd_two_pow hq hpq 6 h'

theorem bad_Wp_two (p : ℕ) : (2 : ℤ) ∣ (Wp p).Δ := ⟨32 * (p : ℤ) ^ 6, by rw [Wp_disc]; ring⟩
theorem bad_Wp_self (p : ℕ) : (p : ℤ) ∣ (Wp p).Δ := ⟨64 * (p : ℤ) ^ 5, by rw [Wp_disc]; ring⟩

/-- **`a_{qᵏ}(Wp) = (q/p)ᵏ a_{qᵏ}(W32)` at every prime `q`.** -/
theorem apk_Wp {p q : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hq : IsPrime q) (k : ℕ) :
    apkZ (Wp p) q k = leg p (q : ℤ) ^ k * apkZ W32 q k := by
  by_cases h2 : q = 2
  · subst h2
    rw [apkZ_bad (Wp p) 2 (bad_Wp_two p), apkZ_bad W32 2 bad_W32_two, ap_Wp hp h3 hq, mul_pow]
  by_cases hpq : q = p
  · subst hpq
    rw [apkZ_bad (Wp q) q (bad_Wp_self q), ap_Wp_self hp h3, leg_dvd hp ⟨1, by ring⟩]
    cases k with
    | zero => rfl
    | succ k => rw [zero_pow (Nat.succ_ne_zero k), Int.zero_mul]
  have hnd : ¬ (q : ℤ) ∣ (p : ℤ) := fun h => hpq (eq_of_dvd_primeP hp hq h)
  have hnd' : ¬ (p : ℤ) ∣ (q : ℤ) := fun h => hpq (eq_of_dvd_primeP hq hp h).symm
  have g1 := good_Wp hq h2 hnd
  have g2 := good_W32 hq h2
  have hχ : leg p (q : ℤ) * leg p (q : ℤ) = 1 := by
    rcases leg_unit hp h3 (q : ℤ) hnd' with h | h <;> rw [h] <;> rfl
  have ha := ap_Wp hp h3 hq
  have hrec : ∀ (W : WeierstrassCurve ℤ), goodZ W q = true → ∀ k,
      apkZ W q (k + 2) = apZ W q * apkZ W q (k + 1) - q * apkZ W q k := fun W hg k => by
    change apZ W q * apkZ W q (k + 1) - (if goodZ W q then (q : ℤ) else 0) * apkZ W q k = _
    rw [hg]; rfl
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [pow_zero]; rfl
    | 1, _ => change apZ (Wp p) q = leg p (q : ℤ) ^ 1 * apZ W32 q; rw [pow_one]; exact ha
    | k + 2, ih =>
      rw [hrec (Wp p) g1, hrec W32 g2, ih (k + 1) (by omega), ih k (by omega), ha]
      linear_combination (leg p (q : ℤ) ^ k * q * apkZ W32 q k) * hχ

/-! ## 3. `aₙ` -/

theorem leg_natpow {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (a : ℕ) :
    ∀ k, leg p (((a ^ k : ℕ)) : ℤ) = leg p (a : ℤ) ^ k
  | 0 => by rw [pow_zero, pow_zero, Nat.cast_one, leg_one hp h3]
  | k + 1 => by
    rw [Nat.pow_succ, Nat.cast_mul, leg_mul hp h3, leg_natpow hp h3 a k, pow_succ]

theorem zprod_legP {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (f : ℕ → ℕ) :
    ∀ n, zprod (fun i => leg p ((f i : ℕ) : ℤ)) n = leg p ((prodTo f n : ℕ) : ℤ)
  | 0 => by
    show (1 : ℤ) = leg p ((1 : ℕ) : ℤ)
    rw [Nat.cast_one, leg_one hp h3]
  | n + 1 => by
    show zprod _ n * leg p ((f n : ℕ) : ℤ) = leg p ((prodTo f n * f n : ℕ) : ℤ)
    rw [zprod_legP hp h3 f n, Nat.cast_mul, leg_mul hp h3]

/-- The multiplicative function with local data `(q/p)ᵏ` is `(·/p)`. -/
theorem mulN_legP {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {n : ℕ} (hn : 0 < n) :
    mulN (fun i k => leg p ((nthPrime i : ℕ) : ℤ) ^ k) n = leg p (n : ℤ) := by
  unfold mulN mulV
  have h := zprod_legP hp h3 (fun i => nthPrime i ^ FactorGraph.exp (ofNat n) i) n
  simp only [leg_natpow hp h3] at h
  rw [h, ← eval_eq (ofNat_stage hn), eval_ofNat n hn]

/-- **`aₙ(Wp) = (n/p) aₙ(W32)` for every odd prime `p` and every `n ≥ 1`**: the coefficients of
`L(y² = x³ − p²x, s)` are the `χ_p`-twist of those of `L(y² = x³ − x, s)`. -/
theorem aN_Wp {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {n : ℕ} (hn : 0 < n) :
    aN (Wp p) n = leg p (n : ℤ) * aN W32 n := by
  have hc : cW (Wp p) = fun i k => leg p ((nthPrime i : ℕ) : ℤ) ^ k * cW W32 i k :=
    funext fun i => funext fun k => apk_Wp hp h3 (isPrime_nth i) k
  unfold aN
  rw [hc, mulN_mul, mulN_legP hp h3 hn]

/-- **`aₙ(Wp) = χ_p(n mod p) aₙ(W32)`** with the constructive symbol `Cx.chiP` (Euler's criterion),
for every odd prime `p` and every `n ≥ 1`. -/
theorem aN_Wp_chiP {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {n : ℕ} (hn : 0 < n) :
    aN (Wp p) n = Cx.chiP p (n % p) * aN W32 n := by
  rw [aN_Wp hp h3 hn, leg_chiP hp h3 n]

end TDLean.Millennium.BSD.CF

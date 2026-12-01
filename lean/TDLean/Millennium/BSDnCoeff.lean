import TDLean.Millennium.BSDpThetaQ3
import TDLean.Millennium.BSDpRoot

/-!
# BSD family `E_{pq} : y² = x³ − (pq)²x`: the coefficients are the `χ_{pq}`-twist of those of
`y² = x³ − x`, for distinct odd primes `p, q`, choice-free

`Wp (p * q) = y² = x³ − (pq)²x` is the quadratic twist of `W32` by the Jacobi symbol
`χ_{pq} = (·/p)(·/q)`. Symbolically in `p, q`:

* **`ap_Wpq`**: `a_ℓ(W_{pq}) = (ℓ/p)(ℓ/q) a_ℓ(W32)` at every prime `ℓ` (`ℓ = 2`: both `0`; `ℓ ∈ {p, q}`:
  additive reduction, `a_ℓ = φ(0) = 0`; otherwise `a_ℓ = (pq/ℓ) a_ℓ(W32)` by `phi_scale`, which vanishes for
  `ℓ ≡ 3 mod 4` and equals `(ℓ/p)(ℓ/q) a_ℓ(W32)` for `ℓ ≡ 1 mod 4` by reciprocity `legP_recip`, once per
  prime);
* `apk_Wpq`: `a_{ℓᵏ}(W_{pq}) = ((ℓ/p)(ℓ/q))ᵏ a_{ℓᵏ}(W32)`;
* **`aN_Wpq`**: `aₙ(W_{pq}) = (n/p)(n/q) aₙ(W32)` for all `n ≥ 1`;
* **`cPQ_eq_aN`**: with the constructive Euler-criterion symbols,
  `cPQ p q n = χ_p(n mod p) χ_q(n mod q) aₙ(32a2)` is `aₙ(W_{pq})`;
* `chiPQ_two`, `rootNPQ_eq_one`: for `p ≡ q ≡ 3 (mod 8)`, `χ_{pq}(2) = 1` and `χ_{pq}(−1) = 1`, so the
  expected root number `χ_{pq}(−1) χ_{pq}(2)` of `E_{pq}` is `+1` (`pq ≡ 1 mod 8`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph

theorem odd_mulPQ {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1) : (p * q) % 2 = 1 := by
  rw [Nat.mul_mod, hp, hq]

/-- `a_ℓ(W_{pq}) = 0` at `ℓ = p` (additive reduction). -/
theorem ap_Wpq_left {p q : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) : apZ (Wp (p * q)) p = 0 := by
  rw [ap_Wp_phi, phi_congr p (c' := 0) ⟨-(p : ℤ) * (q : ℤ) ^ 2, by push_cast; ring⟩, phi_zero hp h3]
  rfl

/-- **`a_ℓ(W_{pq}) = (ℓ/p)(ℓ/q) a_ℓ(W32)` at every prime `ℓ`.** -/
theorem ap_Wpq {p q l : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hl : IsPrime l) :
    apZ (Wp (p * q)) l = leg p (l : ℤ) * leg q (l : ℤ) * apZ W32 l := by
  by_cases h2 : l = 2
  · subst h2
    rw [ap_Wp_two (odd_mulPQ (prime_odd hp hp3) (prime_odd hq hq3)), ap_W32_two, Int.mul_zero]
  by_cases hlp : l = p
  · subst hlp; rw [ap_Wpq_left hp hp3, leg_dvd hp ⟨1, by ring⟩, Int.zero_mul, Int.zero_mul]
  by_cases hlq : l = q
  · subst hlq
    rw [Nat.mul_comm, ap_Wpq_left hq hq3, leg_dvd hq ⟨1, by ring⟩, Int.mul_zero, Int.zero_mul]
  have hl3 : 3 ≤ l := by have := hl.1; omega
  have hndp : ¬ (l : ℤ) ∣ (p : ℤ) := fun h => hlp (eq_of_dvd_primeP hp hl h)
  have hndq : ¬ (l : ℤ) ∣ (q : ℤ) := fun h => hlq (eq_of_dvd_primeP hq hl h)
  have hnd : ¬ (l : ℤ) ∣ ((p * q : ℕ) : ℤ) := fun h => by
    rw [Nat.cast_mul] at h
    rcases zdvd_mul hl _ _ h with h' | h'
    · exact hndp h'
    · exact hndq h'
  have e := phi_scale hl hl3 (-1) ((p * q : ℕ) : ℤ) hnd
  rw [ap_Wp_phi, e, ap_eq_phi hl, Nat.cast_mul, leg_mul hl hl3]
  by_cases h4 : l % 4 = 1
  · rw [legP_recip hp hl hp3 h4 (Ne.symm hlp), legP_recip hq hl hq3 h4 (Ne.symm hlq)]
    ring
  · have h43 : l % 4 = 3 := by have := prime_odd hl hl3; omega
    have z := ap_W32_three hl h43
    rw [ap_eq_phi hl] at z
    have z' : phi l (-1) = 0 := by omega
    rw [z']
    ring

/-- **`a_{ℓᵏ}(W_{pq}) = ((ℓ/p)(ℓ/q))ᵏ a_{ℓᵏ}(W32)` at every prime `ℓ`.** -/
theorem apk_Wpq {p q l : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hl : IsPrime l) (k : ℕ) :
    apkZ (Wp (p * q)) l k = (leg p (l : ℤ) * leg q (l : ℤ)) ^ k * apkZ W32 l k := by
  have ha := ap_Wpq hp hq hp3 hq3 hl
  by_cases h2 : l = 2
  · subst h2
    rw [apkZ_bad (Wp (p * q)) 2 (bad_Wp_two (p * q)), apkZ_bad W32 2 bad_W32_two, ha, mul_pow]
  by_cases hbad : (l : ℤ) ∣ (Wp (p * q)).Δ
  · rw [apkZ_bad (Wp (p * q)) l hbad, ha]
    -- `l ∣ 2⁶(pq)⁶`, `l ≠ 2`, so `l ∈ {p, q}` and the symbol vanishes
    have hz : leg p (l : ℤ) * leg q (l : ℤ) = 0 := by
      rw [Wp_disc] at hbad
      rcases zdvd_mul hl _ _ hbad with h' | h'
      · exact absurd h' (dvd_two_pow hl (not_dvd_two hl h2) 6)
      · have h'' : (l : ℤ) ∣ ((p : ℤ) * q) ^ 6 := by rw [← Nat.cast_mul]; exact h'
        have hpq : (l : ℤ) ∣ (p : ℤ) * q := by
          by_cases hd : (l : ℤ) ∣ (p : ℤ) * q
          · exact hd
          · exact absurd h'' (dvd_two_pow hl hd 6)
        rcases zdvd_mul hl _ _ hpq with h3 | h3
        · rw [eq_of_dvd_primeP hp hl h3, leg_dvd hp ⟨1, by ring⟩, Int.zero_mul]
        · rw [eq_of_dvd_primeP hq hl h3, leg_dvd hq ⟨1, by ring⟩, Int.mul_zero]
    rw [hz, Int.zero_mul]
    cases k with
    | zero => rfl
    | succ k => rw [zero_pow (Nat.succ_ne_zero k), Int.zero_mul]
  have g1 : goodZ (Wp (p * q)) l = true := by rw [goodZ_iff]; exact hbad
  have g2 := good_W32 hl h2
  have hrec : ∀ (W : WeierstrassCurve ℤ), goodZ W l = true → ∀ k,
      apkZ W l (k + 2) = apZ W l * apkZ W l (k + 1) - l * apkZ W l k := fun W hg k => by
    change apZ W l * apkZ W l (k + 1) - (if goodZ W l then (l : ℤ) else 0) * apkZ W l k = _
    rw [hg]; rfl
  have hχ : (leg p (l : ℤ) * leg q (l : ℤ)) * (leg p (l : ℤ) * leg q (l : ℤ)) = 1 := by
    have hl3 : 3 ≤ l := by have := hl.1; omega
    have hp' : ¬ (p : ℤ) ∣ (l : ℤ) := fun h => hbad (by
      rw [eq_of_dvd_primeP hl hp h]
      exact ⟨2 ^ 6 * (l : ℤ) ^ 5 * (q : ℤ) ^ 6, by rw [Wp_disc]; push_cast; ring⟩)
    have hq' : ¬ (q : ℤ) ∣ (l : ℤ) := fun h => hbad (by
      rw [eq_of_dvd_primeP hl hq h]
      exact ⟨2 ^ 6 * (p : ℤ) ^ 6 * (l : ℤ) ^ 5, by rw [Wp_disc]; push_cast; ring⟩)
    rcases leg_unit hp hp3 (l : ℤ) hp' with h | h <;>
      rcases leg_unit hq hq3 (l : ℤ) hq' with h' | h' <;> rw [h, h'] <;> rfl
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [pow_zero]; rfl
    | 1, _ =>
      change apZ (Wp (p * q)) l = (leg p (l : ℤ) * leg q (l : ℤ)) ^ 1 * apZ W32 l
      rw [pow_one]; exact ha
    | k + 2, ih =>
      rw [hrec (Wp (p * q)) g1, hrec W32 g2, ih (k + 1) (by omega), ih k (by omega), ha]
      linear_combination ((leg p (l : ℤ) * leg q (l : ℤ)) ^ k * l * apkZ W32 l k) * hχ

/-- **`aₙ(W_{pq}) = (n/p)(n/q) aₙ(W32)` for distinct odd primes `p, q` and every `n ≥ 1`.** -/
theorem aN_Wpq {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) {n : ℕ}
    (hn : 0 < n) : aN (Wp (p * q)) n = leg p (n : ℤ) * leg q (n : ℤ) * aN W32 n := by
  have hc : cW (Wp (p * q)) = fun i k => (leg p ((nthPrime i : ℕ) : ℤ) ^ k *
      leg q ((nthPrime i : ℕ) : ℤ) ^ k) * cW W32 i k :=
    funext fun i => funext fun k => by
      rw [← mul_pow]; exact apk_Wpq hp hq hp3 hq3 (isPrime_nth i) k
  unfold aN
  rw [hc, mulN_mul, mulN_mul, mulN_legP hp hp3 hn, mulN_legP hq hq3 hn]

/-- The constructive coefficient `χ_p(n mod p) χ_q(n mod q) aₙ(32a2)`. -/
def cPQ (p q n : ℕ) : ℤ := chiP p (n % p) * chiP q (n % q) * aN W32 n

/-- **`cPQ p q (m+1) = aₘ₊₁(y² = x³ − (pq)²x)`** for distinct odd primes `p, q`. -/
theorem cPQ_eq_aN {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (m : ℕ) :
    cPQ p q (m + 1) = aN (Wp (p * q)) (m + 1) := by
  unfold cPQ
  rw [aN_Wpq hp hq hp3 hq3 (Nat.succ_pos m), leg_chiP hp hp3, leg_chiP hq hq3]

/-! ## The root number is `+1` -/

/-- `χ_p(2) χ_q(2) = 1` for `p ≡ q ≡ 3 (mod 8)`. -/
theorem chiPQ_two {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) :
    chiP p 2 * chiP q 2 = 1 := by
  rw [MCx.chiP_two_mod8 hp (by omega), MCx.chiP_two_mod8 hq (by omega), if_neg (by omega),
    if_neg (by omega)]
  rfl

/-- `χ_p(−1) χ_q(−1) = sgnP p · sgnP q = 1` for `p ≡ q ≡ 3 (mod 4)`. -/
theorem chiPQ_neg_one {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) :
    chiP p (p - 1) * chiP q (q - 1) = 1 := by
  rw [MCx.chiP_neg_one hp (by omega), MCx.chiP_neg_one hq (by omega)]
  unfold sgnP
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

/-- **The root number of `E_{pq}`, `χ_{pq}(−1) χ_{pq}(2)`, is `+1`** for `p ≡ q ≡ 3 (mod 8)`. -/
theorem rootNPQ_eq_one {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) :
    (chiP p (p - 1) * chiP q (q - 1)) * (chiP p 2 * chiP q 2) = 1 := by
  rw [chiPQ_neg_one hp hq (by omega) (by omega), chiPQ_two hp hq hp8 hq8]
  rfl

end TDLean.Millennium.BSD.CF


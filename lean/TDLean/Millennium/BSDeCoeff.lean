import TDLean.Millennium.BSDnCoeff

/-!
# BSD family `E_{2m} : y² = x³ − (2m)²x`: the coefficients are the `χ₈χ_m`-twist of those of
`y² = x³ − x`, choice-free

`Wp (2m) = y² = x³ − (2m)²x` is the quadratic twist of `W32` by `(2m/·)`; at odd primes `ℓ ∤ m`,
`(2m/ℓ) = (2/ℓ)(m/ℓ)` with `(2/ℓ) = χ₈(ℓ)` (`χ₈ = 1` on `±1 mod 8`, `−1` on `±3 mod 8`, the second
supplement `MCx.leg_two_mod8`). For any completely multiplicative `χ_m` with `χ_m(ℓ) = (m/ℓ)` at good
odd primes and `χ_m(ℓ) = 0` at `ℓ ∣ m` (`TwistE m χ_m`):

* **`ap_W2m`**: `a_ℓ(W_{2m}) = χ₈(ℓ) χ_m(ℓ) a_ℓ(W32)` at every prime `ℓ` (`ℓ = 2`: both `0`, `ap_Wp_two_even`;
  `ℓ ∣ m`: additive, `φ(0) = 0`; otherwise `phi_scale`);
* `apk_W2m`, **`aN_W2m`**: `aₙ(W_{2m}) = χ₈(n) χ_m(n) aₙ(W32)` for all `n ≥ 1`;
* `twist_p`, `twist_pq`: `χ_p = (·/p)` for a prime `p ≡ 1 (mod 4)`, and `χ_p χ_q` (reciprocity
  `legP_recip`), so **`aN_W2p`**, **`aN_W2pq`**;
* `c2P p n = χ₈(n) χ_p(n mod p) aₙ(32a2)` and `c2PQ p q n = χ₈(n) χ_p χ_q aₙ(32a2)`: **`c2P_eq_aN`**,
  **`c2PQ_eq_aN`**.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph

/-! ## The character `χ₈ = (2/·)` -/

/-- `χ₈` on residues mod 8. -/
def chi8r (r : ℕ) : ℤ := if r = 1 ∨ r = 7 then 1 else if r = 3 ∨ r = 5 then -1 else 0

/-- **`χ₈(n) = (2/n)`**: `1` for `n ≡ ±1`, `−1` for `n ≡ ±3 (mod 8)`, `0` for even `n`. -/
def chi8 (n : ℕ) : ℤ := chi8r (n % 8)

theorem chi8r_mul : ∀ x, x < 8 → ∀ y, y < 8 → chi8r ((x * y) % 8) = chi8r x * chi8r y := by decide

theorem chi8_mul (a b : ℕ) : chi8 (a * b) = chi8 a * chi8 b := by
  unfold chi8
  rw [Nat.mul_mod]
  exact chi8r_mul _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))

theorem chi8_one : chi8 1 = 1 := rfl
theorem chi8_two : chi8 2 = 0 := rfl

theorem chi8_sq_odd {n : ℕ} (h : n % 2 = 1) : chi8 n * chi8 n = 1 := by
  unfold chi8 chi8r
  have h8 : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : (n % 8) % 2 = 1 := by omega
  generalize n % 8 = r at h8 h2
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r
  · exact absurd h2 (by decide)
  · rfl
  · exact absurd h2 (by decide)
  · rfl
  · exact absurd h2 (by decide)
  · rfl
  · exact absurd h2 (by decide)
  · rfl
  · exact absurd h8 (by omega)

/-- **The second supplement as `χ₈`**: `(2/ℓ) = χ₈(ℓ)` for an odd prime `ℓ`. -/
theorem leg_two_chi8 {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) : leg l 2 = chi8 l := by
  rw [MCx.leg_two_mod8 hl h3]
  unfold chi8 chi8r
  have hodd := prime_odd hl h3
  by_cases h1 : l % 8 = 1 ∨ l % 8 = 7
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_pos (by omega)]

/-! ## Multiplicative functions -/

theorem zprod_chiE (χ : ℕ → ℤ) (h1 : χ 1 = 1) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (f : ℕ → ℕ) :
    ∀ n, zprod (fun i => χ (f i)) n = χ (prodTo f n)
  | 0 => by show (1 : ℤ) = χ 1; rw [h1]
  | n + 1 => by
    show zprod _ n * χ (f n) = χ (prodTo f n * f n)
    rw [zprod_chiE χ h1 hmul f n, hmul]

theorem chi_natpowE (χ : ℕ → ℤ) (h1 : χ 1 = 1) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (a : ℕ) :
    ∀ k, χ (a ^ k) = χ a ^ k
  | 0 => by rw [pow_zero, pow_zero, h1]
  | k + 1 => by rw [Nat.pow_succ, hmul, chi_natpowE χ h1 hmul a k, pow_succ]

/-- The multiplicative function with local data `χ(ℓ)ᵏ` is `χ`, for completely multiplicative `χ`. -/
theorem mulN_chiE (χ : ℕ → ℤ) (h1 : χ 1 = 1) (hmul : ∀ a b, χ (a * b) = χ a * χ b) {n : ℕ}
    (hn : 0 < n) : mulN (fun i k => χ (nthPrime i) ^ k) n = χ n := by
  unfold mulN mulV
  have h := zprod_chiE χ h1 hmul (fun i => nthPrime i ^ FactorGraph.exp (ofNat n) i) n
  simp only [chi_natpowE χ h1 hmul] at h
  rw [h, ← eval_eq (ofNat_stage hn), eval_ofNat n hn]

/-! ## The twist -/

/-- The data of the twist by `(m/·)`: a completely multiplicative `χ_m`, `0` at the primes of `m`, `(m/ℓ)`
at the other odd primes. -/
structure TwistE (m : ℕ) (χ : ℕ → ℤ) : Prop where
  odd : m % 2 = 1
  one : χ 1 = 1
  mul : ∀ a b, χ (a * b) = χ a * χ b
  bad : ∀ l, IsPrime l → (l : ℤ) ∣ (m : ℤ) → χ l = 0
  good : ∀ l, IsPrime l → 3 ≤ l → ¬ (l : ℤ) ∣ (m : ℤ) → leg l (m : ℤ) = χ l

/-- `a₂(W_N) = 0` for even `N` (and for odd `N`, `ap_Wp_two`). -/
theorem ap_Wp_two_even {N : ℕ} (hev : N % 2 = 0) : apZ (Wp N) 2 = 0 := by
  rw [ap_Wp_phi]
  obtain ⟨k, hk⟩ : ∃ k, N = 2 * k := ⟨N / 2, by omega⟩
  show -(sumZ _ 0 + leg 2 ((0 : ℕ) * (((0 : ℕ) : ℤ) ^ 2 + -1 * (N : ℤ) ^ 2))
    + leg 2 ((1 : ℕ) * (((1 : ℕ) : ℤ) ^ 2 + -1 * (N : ℤ) ^ 2))) = 0
  rw [leg_dvd isPrime_twoP ⟨0, by push_cast; ring⟩]
  have e : leg 2 ((1 : ℕ) * (((1 : ℕ) : ℤ) ^ 2 + -1 * (N : ℤ) ^ 2)) = leg 2 1 :=
    leg_congr 2 ⟨-2 * (k : ℤ) ^ 2, by rw [hk]; push_cast; ring⟩
  rw [e, show leg 2 1 = 0 by decide]
  rfl

section Twist

variable {m : ℕ} {χ : ℕ → ℤ} (hT : TwistE m χ)
include hT

theorem m_pos : 0 < m := by have := hT.odd; omega

omit hT in
/-- `l ∣ Δ(W_{2m}) = 2¹²m⁶` for an odd prime `l` forces `l ∣ m`. -/
theorem bad_W2m {l : ℕ} (hl : IsPrime l) (h2 : l ≠ 2) (h : (l : ℤ) ∣ (Wp (2 * m)).Δ) :
    (l : ℤ) ∣ (m : ℤ) := by
  rw [Wp_disc] at h
  rcases zdvd_mul hl _ _ h with h' | h'
  · exact absurd h' (dvd_two_pow hl (not_dvd_two hl h2) 6)
  · have h'' : (l : ℤ) ∣ (2 * (m : ℤ)) ^ 6 := by rw [← show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring]; exact h'
    by_contra hd
    have hd2 : ¬ (l : ℤ) ∣ 2 * (m : ℤ) := fun h3 => by
      rcases zdvd_mul hl _ _ h3 with h4 | h4
      · exact not_dvd_two hl h2 h4
      · exact hd h4
    exact dvd_two_pow hl hd2 6 h''

/-- **`a_ℓ(W_{2m}) = χ₈(ℓ) χ_m(ℓ) a_ℓ(W32)` at every prime `ℓ`.** -/
theorem ap_W2m {l : ℕ} (hl : IsPrime l) : apZ (Wp (2 * m)) l = chi8 l * χ l * apZ W32 l := by
  by_cases h2 : l = 2
  · subst h2
    rw [ap_Wp_two_even (by omega), chi8_two, Int.zero_mul, Int.zero_mul]
  have hl3 : 3 ≤ l := by have := hl.1; omega
  by_cases hlm : (l : ℤ) ∣ (m : ℤ)
  · obtain ⟨c, hc⟩ := hlm
    rw [ap_Wp_phi, phi_congr l (c' := 0) ⟨-4 * (l : ℤ) * c ^ 2, by push_cast; rw [hc]; ring⟩, phi_zero hl hl3,
      hT.bad l hl ⟨c, hc⟩, Int.mul_zero, Int.zero_mul]
    rfl
  have hnd : ¬ (l : ℤ) ∣ ((2 * m : ℕ) : ℤ) := fun h => by
    rw [show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring] at h
    rcases zdvd_mul hl _ _ h with h' | h'
    · exact not_dvd_two hl h2 h'
    · exact hlm h'
  have e := phi_scale hl hl3 (-1) ((2 * m : ℕ) : ℤ) hnd
  rw [ap_Wp_phi, e, ap_eq_phi hl, show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring,
    leg_mul hl hl3, leg_two_chi8 hl hl3, hT.good l hl hl3 hlm]
  ring

/-- **`a_{ℓᵏ}(W_{2m}) = (χ₈(ℓ)χ_m(ℓ))ᵏ a_{ℓᵏ}(W32)` at every prime `ℓ`.** -/
theorem apk_W2m {l : ℕ} (hl : IsPrime l) (k : ℕ) :
    apkZ (Wp (2 * m)) l k = (chi8 l * χ l) ^ k * apkZ W32 l k := by
  have ha := ap_W2m hT hl
  by_cases h2 : l = 2
  · subst h2
    rw [apkZ_bad (Wp (2 * m)) 2 (bad_Wp_two (2 * m)), apkZ_bad W32 2 bad_W32_two, ha, mul_pow]
  by_cases hbad : (l : ℤ) ∣ (Wp (2 * m)).Δ
  · rw [apkZ_bad (Wp (2 * m)) l hbad, ha]
    have hz : chi8 l * χ l = 0 := by rw [hT.bad l hl (bad_W2m hl h2 hbad), Int.mul_zero]
    rw [hz, Int.zero_mul]
    cases k with
    | zero => rfl
    | succ k => rw [zero_pow (Nat.succ_ne_zero k), Int.zero_mul]
  have g1 : goodZ (Wp (2 * m)) l = true := by rw [goodZ_iff]; exact hbad
  have g2 := good_W32 hl h2
  have hrec : ∀ (W : WeierstrassCurve ℤ), goodZ W l = true → ∀ k,
      apkZ W l (k + 2) = apZ W l * apkZ W l (k + 1) - l * apkZ W l k := fun W hg k => by
    change apZ W l * apkZ W l (k + 1) - (if goodZ W l then (l : ℤ) else 0) * apkZ W l k = _
    rw [hg]; rfl
  have hl3 : 3 ≤ l := by have := hl.1; omega
  have hlm : ¬ (l : ℤ) ∣ (m : ℤ) := fun ⟨c, hc⟩ => hbad ⟨2 ^ 12 * (l : ℤ) ^ 5 * c ^ 6, by
    rw [Wp_disc]; push_cast; rw [hc]; ring⟩
  have hχ : (chi8 l * χ l) * (chi8 l * χ l) = 1 := by
    have h8 := chi8_sq_odd (prime_odd hl hl3)
    have hm : χ l * χ l = 1 := by
      rw [← hT.good l hl hl3 hlm]
      rcases leg_unit hl hl3 (m : ℤ) hlm with h | h <;> rw [h] <;> rfl
    calc (chi8 l * χ l) * (chi8 l * χ l) = (chi8 l * chi8 l) * (χ l * χ l) := by ring
      _ = 1 := by rw [h8, hm]; rfl
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [pow_zero]; rfl
    | 1, _ =>
      change apZ (Wp (2 * m)) l = (chi8 l * χ l) ^ 1 * apZ W32 l
      rw [pow_one]; exact ha
    | k + 2, ih =>
      rw [hrec (Wp (2 * m)) g1, hrec W32 g2, ih (k + 1) (by omega), ih k (by omega), ha]
      linear_combination ((chi8 l * χ l) ^ k * l * apkZ W32 l k) * hχ

/-- **`aₙ(W_{2m}) = χ₈(n) χ_m(n) aₙ(W32)` for every `n ≥ 1`.** -/
theorem aN_W2m {n : ℕ} (hn : 0 < n) : aN (Wp (2 * m)) n = chi8 n * χ n * aN W32 n := by
  have hc : cW (Wp (2 * m)) = fun i k => (chi8 (nthPrime i) ^ k * χ (nthPrime i) ^ k) * cW W32 i k :=
    funext fun i => funext fun k => by
      rw [← mul_pow]; exact apk_W2m hT (isPrime_nth i) k
  unfold aN
  rw [hc, mulN_mul, mulN_mul, mulN_chiE chi8 chi8_one chi8_mul hn, mulN_chiE χ hT.one hT.mul hn]

end Twist

/-! ## `m = p` and `m = pq` -/

/-- `χ_p = (·/p)` is the twist data of `m = p` for a prime `p ≡ 1 (mod 4)`. -/
theorem twist_p {p : ℕ} (hp : IsPrime p) (h4 : p % 4 = 1) : TwistE p (fun n => leg p (n : ℤ)) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  refine ⟨by omega, leg_one hp hp3, fun a b => by push_cast; exact leg_mul hp hp3 _ _,
    fun l hl hd => ?_, fun l hl hl3 hd => ?_⟩
  · rw [eq_of_dvd_primeP hp hl hd]; exact leg_dvd hp ⟨1, by ring⟩
  · have hlp : l ≠ p := fun h => hd (by rw [h])
    exact legP_recip hl hp hl3 h4 hlp

/-- `χ_p χ_q` is the twist data of `m = pq` for distinct primes `p, q ≡ 1 (mod 4)`. -/
theorem twist_pq {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) :
    TwistE (p * q) (fun n => leg p (n : ℤ) * leg q (n : ℤ)) := by
  have Tp := twist_p hp hp4
  have Tq := twist_p hq hq4
  refine ⟨by rw [Nat.mul_mod, Tp.odd, Tq.odd], by rw [Tp.one, Tq.one]; rfl, fun a b => ?_,
    fun l hl hd => ?_, fun l hl hl3 hd => ?_⟩
  · have e1 : leg p ((a * b : ℕ) : ℤ) = leg p (a : ℤ) * leg p (b : ℤ) := Tp.mul a b
    have e2 : leg q ((a * b : ℕ) : ℤ) = leg q (a : ℤ) * leg q (b : ℤ) := Tq.mul a b
    show leg p ((a * b : ℕ) : ℤ) * leg q ((a * b : ℕ) : ℤ) = _
    rw [e1, e2]; ring
  · rw [Nat.cast_mul] at hd
    rcases zdvd_mul hl _ _ hd with h | h
    · show leg p (l : ℤ) * leg q (l : ℤ) = 0
      rw [show leg p (l : ℤ) = 0 from Tp.bad l hl h, Int.zero_mul]
    · show leg p (l : ℤ) * leg q (l : ℤ) = 0
      rw [show leg q (l : ℤ) = 0 from Tq.bad l hl h, Int.mul_zero]
  · rw [Nat.cast_mul] at hd ⊢
    have hdp : ¬ (l : ℤ) ∣ (p : ℤ) := fun h => hd (Dvd.dvd.mul_right h _)
    have hdq : ¬ (l : ℤ) ∣ (q : ℤ) := fun h => hd (Dvd.dvd.mul_left h _)
    show leg l ((p : ℤ) * (q : ℤ)) = leg p (l : ℤ) * leg q (l : ℤ)
    rw [leg_mul hl hl3, Tp.good l hl hl3 hdp, Tq.good l hl hl3 hdq]

/-- **`aₙ(W_{2p}) = χ₈(n)(n/p) aₙ(W32)`**, `p ≡ 1 (mod 4)` prime. -/
theorem aN_W2p {p : ℕ} (hp : IsPrime p) (h4 : p % 4 = 1) {n : ℕ} (hn : 0 < n) :
    aN (Wp (2 * p)) n = chi8 n * leg p (n : ℤ) * aN W32 n :=
  aN_W2m (twist_p hp h4) hn

/-- **`aₙ(W_{2pq}) = χ₈(n)(n/p)(n/q) aₙ(W32)`**, `p ≠ q` primes `≡ 1 (mod 4)`. -/
theorem aN_W2pq {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {n : ℕ}
    (hn : 0 < n) : aN (Wp (2 * (p * q))) n = chi8 n * (leg p (n : ℤ) * leg q (n : ℤ)) * aN W32 n :=
  aN_W2m (twist_pq hp hq hp4 hq4) hn

/-- The constructive coefficient `χ₈(n) χ_p(n mod p) aₙ(32a2)`. -/
def c2P (p n : ℕ) : ℤ := chi8 n * chiP p (n % p) * aN W32 n

/-- The constructive coefficient `χ₈(n) χ_p(n mod p) χ_q(n mod q) aₙ(32a2)`. -/
def c2PQ (p q n : ℕ) : ℤ := chi8 n * (chiP p (n % p) * chiP q (n % q)) * aN W32 n

theorem c2P_eq_aN {p : ℕ} (hp : IsPrime p) (h4 : p % 4 = 1) (m : ℕ) :
    c2P p (m + 1) = aN (Wp (2 * p)) (m + 1) := by
  unfold c2P
  rw [aN_W2p hp h4 (Nat.succ_pos m), leg_chiP hp (by have := hp.1; omega)]

theorem c2PQ_eq_aN {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1)
    (m : ℕ) : c2PQ p q (m + 1) = aN (Wp (2 * (p * q))) (m + 1) := by
  unfold c2PQ
  rw [aN_W2pq hp hq hp4 hq4 (Nat.succ_pos m), leg_chiP hp (by have := hp.1; omega),
    leg_chiP hq (by have := hq.1; omega)]

end TDLean.Millennium.BSD.CF

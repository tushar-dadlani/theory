import TDLean.Millennium.BSDSLocal
import TDLean.Millennium.BSDQChar

/-!
# Sextic twists: cubic reciprocity for rational primes, and the supplement at `3`, choice-free

Let `p ≡ 1 (mod 3)` be prime, `π = a + bω` primary (`a ≡ 2`, `b ≡ 0 mod 3`) with `N π = p`, and
`w` with `p ∣ w² + w + 1`, `p ∣ a + bw`, so that `(t/π)₃ = c3 p w t` (`= (chi6 p w t)²`). Then:

* **`recipL`**: for every prime `ℓ ≠ 3, p`: `(ℓ/π)₃ = χ_ℓ(π)` (`chiL`, `BSDSLocal`), from the Gauss
  sum identities `gauss_frob1`, `gauss_frob2` (`BSDSGauss`) with `J = π` (`J_eq_pi`): reduction
  mod a prime above `ℓ` (`ρ_w`) for split `ℓ`, mod `ℓ` itself for inert `ℓ` (`ℓ = 2` included);
* `c3_pf`: `(n/π)₃ = Π_{ℓ^e ∥ n} χ_ℓ(π)^e` for `n` prime to `3p` (`pf`, a product over the
  least-factor factorisation);
* **`chi3_three`** (the supplement at `3`): `(3/π)₃ = ω^{(−b mod 9)/3}`, i.e. `ω^{2b/3}`. Proof:
  `(a + b)² + 3(a − b)² = 4p`, so `(3/π)₃ = ((a+b)/π)₃² ((a−b)/π)₃`; at a prime `ℓ ∣ a + b`,
  `π ≡ a(1 − ω)`, at `ℓ ∣ a − b`, `π ≡ b(1 + ω) (mod ℓ)`, and `χ_ℓ(1 ∓ ω) = ω^{2e₉(ℓ)}`
  (`chiL_lam`, `chiL_uW1`) with `e₉` a character mod `9`; a finite check mod `9` concludes.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW GRR

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 1. Unit tables -/

theorem uW_sq_idx : ∀ m, m < 6 → uW m ^ 2 = uW ((2 * m) % 6) := by decide +kernel

theorem cjA_B : ∀ m1, m1 < 6 → ∀ m2, m2 < 6 →
    cjW (uW m1 ^ 2) * uW m2 ^ 2 = uW ((4 * m1 + 2 * m2) % 6) := by decide +kernel

theorem cjA_B_sq : ∀ m1, m1 < 6 → ∀ m2, m2 < 6 →
    (cjW (uW m1 ^ 2) * uW m2 ^ 2) ^ 2 = uW m1 ^ 2 * cjW (uW m2 ^ 2) := by decide +kernel

theorem cube_sq : ∀ m, m < 6 → ∀ n, n < 6 → uW m ^ 2 * uW n ^ 2 = 1 →
    (uW m ^ 2) ^ 2 = uW n ^ 2 := by decide +kernel

theorem c3_cube : ∀ m, m < 6 → (uW m ^ 2) ^ 3 = 1 := by decide +kernel

/-! ## 2. Reciprocity for rational primes -/

section Recip

variable {p : ℕ} {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
  {a b : ℤ} (hN : nW ⟨a, b⟩ = p) (ha : a % 3 = 2) (hb : b % 3 = 0) (hπ : (p : ℤ) ∣ a + b * w)
include hp h1 hw hN ha hb hπ

theorem ndvd_prime {l : ℕ} (hl : IsPrime l) (hlp : l ≠ p) : ¬ (p : ℤ) ∣ (l : ℤ) := fun h => by
  have h' : p ∣ l := Int.ofNat_dvd.mp h
  rcases hl.2 p h' with e | e
  · have := hp.1; omega
  · exact hlp e.symm

/-- The inverse of `ℓ` in `ℤ/p`, and `χ(k)² = χ(ℓ)`. -/
theorem inv_chi {l : ℕ} (hl : IsPrime l) (hlp : l ≠ p) :
    ∃ k : ZMod p, ∃ _ : NeZero p, k * l = 1 ∧ chi3 p w k ^ 2 = c3 p w l ∧
      ∃ m, m < 6 ∧ chi3 p w k = uW m ^ 2 := by
  have h7 := p7_of hp h1
  haveI : NeZero p := ⟨by omega⟩
  have hnd := ndvd_prime hp h1 hw hN ha hb hπ hl hlp
  have hl0 : (l : ZMod p) ≠ 0 := by
    rw [← ZMod.natCast_mod]
    refine natCast_ne_zero hp h1 hw ?_ (Nat.mod_lt _ (by omega))
    rcases Nat.eq_zero_or_pos (l % p) with e | e
    · exfalso; exact hnd (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero e))
    · exact e
  obtain ⟨k, hk⟩ := exists_inv hp h1 hw hl0
  have hk' : k * l = 1 := by rw [mul_comm]; exact hk
  have hk0 : k ≠ 0 := fun h => one_ne_zero' hp h1 hw (by rw [← hk', h, zero_mul])
  have hc : chi3 p w (l : ZMod p) = c3 p w l := by
    unfold chi3 c3
    rw [show ((l : ℕ) : ZMod p) = (((l : ℤ)) : ZMod p) by push_cast; rfl, zc6_cast hp h1 hw]
  have h1k : chi3 p w k * chi3 p w l = 1 := by
    rw [← chi3_mul hp h1 hw, hk']; unfold chi3; rw [zc6_one hp h1 hw]; ring
  refine ⟨k, this, hk', ?_, chiK6 p w (k.val : ℤ), chi6_unit hp h1 hw (val_ndvd hp h1 hw hk0), rfl⟩
  rw [← hc]
  calc chi3 p w k ^ 2 = chi3 p w k ^ 2 * (chi3 p w k * chi3 p w l) := by rw [h1k, mul_one]
    _ = chi3 p w k ^ 3 * chi3 p w l := by ring
    _ = chi3 p w l := by rw [chi3_cube hp h1 hw hk0, one_mul]

/-- **Reciprocity at an inert prime** `ℓ ≡ 2 (mod 3)` (`ℓ = 2` included): `(ℓ/π)₃ = χ_ℓ(π)`. -/
theorem recipI {l : ℕ} (hl : IsPrime l) (hl2 : l % 3 = 2) (hlp : l ≠ p) :
    c3 p w l = chiI l ⟨a, b⟩ := by
  obtain ⟨k, _, hk, hsq, -⟩ := inv_chi hp h1 hw hN ha hb hπ hl hlp
  have hf := gauss_frob2 hp h1 hw hl hl2 hk
  rw [J_eq_pi hp h1 hw hN ha hb hπ, hsq] at hf
  have hnd := ndvd_prime hp h1 hw hN ha hb hπ hl hlp
  have hm := chi6_unit hp h1 hw (t := (l : ℤ)) (fun h => by
    have h7 := p7_of hp h1
    exact hnd h)
  have hc : c3 p w l = uW ((2 * chiK6 p w l) % 6) := by unfold c3 chi6; exact uW_sq_idx _ hm
  unfold chiI
  rw [chiKI_of hl hl2 (z := ⟨a, b⟩) (om_even _) (by
    unfold bI
    rw [hN, show (l + 1) / 3 = l / 3 + 1 by omega, show (l - 2) / 3 = l / 3 by omega, ← hc]
    push_cast; exact hf), hc]

theorem uW_rho_inj {l : ℕ} (hl : IsPrime l) (hl1 : l % 3 = 1) {v : ℤ} (hv : (l : ℤ) ∣ v ^ 2 + v + 1)
    {i j : ℕ} (hi : i < 6) (hj : j < 6) (h : (l : ℤ) ∣ rhoW v (uW i) - rhoW v (uW j)) : uW i = uW j := by
  rw [rhoW_uW, rhoW_uW] at h
  have := p7_of hl hl1
  rw [zz_inj hl (by omega) hv hi hj h]

/-- **Reciprocity at a split prime** `ℓ ≡ 1 (mod 3)`: `(ℓ/π)₃ = χ_ℓ(π)`. -/
theorem recipS {l : ℕ} (hl : IsPrime l) (hl1 : l % 3 = 1) (hlp : l ≠ p) {v : ℤ}
    (hv : (l : ℤ) ∣ v ^ 2 + v + 1) : c3 p w l = chiS l v ⟨a, b⟩ := by
  have hl7 := p7_of hl hl1
  obtain ⟨k, _, hk, hsq, m, hm, hU⟩ := inv_chi hp h1 hw hN ha hb hπ hl hlp
  have hf := gauss_frob1 hp h1 hw hl hl1 hk
  rw [J_eq_pi hp h1 hw hN ha hb hπ, hU] at hf
  set x := rhoW v ⟨a, b⟩
  set y := rhoW (-1 - v) ⟨a, b⟩
  have hxy : (l : ℤ) ∣ x * y - p := by have := rhoW_norm hv ⟨a, b⟩; rwa [hN] at this
  have hnd : ¬ (l : ℤ) ∣ (p : ℤ) := fun h => by
    rcases hp.2 l (Int.ofNat_dvd.mp h) with e | e
    · have := hl.1; omega
    · exact hlp e
  have hx : ¬ (l : ℤ) ∣ x := fun h => hnd (by
    obtain ⟨c, hc⟩ := hxy; obtain ⟨d, hd⟩ := h
    exact ⟨d * y - c, by linear_combination hd * y - hc⟩)
  have hy : ¬ (l : ℤ) ∣ y := fun h => hnd (by
    obtain ⟨c, hc⟩ := hxy; obtain ⟨d, hd⟩ := h
    exact ⟨x * d - c, by linear_combination x * hd - hc⟩)
  have hm1 := chi6_unit hl hl1 hv hx
  have hm2 := chi6_unit hl hl1 hv hy
  have hj : l / 3 = 2 * (l / 6) := by omega
  -- `ρ(A) ≡ x^j`, `ρ(B) ≡ y^j`
  have hA : (l : ℤ) ∣ rhoW v (c3 l v x) - x ^ (l / 3) := by
    unfold c3
    obtain ⟨c, hc⟩ := rhoW_pow hv (chi6 l v x) 2
    obtain ⟨d, hd⟩ := chi6_rho hl hl1 hv x
    obtain ⟨e, he⟩ := pow_sub_dvd17 (rhoW v (chi6 l v x)) (x ^ (l / 6)) 2
    rw [hj, pow_mul]
    refine ⟨c + d * e, ?_⟩
    rw [hd] at he
    linear_combination hc + he
  have hB : (l : ℤ) ∣ rhoW v (c3 l v y) - y ^ (l / 3) := by
    unfold c3
    obtain ⟨c, hc⟩ := rhoW_pow hv (chi6 l v y) 2
    obtain ⟨d, hd⟩ := chi6_rho hl hl1 hv y
    obtain ⟨e, he⟩ := pow_sub_dvd17 (rhoW v (chi6 l v y)) (y ^ (l / 6)) 2
    rw [hj, pow_mul]
    refine ⟨c + d * e, ?_⟩
    rw [hd] at he
    linear_combination hc + he
  -- `ρ(cj A) = ρ(A²) ≡ x^{2j}`
  have hcA : cjW (c3 l v x) = c3 l v x ^ 2 := by
    unfold c3 chi6; rw [uW_cj2 _ (by omega)]; ring
  -- `ρ(U) ≡ x^{2j} y^j`
  have hUr : (l : ℤ) ∣ rhoW v (uW m ^ 2) - x ^ (l / 3) * x ^ (l / 3) * y ^ (l / 3) := by
    obtain ⟨z, hz⟩ := hf
    have e1 := rhoW_wdvd (w := v) ⟨z, hz⟩
    rw [rhoW_sub] at e1
    obtain ⟨c1, hc1⟩ := rhoW_mul hv ((⟨a, b⟩ : ZW) ^ (l / 3)) ((p : ZW) ^ (l / 3))
    obtain ⟨c2, hc2⟩ := rhoW_pow hv (⟨a, b⟩ : ZW) (l / 3)
    obtain ⟨c3', hc3⟩ := rhoW_pow hv (p : ZW) (l / 3)
    rw [rhoW_natCast] at hc3
    obtain ⟨c4, hc4⟩ := pow_sub_dvd17 (x * y) (p : ℤ) (l / 3)
    obtain ⟨c5, hc5⟩ := hxy
    obtain ⟨c6, hc6⟩ := e1
    rw [hc5] at hc4
    refine ⟨-c6 + c1 + c2 * rhoW v ((p : ZW) ^ (l / 3)) + x ^ (l / 3) * c3' - x ^ (l / 3) * c5 * c4, ?_⟩
    rw [mul_pow] at hc4
    linear_combination -hc6 + hc1 + rhoW v ((p : ZW) ^ (l / 3)) * hc2 + x ^ (l / 3) * hc3
      - x ^ (l / 3) * hc4
  have hU' : uW m ^ 2 = cjW (c3 l v x) * c3 l v y := by
    have i1 := uW_sq_idx m hm
    have i2 : cjW (c3 l v x) * c3 l v y = uW ((4 * chiK6 l v x + 2 * chiK6 l v y) % 6) := by
      unfold c3 chi6; exact cjA_B _ hm1 _ hm2
    rw [i1, i2]
    have hi1 : (2 * m) % 6 < 6 := Nat.mod_lt _ (by decide)
    have hi2 : (4 * chiK6 l v x + 2 * chiK6 l v y) % 6 < 6 := Nat.mod_lt _ (by decide)
    refine uW_rho_inj hp h1 hw hN ha hb hπ hl hl1 hv hi1 hi2 ?_
    rw [← i1, ← i2, hcA]
    obtain ⟨c1, hc1⟩ := rhoW_mul hv (c3 l v x ^ 2) (c3 l v y)
    obtain ⟨c2, hc2⟩ := rhoW_pow hv (c3 l v x) 2
    obtain ⟨d1, hd1⟩ := hA
    obtain ⟨d2, hd2⟩ := hB
    obtain ⟨u, hu⟩ := hUr
    refine ⟨u - c1 - c2 * rhoW v (c3 l v y) - (rhoW v (c3 l v x) + x ^ (l / 3)) * d1 * rhoW v (c3 l v y)
      - x ^ (l / 3) * x ^ (l / 3) * d2, ?_⟩
    linear_combination hu - hc1 - rhoW v (c3 l v y) * hc2
      - (rhoW v (c3 l v x) + x ^ (l / 3)) * rhoW v (c3 l v y) * hd1 - x ^ (l / 3) * x ^ (l / 3) * hd2
  rw [← hsq, hU, hU', show c3 l v x = uW (chiK6 l v x) ^ 2 from rfl,
    show c3 l v y = uW (chiK6 l v y) ^ 2 from rfl, cjA_B_sq _ hm1 _ hm2]
  rfl

/-- **Cubic reciprocity for rational primes**: `(ℓ/π)₃ = χ_ℓ(π)` for every prime `ℓ ≠ 3, p`. -/
theorem recipL {l : ℕ} (hl : IsPrime l) (hl3 : l ≠ 3) (hlp : l ≠ p) : c3 p w l = chiL l ⟨a, b⟩ := by
  unfold chiL
  rcases l_mod3 hl hl3 with h | h
  · rw [if_pos h]; exact recipS hp h1 hw hN ha hb hπ hl h hlp (wS_spec hl h)
  · have h' : ¬ l % 3 = 1 := fun e => by omega
    rw [if_neg h', if_pos h]; exact recipI hp h1 hw hN ha hb hπ hl h hlp

end Recip

/-! ## 3. `e₉` is a character mod `9` -/

theorem e9_congr {x y : ℤ} (h : x % 9 = y % 9) : e9 x = e9 y := by unfold e9; rw [h]

theorem e9_res (x : ℤ) : ∃ r : ℕ, r < 9 ∧ x % 9 = r := by
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg x (by decide : (9 : ℤ) ≠ 0))
  exact ⟨r, by omega, hr⟩

theorem e9_tab : ∀ r : ℕ, r < 9 → ∀ s : ℕ, s < 9 → 0 < r % 3 → 0 < s % 3 →
    e9 ((r : ℤ) * (s : ℤ)) % 3 = (e9 (r : ℤ) + e9 (s : ℤ)) % 3 := by decide +kernel

theorem e9_negtab : ∀ r : ℕ, r < 9 → e9 (-(r : ℤ)) = e9 (r : ℤ) := by decide +kernel

theorem e9_mul {x y : ℤ} (hx : 0 < x % 3) (hy : 0 < y % 3) :
    e9 (x * y) % 3 = (e9 x + e9 y) % 3 := by
  obtain ⟨r, hr9, hr⟩ := e9_res x
  obtain ⟨s, hs9, hs⟩ := e9_res y
  rw [e9_congr (x := x * y) (y := (r : ℤ) * s) (by rw [Int.mul_emod, hr, hs]),
    e9_congr (x := x) (y := r) (by rw [hr]; omega), e9_congr (x := y) (y := s) (by rw [hs]; omega)]
  exact e9_tab r hr9 s hs9 (by omega) (by omega)

theorem e9_neg (x : ℤ) : e9 (-x) = e9 x := by
  obtain ⟨r, hr9, hr⟩ := e9_res x
  rw [e9_congr (x := -x) (y := -(r : ℤ)) (by omega), e9_congr (x := x) (y := r) (by omega)]
  exact e9_negtab r hr9

/-- The finite check behind the supplement. -/
theorem supp_tab : ∀ r : ℕ, r < 9 → ∀ s : ℕ, s < 9 → r % 3 = 2 → s % 3 = 0 →
    (4 * e9 ((r : ℤ) + s) + 2 * e9 ((r : ℤ) - s)) % 3 = (2 * (s / 3)) % 3 := by decide +kernel

/-! ## 4. `(n/π)₃` for `n` built from primes with prescribed symbols, and the supplement at `3` -/

section Supp

variable {p : ℕ} {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
  {a b : ℤ} (hN : nW ⟨a, b⟩ = p) (ha : a % 3 = 2) (hb : b % 3 = 0) (hπ : (p : ℤ) ∣ a + b * w)
include hp h1 hw hN ha hb hπ

theorem c3_one' : c3 p w 1 = 1 := by unfold c3; rw [chi6_one hp h1 hw]; ring

/-- If every prime `ℓ ∣ n` has `χ_ℓ(π) = ω^{2e₉(ℓ)}`, then `(n/π)₃ = ω^{2e₉(n)}`. -/
theorem c3_e9 : ∀ f n : ℕ, n ≤ f → 0 < n → 0 < n % 3 → ¬ (p : ℤ) ∣ (n : ℤ) →
    (∀ l : ℕ, IsPrime l → l ∣ n → chiL l ⟨a, b⟩ = om (2 * e9 l)) →
    c3 p w (n : ℤ) = om (2 * e9 (n : ℤ))
  | 0, n, hn, h0, _, _, _ => absurd h0 (by omega)
  | f + 1, n, hn, h0, h3, hpn, hL => by
    by_cases h2 : 2 ≤ n
    · obtain ⟨hlp, hl2, he, hlt, hm0⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
      generalize TDLean.Factor.EuclidLoop.lf n = l at hlp hl2 he hlt hm0
      generalize n / l = m at hlt hm0 he
      subst he
      have hl3 : l ≠ 3 := by
        rintro rfl; exact absurd h3 (by rw [Nat.mul_mod_right]; decide)
      have hne : l ≠ p := by
        rintro rfl; exact hpn ⟨(m : ℤ), by push_cast; ring⟩
      have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := fun h => hpn (by
        obtain ⟨r, hr⟩ := h; exact ⟨l * r, by push_cast; rw [hr]; ring⟩)
      have hm3 : 0 < m % 3 := by
        rcases Nat.eq_zero_or_pos (m % 3) with e | e
        · exfalso
          have : l * m % 3 = 0 := by rw [Nat.mul_mod, e, Nat.mul_zero, Nat.zero_mod]
          omega
        · exact e
      have hl3' : 0 < l % 3 := by
        rcases l_mod3 hlp hl3 with e | e <;> omega
      have ih := c3_e9 f m (by omega) hm0 hm3 hpm (fun q hq hqm => hL q hq (Nat.dvd_trans hqm
        ⟨l, by rw [Nat.mul_comm]⟩))
      have hll := hL l hlp ⟨m, rfl⟩
      rw [show ((l * m : ℕ) : ℤ) = (l : ℤ) * (m : ℤ) by push_cast; rfl, c3_mul hp h1 hw,
        recipL hp h1 hw hN ha hb hπ hlp hl3 hne, hll, ih, ← om_add, ← om_mod,
        ← om_mod (2 * e9 ((l : ℤ) * (m : ℤ)))]
      have := e9_mul (x := (l : ℤ)) (y := (m : ℤ)) (by omega) (by omega)
      congr 1; omega
    · have : n = 1 := by omega
      subst this
      rw [show ((1 : ℕ) : ℤ) = 1 from rfl, c3_one' hp h1 hw hN ha hb hπ]; rfl

/-- Integer version. -/
theorem c3_e9_int {t : ℤ} (h3 : 0 < t % 3) (hpt : ¬ (p : ℤ) ∣ t)
    (hL : ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ t → chiL l ⟨a, b⟩ = om (2 * e9 l)) :
    c3 p w t = om (2 * e9 t) := by
  rcases Int.natAbs_eq t with e | e
  · rw [e] at h3 hpt hL ⊢
    exact c3_e9 hp h1 hw hN ha hb hπ _ _ (le_refl _) (by omega) (by omega) hpt
      (fun l hl hd => hL l hl (by obtain ⟨k, hk⟩ := hd; exact ⟨k, by rw [hk]; push_cast; rfl⟩))
  · rw [e] at h3 hpt hL ⊢
    have hpt' : ¬ (p : ℤ) ∣ (t.natAbs : ℤ) := fun h => hpt (by
      obtain ⟨k, hk⟩ := h; exact ⟨-k, by rw [hk]; ring⟩)
    rw [show -(t.natAbs : ℤ) = -1 * (t.natAbs : ℤ) by ring, c3_mul hp h1 hw, c3_neg_one hp h1 hw,
      one_mul, show (-1 : ℤ) * (t.natAbs : ℤ) = -(t.natAbs : ℤ) by ring, e9_neg]
    exact c3_e9 hp h1 hw hN ha hb hπ _ _ (le_refl _) (by omega) (by omega) hpt'
      (fun l hl hd => hL l hl (by obtain ⟨k, hk⟩ := hd; exact ⟨-k, by rw [hk]; push_cast; ring⟩))

theorem no_common {l : ℕ} (hl : IsPrime l) (hla : (l : ℤ) ∣ a) (hlb : (l : ℤ) ∣ b) : False := by
  have h7 := p7_of hp h1
  obtain ⟨x, hx⟩ := hla; obtain ⟨y, hy⟩ := hlb
  have hll : (l : ℤ) * l ∣ (p : ℤ) := ⟨x * x - x * y + y * y, by
    rw [← hN]; unfold nW; show a ^ 2 - a * b + b ^ 2 = _; rw [hx, hy]; ring⟩
  have hlp : l ∣ p := Int.ofNat_dvd.mp (dvd_trans ⟨(l : ℤ), rfl⟩ hll)
  rcases hp.2 l hlp with e | e
  · have := hl.1; omega
  · subst e
    exact sq_ndvd (l := l) (n := l) (by omega) (Nat.lt_of_lt_of_le (by omega : l < l * 2)
      (Nat.mul_le_mul_left l (by omega))) hll

theorem np_sum : ¬ (p : ℤ) ∣ a + b ∧ ¬ (p : ℤ) ∣ a - b := by
  have h7 := p7_of hp h1
  have hpr : IsPrime p := hp
  have key : (a + b) ^ 2 + 3 * (a - b) ^ 2 = 4 * p := by
    rw [← hN]; unfold nW; show _ = 4 * (a ^ 2 - a * b + b ^ 2); ring
  have n2 : ¬ (p : ℤ) ∣ 2 := not_dvd_of_lt (p := p) (x := 2) (by decide) (by omega)
  have n3 : ¬ (p : ℤ) ∣ 3 := not_dvd_of_lt (p := p) (x := 3) (by decide) (by omega)
  have both : (p : ℤ) ∣ a + b → (p : ℤ) ∣ a - b → False := fun hs hd => by
    have h2a : (p : ℤ) ∣ 2 * a := by
      obtain ⟨x, hx⟩ := hs; obtain ⟨y, hy⟩ := hd; exact ⟨x + y, by linear_combination hx + hy⟩
    have hpa : (p : ℤ) ∣ a := (zdvd_mul hp _ _ h2a).resolve_left n2
    have hpb : (p : ℤ) ∣ b := by
      obtain ⟨x, hx⟩ := hs; obtain ⟨y, hy⟩ := hpa; exact ⟨x - y, by linear_combination hx - hy⟩
    exact no_common hp h1 hw hN ha hb hπ hp hpa hpb
  constructor
  · intro hs
    apply both hs
    have : (p : ℤ) ∣ 3 * ((a - b) * (a - b)) := by
      obtain ⟨x, hx⟩ := hs; exact ⟨4 - x * (a + b), by linear_combination key - (a + b) * hx⟩
    rcases zdvd_mul hp _ _ this with h | h
    · exact absurd h n3
    · rcases zdvd_mul hp _ _ h with h' | h' <;> exact h'
  · intro hd
    apply both _ hd
    have : (p : ℤ) ∣ (a + b) * (a + b) := by
      obtain ⟨x, hx⟩ := hd; exact ⟨4 - 3 * x * (a - b), by linear_combination key - 3 * (a - b) * hx⟩
    rcases zdvd_mul hp _ _ this with h | h <;> exact h

theorem c3_cube' {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) : c3 p w t ^ 3 = 1 := by
  unfold c3 chi6; exact c3_cube _ (chi6_unit hp h1 hw ht)

theorem c3_sum : c3 p w (a + b) = om (2 * e9 (a + b)) := by
  refine c3_e9_int hp h1 hw hN ha hb hπ (by omega) (np_sum hp h1 hw hN ha hb hπ).1 ?_
  intro l hl hd
  have hl3 : l ≠ 3 := by rintro rfl; obtain ⟨k, hk⟩ := hd; omega
  have hla : ¬ (l : ℤ) ∣ a := fun h => no_common hp h1 hw hN ha hb hπ hl h (by
    obtain ⟨x, hx⟩ := hd; obtain ⟨y, hy⟩ := h; exact ⟨x - y, by linear_combination hx - hy⟩)
  obtain ⟨k, hk⟩ := hd
  rw [chiL_congr hl hl3 (z' := (a : ZW) * ⟨1, -1⟩) (wdvd_iff.mpr ⟨⟨0, by
      show a - (a * 1 - 0 * (-1)) = _; ring⟩, ⟨k, by
      show b - (a * (-1) + 0 * 1 - 0 * (-1)) = _; linear_combination hk⟩⟩),
    chiL_mul hl hl3, chiL_int hl hl3 hla, one_mul, chiL_lam hl hl3]

theorem c3_diff : c3 p w (a - b) = om (2 * e9 (a - b)) := by
  refine c3_e9_int hp h1 hw hN ha hb hπ (by omega) (np_sum hp h1 hw hN ha hb hπ).2 ?_
  intro l hl hd
  have hl3 : l ≠ 3 := by rintro rfl; obtain ⟨k, hk⟩ := hd; omega
  have hlb : ¬ (l : ℤ) ∣ b := fun h => no_common hp h1 hw hN ha hb hπ hl (by
    obtain ⟨x, hx⟩ := hd; obtain ⟨y, hy⟩ := h; exact ⟨x + y, by linear_combination hx + hy⟩) h
  obtain ⟨k, hk⟩ := hd
  rw [chiL_congr hl hl3 (z' := (b : ZW) * uW 1) (wdvd_iff.mpr ⟨⟨k, by
      show a - (b * 1 - 0 * 1) = _; linear_combination hk⟩, ⟨0, by
      show b - (b * 1 + 0 * 1 - 0 * 1) = _; ring⟩⟩),
    chiL_mul hl hl3, chiL_int hl hl3 hlb, one_mul, chiL_uW1 hl hl3]

/-- **The supplement at `3`**: for `π = a + bω` primary (`a ≡ 2`, `b ≡ 0 mod 3`) of prime norm
`p ≡ 1 (mod 3)`: `(3/π)₃ = ω^{2·(b mod 9)/3}`. -/
theorem c3_three : c3 p w 3 = om (2 * ((b % 9).toNat / 3)) := by
  obtain ⟨hs, hd⟩ := np_sum hp h1 hw hN ha hb hπ
  have key : (p : ℤ) ∣ 3 * ((a - b) * (a - b)) - (-1) * ((a + b) * (a + b)) := ⟨4, by
    rw [← hN]; unfold nW; show _ = (a ^ 2 - a * b + b ^ 2) * 4; ring⟩
  have e1 := c3_congr hp h1 hw key
  rw [c3_mul hp h1 hw, c3_mul hp h1 hw, c3_mul hp h1 hw, c3_mul hp h1 hw, c3_neg_one hp h1 hw,
    one_mul] at e1
  have e2 : c3 p w 3 = c3 p w (a + b) * c3 p w (a + b) * c3 p w (a - b) := by
    calc c3 p w 3 = c3 p w 3 * c3 p w (a - b) ^ 3 := by rw [c3_cube' hp h1 hw hN ha hb hπ hd, mul_one]
      _ = (c3 p w 3 * (c3 p w (a - b) * c3 p w (a - b))) * c3 p w (a - b) := by ring
      _ = _ := by rw [e1]
  rw [e2, c3_sum hp h1 hw hN ha hb hπ, c3_diff hp h1 hw hN ha hb hπ, ← om_add, ← om_add]
  obtain ⟨r, hr9, hr⟩ := e9_res a
  obtain ⟨s, hs9, hsr⟩ := e9_res b
  rw [e9_congr (x := a + b) (y := (r : ℤ) + s) (by omega),
    e9_congr (x := a - b) (y := (r : ℤ) - s) (by omega), hsr, Int.toNat_natCast, ← om_mod,
    ← om_mod (2 * (s / 3))]
  have := supp_tab r hr9 s hs9 (by omega) (by omega)
  congr 1; omega

end Supp

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.recipI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.recipI

/-- info: 'TDLean.Millennium.BSD.SX.recipS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.recipS

/-- info: 'TDLean.Millennium.BSD.SX.recipL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.recipL

/-- info: 'TDLean.Millennium.BSD.SX.e9_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.e9_mul

/-- info: 'TDLean.Millennium.BSD.SX.c3_e9_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.c3_e9_int

/-- info: 'TDLean.Millennium.BSD.SX.c3_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.c3_sum

/-- info: 'TDLean.Millennium.BSD.SX.c3_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.c3_diff

/-- info: 'TDLean.Millennium.BSD.SX.c3_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.c3_three

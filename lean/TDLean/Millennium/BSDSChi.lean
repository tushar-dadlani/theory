import TDLean.Millennium.BSDSRing

/-!
# Sextic twists: the sextic residue character mod a split prime, choice-free

For a prime `p ≡ 1 (mod 3)`, `n = (p − 1)/6`, and `w` with `p ∣ w² + w + 1` (the image of `ω` in
`ℤ[ω]/π ≅ 𝔽_p` for the prime `π ∣ (ω − w)`), the sextic residue symbol `(t/π)₆ = (1 + ω)^k` is
defined by `t^n ≡ (1 + w)^k (mod p)` (`chi6 p w t`, `0` for `p ∣ t`):

* `rhoW_norm`: `ρ_w(z) ρ_{−1−w}(z) ≡ N z (mod p)`; **`zz_inj`**: the six values
  `ρ_w(uW k)` are distinct mod `p` (differences of units have norm `1, 3` or `4`);
* **`chiK6_spec`**: `t^n ≡ ρ_w(uW k)` with `k < 6` (Fermat, `X⁶ − 1 ≡ Π (X − ρ_w(uW k))`);
* **`chi6_rho`**: `ρ_w(χ(t)) ≡ t^n (mod p)` for all `t`; `chi6_congr`; **`chi6_mul`**;
  `chi6_one`; **`chi6_cube`**: `χ(t)³ = (t/p)`;
* the same on `ℤ/p` (`zc6`), for the Gauss sums of `BSDSJac`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false

theorem rhoW_norm {p w : ℤ} (hw : p ∣ w ^ 2 + w + 1) (z : ZW) :
    p ∣ rhoW w z * rhoW (-1 - w) z - nW z := by
  obtain ⟨c, hc⟩ := hw
  exact ⟨-(z.im ^ 2 * c), by unfold rhoW nW; linear_combination (-(z.im ^ 2)) * hc⟩

theorem uW_diff_norm : ∀ k, k < 6 → ∀ l, l < 6 → k ≠ l →
    nW (uW k - uW l) = 1 ∨ nW (uW k - uW l) = 3 ∨ nW (uW k - uW l) = 4 := by
  decide +kernel

theorem ndvd_134 {p : ℕ} (h5 : 5 ≤ p) {n : ℤ} (h : n = 1 ∨ n = 3 ∨ n = 4) : ¬ (p : ℤ) ∣ n := by
  rcases h with rfl | rfl | rfl
  · exact not_dvd_of_lt (x := 1) (by decide) (by omega)
  · exact not_dvd_of_lt (x := 3) (by decide) (by omega)
  · exact not_dvd_of_lt (x := 4) (by decide) (by omega)

/-- **The six values `ρ_w(uW k)` are distinct mod `p ≥ 5`.** -/
theorem zz_inj {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {w : ℤ} (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
    {k l : ℕ} (hk : k < 6) (hl : l < 6) (h : (p : ℤ) ∣ zz w k - zz w l) : k = l := by
  by_cases e : k = l
  · exact e
  exfalso
  have h1 : (p : ℤ) ∣ rhoW w (uW k - uW l) := by rw [rhoW_sub, rhoW_uW, rhoW_uW]; exact h
  have h2 : (p : ℤ) ∣ nW (uW k - uW l) := by
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := rhoW_norm hw (uW k - uW l)
    exact ⟨a * rhoW (-1 - w) (uW k - uW l) - b, by rw [ha] at hb; linear_combination -hb⟩
  exact ndvd_134 h5 (uW_diff_norm k hk l hl e) h2

theorem p6_of {p : ℕ} (hp : IsPrime p) (h1 : p % 3 = 1) : p % 6 = 1 := by
  have h2 := hp.1
  have h3 : 3 ≤ p := by omega
  have hodd := prime_odd hp h3
  omega

theorem p7_of' {p : ℕ} (hp : IsPrime p) (h1 : p % 3 = 1) : 7 ≤ p := by
  have h2 := hp.1
  have h6 := p6_of hp h1
  omega

theorem p7_of {p : ℕ} (hp : IsPrime p) (h1 : p % 3 = 1) : 7 ≤ p ∧ p % 6 = 1 :=
  ⟨p7_of' hp h1, p6_of hp h1⟩

/-- The index `k < 6` with `t^n ≡ ρ_w(uW k)`, or `6` when `p ∣ t`. -/
def chiK6 (p : ℕ) (w : ℤ) (t : ℤ) : ℕ :=
  if t % p = 0 then 6
  else if (t ^ (p / 6) - zz w 0) % p = 0 then 0
  else if (t ^ (p / 6) - zz w 1) % p = 0 then 1
  else if (t ^ (p / 6) - zz w 2) % p = 0 then 2
  else if (t ^ (p / 6) - zz w 3) % p = 0 then 3
  else if (t ^ (p / 6) - zz w 4) % p = 0 then 4 else 5

/-- **The sextic residue symbol** `(t/π)₆ ∈ {0} ∪ μ₆`. -/
def chi6 (p : ℕ) (w : ℤ) (t : ℤ) : ZW := uW (chiK6 p w t)

theorem chiK6_lt (p : ℕ) (w t : ℤ) : chiK6 p w t < 7 := by
  unfold chiK6
  repeat' split
  all_goals omega

theorem chiK6_dvd {p : ℕ} {w t : ℤ} (ht : (p : ℤ) ∣ t) : chiK6 p w t = 6 := by
  unfold chiK6; rw [if_pos (Int.emod_eq_zero_of_dvd ht)]

theorem uW_cube : ∀ k, k < 6 → uW k ^ 3 = uW ((3 * k) % 6) := by decide +kernel

section Chi

variable {p : ℕ} {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
include hp h1 hw

theorem fermat6 {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) : (p : ℤ) ∣ (t ^ (p / 6)) ^ 6 - 1 := by
  have h7 := p7_of hp h1
  have e : (t ^ (p / 6)) ^ 6 = t ^ (p - 1) := by
    rw [← pow_mul]; congr 1; omega
  rw [e]; exact flt_unit hp t ht

/-- **`t^n ≡ ρ_w(uW k)`, `k = chiK6 t < 6`.** -/
theorem chiK6_spec {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) :
    chiK6 p w t < 6 ∧ (p : ℤ) ∣ t ^ (p / 6) - zz w (chiK6 p w t) := by
  have h0 : ¬ t % p = 0 := fun h => ht (Int.dvd_of_emod_eq_zero h)
  unfold chiK6
  rw [if_neg h0]
  by_cases c0 : (t ^ (p / 6) - zz w 0) % p = 0
  · rw [if_pos c0]; exact ⟨by decide, Int.dvd_of_emod_eq_zero c0⟩
  rw [if_neg c0]
  by_cases c1 : (t ^ (p / 6) - zz w 1) % p = 0
  · rw [if_pos c1]; exact ⟨by decide, Int.dvd_of_emod_eq_zero c1⟩
  rw [if_neg c1]
  by_cases c2 : (t ^ (p / 6) - zz w 2) % p = 0
  · rw [if_pos c2]; exact ⟨by decide, Int.dvd_of_emod_eq_zero c2⟩
  rw [if_neg c2]
  by_cases c3 : (t ^ (p / 6) - zz w 3) % p = 0
  · rw [if_pos c3]; exact ⟨by decide, Int.dvd_of_emod_eq_zero c3⟩
  rw [if_neg c3]
  by_cases c4 : (t ^ (p / 6) - zz w 4) % p = 0
  · rw [if_pos c4]; exact ⟨by decide, Int.dvd_of_emod_eq_zero c4⟩
  rw [if_neg c4]
  refine ⟨by decide, ?_⟩
  obtain ⟨r, hr⟩ := fermat6 hp h1 hw ht
  obtain ⟨q, hq⟩ := hw
  generalize t ^ (p / 6) = X at *
  simp only [zz] at c0 c1 c2 c3 c4 ⊢
  have hprod : (p : ℤ) ∣ ((X - 1) * (X - (1 + w))) * ((X - w) * (X - -1)) *
      ((X - (-1 - w)) * (X - -w)) := by
    refine ⟨r - q * ((X - 1) * (X ^ 3 + 1) + (X + 1) * (X ^ 3 - 1)) +
      q * (w ^ 2 + w + 1) * (X ^ 2 - 1), ?_⟩
    linear_combination hr - ((X - 1) * (X ^ 3 + 1) + (X + 1) * (X ^ 3 - 1)) * hq
      + (w ^ 2 + w + 1) * (X ^ 2 - 1) * hq
  rcases zdvd_mul hp _ _ hprod with h | h
  · rcases zdvd_mul hp _ _ h with h | h
    · rcases zdvd_mul hp _ _ h with h | h
      · exact absurd (Int.emod_eq_zero_of_dvd h) c0
      · exact absurd (Int.emod_eq_zero_of_dvd h) c1
    · rcases zdvd_mul hp _ _ h with h | h
      · exact absurd (Int.emod_eq_zero_of_dvd h) c2
      · exact absurd (Int.emod_eq_zero_of_dvd h) c3
  · rcases zdvd_mul hp _ _ h with h | h
    · exact absurd (Int.emod_eq_zero_of_dvd h) c4
    · exact h

/-- The index is determined by the congruence. -/
theorem chiK6_of {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) {k : ℕ} (hk : k < 6)
    (h : (p : ℤ) ∣ t ^ (p / 6) - zz w k) : chiK6 p w t = k := by
  obtain ⟨hk', h'⟩ := chiK6_spec hp h1 hw ht
  have h7 := p7_of hp h1
  refine zz_inj hp (by omega) hw hk' hk ?_
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'
  exact ⟨a - b, by linear_combination ha - hb⟩

theorem pos_n6 : 0 < p / 6 := by have := p7_of hp h1; omega

/-- **`ρ_w(χ(t)) ≡ t^n (mod p)`** for every `t`. -/
theorem chi6_rho (t : ℤ) : (p : ℤ) ∣ rhoW w (chi6 p w t) - t ^ (p / 6) := by
  unfold chi6
  by_cases ht : (p : ℤ) ∣ t
  · rw [chiK6_dvd ht, rhoW_uW]
    obtain ⟨r, hr⟩ := ht
    obtain ⟨j, hj⟩ : ∃ j, p / 6 = j + 1 := ⟨p / 6 - 1, by have := pos_n6 hp h1 hw; omega⟩
    refine ⟨-(r * t ^ j), ?_⟩
    show (0 : ℤ) - t ^ (p / 6) = _
    rw [hj, pow_succ, hr]; ring
  · rw [rhoW_uW]
    obtain ⟨_, ⟨b, hb⟩⟩ := chiK6_spec hp h1 hw ht
    exact ⟨-b, by linear_combination -hb⟩

/-- `χ` is `p`-periodic. -/
theorem chi6_congr {t t' : ℤ} (h : (p : ℤ) ∣ t - t') : chi6 p w t = chi6 p w t' := by
  unfold chi6
  by_cases ht : (p : ℤ) ∣ t
  · have ht' : (p : ℤ) ∣ t' := by
      obtain ⟨a, ha⟩ := ht; obtain ⟨b, hb⟩ := h; exact ⟨a - b, by linear_combination ha - hb⟩
    rw [chiK6_dvd ht, chiK6_dvd ht']
  · have ht' : ¬ (p : ℤ) ∣ t' := fun ⟨a, ha⟩ => ht (by
      obtain ⟨b, hb⟩ := h; exact ⟨a + b, by linear_combination hb + ha⟩)
    obtain ⟨k1, d1⟩ := chiK6_spec hp h1 hw ht
    have d3 := dvd_trans h (pow_sub_dvd17 t t' (p / 6))
    rw [chiK6_of hp h1 hw ht' k1 (by
      obtain ⟨a, ha⟩ := d1; obtain ⟨c, hc⟩ := d3
      exact ⟨a - c, by linear_combination ha - hc⟩)]

/-- **`χ` is totally multiplicative.** -/
theorem chi6_mul (s t : ℤ) : chi6 p w (s * t) = chi6 p w s * chi6 p w t := by
  unfold chi6
  by_cases hs : (p : ℤ) ∣ s
  · rw [chiK6_dvd hs, chiK6_dvd (Dvd.dvd.mul_right hs t), uW_six]; rfl
  by_cases ht : (p : ℤ) ∣ t
  · rw [chiK6_dvd ht, chiK6_dvd (Dvd.dvd.mul_left ht s), mul_comm, uW_six]; rfl
  have hst : ¬ (p : ℤ) ∣ s * t := fun h => (zdvd_mul hp s t h).elim hs ht
  obtain ⟨k1, d1⟩ := chiK6_spec hp h1 hw hs
  obtain ⟨k2, d2⟩ := chiK6_spec hp h1 hw ht
  generalize chiK6 p w s = k at *
  generalize chiK6 p w t = l at *
  -- `ρ(uW k uW l) ≡ zz k zz l`
  obtain ⟨a, ha⟩ := rhoW_mul hw (uW k) (uW l)
  rw [← uW_mul k k1 l k2, rhoW_uW, rhoW_uW, rhoW_uW] at ha
  have key : chiK6 p w (s * t) = (k + l) % 6 := chiK6_of hp h1 hw hst (Nat.mod_lt _ (by decide)) (by
    obtain ⟨b, hb⟩ := d1; obtain ⟨c, hc⟩ := d2
    refine ⟨b * t ^ (p / 6) + zz w k * c - a, ?_⟩
    rw [mul_pow]; linear_combination t ^ (p / 6) * hb + zz w k * hc - ha)
  rw [key, uW_mul k k1 l k2]

theorem chi6_one : chi6 p w 1 = 1 := by
  have h7 := p7_of hp h1
  have h1p : ¬ (p : ℤ) ∣ 1 := not_dvd_of_lt (x := 1) (by decide) (by omega)
  unfold chi6
  rw [chiK6_of hp h1 hw h1p (k := 0) (by decide) ⟨0, by rw [one_pow]; show (1 : ℤ) - 1 = _; ring⟩]
  rfl

theorem chi6_unit {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) : chiK6 p w t < 6 := (chiK6_spec hp h1 hw ht).1

/-- **`χ(t)³ = (t/p)`.** -/
theorem chi6_cube (t : ℤ) : chi6 p w t ^ 3 = ((leg p t : ℤ) : ZW) := by
  have h7 := p7_of hp h1
  have h3 : 3 ≤ p := by omega
  unfold chi6
  by_cases ht : (p : ℤ) ∣ t
  · rw [chiK6_dvd ht, leg_dvd hp ht]; rfl
  obtain ⟨hk, hd⟩ := chiK6_spec hp h1 hw ht
  generalize hk' : chiK6 p w t = k at *
  rw [uW_cube k hk]
  -- `ρ(χ³) ≡ t^{3n} ≡ (t/p)`
  have he := euler_leg hp h3 t
  have hn : (p - 1) / 2 = 3 * (p / 6) := by omega
  rw [hn] at he
  have hz : (p : ℤ) ∣ zz w ((3 * k) % 6) - leg p t := by
    have e1 : uW ((3 * k) % 6) = uW k ^ 3 := (uW_cube k hk).symm
    obtain ⟨b, hb⟩ := rhoW_pow hw (uW k) 3
    rw [← e1, rhoW_uW, rhoW_uW] at hb
    obtain ⟨c, hc⟩ := hd
    obtain ⟨d, hd'⟩ := he
    obtain ⟨e, he'⟩ := pow_sub_dvd17 (t ^ (p / 6)) (zz w k) 3
    have ep : t ^ (3 * (p / 6)) = (t ^ (p / 6)) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [ep] at hd'
    refine ⟨b - c * e + d, ?_⟩
    linear_combination hb - he' + hd' - e * hc
  rcases leg_unit hp h3 t ht with hl | hl
  · rw [hl] at hz ⊢
    rw [zz_inj hp (by omega) hw (Nat.mod_lt _ (by decide)) (k := (3 * k) % 6) (l := 0)
      (by decide) (by show (p : ℤ) ∣ zz w ((3 * k) % 6) - 1; exact hz)]; rfl
  · rw [hl] at hz ⊢
    rw [zz_inj hp (by omega) hw (Nat.mod_lt _ (by decide)) (k := (3 * k) % 6) (l := 3)
      (by decide) (by show (p : ℤ) ∣ zz w ((3 * k) % 6) - -1; exact hz)]; rfl

/-- `χ` on `ℤ/p`. -/
def zc6 (p : ℕ) (w : ℤ) (t : ZMod p) : ZW := chi6 p w (t.val : ℤ)

omit hp h1 hw in
theorem zc6_def [NeZero p] (t : ZMod p) : zc6 p w t = chi6 p w (t.val : ℤ) := rfl

theorem zc6_cast [NeZero p] (z : ℤ) : zc6 p w (z : ZMod p) = chi6 p w z :=
  chi6_congr hp h1 hw (zval_cong17 z)

theorem zc6_mul [NeZero p] (x y : ZMod p) : zc6 p w (x * y) = zc6 p w x * zc6 p w y := by
  rw [zmod_eq_cast17 x, zmod_eq_cast17 y, ← Int.cast_mul, zc6_cast hp h1 hw,
    zc6_cast hp h1 hw, zc6_cast hp h1 hw, chi6_mul hp h1 hw]

end Chi

/-- info: 'TDLean.Millennium.BSD.SX.chiK6_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chiK6_spec

/-- info: 'TDLean.Millennium.BSD.SX.chi6_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chi6_rho

/-- info: 'TDLean.Millennium.BSD.SX.chi6_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chi6_mul

/-- info: 'TDLean.Millennium.BSD.SX.chi6_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chi6_cube

/-- info: 'TDLean.Millennium.BSD.SX.zc6_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zc6_mul

end TDLean.Millennium.BSD.SX

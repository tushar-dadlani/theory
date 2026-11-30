import TDLean.Millennium.BSD17CoeffGR
import TDLean.Millennium.BSD17Coeff

/-!
# BSD (rank 2, `y² = x³ − 17x`): the quartic character mod `p`, choice-free

For a prime `p ≡ 1 (mod 4)`, `m = (p − 1)/4`, and `I` with `p ∣ I² + 1`, the quartic character
`χ(t) = i^k ∈ ℤ[i]` is defined by `t^m ≡ I^k (mod p)` (`χ(t) = 0` for `p ∣ t`):

* `chiK17_spec`: `t^m ≡ I^k` with `k < 4` (Fermat: `(t^m)⁴ ≡ 1`, and
  `X⁴ − 1 ≡ (X − 1)(X + 1)(X − I)(X + I)`); `powI_inj17`: `k` is unique;
* **`chiG17_rho`**: `ρ(χ(t)) ≡ t^m (mod p)` for all `t`, where `ρ(x + iy) = x + yI`;
* **`chiG17_mul`** (totally multiplicative), `chiG17_congr` (periodic), `chiG17_sq`
  (`χ² = (·/p)`), `chiG17_pow17` (`χ¹⁷ = χ`), `chiG17_one`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSectionVars false

/-- `i^k` for `k < 4`, and `0` for `k = 4`. -/
def iU17 : ℕ → GaussianInt
  | 0 => 1
  | 1 => ⟨0, 1⟩
  | 2 => -1
  | 3 => ⟨0, -1⟩
  | _ => 0

/-- The index `k` of `χ(t) = i^k` (`4` when `p ∣ t`). -/
def chiK17 (p : ℕ) (I : ℤ) (t : ℤ) : ℕ :=
  if t % p = 0 then 4 else if (t ^ (p / 4) - 1) % p = 0 then 0
  else if (t ^ (p / 4) - I) % p = 0 then 1 else if (t ^ (p / 4) + 1) % p = 0 then 2 else 3

/-- The quartic character `χ(t) ∈ {0, ±1, ±i}`. -/
def chiG17 (p : ℕ) (I : ℤ) (t : ℤ) : GaussianInt := iU17 (chiK17 p I t)

/-- `ρ(x + iy) = x + yI`: reduction `ℤ[i] → ℤ/p` along `i ↦ I`. -/
def rho17 (I : ℤ) (z : GaussianInt) : ℤ := z.re + z.im * I

theorem rho17_mul {p : ℕ} {I : ℤ} (hI : (p : ℤ) ∣ I ^ 2 + 1) (z w : GaussianInt) :
    (p : ℤ) ∣ rho17 I (z * w) - rho17 I z * rho17 I w := by
  obtain ⟨r, hr⟩ := hI
  refine ⟨-(z.im * w.im * r), ?_⟩
  unfold rho17
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  linear_combination (-(z.im * w.im)) * hr

theorem rho17_add (I : ℤ) (z w : GaussianInt) : rho17 I (z + w) = rho17 I z + rho17 I w := by
  unfold rho17; rw [Zsqrtd.re_add, Zsqrtd.im_add]; ring

theorem rho17_sub (I : ℤ) (z w : GaussianInt) : rho17 I (z - w) = rho17 I z - rho17 I w := by
  unfold rho17; rw [Zsqrtd.re_sub, Zsqrtd.im_sub]; ring

theorem dvd_of_emod17 {p : ℕ} {a : ℤ} (h : a % p = 0) : (p : ℤ) ∣ a := Int.dvd_of_emod_eq_zero h
theorem emod_of_dvd17 {p : ℕ} {a : ℤ} (h : (p : ℤ) ∣ a) : a % p = 0 := Int.emod_eq_zero_of_dvd h

theorem pow_sub_dvd17 (a b : ℤ) : ∀ n : ℕ, (a - b) ∣ a ^ n - b ^ n
  | 0 => ⟨0, by ring⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := pow_sub_dvd17 a b n
    exact ⟨a ^ n + b * c, by rw [pow_succ, pow_succ]; linear_combination b * hc⟩


theorem iU17_mul : ∀ k, k < 4 → ∀ l, l < 4 → iU17 ((k + l) % 4) = iU17 k * iU17 l := by
  decide +kernel

theorem iU17_four (z : GaussianInt) : iU17 4 * z = 0 := by
  show (0 : GaussianInt) * z = 0; exact zero_mul z


theorem iU17_pow17 : ∀ k, k < 5 → iU17 k ^ 17 = iU17 k := by decide +kernel


theorem iU17_sq_cases : ∀ k, k < 4 → (iU17 k ^ 2 = 1 ∧ k % 2 = 0) ∨ (iU17 k ^ 2 = -1 ∧ k % 2 = 1) := by
  decide +kernel


section Pure
variable {p : ℕ} {I : ℤ}

theorem chiK17_lt' (t : ℤ) : chiK17 p I t < 5 := by
  unfold chiK17
  by_cases a : t % p = 0
  · rw [if_pos a]; decide
  rw [if_neg a]
  by_cases b : (t ^ (p / 4) - 1) % p = 0
  · rw [if_pos b]; decide
  rw [if_neg b]
  by_cases c : (t ^ (p / 4) - I) % p = 0
  · rw [if_pos c]; decide
  rw [if_neg c]
  by_cases d : (t ^ (p / 4) + 1) % p = 0
  · rw [if_pos d]; decide
  rw [if_neg d]; decide

theorem chiG17_pow17 (t : ℤ) : chiG17 p I t ^ 17 = chiG17 p I t :=
  iU17_pow17 _ (chiK17_lt' t)


theorem chiK17_dvd {t : ℤ} (ht : (p : ℤ) ∣ t) : chiK17 p I t = 4 := by
  unfold chiK17; rw [if_pos (emod_of_dvd17 ht)]


end Pure

section Chi

variable {p : ℕ} {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
include hp h1

theorem p5_17 : 5 ≤ p := by
  have h2 := hp.1
  rcases Nat.lt_or_ge p 5 with h | h
  · exfalso
    have : p = 1 := by omega
    omega
  · exact h

theorem ndvd17_one : ¬ (p : ℤ) ∣ 1 := not_dvd_small (by have := p5_17 hp h1; omega)
  (by decide) (by decide)

theorem ndvd17_two : ¬ (p : ℤ) ∣ 2 := not_dvd_small (by have := p5_17 hp h1; omega)
  (by decide) (by decide)

include hI

theorem ndvd17_I : ¬ (p : ℤ) ∣ I := fun ⟨r, hr⟩ => by
  obtain ⟨s, hs⟩ := hI
  exact ndvd17_one hp h1 ⟨s - p * r * r, by rw [hr] at hs; linear_combination hs⟩

theorem ndvd17_1mI : ¬ (p : ℤ) ∣ 1 - I := fun ⟨r, hr⟩ => by
  obtain ⟨s, hs⟩ := hI
  exact ndvd17_two hp h1 ⟨r * (1 + I) + s, by linear_combination (1 + I) * hr + hs⟩

theorem ndvd17_1pI : ¬ (p : ℤ) ∣ 1 + I := fun ⟨r, hr⟩ => by
  obtain ⟨s, hs⟩ := hI
  exact ndvd17_two hp h1 ⟨r * (1 - I) + s, by linear_combination (1 - I) * hr + hs⟩

/-- **The power `I^k`, `k < 4`, is determined mod `p`.** -/
theorem powI_inj17 {k l : ℕ} (hk : k < 4) (hl : l < 4) (h : (p : ℤ) ∣ I ^ k - I ^ l) : k = l := by
  obtain ⟨s, hs⟩ := hI
  have nI := ndvd17_I hp h1 ⟨s, hs⟩
  have n1 := ndvd17_1mI hp h1 ⟨s, hs⟩
  have n2 := ndvd17_1pI hp h1 ⟨s, hs⟩
  have n3 := ndvd17_two hp h1
  obtain ⟨r, hr⟩ := h
  -- each off-diagonal case gives `p ∣ 2`, `p ∣ I(1 − I)`, `p ∣ 1 ± I` or `p ∣ 2I`
  have hIm : ∀ a b : ℤ, (p : ℤ) ∣ a * b → ¬ (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ b → False :=
    fun a b hab ha hb => (zdvd_mul hp a b hab).elim ha hb
  match k, l, hk, hl with
  | 0, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | 3, 3, _, _ => rfl
  | 0, 1, _, _ => exact absurd ⟨r, by linear_combination hr⟩ n1
  | 1, 0, _, _ => exact absurd ⟨-r, by linear_combination -hr⟩ n1
  | 0, 2, _, _ => exact absurd ⟨r + s, by linear_combination hr + hs⟩ n3
  | 2, 0, _, _ => exact absurd ⟨s - r, by linear_combination hs - hr⟩ n3
  | 0, 3, _, _ => exact absurd ⟨r + I * s, by linear_combination hr + I * hs⟩ n2
  | 3, 0, _, _ => exact absurd ⟨-r + I * s, by linear_combination -hr + I * hs⟩ n2
  | 1, 2, _, _ => exact (hIm I (1 - I) ⟨r, by linear_combination hr⟩ nI n1).elim
  | 2, 1, _, _ => exact (hIm I (1 - I) ⟨-r, by linear_combination -hr⟩ nI n1).elim
  | 1, 3, _, _ => exact (hIm I 2 ⟨r + I * s, by linear_combination hr + I * hs⟩ nI n3).elim
  | 3, 1, _, _ => exact (hIm I 2 ⟨-r + I * s, by linear_combination -hr + I * hs⟩ nI n3).elim
  | 2, 3, _, _ =>
    exact (hIm (I * I) (1 - I) ⟨r, by linear_combination hr⟩
      (fun h => (zdvd_mul hp I I h).elim nI nI) n1).elim
  | 3, 2, _, _ =>
    exact (hIm (I * I) (1 - I) ⟨-r, by linear_combination -hr⟩
      (fun h => (zdvd_mul hp I I h).elim nI nI) n1).elim

omit hI in
/-- Fermat: `(t^m)⁴ ≡ 1` for `p ∤ t`. -/
theorem fermat4_17 {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) : (p : ℤ) ∣ (t ^ (p / 4)) ^ 4 - 1 := by
  have e : (t ^ (p / 4)) ^ 4 = t ^ (p - 1) := by
    rw [← pow_mul]; congr 1; omega
  rw [e]
  have hf := flt hp t
  have hp1 : t ^ p = t * t ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hp.1; omega
  rw [hp1, show t * t ^ (p - 1) - t = t * (t ^ (p - 1) - 1) by ring] at hf
  exact (zdvd_mul hp _ _ hf).resolve_left ht

/-- **`t^m ≡ I^k`, `k = chiK t < 4`.** -/
theorem chiK17_spec {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) :
    chiK17 p I t < 4 ∧ (p : ℤ) ∣ t ^ (p / 4) - I ^ chiK17 p I t := by
  obtain ⟨s, hs⟩ := hI
  have h0 : ¬ t % p = 0 := fun h => ht (dvd_of_emod17 h)
  unfold chiK17
  rw [if_neg h0]
  by_cases c1 : (t ^ (p / 4) - 1) % p = 0
  · rw [if_pos c1]; exact ⟨by decide, by rw [pow_zero]; exact dvd_of_emod17 c1⟩
  rw [if_neg c1]
  by_cases c2 : (t ^ (p / 4) - I) % p = 0
  · rw [if_pos c2]; exact ⟨by decide, by rw [pow_one]; exact dvd_of_emod17 c2⟩
  rw [if_neg c2]
  by_cases c3 : (t ^ (p / 4) + 1) % p = 0
  · rw [if_pos c3]
    obtain ⟨r, hr⟩ := dvd_of_emod17 c3
    exact ⟨by decide, ⟨r - s, by linear_combination hr - hs⟩⟩
  rw [if_neg c3]
  refine ⟨by decide, ?_⟩
  obtain ⟨q, hq⟩ := fermat4_17 hp h1 ht
  generalize t ^ (p / 4) = X at *
  have hprod : (p : ℤ) ∣ (X - 1) * (X + 1) * ((X - I) * (X + I)) :=
    ⟨q - (X ^ 2 - 1) * s, by linear_combination hq - (X ^ 2 - 1) * hs⟩
  rcases zdvd_mul hp _ _ hprod with h | h
  · rcases zdvd_mul hp _ _ h with h | h
    · exact absurd (emod_of_dvd17 h) c1
    · exact absurd (emod_of_dvd17 h) c3
  · rcases zdvd_mul hp _ _ h with h | h
    · exact absurd (emod_of_dvd17 h) c2
    · obtain ⟨r, hr⟩ := h
      exact ⟨r - I * s, by linear_combination hr - I * hs⟩

theorem rho17_iU {k : ℕ} (hk : k < 4) : (p : ℤ) ∣ rho17 I (iU17 k) - I ^ k := by
  obtain ⟨s, hs⟩ := hI
  match k, hk with
  | 0, _ => exact ⟨0, by unfold rho17 iU17; simp only [Zsqrtd.re_one, Zsqrtd.im_one]; ring⟩
  | 1, _ => exact ⟨0, by unfold rho17 iU17; ring⟩
  | 2, _ => exact ⟨-s, by unfold rho17 iU17; simp only [Zsqrtd.re_neg, Zsqrtd.im_neg,
      Zsqrtd.re_one, Zsqrtd.im_one]; linear_combination -hs⟩
  | 3, _ => exact ⟨-(I * s), by unfold rho17 iU17; linear_combination -I * hs⟩

theorem pos_m17 : 0 < p / 4 := by have := p5_17 hp h1; omega

/-- **`ρ(χ(t)) ≡ t^m (mod p)`** for every `t`. -/
theorem chiG17_rho (t : ℤ) : (p : ℤ) ∣ rho17 I (chiG17 p I t) - t ^ (p / 4) := by
  by_cases ht : (p : ℤ) ∣ t
  · unfold chiG17; rw [chiK17_dvd ht]
    obtain ⟨r, hr⟩ := ht
    obtain ⟨j, hj⟩ : ∃ j, p / 4 = j + 1 := ⟨p / 4 - 1, by have := pos_m17 hp h1 hI; omega⟩
    refine ⟨-(r * t ^ j), ?_⟩
    show (0 : ℤ) + 0 * I - t ^ (p / 4) = _
    rw [hj, pow_succ]; rw [hr]; ring
  · obtain ⟨hk, hd⟩ := chiK17_spec hp h1 hI ht
    obtain ⟨a, ha⟩ := rho17_iU hp h1 hI hk
    obtain ⟨b, hb⟩ := hd
    exact ⟨a - b, by unfold chiG17; linear_combination ha - hb⟩

/-- `χ` is `p`-periodic. -/
theorem chiG17_congr {t t' : ℤ} (h : (p : ℤ) ∣ t - t') : chiG17 p I t = chiG17 p I t' := by
  unfold chiG17
  by_cases ht : (p : ℤ) ∣ t
  · have ht' : (p : ℤ) ∣ t' := by
      obtain ⟨a, ha⟩ := ht; obtain ⟨b, hb⟩ := h; exact ⟨a - b, by linear_combination ha - hb⟩
    rw [chiK17_dvd ht, chiK17_dvd ht']
  · have ht' : ¬ (p : ℤ) ∣ t' := fun ⟨a, ha⟩ => ht (by
      obtain ⟨b, hb⟩ := h; exact ⟨a + b, by linear_combination hb + ha⟩)
    obtain ⟨k1, d1⟩ := chiK17_spec hp h1 hI ht
    obtain ⟨k2, d2⟩ := chiK17_spec hp h1 hI ht'
    have d3 := dvd_trans h (pow_sub_dvd17 t t' (p / 4))
    obtain ⟨a, ha⟩ := d1; obtain ⟨b, hb⟩ := d2; obtain ⟨c, hc⟩ := d3
    rw [powI_inj17 hp h1 hI k1 k2 ⟨b - a + c, by linear_combination hb - ha + hc⟩]

/-- **`χ` is totally multiplicative.** -/
theorem chiG17_mul (s t : ℤ) : chiG17 p I (s * t) = chiG17 p I s * chiG17 p I t := by
  unfold chiG17
  by_cases hs : (p : ℤ) ∣ s
  · rw [chiK17_dvd hs, chiK17_dvd (Dvd.dvd.mul_right hs t), iU17_four]; rfl
  by_cases ht : (p : ℤ) ∣ t
  · rw [chiK17_dvd ht, chiK17_dvd (Dvd.dvd.mul_left ht s), mul_comm,
      iU17_four]; rfl
  have hst : ¬ (p : ℤ) ∣ s * t := fun h => (zdvd_mul hp s t h).elim hs ht
  obtain ⟨k1, ⟨a, ha⟩⟩ := chiK17_spec (I := I) hp h1 hI hs
  obtain ⟨k2, ⟨b, hb⟩⟩ := chiK17_spec (I := I) hp h1 hI ht
  obtain ⟨k3, ⟨c, hc⟩⟩ := chiK17_spec (I := I) hp h1 hI hst
  generalize chiK17 p I s = k at *
  generalize chiK17 p I t = l at *
  generalize chiK17 p I (s * t) = n at *
  -- `I^{k+l} ≡ I^{(k+l) % 4}`
  obtain ⟨q, hq⟩ := hI
  have e4 : (p : ℤ) ∣ I ^ (k + l) - I ^ ((k + l) % 4) := by
    have e : I ^ (k + l) = I ^ ((k + l) % 4) * (I ^ 4) ^ ((k + l) / 4) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [e]
    obtain ⟨w, hw⟩ := pow_sub_dvd17 (I ^ 4) 1 ((k + l) / 4)
    rw [one_pow] at hw
    exact ⟨I ^ ((k + l) % 4) * ((I ^ 2 - 1) * q * w), by
      linear_combination I ^ ((k + l) % 4) * hw + I ^ ((k + l) % 4) * w * (I ^ 2 - 1) * hq⟩
  obtain ⟨d, hd⟩ := e4
  have key : n = (k + l) % 4 := powI_inj17 hp h1 ⟨q, hq⟩ k3 (Nat.mod_lt _ (by decide))
    ⟨-c + t ^ (p / 4) * a + I ^ k * b + d, by
      rw [mul_pow] at hc; rw [pow_add] at hd; linear_combination -hc + t ^ (p / 4) * ha
        + I ^ k * hb + hd⟩
  rw [key, iU17_mul k k1 l k2]

theorem chiG17_one : chiG17 p I 1 = 1 := by
  unfold chiG17 chiK17
  have : ¬ (1 : ℤ) % p = 0 := fun h => ndvd17_one hp h1 (dvd_of_emod17 h)
  rw [if_neg this, one_pow, sub_self, Int.zero_emod, if_pos rfl]; rfl

/-- **`χ² = (·/p)`.** -/
theorem chiG17_sq (t : ℤ) : chiG17 p I t ^ 2 = (leg p t : GaussianInt) := by
  have h3 : 3 ≤ p := by have := p5_17 hp h1; omega
  unfold chiG17
  by_cases ht : (p : ℤ) ∣ t
  · rw [chiK17_dvd ht, leg_dvd hp ht]; rfl
  obtain ⟨hk, ⟨a, ha⟩⟩ := chiK17_spec (I := I) hp h1 hI ht
  obtain ⟨b, hb⟩ := euler_leg hp h3 t
  obtain ⟨q, hq⟩ := hI
  generalize chiK17 p I t = k at *
  have e2 : (p - 1) / 2 = 2 * (p / 4) := by omega
  rw [e2, show t ^ (2 * (p / 4)) = (t ^ (p / 4)) ^ 2 by rw [← pow_mul, mul_comm]] at hb
  -- `leg t ≡ (t^m)² ≡ I^{2k} ≡ (−1)^k`
  have hsq : (p : ℤ) ∣ leg p t - (I ^ 2) ^ k := by
    refine ⟨-b + (t ^ (p / 4) + I ^ k) * a, ?_⟩
    rw [show (I ^ 2) ^ k = (I ^ k) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]]
    linear_combination -hb + (t ^ (p / 4) + I ^ k) * ha
  have hm1 : ∀ j : ℕ, (p : ℤ) ∣ (I ^ 2) ^ j - (-1) ^ j := fun j => by
    have := pow_sub_dvd17 (I ^ 2) (-1) j
    exact dvd_trans ⟨q, by linear_combination hq⟩ this
  obtain ⟨r, hr⟩ := hm1 k
  obtain ⟨c, hc⟩ := hsq
  rcases leg_unit hp h3 t ht with hl | hl <;>
  rcases iU17_sq_cases k hk with ⟨e, hpar⟩ | ⟨e, hpar⟩ <;> rw [e, hl]
  · rfl
  · exfalso
    have : (-1 : ℤ) ^ k = -1 := by
      rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hl] at hc; rw [this] at hr
    exact ndvd17_two hp h1 ⟨c + r, by linear_combination hc + hr⟩
  · exfalso
    have : (-1 : ℤ) ^ k = 1 := by
      rw [show k = 2 * (k / 2) by omega, pow_mul]; norm_num
    rw [hl] at hc; rw [this] at hr
    exact ndvd17_two hp h1 ⟨-(c + r), by linear_combination -hc - hr⟩
  · rfl

end Chi

end TDLean.Millennium.BSD.CF

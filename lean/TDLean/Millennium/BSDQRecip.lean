import TDLean.Millennium.BSDQJac
import TDLean.Millennium.BSDp1BCCong

/-!
# Quartic reciprocity for rational primes, and the supplements, choice-free

Let `p ≡ 1 (mod 4)` be prime, `p = a² + b²` with `b` even, `π = a + bi`, and `I` with
`p ∣ I² + 1`, `p ∣ a + bI`. The quartic residue symbol `(t/π)₄` is `chiG17 p I t` (the unit
`i^k` with `t^{(p−1)/4} ≡ I^k (mod p)`, i.e. mod `π`). For every rational prime `ℓ ≠ p` this
file evaluates `(ℓ/π)₄` as an explicit function of `π mod ℓ` (resp. `mod 8`):

* **`recipL1`** (`ℓ ≡ 1 mod 4`, `ℓ ∣ J² + 1`): `(ℓ/π)₄ = χ_ℓ(a + bJ) · conj χ_ℓ(a − bJ)`
  (`chiL1`), where `χ_ℓ = chiG17 ℓ J` is the quartic character mod `ℓ`. This is quartic
  reciprocity `(ℓ/π)₄ = (π/λ)₄ (π/λ̄)₄`, `ℓ = λλ̄`.
* **`recipL3`** (`ℓ ≡ 3 mod 4`): `(ℓ/π)₄ = (−1/π)₄ · chiL3 ℓ π`, where `chiL3 ℓ α` is the unit
  `≡ α^{(ℓ+1)/2} N(α)^{(ℓ−3)/4} (mod ℓ)` (`= (α/ℓ)₄`, reciprocity for `−ℓ` primary).
* **`recipM1`**: `(−1/π)₄ = (−1)^{(p−1)/4}` (`chiM1`).
* **`recip2`**: `(2/π)₄ = χ₈(a + b) · i^{3(p−1)/4}` (`chi2`), via `(a + b)² ≡ 2ab`, `b ≡ aI`,
  `(a/p) = 1` (`leg_sum_two_sq`) and `((a + b)/p) = χ₈(a + b)` (quadratic reciprocity prime by
  prime, `BC.leg_of_primes`; `2p = (a + b)² + (a − b)²`).

The proofs of `recipL1` and `recipL3` take the Gauss-sum identities `gauss_frob1`,
`gauss_frob3` (`BSDQGauss`) with `J = ±π` (`BSDQJac.J_pm`), and reduce mod a prime of `ℤ[i]`
above `ℓ` (`ρ_J : i ↦ J`), resp. mod `ℓ` in `ℤ[i]` (`BSDQFrob.unit_of_pow3`).
-/

namespace TDLean.Millennium.BSD.QT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.CF.GR17

set_option linter.unusedSectionVars false

/-! ## 1. The local symbols -/

/-- The symbol `(α/ℓ)₄` at a split prime `ℓ ≡ 1 (mod 4)` (`ℓ ∣ J² + 1`), `α = x + iy`. -/
def chiL1 (l : ℕ) (J : ℤ) (x y : ℤ) : GaussianInt :=
  chiG17 l J (x + y * J) * cj17 (chiG17 l J (x - y * J))

/-- The index `c` with `α^{(ℓ+1)/2} N(α)^{(ℓ−3)/4} ≡ i^c (mod ℓ)`, or `4`. -/
def chiK3 (l : ℕ) (z : GaussianInt) : ℕ :=
  if (b3 l z - iU17 0).re % l = 0 ∧ (b3 l z - iU17 0).im % l = 0 then 0
  else if (b3 l z - iU17 1).re % l = 0 ∧ (b3 l z - iU17 1).im % l = 0 then 1
  else if (b3 l z - iU17 2).re % l = 0 ∧ (b3 l z - iU17 2).im % l = 0 then 2
  else if (b3 l z - iU17 3).re % l = 0 ∧ (b3 l z - iU17 3).im % l = 0 then 3 else 4

/-- The symbol `(α/ℓ)₄` at an inert prime `ℓ ≡ 3 (mod 4)`. -/
def chiL3 (l : ℕ) (x y : ℤ) : GaussianInt := iU17 (chiK3 l ⟨x, y⟩)

/-- `(−1/α)₄ = (−1)^{(N α − 1)/4}`. -/
def chiM1 (x y : ℤ) : GaussianInt := if ((x ^ 2 + y ^ 2) / 4) % 2 = 0 then 1 else -1

/-- `χ₈(n) = (2/|n|)` for odd `n`. -/
def c8z (n : ℤ) : ℤ := TDLean.Millennium.BSD.BC.c8 n.natAbs

/-- `(2/α)₄ = χ₈(x + y) i^{3(N α − 1)/4}`. -/
def chi2 (x y : ℤ) : GaussianInt :=
  (c8z (x + y) : GaussianInt) * iU17 ((3 * ((x ^ 2 + y ^ 2) / 4) % 4).toNat)

/-! ## 2. Reduction `ρ_J` and units -/

theorem rho_gdvd {l : ℕ} {J : ℤ} {z : GaussianInt} (h : GDvd l z) : (l : ℤ) ∣ rho17 J z := by
  obtain ⟨w, rfl⟩ := h
  refine ⟨w.re + w.im * J, ?_⟩
  unfold rho17; rw [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]; ring

theorem rho_pow {l : ℕ} {J : ℤ} (hJ : (l : ℤ) ∣ J ^ 2 + 1) (z : GaussianInt) :
    ∀ n : ℕ, (l : ℤ) ∣ rho17 J (z ^ n) - rho17 J z ^ n
  | 0 => ⟨0, by unfold rho17; rw [pow_zero, pow_zero, Zsqrtd.re_one, Zsqrtd.im_one]; ring⟩
  | n + 1 => by
    obtain ⟨a, ha⟩ := rho_pow hJ z n
    obtain ⟨b, hb⟩ := rho17_mul hJ (z ^ n) z
    rw [pow_succ, pow_succ]
    exact ⟨b + a * rho17 J z, by linear_combination hb + rho17 J z * ha⟩

theorem rho_cj (J : ℤ) (z : GaussianInt) : rho17 J (cj17 z) = rho17 (-J) z := by
  unfold rho17 cj17; ring

theorem rho_natCast (J : ℤ) (n : ℕ) : rho17 J (n : GaussianInt) = n := by
  unfold rho17; rw [Zsqrtd.re_natCast, Zsqrtd.im_natCast]; ring

theorem rho_neg (J : ℤ) (z : GaussianInt) : rho17 J (-z) = -rho17 J z := by
  unfold rho17; rw [Zsqrtd.re_neg, Zsqrtd.im_neg]; ring

/-- Units are determined by `ρ_J` mod a split prime `ℓ`. -/
theorem unit_rho_inj {l : ℕ} {J : ℤ} (hl : IsPrime l) (hl1 : l % 4 = 1) (hJ : (l : ℤ) ∣ J ^ 2 + 1)
    {c d : ℕ} (hc : c < 4) (hd : d < 4) (h : (l : ℤ) ∣ rho17 J (iU17 c) - rho17 J (iU17 d)) :
    c = d := by
  obtain ⟨a, ha⟩ := rho17_iU hl hl1 hJ hc
  obtain ⟨b, hb⟩ := rho17_iU hl hl1 hJ hd
  obtain ⟨e, he⟩ := h
  exact powI_inj17 hl hl1 hJ hc hd ⟨e - a + b, by linear_combination he - ha + hb⟩

theorem iU_mul_cj : ∀ c, c < 4 → ∀ d, d < 4 → iU17 c * cj17 (iU17 d) = iU17 ((c + 3 * d) % 4) := by
  decide +kernel

theorem iU_cj_pow : ∀ c, c < 5 → cj17 (iU17 c) = iU17 c ^ 3 := by decide +kernel

theorem chiK_lt4 {l : ℕ} {J : ℤ} (hl : IsPrime l) (hl1 : l % 4 = 1) (hJ : (l : ℤ) ∣ J ^ 2 + 1)
    {t : ℤ} (ht : ¬ (l : ℤ) ∣ t) : chiK17 l J t < 4 := (chiK17_spec hl hl1 hJ ht).1

/-- `p ∤ ℓ` for distinct primes. -/
theorem ndvd_primes {p l : ℕ} (hp : IsPrime p) (hl : IsPrime l) (hpl : l ≠ p) : ¬ (p : ℤ) ∣ (l : ℤ) := by
  intro h
  rcases hl.2 p (Int.ofNat_dvd.mp h) with e | e
  · have := hp.1; omega
  · exact hpl e.symm

theorem natCast_ne_zmod {p l : ℕ} [NeZero p] (hp : IsPrime p) (hl : IsPrime l) (hpl : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_natCast] at hv
  exact ndvd_primes hp hl hpl (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hv))

section Recip

variable {p : ℕ} {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
  {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (hπ : (p : ℤ) ∣ a + b * I)
include hp h1 hI hab hb hπ

/-- `J^{2n} = π^{2n}`. -/
theorem J_even_pow [NeZero p] (n : ℕ) : jJ17 p I ^ (2 * n) = (⟨a, b⟩ : GaussianInt) ^ (2 * n) := by
  rcases J_pm hp h1 hI hab hb hπ with e | e <;> rw [e]
  rw [pow_mul, pow_mul, neg_sq]

/-- `χ(k) χ(ℓ) = 1` for `kℓ = 1` in `ℤ/p`, and `χ(ℓ)` is a unit. -/
theorem chi_inv_unit [NeZero p] {l : ℕ} (hl : IsPrime l) (hlp : l ≠ p) {k : ZMod p} (hk : k * l = 1) :
    chiK17 p I (l : ℤ) < 4 ∧ chiK17 p I (k.val : ℤ) < 4 ∧
      zchi17 p I k * chiG17 p I (l : ℤ) = 1 := by
  have hk1 : chiK17 p I (l : ℤ) < 4 := (chiK17_spec hp h1 hI (ndvd_primes hp hl hlp)).1
  have h1z : zchi17 p I 1 = 1 := by
    rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by push_cast; rfl, zchi17_cast hp h1 hI,
      chiG17_one hp h1 hI]
  have hlc : zchi17 p I (l : ZMod p) = chiG17 p I (l : ℤ) := by
    rw [show (l : ZMod p) = ((l : ℤ) : ZMod p) by push_cast; rfl, zchi17_cast hp h1 hI]
  have hprod : zchi17 p I k * chiG17 p I (l : ℤ) = 1 := by rw [← hlc, ← zchi17_mul hp h1 hI, hk, h1z]
  refine ⟨hk1, ?_, hprod⟩
  have hl5 := chiK17_lt' (p := p) (I := I) (k.val : ℤ)
  rcases Nat.lt_or_ge (chiK17 p I (k.val : ℤ)) 4 with h | h
  · exact h
  · exfalso
    have e4 : chiK17 p I (k.val : ℤ) = 4 := by omega
    have : zchi17 p I k = iU17 4 := by rw [zchi17_def, chiG17, e4]
    rw [this, iU17_four] at hprod; exact absurd hprod (by decide)

/-- **Quartic reciprocity, `ℓ ≡ 1 (mod 4)`**: `(ℓ/π)₄ = χ_ℓ(a + bJ) conj χ_ℓ(a − bJ)`. -/
theorem recipL1 {l : ℕ} (hl : IsPrime l) (hl1 : l % 4 = 1) (hlp : l ≠ p) {Jl : ℤ}
    (hJl : (l : ℤ) ∣ Jl ^ 2 + 1) : chiG17 p I (l : ℤ) = chiL1 l Jl a b := by
  have hp5 := p5_17 hp h1
  haveI : NeZero p := ⟨by omega⟩
  obtain ⟨k', hk'⟩ := exists_inv17 hp h1 hI (natCast_ne_zmod hp hl hlp)
  have hk : k' * l = 1 := by rw [mul_comm]; exact hk'
  have G := gauss_frob1 hp h1 hI hl hl1 hk
  rw [J_even_pow hp h1 hI hab hb hπ] at G
  obtain ⟨hcl, hck, hprod⟩ := chi_inv_unit hp h1 hI hab hb hπ hl hlp hk
  -- `χ(k) = conj χ(ℓ)`
  have hcj : zchi17 p I k' = cj17 (chiG17 p I (l : ℤ)) := by
    rw [zchi17_def, chiG17, chiG17] at hprod ⊢
    exact (cj_iU_inv17 _ hcl _ hck (by rw [mul_comm]; exact hprod)).symm
  rw [hcj] at G
  -- reduce along `i ↦ −J`
  have hJm : (l : ℤ) ∣ (-Jl) ^ 2 + 1 := by rw [neg_sq]; exact hJl
  have R := rho_gdvd (J := -Jl) G
  rw [rho17_sub, rho_cj, neg_neg] at R
  set j := l / 4 with hj
  have hπm : rho17 (-Jl) (⟨a, b⟩ : GaussianInt) = a - b * Jl := by unfold rho17; ring
  have hpp : (l : ℤ) ∣ (p : ℤ) - (a + b * Jl) * (a - b * Jl) := by
    obtain ⟨r, hr⟩ := hJl; exact ⟨b ^ 2 * r, by rw [hab]; linear_combination b ^ 2 * hr⟩
  -- `ρ(π^{2j} p^j) ≡ (a − bJ)^{3j} (a + bJ)^j`
  have L1 : (l : ℤ) ∣ rho17 (-Jl) ((⟨a, b⟩ : GaussianInt) ^ (2 * j) * (p : GaussianInt) ^ j) -
      (a - b * Jl) ^ (3 * j) * (a + b * Jl) ^ j := by
    obtain ⟨u, hu⟩ := rho17_mul hJm ((⟨a, b⟩ : GaussianInt) ^ (2 * j)) ((p : GaussianInt) ^ j)
    obtain ⟨v, hv⟩ := rho_pow hJm (⟨a, b⟩ : GaussianInt) (2 * j)
    obtain ⟨w, hw⟩ := rho_pow hJm (p : GaussianInt) j
    rw [hπm] at hv
    rw [rho_natCast] at hw
    obtain ⟨x, hx⟩ := dvd_trans hpp (pow_sub_dvd17 _ _ j)
    rw [mul_pow] at hx
    refine ⟨u + rho17 (-Jl) ((p : GaussianInt) ^ j) * v + (a - b * Jl) ^ (2 * j) * (w + x), ?_⟩
    rw [show (a - b * Jl) ^ (3 * j) * (a + b * Jl) ^ j =
      (a - b * Jl) ^ (2 * j) * ((a + b * Jl) ^ j * (a - b * Jl) ^ j) by ring]
    linear_combination hu + rho17 (-Jl) ((p : GaussianInt) ^ j) * hv + (a - b * Jl) ^ (2 * j) * hw
      + (a - b * Jl) ^ (2 * j) * hx
  -- the two units
  have hna : ¬ (l : ℤ) ∣ a + b * Jl := fun h => ndvd_primes hl hp (Ne.symm hlp)
    (by obtain ⟨r, hr⟩ := h; obtain ⟨s, hs⟩ := hpp
        exact ⟨s + r * (a - b * Jl), by linear_combination hs + (a - b * Jl) * hr⟩)
  have hnb : ¬ (l : ℤ) ∣ a - b * Jl := fun h => ndvd_primes hl hp (Ne.symm hlp)
    (by obtain ⟨r, hr⟩ := h; obtain ⟨s, hs⟩ := hpp
        exact ⟨s + r * (a + b * Jl), by linear_combination hs + (a + b * Jl) * hr⟩)
  have c1 := chiK_lt4 hl hl1 hJl hna
  have c2 := chiK_lt4 hl hl1 hJl hnb
  have hX : chiL1 l Jl a b = iU17 ((chiK17 l Jl (a + b * Jl) + 3 * chiK17 l Jl (a - b * Jl)) % 4) := by
    unfold chiL1 chiG17; exact iU_mul_cj _ c1 _ c2
  -- `ρ_J(X) ≡ (a + bJ)^j (a − bJ)^{3j}`
  have L2 : (l : ℤ) ∣ rho17 Jl (chiL1 l Jl a b) - (a + b * Jl) ^ j * ((a - b * Jl) ^ j) ^ 3 := by
    unfold chiL1
    have e3 : cj17 (chiG17 l Jl (a - b * Jl)) = chiG17 l Jl (a - b * Jl) ^ 3 :=
      iU_cj_pow _ (chiK17_lt' _)
    rw [e3]
    obtain ⟨u, hu⟩ := rho17_mul hJl (chiG17 l Jl (a + b * Jl)) (chiG17 l Jl (a - b * Jl) ^ 3)
    obtain ⟨v, hv⟩ := rho_pow hJl (chiG17 l Jl (a - b * Jl)) 3
    obtain ⟨w1, hw1⟩ := chiG17_rho hl hl1 hJl (a + b * Jl)
    obtain ⟨w2, hw2⟩ := chiG17_rho hl hl1 hJl (a - b * Jl)
    obtain ⟨w3, hw3⟩ := pow_sub_dvd17 (rho17 Jl (chiG17 l Jl (a - b * Jl))) ((a - b * Jl) ^ (l / 4)) 3
    rw [hw2] at hw3
    refine ⟨u + rho17 Jl (chiG17 l Jl (a + b * Jl)) * (v + w2 * w3) + w1 * ((a - b * Jl) ^ j) ^ 3, ?_⟩
    linear_combination hu + rho17 Jl (chiG17 l Jl (a + b * Jl)) * hv
      + rho17 Jl (chiG17 l Jl (a + b * Jl)) * hw3 + ((a - b * Jl) ^ j) ^ 3 * hw1
  have key : (l : ℤ) ∣ rho17 Jl (chiG17 p I (l : ℤ)) - rho17 Jl (chiL1 l Jl a b) := by
    obtain ⟨r1, hr1⟩ := R; obtain ⟨r2, hr2⟩ := L1; obtain ⟨r3, hr3⟩ := L2
    exact ⟨r2 - r1 - r3, by
      rw [show (a - b * Jl) ^ (3 * j) = ((a - b * Jl) ^ j) ^ 3 by rw [← pow_mul, Nat.mul_comm j 3]] at hr2
      linear_combination hr2 - hr1 - hr3⟩
  rw [hX] at key ⊢
  unfold chiG17 at key ⊢
  rw [unit_rho_inj hl hl1 hJl hcl (Nat.mod_lt _ (by decide)) key]

theorem chiM1_val : chiM1 a b = if ((p / 4 : ℕ) % 2 = 0) then 1 else -1 := by
  unfold chiM1
  rw [← hab]
  have e : ((p : ℤ) / 4) % 2 = (((p / 4 : ℕ) % 2 : ℕ) : ℤ) := by omega
  rw [e]
  by_cases h : (p / 4) % 2 = 0
  · rw [if_pos h, h]; rfl
  · rw [if_neg h, if_neg (by omega)]

/-- **First supplement**: `(−1/π)₄ = (−1)^{(p−1)/4}`. -/
theorem recipM1 : chiG17 p I (-1) = chiM1 a b := by
  have hp5 := p5_17 hp h1
  rw [chiM1_val hp h1 hI hab hb hπ]
  have hnd : ¬ (p : ℤ) ∣ -1 := fun h => ndvd17_one hp h1 (Int.dvd_neg.mp h)
  obtain ⟨hk, ⟨r, hr⟩⟩ := chiK17_spec hp h1 hI hnd
  obtain ⟨s, hs⟩ := hI
  unfold chiG17
  by_cases hm : (p / 4) % 2 = 0
  · rw [if_pos hm]
    have e : (-1 : ℤ) ^ (p / 4) = 1 := by
      rw [show p / 4 = 2 * (p / 4 / 2) by omega, pow_mul]; norm_num
    rw [e] at hr
    have := powI_inj17 hp h1 ⟨s, hs⟩ hk (show 0 < 4 by decide) ⟨-r, by rw [pow_zero]; linear_combination -hr⟩
    rw [this]; rfl
  · rw [if_neg hm]
    have e : (-1 : ℤ) ^ (p / 4) = -1 := by
      rw [show p / 4 = 2 * (p / 4 / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [e] at hr
    have := powI_inj17 hp h1 ⟨s, hs⟩ hk (show 2 < 4 by decide) ⟨-s - r, by linear_combination -hr - hs⟩
    rw [this]; rfl

/-- **Quartic reciprocity, `ℓ ≡ 3 (mod 4)`**: `(ℓ/π)₄ = (−1/π)₄ (π/ℓ)₄`. -/
theorem recipL3 {l : ℕ} (hl : IsPrime l) (hl3 : l % 4 = 3) (hlp : l ≠ p) :
    chiG17 p I (l : ℤ) = chiM1 a b * chiL3 l a b := by
  have hp5 := p5_17 hp h1
  have hl3' : 3 ≤ l := by have := hl.1; omega
  haveI : NeZero p := ⟨by omega⟩
  obtain ⟨k', hk'⟩ := exists_inv17 hp h1 hI (natCast_ne_zmod hp hl hlp)
  have hk : k' * l = 1 := by rw [mul_comm]; exact hk'
  have G := gauss_frob3 hp h1 hI hl hl3 hk
  rw [show 2 * (l / 4) + 2 = 2 * (l / 4 + 1) by ring, J_even_pow hp h1 hI hab hb hπ] at G
  obtain ⟨hcl, hck, hprod⟩ := chi_inv_unit hp h1 hI hab hb hπ hl hlp hk
  -- `ε = χ(−1)`, `χ(k)³ = χ(ℓ)`
  have hε : zchb17 p I (-1) = chiG17 p I (-1) := by
    unfold zchb17
    rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by push_cast; rfl, zchi17_cast hp h1 hI,
      pow_succ, chiG17_sq hp h1 hI, leg_neg_one hp h1]; push_cast; ring
  have hk3 : zchi17 p I k' ^ 3 = chiG17 p I (l : ℤ) := by
    have h4 : zchi17 p I k' ^ 4 = 1 := by rw [zchi17_def, chiG17]; exact iU_pow4 _ hck
    linear_combination (chiG17 p I (l : ℤ)) * h4 - zchi17 p I k' ^ 3 * hprod
  rw [hε, hk3] at G
  -- `b3 ℓ π = π^{2(j+1)} p^j`
  have hb3 : b3 l (⟨a, b⟩ : GaussianInt) = (⟨a, b⟩ : GaussianInt) ^ (2 * (l / 4 + 1)) *
      (p : GaussianInt) ^ (l / 4) := by
    unfold b3 gN
    rw [show (l + 1) / 2 = 2 * (l / 4 + 1) by omega, show (l - 3) / 4 = l / 4 by omega]
    congr 2
    show (((a ^ 2 + b ^ 2 : ℤ)) : GaussianInt) = _
    rw [← hab]; push_cast; rfl
  rw [← hb3] at G
  -- `χ(−1)χ(ℓ)` is a unit, so it is `chiL3`
  have hm1 : chiG17 p I (-1) = iU17 0 ∨ chiG17 p I (-1) = iU17 2 := by
    rw [recipM1 hp h1 hI hab hb hπ, chiM1_val hp h1 hI hab hb hπ]
    by_cases h : (p / 4) % 2 = 0
    · left; rw [if_pos h]; rfl
    · right; rw [if_neg h]; rfl
  have hu : ∃ c, c < 4 ∧ chiG17 p I (-1) * chiG17 p I (l : ℤ) = iU17 c := by
    unfold chiG17 at hm1 ⊢
    rcases hm1 with e | e <;> rw [e]
    · exact ⟨_, Nat.mod_lt _ (by decide), (iU17_mul 0 (by decide) _ hcl).symm⟩
    · exact ⟨_, Nat.mod_lt _ (by decide), (iU17_mul 2 (by decide) _ hcl).symm⟩
  obtain ⟨c, hc, hce⟩ := hu
  rw [hce] at G
  -- `chiK3 ℓ π = c`
  have hK : chiK3 l ⟨a, b⟩ = c := by
    have hGc := fun c' (hc' : c' < 4) (h : GDvd l (b3 l ⟨a, b⟩ - iU17 c')) =>
      iU_inj3 hl3' hc hc' (by
        have := gdvd_sub h G
        rw [show b3 l ⟨a, b⟩ - iU17 c' - (b3 l ⟨a, b⟩ - iU17 c) = iU17 c - iU17 c' by ring] at this
        exact this)
    have hE : ∀ c', c' < 4 → ((b3 l ⟨a, b⟩ - iU17 c').re % l = 0 ∧
        (b3 l ⟨a, b⟩ - iU17 c').im % l = 0 ↔ c = c') := fun c' hc' => by
      constructor
      · rintro ⟨e1, e2⟩
        exact hGc c' hc' (gdvd_iff.mpr ⟨Int.dvd_of_emod_eq_zero e1, Int.dvd_of_emod_eq_zero e2⟩)
      · rintro rfl
        obtain ⟨d1, d2⟩ := gdvd_iff.mp G
        exact ⟨Int.emod_eq_zero_of_dvd d1, Int.emod_eq_zero_of_dvd d2⟩
    unfold chiK3
    match c, hc with
    | 0, _ => rw [if_pos ((hE 0 (by decide)).mpr rfl)]
    | 1, _ =>
      rw [if_neg (fun h => absurd ((hE 0 (by decide)).mp h) (by decide)),
        if_pos ((hE 1 (by decide)).mpr rfl)]
    | 2, _ =>
      rw [if_neg (fun h => absurd ((hE 0 (by decide)).mp h) (by decide)),
        if_neg (fun h => absurd ((hE 1 (by decide)).mp h) (by decide)),
        if_pos ((hE 2 (by decide)).mpr rfl)]
    | 3, _ =>
      rw [if_neg (fun h => absurd ((hE 0 (by decide)).mp h) (by decide)),
        if_neg (fun h => absurd ((hE 1 (by decide)).mp h) (by decide)),
        if_neg (fun h => absurd ((hE 2 (by decide)).mp h) (by decide)),
        if_pos ((hE 3 (by decide)).mpr rfl)]
  have hsq : chiG17 p I (-1) * chiG17 p I (-1) = 1 := by
    unfold chiG17 at hm1 ⊢; rcases hm1 with e | e <;> rw [e] <;> decide
  unfold chiL3
  rw [hK, ← hce, ← recipM1 hp h1 hI hab hb hπ]
  linear_combination (-(chiG17 p I (l : ℤ))) * hsq

end Recip

/-! ## 3. The second supplement -/

theorem c8z_neg (n : ℤ) : c8z (-n) = c8z n := by unfold c8z; rw [Int.natAbs_neg]

theorem c8z_mul (m n : ℤ) : c8z (m * n) = c8z m * c8z n := by
  unfold c8z; rw [Int.natAbs_mul, TDLean.Millennium.BSD.BC.c8_mul]

theorem powI_mod {p : ℕ} {I : ℤ} (hI : (p : ℤ) ∣ I ^ 2 + 1) (n : ℕ) :
    (p : ℤ) ∣ I ^ n - I ^ (n % 4) := by
  obtain ⟨s, hs⟩ := hI
  have e : I ^ n = I ^ (n % 4) * (I ^ 4) ^ (n / 4) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [e]
  obtain ⟨w, hw⟩ := pow_sub_dvd17 (I ^ 4) 1 (n / 4)
  rw [one_pow] at hw
  exact ⟨I ^ (n % 4) * ((I ^ 2 - 1) * s * w), by
    linear_combination I ^ (n % 4) * hw + I ^ (n % 4) * w * (I ^ 2 - 1) * hs⟩

section Supp2

variable {p : ℕ} {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
  {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (hπ : (p : ℤ) ∣ a + b * I)
include hp h1 hab hb

theorem a_odd : a % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · exfalso
    obtain ⟨r, hr⟩ : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero h
    obtain ⟨s, hs⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb
    have e : (p : ℤ) = 2 * (2 * r ^ 2 + 2 * s ^ 2) := by rw [hab, hr, hs]; ring
    generalize 2 * r ^ 2 + 2 * s ^ 2 = K at e
    omega
  · exact h

/-- `((a + b)/p) = χ₈(a + b)`. -/
theorem leg_apb : leg p (a + b) = c8z (a + b) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have ha := a_odd hp h1 hab hb
  set n := (a + b).natAbs with hn
  have hn0 : 0 < n := by omega
  have hsgn : leg p (a + b) = leg p (n : ℤ) := by
    rcases Int.natAbs_eq (a + b) with e | e
    · rw [← hn] at e; rw [e]
    · rw [← hn] at e
      rw [e, show -(n : ℤ) = -1 * n by ring, leg_mul hp hp3, leg_neg_one hp h1, one_mul]
  rw [hsgn]
  unfold c8z
  rw [← hn]
  refine TDLean.Millennium.BSD.BC.leg_of_primes hp hp3 TDLean.Millennium.BSD.BC.c8 rfl
    TDLean.Millennium.BSD.BC.c8_mul n hn0
    fun q hq hqn => ?_
  have hq3 : 3 ≤ q := by
    have h2 := hq.1
    rcases Nat.lt_or_ge q 3 with h | h
    · exfalso
      have : q = 2 := by omega
      subst this
      obtain ⟨r, hr⟩ := hqn
      have : (a + b) % 2 = 1 := by omega
      have : ((a + b).natAbs) % 2 = 1 := by omega
      omega
    · exact h
  have hqz : (q : ℤ) ∣ a + b := Int.ofNat_dvd_left.mpr hqn
  -- `q ≠ p`
  have hqp : p ≠ q := by
    rintro rfl
    obtain ⟨r, hr⟩ := hqz
    have hr0 : r ≠ 0 := by rintro rfl; omega
    have h1r := one_le_sq17 hr0
    have hsq : (a + b) * (a + b) ≤ 2 * (p : ℤ) := by
      have : 0 ≤ (a - b) * (a - b) := by
        rcases Int.le_total 0 (a - b) with h | h
        · exact Int.mul_nonneg h h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
      have e : 2 * (p : ℤ) = (a + b) * (a + b) + (a - b) * (a - b) := by rw [hab]; ring
      omega
    rw [hr] at hsq
    have : (p : ℤ) * p * 1 ≤ (p : ℤ) * p * (r * r) :=
      Int.mul_le_mul_of_nonneg_left h1r (Int.mul_nonneg (by omega) (by omega))
    have e : (p : ℤ) * r * (p * r) = p * p * (r * r) := by ring
    have hpp : 2 * (p : ℤ) < p * p := by
      have := Int.mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ p by omega) (show (0 : ℤ) ≤ p by omega)
      omega
    omega
  rw [TDLean.Millennium.BSD.QRCF.qr_one_mod4 hp hq h1 hq3 hqp]
  -- `leg q (2p) = 1`
  have hqab : ¬ (q : ℤ) ∣ a - b := by
    intro h
    obtain ⟨r, hr⟩ := hqz; obtain ⟨s, hs⟩ := h
    have h2a : (q : ℤ) ∣ 2 * a := ⟨r + s, by linear_combination hr + hs⟩
    have h2b : (q : ℤ) ∣ 2 * b := ⟨r - s, by linear_combination hr - hs⟩
    have n2 : ¬ (q : ℤ) ∣ 2 := not_dvd_small hq3 (by decide) (by decide)
    have hqa := (zdvd_mul hq _ _ h2a).resolve_left n2
    have hqb := (zdvd_mul hq _ _ h2b).resolve_left n2
    obtain ⟨u, hu⟩ := hqa; obtain ⟨v, hv⟩ := hqb
    have : (q : ℤ) ∣ (p : ℤ) := ⟨q * (u ^ 2 + v ^ 2), by rw [hab, hu, hv]; ring⟩
    rcases hp.2 q (Int.ofNat_dvd.mp this) with e | e
    · omega
    · exact hqp e.symm
  have h2p : leg q (2 * p) = 1 := by
    obtain ⟨r, hr⟩ := hqz
    rw [leg_congr q (v := (a - b) ^ 2) ⟨r * (q * r), by
      linear_combination 2 * hab + (a + b + q * r) * hr⟩]
    exact leg_sq hq hq3 _ hqab
  rw [leg_mul hq hq3, TDLean.Millennium.BSD.BC.leg_two_c8 hq hq3] at h2p
  have hc : TDLean.Millennium.BSD.BC.c8 q = 1 ∨ TDLean.Millennium.BSD.BC.c8 q = -1 := by
    unfold TDLean.Millennium.BSD.BC.c8 TDLean.Millennium.BSD.BC.c8r
    have hodd := prime_odd hq hq3
    by_cases h : q % 8 = 1 ∨ q % 8 = 7
    · left; rw [if_pos h]
    · right; rw [if_neg h, if_pos (by omega)]
  rcases hc with e | e <;> rw [e] at h2p ⊢
  · linear_combination h2p
  · linear_combination -h2p

include hI hπ

/-- `2^m ≡ ((a + b)/p) I^{3m} (mod p)`, `m = (p − 1)/4`. -/
theorem two_pow_cong : (p : ℤ) ∣ 2 ^ (p / 4) - leg p (a + b) * I ^ (3 * (p / 4)) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have ha := a_odd hp h1 hab hb
  set m := p / 4 with hm
  have hpm : (p - 1) / 2 = 2 * m := by omega
  -- `b ≡ aI`
  obtain ⟨s, hs⟩ := hI
  obtain ⟨t, ht⟩ := hπ
  have hbI : (p : ℤ) ∣ b - a * I := ⟨-(I * t) + b * s, by linear_combination -I * ht + b * hs⟩
  -- `(a + b)² ≡ 2 a² I`
  have hsq : (p : ℤ) ∣ (a + b) ^ 2 - 2 * a ^ 2 * I := by
    obtain ⟨r, hr⟩ := hbI
    exact ⟨1 + 2 * a * r, by linear_combination (-1 : ℤ) * hab + 2 * a * hr⟩
  have hpow := dvd_trans hsq (pow_sub_dvd17 ((a + b) ^ 2) (2 * a ^ 2 * I) m)
  obtain ⟨e1, he1⟩ := euler_leg hp hp3 (a + b)
  obtain ⟨e2, he2⟩ := euler_leg hp hp3 a
  rw [TDLean.Millennium.BSD.QRCF.leg_sum_two_sq hp h1 hab ha, hpm] at he2
  rw [hpm] at he1
  obtain ⟨e3, he3⟩ := hpow
  -- `I⁴ ≡ 1`
  have hI4 : (p : ℤ) ∣ (I ^ 4) ^ m - 1 := by
    have := pow_sub_dvd17 (I ^ 4) 1 m
    rw [one_pow] at this
    exact dvd_trans ⟨(I ^ 2 - 1) * s, by linear_combination (I ^ 2 - 1) * hs⟩ this
  obtain ⟨e4, he4⟩ := hI4
  refine ⟨I ^ (3 * m) * e1 - I ^ (3 * m) * e3 - 2 ^ m * I ^ m * I ^ (3 * m) * e2 - 2 ^ m * e4, ?_⟩
  have r1 : ((a + b) ^ 2) ^ m = (a + b) ^ (2 * m) := by rw [← pow_mul]
  have r2 : (2 * a ^ 2 * I) ^ m = 2 ^ m * a ^ (2 * m) * I ^ m := by
    rw [mul_pow, mul_pow, ← pow_mul]
  have r3 : (I ^ 4) ^ m = I ^ m * I ^ (3 * m) := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [r1, r2] at he3
  rw [r3] at he4
  linear_combination I ^ (3 * m) * he1 - I ^ (3 * m) * he3 - 2 ^ m * I ^ m * I ^ (3 * m) * he2
    - 2 ^ m * he4

/-- **Second supplement**: `(2/π)₄ = χ₈(a + b) i^{3(p−1)/4}`. -/
theorem recip2 : chiG17 p I 2 = chi2 a b := by
  have hp5 := p5_17 hp h1
  have hp3 : 3 ≤ p := by omega
  have hnd : ¬ (p : ℤ) ∣ 2 := ndvd17_two hp h1
  obtain ⟨hk, hd⟩ := chiK17_spec hp h1 hI hnd
  have hc := two_pow_cong hp h1 hI hab hb hπ
  rw [leg_apb hp h1 hab hb] at hc
  set m := p / 4 with hm
  -- the index of the right side
  have hNm : ((a ^ 2 + b ^ 2) / 4 : ℤ) = (m : ℤ) := by rw [← hab]; omega
  have hidx : ((3 * ((a ^ 2 + b ^ 2) / 4) % 4).toNat) = (3 * m) % 4 := by rw [hNm]; omega
  have hred := powI_mod hI (3 * m)
  obtain ⟨s, hs⟩ := hI
  have hodd : (a + b) % 2 = 1 := by have := a_odd hp h1 hab hb; omega
  have hcv : c8z (a + b) = 1 ∨ c8z (a + b) = -1 := by
    unfold c8z TDLean.Millennium.BSD.BC.c8 TDLean.Millennium.BSD.BC.c8r
    have : (a + b).natAbs % 2 = 1 := by omega
    by_cases h : (a + b).natAbs % 8 = 1 ∨ (a + b).natAbs % 8 = 7
    · left; rw [if_pos h]
    · right; rw [if_neg h, if_pos (by omega)]
  unfold chi2
  rw [hidx]
  unfold chiG17
  have hr3 : (3 * m) % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨r1, hr1⟩ := hd
  obtain ⟨r2, hr2⟩ := hc
  obtain ⟨r3, hr3'⟩ := hred
  rcases hcv with e | e <;> rw [e]
  · rw [e] at hr2
    have := powI_inj17 hp h1 ⟨s, hs⟩ hk hr3 ⟨-r1 + r2 + r3, by linear_combination -hr1 + hr2 + hr3'⟩
    rw [this]; push_cast; ring
  · rw [e] at hr2
    obtain ⟨r5, hr5⟩ := powI_mod ⟨s, hs⟩ ((3 * m) % 4 + 2)
    have := powI_inj17 hp h1 ⟨s, hs⟩ hk (Nat.mod_lt ((3 * m) % 4 + 2) (by decide))
      ⟨r2 - r1 - r3 + r5 - I ^ ((3 * m) % 4) * s, by
        rw [pow_add] at hr5
        linear_combination -hr1 + hr2 - hr3' + hr5 - I ^ ((3 * m) % 4) * hs⟩
    rw [this]
    have key : ∀ c, c < 4 → iU17 ((c + 2) % 4) = ((-1 : ℤ) : GaussianInt) * iU17 c := by
      decide +kernel
    exact key _ hr3

end Supp2

/-- info: 'TDLean.Millennium.BSD.QT.recipL1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms recipL1

/-- info: 'TDLean.Millennium.BSD.QT.recipL3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms recipL3

/-- info: 'TDLean.Millennium.BSD.QT.recipM1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms recipM1

/-- info: 'TDLean.Millennium.BSD.QT.recip2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms recip2

end TDLean.Millennium.BSD.QT

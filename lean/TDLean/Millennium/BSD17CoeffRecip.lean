import TDLean.Millennium.BSD17CoeffJac

/-!
# BSD (rank 2, `y² = x³ − 17x`): quartic reciprocity for `17`, choice-free

For a prime `p ≡ 1 (mod 4)`, `p ≠ 17`, `p = a² + b²`, `π = a + bi`, `m = (p − 1)/4`:

* `I = −a b^{p−2}` satisfies `I² ≡ −1`, `a + bI ≡ 0 (mod p)` (so `ρ(π) ≡ 0`);
* `J = uπ` with `u⁴ = 1` (`N(J) = p`, `π ∣ J`), so `J⁸ = π⁸` and, by `J17_cong`,
  `π⁸ p⁴ ≡ χ(17)⁻¹ (mod 17)`: **the quartic residue symbol `(17/π)₄` is the character
  `χ₁₇(π)` of `BSD17Coeff`** (`tab17_recip`, a finite check mod 17);
* **`recip17`**: `2 Re(χ̄₁₇(π) π) ≡ 2a · 17^m (mod p)`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open GR17

set_option linter.unusedSectionVars false

/-- `π⁸ N(π)⁴`. -/
def X17 (a b : ℤ) : GaussianInt := (⟨a, b⟩ : GaussianInt) ^ 8 * (((a ^ 2 + b ^ 2 : ℤ)) : GaussianInt) ^ 4

/-- The finite reciprocity check mod 17, as a boolean. -/
def chk17 (a0 b0 c : ℕ) : Bool :=
  (((a0 : ℤ) ^ 2 + (b0 : ℤ) ^ 2) % 17 == 0) || !((X17 a0 b0 - iU17 c).re % 17 == 0) ||
    !((X17 a0 b0 - iU17 c).im % 17 == 0) ||
    ((cRe17 (t17 a0 b0) == (iU17 c).re) && (cIm17 (t17 a0 b0) == (iU17 c).im))

theorem chk17_all : ∀ a0 : ℕ, a0 < 17 → ∀ b0 : ℕ, b0 < 17 → ∀ c : ℕ, c < 4 →
    chk17 a0 b0 c = true := by
  decide +kernel

/-- **The finite reciprocity check mod 17**: if `π⁸ N(π)⁴ ≡ i^c (mod 17)` then
`χ̄₁₇(π) = i^c`. -/
theorem tab17_recip (a0 : ℕ) (ha : a0 < 17) (b0 : ℕ) (hb : b0 < 17) (c : ℕ) (hc : c < 4)
    (h0 : ¬ ((a0 : ℤ) ^ 2 + (b0 : ℤ) ^ 2) % 17 = 0)
    (h1 : (X17 a0 b0 - iU17 c).re % 17 = 0) (h2 : (X17 a0 b0 - iU17 c).im % 17 = 0) :
    cRe17 (t17 a0 b0) = (iU17 c).re ∧ cIm17 (t17 a0 b0) = (iU17 c).im := by
  have h := chk17_all a0 ha b0 hb c hc
  unfold chk17 at h
  rw [show ((((a0 : ℤ) ^ 2 + (b0 : ℤ) ^ 2) % 17 == 0) = false) from beq_eq_false_iff_ne.mpr h0,
    show (((X17 a0 b0 - iU17 c).re % 17 == 0) = true) from beq_iff_eq.mpr h1,
    show (((X17 a0 b0 - iU17 c).im % 17 == 0) = true) from beq_iff_eq.mpr h2] at h
  simp only [Bool.false_or, Bool.not_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem cj_iU_inv17 : ∀ c, c < 4 → ∀ k, k < 4 → iU17 c * iU17 k = 1 → cj17 (iU17 c) = iU17 k := by
  decide +kernel

theorem iU_pow8 : ∀ c, c < 4 → iU17 c ^ 8 = 1 := by decide +kernel

theorem gpow_sub_dvd17 {R : Type*} [CommRing R] (x y : R) : ∀ n : ℕ, (x - y) ∣ x ^ n - y ^ n
  | 0 => ⟨0, by ring⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := gpow_sub_dvd17 x y n
    exact ⟨x ^ n + y * c, by rw [pow_succ, pow_succ]; linear_combination y * hc⟩

theorem t17_emod (a b : ℤ) : t17 a b = t17 (a % 17) (b % 17) := by
  unfold t17
  apply emod17_of_dvd
  have ha : (17 : ℤ) ∣ a - a % 17 := ⟨a / 17, by have := Int.emod_add_mul_ediv a 17; omega⟩
  have hb : (17 : ℤ) ∣ b - b % 17 := ⟨b / 17, by have := Int.emod_add_mul_ediv b 17; omega⟩
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  refine dvd17_mul ⟨r + 4 * s, by linear_combination hr + 4 * hs⟩
    (dvd17_pow3 ⟨r - 4 * s, by linear_combination hr - 4 * hs⟩)

/-- `X17` mod 17 depends only on `a, b mod 17`. -/
theorem X17_emod (a b : ℤ) : ∃ w : GaussianInt, X17 a b - X17 (a % 17) (b % 17) = 17 * w := by
  have ha : a = a % 17 + 17 * (a / 17) := (Int.emod_add_mul_ediv a 17).symm
  have hb : b = b % 17 + 17 * (b / 17) := (Int.emod_add_mul_ediv b 17).symm
  generalize a % 17 = a0 at ha
  generalize b % 17 = b0 at hb
  generalize a / 17 = qa at ha
  generalize b / 17 = qb at hb
  subst ha hb
  unfold X17
  obtain ⟨u, hu⟩ := gpow_sub_dvd17 (⟨a0 + 17 * qa, b0 + 17 * qb⟩ : GaussianInt) ⟨a0, b0⟩ 8
  obtain ⟨v, hv⟩ := gpow_sub_dvd17 ((((a0 + 17 * qa) ^ 2 + (b0 + 17 * qb) ^ 2 : ℤ)) : GaussianInt)
    (((a0 ^ 2 + b0 ^ 2 : ℤ)) : GaussianInt) 4
  have e1 : (⟨a0 + 17 * qa, b0 + 17 * qb⟩ : GaussianInt) - ⟨a0, b0⟩ = 17 * ⟨qa, qb⟩ := by
    refine Zsqrtd.ext ?_ ?_ <;>
      simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat,
        Zsqrtd.im_ofNat] <;> ring
  have e2 : ((((a0 + 17 * qa) ^ 2 + (b0 + 17 * qb) ^ 2 : ℤ)) : GaussianInt) -
      (((a0 ^ 2 + b0 ^ 2 : ℤ)) : GaussianInt) =
      17 * (((2 * a0 * qa + 17 * qa ^ 2 + 2 * b0 * qb + 17 * qb ^ 2 : ℤ)) : GaussianInt) := by
    push_cast; ring
  rw [e1] at hu
  rw [e2] at hv
  refine ⟨(⟨a0 + 17 * qa, b0 + 17 * qb⟩ : GaussianInt) ^ 8 *
      ((((2 * a0 * qa + 17 * qa ^ 2 + 2 * b0 * qb + 17 * qb ^ 2 : ℤ)) : GaussianInt) * v) +
      ⟨qa, qb⟩ * u * (((a0 ^ 2 + b0 ^ 2 : ℤ)) : GaussianInt) ^ 4, ?_⟩
  linear_combination (⟨a0 + 17 * qa, b0 + 17 * qb⟩ : GaussianInt) ^ 8 * hv
    + (((a0 ^ 2 + b0 ^ 2 : ℤ)) : GaussianInt) ^ 4 * hu

theorem gi17_dvd {z : GaussianInt} {w : GaussianInt} (h : z = 17 * w) :
    z.re % 17 = 0 ∧ z.im % 17 = 0 := by
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at h1 h2
  constructor
  · rw [h1]; exact Int.emod_eq_zero_of_dvd ⟨w.re, by ring⟩
  · rw [h2]; exact Int.emod_eq_zero_of_dvd ⟨w.im, by ring⟩

theorem nat_of_emod17 (a : ℤ) : ∃ n : ℕ, n < 17 ∧ a % 17 = n :=
  nat_of_range (by omega) (by omega)

/-- **From `π⁸ N(π)⁴ ≡ i^c (mod 17)` to the table**, for all integers `a, b`. -/
theorem tab17_of_cong (a b : ℤ) (hN : ¬ (17 : ℤ) ∣ a ^ 2 + b ^ 2) {c : ℕ} (hc : c < 4)
    {w : GaussianInt} (h : X17 a b - iU17 c = 17 * w) :
    cRe17 (t17 a b) = (iU17 c).re ∧ cIm17 (t17 a b) = (iU17 c).im := by
  obtain ⟨a0, ha0, ea⟩ := nat_of_emod17 a
  obtain ⟨b0, hb0, eb⟩ := nat_of_emod17 b
  obtain ⟨v, hv⟩ := X17_emod a b
  rw [ea, eb] at hv
  have h' : X17 a0 b0 - iU17 c = 17 * (w - v) := by linear_combination h - hv
  obtain ⟨r1, r2⟩ := gi17_dvd h'
  rw [t17_emod, ea, eb]
  refine tab17_recip a0 ha0 b0 hb0 c hc ?_ r1 r2
  intro h0
  apply hN
  have e : (17 : ℤ) ∣ (a ^ 2 + b ^ 2) - ((a0 : ℤ) ^ 2 + (b0 : ℤ) ^ 2) := by
    rw [← ea, ← eb]
    have ha : (17 : ℤ) ∣ a - a % 17 := ⟨a / 17, by have := Int.emod_add_mul_ediv a 17; omega⟩
    have hb : (17 : ℤ) ∣ b - b % 17 := ⟨b / 17, by have := Int.emod_add_mul_ediv b 17; omega⟩
    obtain ⟨r, hr⟩ := dvd17_mul ha ha
    obtain ⟨s, hs⟩ := dvd17_mul hb hb
    exact ⟨r + s, by linear_combination hr + hs⟩
  obtain ⟨q, hq⟩ := e
  obtain ⟨q', hq'⟩ := Int.dvd_of_emod_eq_zero h0
  exact ⟨q + q', by linear_combination hq + hq'⟩

section Recip

variable {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1)
include hp h1

/-- `I = −a b^{p−2}`: `a + bI ≡ 0` and `I² ≡ −1`. -/
theorem exists_I17 {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + b ^ 2) :
    ∃ I : ℤ, (p : ℤ) ∣ I ^ 2 + 1 ∧ (p : ℤ) ∣ a + b * I := by
  have h3 : 3 ≤ p := by have := p5_17 hp h1; omega
  have hnb : ¬ (p : ℤ) ∣ b := not_dvd_two_sq hp h3 (a := b) (b := a) (by rw [hab]; ring)
  have hf : (p : ℤ) ∣ b ^ (p - 1) - 1 := by
    have hf := flt hp b
    have e : b ^ p = b * b ^ (p - 1) := by rw [← pow_succ']; congr 1; have := hp.1; omega
    rw [e, show b * b ^ (p - 1) - b = b * (b ^ (p - 1) - 1) by ring] at hf
    exact (zdvd_mul hp _ _ hf).resolve_left hnb
  obtain ⟨r, hr⟩ := hf
  have e2 : b * b ^ (p - 2) = b ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hp.1; omega
  refine ⟨-a * b ^ (p - 2), ?_, ⟨-(a * r), by linear_combination (-a) * hr - a * e2⟩⟩
  have hd : (p : ℤ) ∣ b * b * ((-a * b ^ (p - 2)) ^ 2 + 1) :=
    ⟨a ^ 2 * (b ^ (p - 1) + 1) * r + 1, by
      linear_combination a ^ 2 * (b ^ (p - 1) + 1) * hr - hab
        + (a ^ 2 * (b * b ^ (p - 2) + b ^ (p - 1))) * e2⟩
  rcases zdvd_mul hp _ _ hd with h | h
  · exact absurd ((zdvd_mul hp _ _ h).elim id id) hnb
  · exact h

omit hp h1 in
theorem pmul_iU17 (n : ℤ) : (n : GaussianInt) * iU17 0 = ⟨n, 0⟩ ∧
    (n : GaussianInt) * iU17 1 = ⟨0, n⟩ ∧ (n : GaussianInt) * iU17 2 = ⟨-n, 0⟩ ∧
    (n : GaussianInt) * iU17 3 = ⟨0, -n⟩ := by
  refine ⟨Zsqrtd.ext ?_ ?_, Zsqrtd.ext ?_ ?_, Zsqrtd.ext ?_ ?_, Zsqrtd.ext ?_ ?_⟩ <;>
    simp only [iU17, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_neg, Zsqrtd.im_neg] <;> ring

omit hp h1 in
theorem sq_eq_sq17 {X q : ℤ} (h : X * X = q * q) : X = q ∨ X = -q := by
  have : (X - q) * (X + q) = 0 := by linear_combination h
  rcases Int.mul_eq_zero.mp this with e | e
  · left; linear_combination e
  · right; linear_combination e

/-- **`J = u π`** with `u ∈ {±1, ±i}`. -/
theorem J17_unit {I : ℤ} [NeZero p] (hI : (p : ℤ) ∣ I ^ 2 + 1) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hπ : (p : ℤ) ∣ a + b * I) :
    ∃ c, c < 4 ∧ jJ17 p I = iU17 c * ⟨a, b⟩ := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hpz : (p : ℤ) ≠ 0 := by omega
  have hN := J17_norm hp h1 hI
  obtain ⟨r0, hr0⟩ := J17_rho hp h1 hI
  generalize jJ17 p I = J at hN hr0 ⊢
  obtain ⟨s0, hs0⟩ := hπ
  unfold rho17 at hr0
  have hD1 : J.re * b - J.im * a = p * (r0 * b - J.im * s0) := by
    linear_combination b * hr0 - J.im * hs0
  generalize r0 * b - J.im * s0 = k1 at hD1
  have hsum : (J.re * a + J.im * b) * (J.re * a + J.im * b) + (p * k1) * (p * k1) = (p : ℤ) * p := by
    rw [← hD1]; linear_combination (a ^ 2 + b ^ 2) * hN - (p : ℤ) * hab
  -- `J π̄ = p u`
  have hJc : J * (⟨a, -b⟩ : GaussianInt) = ⟨J.re * a + J.im * b, -(J.re * b - J.im * a)⟩ :=
    Zsqrtd.ext (by rw [Zsqrtd.re_mul]; ring) (by rw [Zsqrtd.im_mul]; ring)
  have hππ : (⟨a, -b⟩ : GaussianInt) * ⟨a, b⟩ = (((p : ℤ)) : GaussianInt) :=
    Zsqrtd.ext (by rw [Zsqrtd.re_mul, Zsqrtd.re_intCast, hab]; ring)
      (by rw [Zsqrtd.im_mul, Zsqrtd.im_intCast]; ring)
  have hu : ∃ c, c < 4 ∧ (⟨J.re * a + J.im * b, -(J.re * b - J.im * a)⟩ : GaussianInt) =
      (((p : ℤ)) : GaussianInt) * iU17 c := by
    obtain ⟨m0, m1, m2, m3⟩ := pmul_iU17 (p : ℤ)
    rcases k_small hp0 hsum with hk | hk
    · rw [hk, Int.mul_zero] at hD1 hsum
      have hsq : (J.re * a + J.im * b) * (J.re * a + J.im * b) = (p : ℤ) * p := by
        linear_combination hsum
      rcases sq_eq_sq17 hsq with e | e
      · exact ⟨0, by decide, by rw [m0]; exact Zsqrtd.ext e (by rw [hD1]; rfl)⟩
      · exact ⟨2, by decide, by rw [m2]; exact Zsqrtd.ext e (by rw [hD1]; rfl)⟩
    · rw [hk] at hsum
      have hk2 : k1 * k1 = 1 * 1 := by
        refine Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hpz hpz) ?_
        linear_combination hsum
      rcases sq_eq_sq17 hk2 with e | e
      · exact ⟨3, by decide, by rw [m3]; exact Zsqrtd.ext hk (by rw [hD1, e]; ring)⟩
      · exact ⟨1, by decide, by rw [m1]; exact Zsqrtd.ext hk (by rw [hD1, e]; ring)⟩
  obtain ⟨c, hc, hcu⟩ := hu
  refine ⟨c, hc, gi_cancel17 hpz ?_⟩
  rw [← hππ]
  linear_combination (⟨a, b⟩ : GaussianInt) * hJc + (⟨a, b⟩ : GaussianInt) * hcu
    - (iU17 c * ⟨a, b⟩) * hππ

/-- **`(17/π)₄ = χ₁₇(π)`, in the form `2 Re(χ̄₁₇(π) π) ≡ 2a · 17^m (mod p)`.** -/
theorem recip17 (h17 : p ≠ 17) (a b : ℤ) (hab : (p : ℤ) = a ^ 2 + b ^ 2) :
    (p : ℤ) ∣ 2 * psiRe17 a b - 2 * a * 17 ^ (p / 4) := by
  have h3 : 3 ≤ p := by have := p5_17 hp h1; omega
  haveI : NeZero p := ⟨by omega⟩
  obtain ⟨I, hI, hπ⟩ := exists_I17 hp h1 hab
  -- `17` is a unit mod `p`
  have h17z : (17 : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, show (17 : ZMod p) = ((17 : ℕ) : ZMod p) from Nat.cast_ofNat.symm,
      ZMod.val_natCast] at hv
    rcases isPrime17.2 p (Nat.dvd_of_mod_eq_zero hv) with e | e
    · have := hp.1; omega
    · exact h17 e
  obtain ⟨k, hk'⟩ := exists_inv17 hp h1 hI h17z
  have hk : k * 17 = 1 := by rw [mul_comm]; exact hk'
  obtain ⟨w, hw⟩ := J17_cong hp h1 hI hk
  obtain ⟨c, hc, hJ⟩ := J17_unit hp h1 hI hab hπ
  -- `χ(k) χ(17) = 1`
  have h1z : zchi17 p I 1 = 1 := by
    rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by push_cast; rfl, zchi17_cast hp h1 hI,
      chiG17_one hp h1 hI]
  have h17c : zchi17 p I 17 = chiG17 p I 17 := by
    rw [show (17 : ZMod p) = ((17 : ℤ) : ZMod p) by push_cast; rfl, zchi17_cast hp h1 hI]
  have hprod : zchi17 p I k * zchi17 p I 17 = 1 := by rw [← zchi17_mul hp h1 hI, hk, h1z]
  have hkk : zchi17 p I k = iU17 (chiK17 p I (k.val : ℤ)) := rfl
  have hkk' : chiG17 p I 17 = iU17 (chiK17 p I 17) := rfl
  rw [h17c, hkk, hkk'] at hprod
  rw [hkk] at hw
  have hl1 := chiK17_lt' (p := p) (I := I) (k.val : ℤ)
  have hl2 := chiK17_lt' (p := p) (I := I) 17
  generalize chiK17 p I (k.val : ℤ) = c' at hprod hw hl1
  generalize hK17 : chiK17 p I 17 = k17 at hprod hl2
  have hc' : c' < 4 := by
    rcases Nat.lt_or_ge c' 4 with h | h
    · exact h
    · exfalso; have : c' = 4 := by omega
      subst this; rw [iU17_four] at hprod; exact absurd hprod (by decide)
  have hk17 : k17 < 4 := by
    rcases Nat.lt_or_ge k17 4 with h | h
    · exact h
    · exfalso; have : k17 = 4 := by omega
      subst this; rw [mul_comm, iU17_four] at hprod; exact absurd hprod (by decide)
  -- `π⁸ p⁴ ≡ χ(k) (mod 17)`, then the table
  have hX : X17 a b - iU17 c' = 17 * w := by
    rw [← hw, hJ, mul_pow, iU_pow8 c hc, one_mul]
    unfold X17
    rw [← hab]; push_cast; ring
  have hN17 : ¬ (17 : ℤ) ∣ a ^ 2 + b ^ 2 := by
    rw [← hab]; intro h
    rcases hp.2 17 (Int.ofNat_dvd.mp h) with e | e
    · exact absurd e (by decide)
    · exact h17 e.symm
  obtain ⟨t1, t2⟩ := tab17_of_cong a b hN17 hc' hX
  -- `2 Re(uπ) ≡ 2a·17^m`
  set u := iU17 c' with hu
  have hpsi : psiRe17 a b = (u * ⟨a, b⟩).re := by
    unfold psiRe17; rw [t1, t2, Zsqrtd.re_mul]; ring
  have hz2 : 2 * (u * ⟨a, b⟩).re = rho17 I (u * ⟨a, b⟩) + rho17 I (cj17 (u * ⟨a, b⟩)) := by
    unfold rho17 cj17; ring
  have hcj : cj17 (u * ⟨a, b⟩) = iU17 k17 * ⟨a, -b⟩ := by
    rw [cj17_mul, hu, cj_iU_inv17 c' hc' k17 hk17 hprod]; rfl
  obtain ⟨f1, e1⟩ := rho17_mul hI u ⟨a, b⟩
  obtain ⟨f2, e2⟩ := rho17_mul hI (iU17 k17) ⟨a, -b⟩
  obtain ⟨f3, e3⟩ := chiG17_rho hp h1 hI 17
  rw [hkk', hK17] at e3
  obtain ⟨f4, e4⟩ := hπ
  rw [hcj] at hz2
  rw [hpsi]
  have r1 : rho17 I (⟨a, b⟩ : GaussianInt) = a + b * I := rfl
  have r2 : rho17 I (⟨a, -b⟩ : GaussianInt) = a + -b * I := rfl
  rw [r1] at e1
  rw [r2] at e2
  exact ⟨f1 + rho17 I u * f4 + f2 + rho17 I (iU17 k17) * (-f4) + 2 * a * f3, by
    linear_combination hz2 + e1 + rho17 I u * e4 + e2 - rho17 I (iU17 k17) * e4 + 2 * a * e3⟩

end Recip

end TDLean.Millennium.BSD.CF

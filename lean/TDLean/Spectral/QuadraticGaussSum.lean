/-
  TDLean.Spectral.QuadraticGaussSum

  ORACLE: spectral-theory/QuadraticGaussSum.v

  WHAT IS PROVED. All 12 Rocq results. For an odd prime `p`, a primitive root `g`
  (`ord p g = p − 1`) and `a₀` with `2 a₀ = p − 1`, the quadratic character
  `χ = dchar p g a₀` and its Gauss sum `G = gauss p g a₀ = Σ_{n=1}^{p−1} χ(n) ζ^n` satisfy
  * `chi_real`: `conj χ(n) = χ(n)`; `chi_neg1_sq`, `chi_neg1_cases`: `χ(−1) = ±1`;
  * `w_pow_pm1`, `wc_reindex`: `ζ^{(p−1)x} = conj ζ^x`, `ζ̄^{(p−1)x mod p} = ζ^x`;
  * `gauss_conj_chi`: `conj G = χ(−1) G`; `gauss_sq`: `G² = χ(−1) p`;
  * `quadratic_gauss_sum_sq`: for odd `p` there is a primitive root with `G² = χ(−1)p`,
    `χ(−1) = ±1`, `G² = ±p`. Also `pow_real_eq`, `Hp2`, `H0p`, `H0p1`.

  BEYOND ROCQ (the sign Rocq "leaves for future work").
  * `chi_neg1_eq`: `χ(−1) = (−1)^{a₀}`, via `g^{a₀} ≡ −1` (`pw_half_eq`, `dlog_pm1`);
  * `gauss_sq_sign`: `G² = (−1)^{(p−1)/2} p`; `gauss_sq_mod4_one`/`_three`: `G² = p` if
    `p ≡ 1 (mod 4)` and `G² = −p` if `p ≡ 3 (mod 4)`.

  MATHLIB IDENTIFICATIONS.
  * `dchar_quadratic_eq_legendreSym`: `χ(n) = legendreSym p n` (the Rocq character IS the
    Legendre symbol); `dcharMC_quadratic_eq`: `dcharMC p g a₀` is mathlib's
    `quadraticChar (ZMod p)` pushed to `ℂ`.
  * `dcharMC_isQuadratic` (`MulChar.IsQuadratic`) and `gauss_sq_mathlib`: `gauss_sq`
    re-derived from mathlib's `gaussSum_sq`.

  FINDINGS. All true as stated, none vacuous. `w_pow_pm1` holds for every `x` (the range
  hypothesis is unused), and `chi_real`/`chi_neg1_*` need neither primality nor `0 < a₀`
  beyond `2 a₀ = p − 1`. `Ha0 : 0 < a₀ < p − 1` follows from `2 a₀ = p − 1` and `p ≥ 3`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace TDLean.Spectral.QuadraticGaussSum

open Complex
open TDLean.Spectral.RootsOfUnity (w w_pow_N w_eq_exp)
open TDLean.Spectral.DFTInversion (wc wc_w_1 wc_pow_N Cnorm2_w)
open TDLean.Spectral.CharactersModN (conj_w_pow)
open TDLean.Spectral.DirichletModP (dchar dlog dlog_pow dchar_mul dchar_eq_dcharMC dcharMC
  Cpow_w_mod)
open TDLean.Spectral.ZmodOrder (ord pw)
open TDLean.Spectral.GaussSum (gauss gauss_conj_eq Sf_ext Sf_reindex_mul Sf_scale_l chi_mod
  chi_norm1 gauss_abs gauss_eq_gaussSum dcharMC_ne_one)

/-! ## §0 A real power of `w` -/

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : pow_real_eq.
If `w^{2k} = 1` then `w̄^k = w^k`. -/
theorem pow_real_eq (N k : ℕ) (h : w N ^ (k + k) = 1) : wc N ^ k = w N ^ k := by
  have hBA : wc N ^ k * w N ^ k = 1 := by rw [← mul_pow, wc_w_1, one_pow]
  have hAA : w N ^ k * w N ^ k = 1 := by rw [← pow_add]; exact h
  linear_combination (w N ^ k) * hBA - (wc N ^ k) * hAA

/-! ## The quadratic character -/

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : Hp2. -/
theorem Hp2 (p : ℕ) (hp : p.Prime) : 2 ≤ p := hp.two_le

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : H0p. -/
theorem H0p (p : ℕ) (hp : p.Prime) : 0 < p := hp.pos

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : H0p1. -/
theorem H0p1 (p : ℕ) (hp : p.Prime) : 0 < p - 1 := by have := hp.two_le; omega

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : chi_real.
The quadratic character is real-valued (needs only `2 a₀ = p − 1`). -/
theorem chi_real (p g a0 : ℕ) (hhalf : 2 * a0 = p - 1) (n : ℕ) :
    starRingEnd ℂ (dchar p g a0 n) = dchar p g a0 n := by
  unfold dchar
  split_ifs
  · simp
  · rw [conj_w_pow]
    apply pow_real_eq
    rw [show a0 * dlog p g (n % p) + a0 * dlog p g (n % p) = (2 * a0) * dlog p g (n % p) by ring,
      hhalf, pow_mul]
    rcases Nat.eq_zero_or_pos (p - 1) with h | h
    · rw [h, pow_zero, one_pow]
    · rw [w_pow_N _ h, one_pow]

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : chi_neg1_sq. `χ(−1)² = 1`. -/
theorem chi_neg1_sq (p g a0 : ℕ) (hp : p.Prime) (hhalf : 2 * a0 = p - 1) :
    dchar p g a0 (p - 1) * dchar p g a0 (p - 1) = 1 := by
  have h := chi_norm1 p g a0 (p - 1) ⟨by have := hp.two_le; omega, le_rfl⟩
  rwa [chi_real p g a0 hhalf] at h

/-- A real `c` with `c · c = 1` is `±1`. -/
theorem eq_one_or_neg_one_of_mul_self {c : ℂ} (h : c * c = 1) : c = 1 ∨ c = -1 := by
  have : (c - 1) * (c + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : chi_neg1_cases. `χ(−1) = ±1`. -/
theorem chi_neg1_cases (p g a0 : ℕ) (hp : p.Prime) (hhalf : 2 * a0 = p - 1) :
    dchar p g a0 (p - 1) = 1 ∨ dchar p g a0 (p - 1) = -1 :=
  eq_one_or_neg_one_of_mul_self (chi_neg1_sq p g a0 hp hhalf)

/-- Every value of the quadratic character is `0`, `1` or `−1`. -/
theorem chi_cases (p g a0 : ℕ) (hp : p.Prime) (hhalf : 2 * a0 = p - 1) (n : ℕ) :
    dchar p g a0 n = 0 ∨ dchar p g a0 n = 1 ∨ dchar p g a0 n = -1 := by
  by_cases hn : n % p = 0
  · left; simp [dchar, hn]
  · right
    rw [← chi_mod]
    apply eq_one_or_neg_one_of_mul_self
    have h := chi_norm1 p g a0 (n % p)
      ⟨by omega, by have := Nat.mod_lt n hp.pos; omega⟩
    rwa [chi_real p g a0 hhalf] at h

/-! ## §2 Reflection on additive roots -/

theorem w_pow_pred (p : ℕ) (hp : 0 < p) : w p ^ (p - 1) = wc p := by
  have h := wc_w_1 p
  calc w p ^ (p - 1) = w p ^ (p - 1) * (wc p * w p) := by rw [h, mul_one]
    _ = wc p * w p ^ (p - 1 + 1) := by ring
    _ = wc p := by rw [Nat.sub_add_cancel hp, w_pow_N p hp, mul_one]

theorem wc_pow_pred (p : ℕ) (hp : 0 < p) : wc p ^ (p - 1) = w p := by
  have h := wc_w_1 p
  calc wc p ^ (p - 1) = wc p ^ (p - 1) * (wc p * w p) := by rw [h, mul_one]
    _ = wc p ^ (p - 1 + 1) * w p := by ring
    _ = w p := by rw [Nat.sub_add_cancel hp, wc_pow_N p hp, one_mul]

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : w_pow_pm1.
`ζ^{(p−1)x} = conj (ζ^x)`; true for every `x` (Rocq assumes `1 ≤ x ≤ p − 1`). -/
theorem w_pow_pm1 (p : ℕ) (hp : p.Prime) (x : ℕ) :
    w p ^ ((p - 1) * x) = starRingEnd ℂ (w p ^ x) := by
  rw [pow_mul, w_pow_pred p hp.pos, conj_w_pow]

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : wc_reindex. `ζ̄^{(p−1)x mod p} = ζ^x`. -/
theorem wc_reindex (p : ℕ) (hp : p.Prime) (x : ℕ) :
    wc p ^ ((p - 1) * x % p) = w p ^ x := by
  rw [← DFTConvolution.pow_mod_of_pow_eq_one (wc_pow_N p hp.pos), pow_mul,
    wc_pow_pred p hp.pos]

/-! ## §3–4 Reflection identity and the square -/

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : gauss_conj_chi. `conj G = χ(−1) G`. -/
theorem gauss_conj_chi (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hhalf : 2 * a0 = p - 1) :
    starRingEnd ℂ (gauss p g a0) = dchar p g a0 (p - 1) * gauss p g a0 := by
  have hp2 := hp.two_le
  rw [gauss_conj_eq,
    Sf_ext _ (fun b => dchar p g a0 b * wc p ^ b) _ fun b _ => by rw [chi_real p g a0 hhalf],
    Sf_reindex_mul _ (p - 1) p hp (ZmodPStar.unit_not_div p (p - 1) (by omega) le_rfl),
    gauss, ← Sf_scale_l]
  refine Sf_ext _ _ _ fun x _ => ?_
  rw [chi_mod, dchar_mul p g hp hg hord, wc_reindex p hp]
  ring

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : gauss_sq. **`G² = χ(−1) p`**. -/
theorem gauss_sq (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (ha0 : 0 < a0 ∧ a0 < p - 1) (hhalf : 2 * a0 = p - 1) :
    gauss p g a0 * gauss p g a0 = dchar p g a0 (p - 1) * ((p : ℝ) : ℂ) := by
  have h1 := gauss_abs p g a0 hp hg hord ha0
  rw [gauss_conj_chi p g a0 hp hg hord hhalf] at h1
  have h2 := chi_neg1_sq p g a0 hp hhalf
  linear_combination dchar p g a0 (p - 1) * h1 - gauss p g a0 * gauss p g a0 * h2

/-- ORACLE: spectral-theory/QuadraticGaussSum.v : quadratic_gauss_sum_sq.
For an odd prime there is a primitive root with `G² = χ(−1) p`, `χ(−1) = ±1`, `G² = ±p`. -/
theorem quadratic_gauss_sum_sq (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 ∧
      gauss p g ((p - 1) / 2) * gauss p g ((p - 1) / 2)
        = dchar p g ((p - 1) / 2) (p - 1) * ((p : ℝ) : ℂ) ∧
      (dchar p g ((p - 1) / 2) (p - 1) = 1 ∨ dchar p g ((p - 1) / 2) (p - 1) = -1) ∧
      (gauss p g ((p - 1) / 2) * gauss p g ((p - 1) / 2) = ((p : ℝ) : ℂ) ∨
        gauss p g ((p - 1) / 2) * gauss p g ((p - 1) / 2) = -((p : ℝ) : ℂ)) := by
  have hp2 := hp.two_le
  have hhalf : 2 * ((p - 1) / 2) = p - 1 := by omega
  have ha0 : 0 < (p - 1) / 2 ∧ (p - 1) / 2 < p - 1 := by omega
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  have hsq := gauss_sq p g _ hp hg hord ha0 hhalf
  refine ⟨g, hg, hord, hsq, chi_neg1_cases p g _ hp hhalf, ?_⟩
  rcases chi_neg1_cases p g _ hp hhalf with e | e
  · left; rw [hsq, e, one_mul]
  · right; rw [hsq, e, neg_one_mul]

/-! ## Beyond Rocq: the sign -/

/-- `g^{a₀} ≡ −1 (mod p)` for a primitive root `g` and `2 a₀ = p − 1`. -/
theorem pow_half_eq_neg_one (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hhalf : 2 * a0 = p - 1) (ha0 : 0 < a0) :
    (g : ZMod p) ^ a0 = -1 := by
  haveI := Fact.mk hp
  have hpr := (PrimitiveRoot.ord_eq_iff_isPrimitiveRoot p g hp hg).1 hord
  have h2 := hpr.pow_of_dvd (by omega : a0 ≠ 0) ⟨2, by omega⟩
  rw [show (p - 1) / a0 = 2 by rw [← hhalf]; exact Nat.mul_div_cancel _ ha0] at h2
  exact h2.eq_neg_one_of_two_right

theorem pw_half_eq (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hhalf : 2 * a0 = p - 1) (ha0 : 0 < a0) : pw p g a0 = p - 1 := by
  have hp2 := hp.two_le
  have hc : ((pw p g a0 : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [PrimitiveRoot.cast_pw, pow_half_eq_neg_one p g a0 hp hg hord hhalf ha0,
      Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hlt : pw p g a0 < p := Nat.mod_lt _ hp.pos
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hc
  exact hc

/-- `dlog (−1) = (p − 1)/2`. -/
theorem dlog_pm1 (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hhalf : 2 * a0 = p - 1) (ha0 : 0 < a0) : dlog p g (p - 1) = a0 := by
  rw [← pw_half_eq p g a0 hp hg hord hhalf ha0]
  exact dlog_pow p g a0 hp hg hord (by omega)

/-- `w_{2a₀}^{a₀} = −1`. -/
theorem w_pow_half (a0 : ℕ) (ha0 : 0 < a0) : w (2 * a0) ^ a0 = -1 := by
  rw [w_eq_exp, ← Complex.exp_nat_mul]
  have : (a0 : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  rw [show (a0 : ℂ) * (2 * (Real.pi : ℂ) * I / ((2 * a0 : ℕ) : ℂ)) = Real.pi * I by
    push_cast; field_simp, exp_pi_mul_I]

/-- **The sign**: `χ(−1) = (−1)^{a₀}`. -/
theorem chi_neg1_eq (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hhalf : 2 * a0 = p - 1) (ha0 : 0 < a0) :
    dchar p g a0 (p - 1) = (-1) ^ a0 := by
  have hp2 := hp.two_le
  have hmod : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  rw [dchar, if_neg (by omega), hmod, dlog_pm1 p g a0 hp hg hord hhalf ha0, ← hhalf, pow_mul,
    w_pow_half a0 ha0]

/-- **`G² = (−1)^{(p−1)/2} p`** for every primitive root of an odd prime. -/
theorem gauss_sq_sign (p g : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    gauss p g ((p - 1) / 2) * gauss p g ((p - 1) / 2) = (-1) ^ ((p - 1) / 2) * ((p : ℝ) : ℂ) := by
  have hp2 := hp.two_le
  have hhalf : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [gauss_sq p g _ hp hg hord (by omega) hhalf, chi_neg1_eq p g _ hp hg hord hhalf (by omega)]

/-- `p ≡ 1 (mod 4)`: `G² = p`. -/
theorem gauss_sq_mod4_one (p g : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    gauss p g ((p - 1) / 2) * gauss p g ((p - 1) / 2) = ((p : ℝ) : ℂ) := by
  rw [gauss_sq_sign p g hp (by omega) hg hord,
    Even.neg_one_pow ⟨(p - 1) / 4, by omega⟩, one_mul]

/-- `p ≡ 3 (mod 4)`: `G² = −p`. -/
theorem gauss_sq_mod4_three (p g : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    gauss p g ((p - 1) / 2) * gauss p g ((p - 1) / 2) = -((p : ℝ) : ℂ) := by
  rw [gauss_sq_sign p g hp (by omega) hg hord,
    Odd.neg_one_pow ⟨(p - 1) / 4, by omega⟩, neg_one_mul]

/-! ## Mathlib identifications -/

section Mathlib

variable (p : ℕ) [hpF : Fact p.Prime]

/-- `dcharMC p g a₀` is quadratic in mathlib's sense (`MulChar.IsQuadratic`). -/
theorem dcharMC_isQuadratic (g a0 : ℕ) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (hhalf : 2 * a0 = p - 1) : (dcharMC p g hpF.out hg hord a0).IsQuadratic := by
  intro a
  rw [← ZMod.natCast_zmod_val a, ← dchar_eq_dcharMC]
  exact chi_cases p g a0 hpF.out hhalf a.val

/-- `gauss_sq` re-derived from mathlib's `gaussSum_sq`. -/
theorem gauss_sq_mathlib (g a0 : ℕ) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (ha0 : 0 < a0 ∧ a0 < p - 1) (hhalf : 2 * a0 = p - 1) :
    gauss p g a0 * gauss p g a0 = dchar p g a0 (p - 1) * p := by
  have hp2 := hpF.out.two_le
  rw [← pow_two, gauss_eq_gaussSum p g a0 hg hord,
    gaussSum_sq (dcharMC_ne_one p g a0 hg hord ha0) (dcharMC_isQuadratic p g a0 hg hord hhalf)
      (ZMod.isPrimitive_stdAddChar p), ZMod.card, dchar_eq_dcharMC p g hpF.out hg hord,
    Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- **The Rocq quadratic character is mathlib's quadratic character** of `ZMod p`, pushed to
`ℂ`, for odd `p`. -/
theorem dcharMC_quadratic_eq (g a0 : ℕ) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (hhalf : 2 * a0 = p - 1) (ha0 : 0 < a0) :
    dcharMC p g hpF.out hg hord a0 = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) := by
  have hp := hpF.out
  have hp2 := hp.two_le
  haveI : Fact (2 < p) := ⟨by omega⟩
  haveI : NeZero (p - 1) := ⟨by omega⟩
  have hgpow := pow_half_eq_neg_one p g a0 hp hg hord hhalf ha0
  -- the value at `g`
  have hdg : dcharMC p g hp hg hord a0 (g : ZMod p) = -1 := by
    have e := DirichletModP.dchar_on_power p g a0 1 hp hg hord (by omega)
    rw [show pw p g 1 = g from by rw [pw, pow_one, Nat.mod_eq_of_lt (by omega)]] at e
    rw [← dchar_eq_dcharMC, e, CharactersModN.chi, mul_one, ← hhalf, w_pow_half a0 ha0]
  have hqg : quadraticChar (ZMod p) (g : ZMod p) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]
    rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      have h0 : (g : ZMod p) = 0 := by simpa using hb
      rw [h0, zero_pow (by omega)] at hgpow
      exact neg_ne_zero.2 one_ne_zero hgpow.symm
    have h1 : (g : ZMod p) ^ a0 = 1 := by
      rw [hb, ← pow_two, ← pow_mul, hhalf, ZMod.pow_card_sub_one_eq_one hb0]
    exact ZMod.neg_one_ne_one (hgpow.symm.trans h1)
  have hpr := (PrimitiveRoot.ord_eq_iff_isPrimitiveRoot p g hp hg).1 hord
  refine MulChar.ext' fun a => ?_
  by_cases ha : a = 0
  · subst ha; rw [MulChar.map_zero, MulChar.map_zero]
  obtain ⟨i, -, hi⟩ := hpr.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
  rw [← hi, map_pow, map_pow, hdg, MulChar.ringHomComp_apply, hqg]
  simp

/-- **`χ(n)` is the Legendre symbol** `(n / p)` for odd `p`. -/
theorem dchar_quadratic_eq_legendreSym (g a0 : ℕ) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hhalf : 2 * a0 = p - 1) (ha0 : 0 < a0) (n : ℕ) :
    dchar p g a0 n = (legendreSym p n : ℂ) := by
  rw [dchar_eq_dcharMC p g hpF.out hg hord, dcharMC_quadratic_eq p g a0 hg hord hhalf ha0,
    MulChar.ringHomComp_apply, legendreSym]
  simp

end Mathlib

end TDLean.Spectral.QuadraticGaussSum

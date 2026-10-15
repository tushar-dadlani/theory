/-
  TDLean.Spectral.CTwist341

  ORACLE: spectral-theory/CTwist341.v

  WHAT THE ROCQ FILE PROVES. The twisted 3-4-1 inequality at a single integer `q ≥ 2`
  (`tper_prime`): for `χ = dchar p g A`, `a > 1`, real `b`, and the three points
  `z₀ = χ₀(q) q^{−a}`, `z₁ = χ_A(q) q^{−(a+ib)}`, `z₂ = χ_{2A}(q) q^{−(a+2ib)}`
  (`tz0`, `tz1`, `tz2`, via `CTwistedCoeff.Fchi`),
  `1 ≤ |1−z₀|^{−3} |1−z₁|^{−4} |1−z₂|^{−1}`. No argument function: the three moduli agree
  (`tmod_all`, `r := tr q`), `z₀ = r` is real (`tz0_real`), and `z₁² = z₂ · r` (`tz_sq`, from
  `χ_A² = χ_{2A}`, `CTwistPerPrime.dchar_sq`), so `c := Re z₁ / r` gives the `(r, c)` shape of
  `CTwistPerPrime.per_prime_log_c`. Helpers: `Cmod_sqr`, `Cnorm2_one_minus`, `Re_sq`,
  `Re_le_Cmod`, `Cmod_dchar_val`, `Re_Copp_mkC`, `tr_nonneg`, `Re_tz0`, `tr_le_pow`, `tr_lt1`,
  `tnorm2`, `ln_sqrt_loc`, `tQ_ln`, `tQ_pos`. All 18 Rocq results and the definitions `tz0`,
  `tz1`, `tz2`, `tr`, `tQ` are ported.

  TRANSCRIPTION. `Cnorm2` is `Complex.normSq`, `Cmod` is `‖·‖`, `mkC a b` is `⟨a, b⟩`,
  `ln` of a positive real is `Real.log`. `Fchi` is stated with `cpow`, equal to the literal
  Rocq `Fchi` everywhere (`CTwistedCoeff.Fchi_eq_coq`). In `tr_le_pow` the bound is the literal
  Rocq `Rpower (IZR q) (−a)` (`CoqReals.Rpower`, `= exp (−a · ln q)`), since the statement is for
  every integer `q`; `tr_le_rpow` is the `rpow` form for `q > 0`. The section hypotheses `p`
  prime, `g` primitive root are not used by any result (as in Rocq); `1 < a` is an explicit
  argument of `tr_lt1` and `tper_prime`, the only results using it.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `three_four_one_of_sq`: the algebraic core, for any `z₀ z₁ z₂ : ℂ` with `‖z₁‖ < 1`,
    `z₀ = ‖z₁‖`, `‖z₂‖ = ‖z₁‖`, `z₁² = z₂ ‖z₁‖`; from `CTwistPerPrime.three_four_one_complex`.
  * `three_four_one_unit`: for any `w` with `‖w‖ ∈ {0, 1}` and real `x > 1`, `a > 0`.
  * **`three_four_one_dirichletCharacter`**: the per-prime-power 3-4-1 inequality for every
    mathlib `χ : DirichletCharacter ℂ N` and every integer `n ≥ 2`, with points
    `‖χ n‖ n^{−a}`, `χ(n) n^{−(a+ib)}`, `χ(n)² n^{−(a+2ib)}` (`χ²` is the character `χ ^ 2`).

  FINDINGS. All true as stated, none vacuous. `q` need not be prime (any integer `q ≥ 2`), and
  `a > 1` can be weakened to `a > 0` (`three_four_one_unit`). Nothing about `L(1+ib, χ) ≠ 0`
  itself is proved here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTwistPerPrime
import TDLean.Spectral.CTwistedCoeff
import TDLean.Spectral.ThreeFourOne
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace TDLean.Spectral.CTwist341

open Complex
open TDLean.Spectral.DirichletModP (dchar dchar_zero)
open TDLean.Spectral.CTwistedCoeff (Fchi)

/-! ## 0. elementary complex identities -/

/-- ORACLE: spectral-theory/CTwist341.v : Cmod_sqr. `‖z‖² = normSq z`. -/
theorem Cmod_sqr (z : ℂ) : ‖z‖ ^ 2 = normSq z := (normSq_eq_norm_sq z).symm

/-- ORACLE: spectral-theory/CTwist341.v : Cnorm2_one_minus. -/
theorem Cnorm2_one_minus (z : ℂ) : normSq (1 - z) = 1 - 2 * z.re + normSq z := by
  simp only [normSq_apply, sub_re, one_re, sub_im, one_im]; ring

/-- ORACLE: spectral-theory/CTwist341.v : Re_sq. -/
theorem Re_sq (z : ℂ) : (z * z).re = 2 * z.re ^ 2 - normSq z := by
  simp only [mul_re, normSq_apply]; ring

/-- ORACLE: spectral-theory/CTwist341.v : Re_le_Cmod. -/
theorem Re_le_Cmod (z : ℂ) : |z.re| ≤ ‖z‖ := abs_re_le_norm z

/-! ## 1. the three points -/

/-- ORACLE (definition): spectral-theory/CTwist341.v : tz0. `χ₀(q) q^{−a}`. -/
noncomputable def tz0 (p g : ℕ) (a : ℝ) (q : ℤ) : ℂ := Fchi p g 0 ⟨a, 0⟩ q

/-- ORACLE (definition): spectral-theory/CTwist341.v : tz1. `χ_A(q) q^{−(a+ib)}`. -/
noncomputable def tz1 (p g A : ℕ) (a b : ℝ) (q : ℤ) : ℂ := Fchi p g A ⟨a, b⟩ q

/-- ORACLE (definition): spectral-theory/CTwist341.v : tz2. `χ_{2A}(q) q^{−(a+2ib)}`. -/
noncomputable def tz2 (p g A : ℕ) (a b : ℝ) (q : ℤ) : ℂ := Fchi p g (2 * A) ⟨a, 2 * b⟩ q

/-- ORACLE: spectral-theory/CTwist341.v : Cmod_dchar_val. `‖χ_c(n)‖ ∈ {0, 1}`, any `c`. -/
theorem Cmod_dchar_val (p g c n : ℕ) : ‖dchar p g c n‖ = if n % p = 0 then 0 else 1 := by
  unfold dchar
  split_ifs
  · simp
  · rw [norm_pow, CharModulus.Cmod_w, one_pow]

/-- ORACLE (definition): spectral-theory/CTwist341.v : tr. `r = ‖z₀‖`. -/
noncomputable def tr (p g : ℕ) (a : ℝ) (q : ℤ) : ℝ := ‖tz0 p g a q‖

/-- ORACLE: spectral-theory/CTwist341.v : Re_Copp_mkC. -/
theorem Re_Copp_mkC (x y : ℝ) : (-(⟨x, y⟩ : ℂ)).re = -x := by simp

/-- `Fchi` vanishes at integers `q ≤ 0`. -/
theorem Fchi_nonpos (p g c : ℕ) (s : ℂ) (q : ℤ) (hq : q ≤ 0) : Fchi p g c s q = 0 := by
  rw [Fchi, Int.toNat_of_nonpos hq, dchar_zero p g c 0 (dvd_zero p), zero_mul]

/-- The modulus of `Fchi` at `q > 0`. -/
theorem norm_Fchi (p g c : ℕ) (s : ℂ) (q : ℤ) (hq : 0 < q) :
    ‖Fchi p g c s q‖ = (if q.toNat % p = 0 then 0 else 1) * (q : ℝ) ^ (-s.re) := by
  have hx : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Fchi, norm_mul, Cmod_dchar_val, show ((q : ℂ)) = ((q : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hx, neg_re]

/-- `tr q = 1_{p ∤ q} · q^{−a}` for every integer `q` (`0` for `q ≤ 0`). -/
theorem tr_eq (p g : ℕ) (a : ℝ) (q : ℤ) :
    tr p g a q = (if q.toNat % p = 0 then 0 else 1) * (q : ℝ) ^ (-a) := by
  rcases le_or_gt q 0 with hq | hq
  · rw [tr, tz0, Fchi_nonpos _ _ _ _ _ hq, norm_zero, Int.toNat_of_nonpos hq, Nat.zero_mod,
      if_pos rfl, zero_mul]
  · rw [tr, tz0, norm_Fchi _ _ _ _ _ hq]

/-- ORACLE: spectral-theory/CTwist341.v : tmod_all. All three moduli agree. -/
theorem tmod_all (p g A : ℕ) (a b : ℝ) (q : ℤ) :
    ‖tz1 p g A a b q‖ = tr p g a q ∧ ‖tz2 p g A a b q‖ = tr p g a q := by
  rcases le_or_gt q 0 with hq | hq
  · simp [tz1, tz2, tr, tz0, Fchi_nonpos _ _ _ _ _ hq]
  · simp [tz1, tz2, tr, tz0, norm_Fchi _ _ _ _ _ hq]

/-- ORACLE: spectral-theory/CTwist341.v : tr_nonneg. -/
theorem tr_nonneg (p g : ℕ) (a : ℝ) (q : ℤ) : 0 ≤ tr p g a q := norm_nonneg _

/-- ORACLE: spectral-theory/CTwist341.v : tz0_real. `z₀ = r` is a nonnegative real. -/
theorem tz0_real (p g : ℕ) (a : ℝ) (q : ℤ) : tz0 p g a q = (tr p g a q : ℂ) := by
  rcases le_or_gt q 0 with hq | hq
  · rw [tr, tz0, Fchi_nonpos _ _ _ _ _ hq, norm_zero, ofReal_zero]
  have hx : (0 : ℝ) < q := by exact_mod_cast hq
  have e : tz0 p g a q = (((if q.toNat % p = 0 then 0 else 1) * (q : ℝ) ^ (-a) : ℝ) : ℂ) := by
    rw [tz0, Fchi, dchar, show ((q : ℂ)) = ((q : ℝ) : ℂ) by push_cast; rfl,
      show -(⟨a, 0⟩ : ℂ) = ((-a : ℝ) : ℂ) by apply Complex.ext <;> simp,
      ← ofReal_cpow hx.le]
    split_ifs <;> simp
  rw [e, ← tr_eq]

/-- ORACLE: spectral-theory/CTwist341.v : Re_tz0. -/
theorem Re_tz0 (p g : ℕ) (a : ℝ) (q : ℤ) : (tz0 p g a q).re = tr p g a q := by
  rw [tz0_real, ofReal_re]

/-- ORACLE: spectral-theory/CTwist341.v : tz_sq. **The algebraic identity `z₁² = z₂ · r`.** -/
theorem tz_sq (p g A : ℕ) (a b : ℝ) (q : ℤ) :
    tz1 p g A a b q * tz1 p g A a b q = tz2 p g A a b q * (tr p g a q : ℂ) := by
  rcases le_or_gt q 0 with hq | hq
  · simp [tz1, tz2, Fchi_nonpos _ _ _ _ _ hq]
  have hx : (0 : ℝ) < q := by exact_mod_cast hq
  have hx0 : ((q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [tr_eq, tz1, tz2, Fchi, Fchi, show ((q : ℂ)) = ((q : ℝ) : ℂ) by push_cast; rfl]
  have hsq := CTwistPerPrime.dchar_sq p g A q.toNat
  by_cases h : q.toNat % p = 0
  · rw [dchar_zero p g (2 * A) _ (Nat.dvd_of_mod_eq_zero h),
      dchar_zero p g A _ (Nat.dvd_of_mod_eq_zero h)]
    simp
  rw [if_neg h, one_mul, ofReal_cpow hx.le]
  calc dchar p g A q.toNat * ((q : ℝ) : ℂ) ^ (-(⟨a, b⟩ : ℂ)) *
        (dchar p g A q.toNat * ((q : ℝ) : ℂ) ^ (-(⟨a, b⟩ : ℂ)))
      = (dchar p g A q.toNat * dchar p g A q.toNat) *
          ((q : ℝ) : ℂ) ^ (-(⟨a, b⟩ : ℂ) + -(⟨a, b⟩ : ℂ)) := by rw [cpow_add _ _ hx0]; ring
    _ = dchar p g (2 * A) q.toNat *
          ((q : ℝ) : ℂ) ^ (-(⟨a, 2 * b⟩ : ℂ) + ((-a : ℝ) : ℂ)) := by
        rw [hsq]; congr 2; apply Complex.ext <;> simp; ring
    _ = _ := by rw [cpow_add _ _ hx0]; ring

/-! ## 2. the per-prime 3-4-1 inequality -/

/-- ORACLE (definition): spectral-theory/CTwist341.v : tQ. `‖1 − z‖⁻¹`. -/
noncomputable def tQ (z : ℂ) : ℝ := ‖1 - z‖⁻¹

/-- ORACLE: spectral-theory/CTwist341.v : tr_le_pow.
`r ≤ Rpower q (−a)` (Rocq's `Rpower`, for every integer `q`). -/
theorem tr_le_pow (p g : ℕ) (a : ℝ) (q : ℤ) : tr p g a q ≤ CoqReals.Rpower (q : ℝ) (-a) := by
  rcases le_or_gt q 0 with hq | hq
  · rw [tr_eq, Int.toNat_of_nonpos hq, Nat.zero_mod, if_pos rfl, zero_mul]
    exact (Real.exp_pos _).le
  have hx : (0 : ℝ) < q := by exact_mod_cast hq
  rw [tr_eq, CoqReals.Rpower_eq_rpow hx]
  have := Real.rpow_nonneg hx.le (-a)
  split_ifs <;> linarith

/-- `r ≤ q^{−a}` (mathlib's `rpow`), `q > 0`. -/
theorem tr_le_rpow (p g : ℕ) (a : ℝ) (q : ℤ) (hq : 0 < q) : tr p g a q ≤ (q : ℝ) ^ (-a) := by
  have := tr_le_pow p g a q
  rwa [CoqReals.Rpower_eq_rpow (by exact_mod_cast hq)] at this

/-- ORACLE: spectral-theory/CTwist341.v : tr_lt1. -/
theorem tr_lt1 (p g : ℕ) (a : ℝ) (Ha : 1 < a) (q : ℤ) (Hq : 2 ≤ (q : ℝ)) : tr p g a q < 1 := by
  have hq : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
  exact (tr_le_rpow p g a q hq).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))

/-- ORACLE: spectral-theory/CTwist341.v : tnorm2. -/
theorem tnorm2 (p g A : ℕ) (a b : ℝ) (q : ℤ) :
    normSq (tz0 p g a q) = tr p g a q ^ 2 ∧ normSq (tz1 p g A a b q) = tr p g a q ^ 2 ∧
      normSq (tz2 p g A a b q) = tr p g a q ^ 2 := by
  obtain ⟨h1, h2⟩ := tmod_all p g A a b q
  rw [← Cmod_sqr, ← Cmod_sqr, ← Cmod_sqr, h1, h2, tr]
  exact ⟨rfl, rfl, rfl⟩

/-- ORACLE: spectral-theory/CTwist341.v : ln_sqrt_loc. -/
theorem ln_sqrt_loc (x : ℝ) (hx : 0 < x) : Real.log (√x) = 2⁻¹ * Real.log x := by
  rw [Real.log_sqrt hx.le]; ring

/-- ORACLE: spectral-theory/CTwist341.v : tQ_ln. -/
theorem tQ_ln (z : ℂ) (hz : 0 < normSq (1 - z)) :
    Real.log (tQ z) = -2⁻¹ * Real.log (normSq (1 - z)) := by
  rw [tQ, Real.log_inv, norm_def, ln_sqrt_loc _ hz]; ring

/-- ORACLE: spectral-theory/CTwist341.v : tQ_pos. -/
theorem tQ_pos (z : ℂ) (hz : 0 < normSq (1 - z)) : 0 < tQ z := by
  rw [tQ, norm_def]; exact inv_pos.2 (Real.sqrt_pos.2 hz)

/-- `tQ 0 = 1`. -/
theorem tQ_zero : tQ 0 = 1 := by simp [tQ]

/-- `‖1 − z‖ > 0` when `‖z‖ < 1`. -/
theorem norm_one_sub_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ‖1 - z‖ := by
  have := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at this; linarith

/-- **The algebraic core** (beyond Rocq): if `‖z₁‖ < 1`, `z₀ = ‖z₁‖`, `‖z₂‖ = ‖z₁‖` and
`z₁² = z₂ ‖z₁‖`, then `1 ≤ tQ z₀³ tQ z₁⁴ tQ z₂`. -/
theorem three_four_one_of_sq (z0 z1 z2 : ℂ) (hr : ‖z1‖ < 1) (h0 : z0 = (‖z1‖ : ℂ))
    (h2 : ‖z2‖ = ‖z1‖) (hsq : z1 * z1 = z2 * (‖z1‖ : ℂ)) :
    1 ≤ tQ z0 ^ 3 * tQ z1 ^ 4 * tQ z2 := by
  rcases eq_or_ne ‖z1‖ 0 with hz | hz
  · have e1 : z1 = 0 := norm_eq_zero.1 hz
    have e2 : z2 = 0 := norm_eq_zero.1 (h2.trans hz)
    rw [h0, hz, e1, e2, ofReal_zero, tQ_zero]; norm_num
  have hz2 : z2 = z1 ^ 2 / (‖z1‖ : ℂ) := by
    rw [eq_div_iff (ofReal_ne_zero.2 hz), sq, hsq]
  have H := CTwistPerPrime.three_four_one_complex z1 hr
  have e0 : ‖1 - z0‖ = 1 - ‖z1‖ := by
    rw [h0, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have p0 : 0 < ‖1 - z0‖ := by rw [e0]; linarith
  have p1 : 0 < ‖1 - z1‖ := norm_one_sub_pos hr
  have p2 : 0 < ‖1 - z2‖ := norm_one_sub_pos (h2 ▸ hr)
  have hX : 0 < tQ z0 := inv_pos.2 p0
  have hY : 0 < tQ z1 := inv_pos.2 p1
  have hZ : 0 < tQ z2 := inv_pos.2 p2
  have hpos : 0 < tQ z0 ^ 3 * tQ z1 ^ 4 * tQ z2 := by positivity
  have l0 : Real.log (tQ z0) = -Real.log (1 - ‖z1‖) := by rw [tQ, Real.log_inv, e0]
  have l1 : Real.log (tQ z1) = -Real.log ‖1 - z1‖ := by rw [tQ, Real.log_inv]
  have l2 : Real.log (tQ z2) = -Real.log ‖1 - z1 ^ 2 / (‖z1‖ : ℂ)‖ := by
    rw [tQ, Real.log_inv, hz2]
  rw [← Real.log_nonneg_iff hpos, Real.log_mul (by positivity) hZ.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, l0, l1, l2]
  push_cast
  linarith

/-- ORACLE: spectral-theory/CTwist341.v : tper_prime.
**The twisted 3-4-1 inequality at `q ≥ 2`**: `1 ≤ |1−z₀|^{−3} |1−z₁|^{−4} |1−z₂|^{−1}`. -/
theorem tper_prime (p g A : ℕ) (a b : ℝ) (Ha : 1 < a) (q : ℤ) (Hq : 2 ≤ (q : ℝ)) :
    1 ≤ tQ (tz0 p g a q) ^ 3 * tQ (tz1 p g A a b q) ^ 4 * tQ (tz2 p g A a b q) := by
  obtain ⟨h1, h2⟩ := tmod_all p g A a b q
  refine three_four_one_of_sq _ _ _ (h1 ▸ tr_lt1 p g a Ha q Hq) ?_ (h2.trans h1.symm) ?_
  · rw [h1]; exact tz0_real p g a q
  · rw [h1]; exact tz_sq p g A a b q

/-! ## Beyond Rocq: unimodular twists and mathlib Dirichlet characters -/

/-- **3-4-1 for a coefficient of modulus `0` or `1`**, at a real base `x > 1`, any `a > 0`. -/
theorem three_four_one_unit (w : ℂ) (hw : ‖w‖ = 0 ∨ ‖w‖ = 1) (x a b : ℝ) (hx : 1 < x)
    (ha : 0 < a) :
    1 ≤ tQ ((‖w‖ * x ^ (-a) : ℝ) : ℂ) ^ 3 * tQ (w * (x : ℂ) ^ (-(⟨a, b⟩ : ℂ))) ^ 4 *
      tQ (w ^ 2 * (x : ℂ) ^ (-(⟨a, 2 * b⟩ : ℂ))) := by
  rcases hw with h0 | h1
  · have : w = 0 := norm_eq_zero.1 h0
    subst this; simp [tQ]
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  have hn1 : ‖w * (x : ℂ) ^ (-(⟨a, b⟩ : ℂ))‖ = x ^ (-a) := by
    rw [norm_mul, h1, one_mul, norm_cpow_eq_rpow_re_of_pos hx0]; simp
  refine three_four_one_of_sq _ _ _ ?_ ?_ ?_ ?_
  · rw [hn1]; exact Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
  · rw [hn1, h1, one_mul]
  · rw [hn1, norm_mul, norm_pow, h1, one_pow, one_mul, norm_cpow_eq_rpow_re_of_pos hx0]; simp
  · rw [hn1, ofReal_cpow hx0.le]
    calc w * (x : ℂ) ^ (-(⟨a, b⟩ : ℂ)) * (w * (x : ℂ) ^ (-(⟨a, b⟩ : ℂ)))
        = w ^ 2 * (x : ℂ) ^ (-(⟨a, b⟩ : ℂ) + -(⟨a, b⟩ : ℂ)) := by rw [cpow_add _ _ hxc]; ring
      _ = w ^ 2 * (x : ℂ) ^ (-(⟨a, 2 * b⟩ : ℂ) + ((-a : ℝ) : ℂ)) := by
          congr 2; apply Complex.ext <;> simp; ring
      _ = _ := by rw [cpow_add _ _ hxc]; ring

/-- **The 3-4-1 inequality for a mathlib Dirichlet character** `χ` (any modulus `N`) at any
integer `n ≥ 2` and any `a > 0`: with `z₀ = ‖χ n‖ n^{−a}`, `z₁ = χ(n) n^{−(a+ib)}`,
`z₂ = χ(n)² n^{−(a+2ib)}`, `1 ≤ |1−z₀|^{−3} |1−z₁|^{−4} |1−z₂|^{−1}`. -/
theorem three_four_one_dirichletCharacter {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ)
    (hn : 2 ≤ n) (a b : ℝ) (ha : 0 < a) :
    1 ≤ tQ ((‖χ n‖ * (n : ℝ) ^ (-a) : ℝ) : ℂ) ^ 3 *
      tQ (χ n * (n : ℂ) ^ (-(⟨a, b⟩ : ℂ))) ^ 4 *
      tQ (χ n ^ 2 * (n : ℂ) ^ (-(⟨a, 2 * b⟩ : ℂ))) := by
  have hw : ‖χ n‖ = 0 ∨ ‖χ n‖ = 1 := by
    by_cases hu : IsUnit (n : ZMod N)
    · right; exact χ.unit_norm_eq_one hu.unit
    · left; rw [χ.map_nonunit hu, norm_zero]
  have := three_four_one_unit (χ n) hw n a b (by exact_mod_cast hn) ha
  simpa only [ofReal_natCast] using this

/-- `tz1` and `tz2` in terms of the mathlib character `dcharMC` and its square. -/
theorem tz12_eq_dcharMC (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (a b : ℝ) (q : ℤ) (hq : 0 < q) :
    tz1 p g A a b q = DirichletModP.dcharMC p g hp hg hord A (q.toNat : ZMod p) *
        ((q.toNat : ℕ) : ℂ) ^ (-(⟨a, b⟩ : ℂ)) ∧
      tz2 p g A a b q = (DirichletModP.dcharMC p g hp hg hord A ^ 2) (q.toNat : ZMod p) *
        ((q.toNat : ℕ) : ℂ) ^ (-(⟨a, 2 * b⟩ : ℂ)) := by
  have hc : ((q.toNat : ℕ) : ℂ) = (q : ℂ) := by
    rw [show ((q.toNat : ℕ) : ℂ) = ((q.toNat : ℤ) : ℂ) by push_cast; rfl, Int.toNat_of_nonneg
      hq.le]
  rw [sq, CTwistPerPrime.dcharMC_index_add, ← two_mul, ← DirichletModP.dchar_eq_dcharMC,
    ← DirichletModP.dchar_eq_dcharMC, hc]
  exact ⟨rfl, rfl⟩

end TDLean.Spectral.CTwist341

/-
  TDLean.Spectral.CLLineNonzero

  ORACLE: spectral-theory/CLLineNonzero.v

  WHAT THE ROCQ FILE PROVES. For `χ = dchar p g A` (`p` prime, `g` a primitive root,
  `0 < A < p − 1`, i.e. `χ` non-principal) and **under the extra hypothesis that `χ²` is
  non-principal** (`χ_{2A} = χ_B` with `0 < B < p − 1`, resp. `0 < 2A mod (p − 1)`):
  `L(1 + it, χ) ≠ 0` for **every** real `t`, including `t = 0` (`LFun_line_nonzero`,
  `LFun_line_nonzero_mod`, `LFun_one_nonzero`), by the 3-4-1 argument at `σ = 1 + e`:
  `1 ≤ |L(σ,χ₀)|³ |L(σ+it,χ)|⁴ |L(σ+2it,χ²)|` with `|L(σ,χ₀)| ≤ 2/(σ−1)`, `|L(σ+it,χ)| ≤ C(σ−1)`
  at an assumed zero, `|L(σ+2it,χ²)| ≤ M`; `tfo_bound_pt` is the real bookkeeping. All four
  Rocq results are ported with their names and hypotheses.

  TRANSCRIPTION. `LFun` is `CLHolo1.LFun` (no proof arguments); Rocq's `LC … Hgt0` is
  `CLSeries.LC` (a `tsum`); `mkC 1 t` is `⟨1, t⟩`; `Cmod` is `‖·‖`; Rocq's `ε`–`δ` holomorphy
  (`LFun_holo`) is used through `HasDerivAt.tendsto_slope_zero` along `σ ↓ 1`, and the
  explicit `e` by an eventually-argument (as in `ZetaLineNonzero`).

  BEYOND ROCQ: THE HYPOTHESIS ON `χ²` IS REMOVED. **`LFun_line_nonzero_all`: for every
  non-principal `χ` mod a prime `p` and every real `t`, `L(1 + it, χ) ≠ 0`**, unconditionally:
  * `χ²` non-principal: the Rocq argument (`LFun_line_nonzero_mod`);
  * `χ²` principal, `t ≠ 0` (`LFun_line_nonzero_quadratic`): the third factor is
    `L(s, χ₀) = (1 − p^{−s}) ζ(s)` (`CLPrincipal.LC_zero_eq`), continuous at `1 + 2it ≠ 1`
    (`TDLean.Zeta.differentiableAt_zetaCont`), so the same argument runs. The Rocq header's
    claim that "this argument does not apply" when `χ² = χ₀` is true only at `t = 0`;
  * `χ²` principal, `t = 0` (`LFun_one_nonzero_real`): `χ` is real (`Hreal_of_sq`), and
    `L(1, χ) = Lchi1 ≠ 0` by the hyperbola method (`HyperbolaUpper.Lchi1_ne0`), with
    `LFun_one_eq_Lchi1` identifying the two limits.
  `LFun_ne_zero_of_one_le_re`: no zero on `Re s ≥ 1` (with `CTwistedEuler.LC_ne_zero`).
  Mathlib form (`dirichletCharacter_line_ne_zero`, `exists_tendsto_ne_zero`): for every
  `χ : DirichletCharacter ℂ p`, `χ ≠ 1`, `p` prime, and `Re s ≥ 1`, the partial sums of
  `Σ χ(n) n^{−s}` converge to a **nonzero** limit. mathlib's own `L(1+it, χ) ≠ 0`
  (`Mathlib.NumberTheory.LSeries.*`) is banned and not used.

  FINDINGS. Rocq results true, none vacuous (the `χ²` hypothesis is satisfiable, e.g. any `χ`
  of order `≥ 3`). The header's remark that `t ≠ 0` is unused is right: the Rocq theorems hold
  at `t = 0` under the `χ²` hypothesis (`LFun_one_nonzero`, the complex-`χ` half of
  `L(1, χ) ≠ 0`). The theorem is non-vanishing ON `Re s = 1` only: no zero-free region, and by
  itself not Dirichlet's theorem on primes in progressions.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLDeriv
import TDLean.Spectral.CTwistEuler341
import TDLean.Spectral.CLLineTools
import TDLean.Spectral.ZetaLineNonzero
import TDLean.Spectral.CLPrincipal
import TDLean.Spectral.HyperbolaUpper

namespace TDLean.Spectral.CLLineNonzero

open Complex Filter Topology Set Finset
open TDLean.Spectral.CSeries (Cseries_cv Cseries_cv_iff)
open TDLean.Spectral.CTwistedCoeff (Gchi)
open TDLean.Spectral.CLSeries (Lterm LC)
open TDLean.Spectral.CLHolo1 (LFun)
open TDLean.Spectral.DirichletModP (dchar dcharMC dchar_eq_dcharMC)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## 1. the 3-4-1 endgame at a single `σ` -/

/-- ORACLE: spectral-theory/CLLineNonzero.v : tfo_bound_pt. -/
theorem tfo_bound_pt (Fv Gv Hv Cc Mm sg : ℝ) (Hs : 1 < sg) (HF0 : 0 ≤ Fv) (HG0 : 0 ≤ Gv)
    (HH0 : 0 ≤ Hv) (_HC0 : 0 ≤ Cc) (_HM0 : 0 ≤ Mm) (HFb : Fv ≤ 2 / (sg - 1))
    (HGb : Gv ≤ Cc * (sg - 1)) (HHb : Hv ≤ Mm) (Htfo : 1 ≤ Fv ^ 3 * Gv ^ 4 * Hv) :
    1 ≤ 8 * Cc ^ 4 * Mm * (sg - 1) := by
  have He : 0 < sg - 1 := by linarith
  have HF3 : Fv ^ 3 ≤ (2 / (sg - 1)) ^ 3 := pow_le_pow_left₀ HF0 HFb 3
  have HG4 : Gv ^ 4 ≤ (Cc * (sg - 1)) ^ 4 := pow_le_pow_left₀ HG0 HGb 4
  have Hchain : Fv ^ 3 * Gv ^ 4 * Hv ≤ (2 / (sg - 1)) ^ 3 * (Cc * (sg - 1)) ^ 4 * Mm :=
    mul_le_mul (mul_le_mul HF3 HG4 (by positivity) (by positivity)) HHb HH0 (by positivity)
  have Hval : (2 / (sg - 1)) ^ 3 * (Cc * (sg - 1)) ^ 4 * Mm = 8 * Cc ^ 4 * Mm * (sg - 1) := by
    field_simp; ring
  linarith

/-! ## 2. the core argument, with the third factor abstracted -/

/-- `LC` depends only on the values of the character. -/
theorem LC_congr (p g a b : ℕ) (s : ℂ) (h : ∀ n, dchar p g a n = dchar p g b n) :
    LC p g a s = LC p g b s := by
  simp only [LC, Lterm, Gchi, h]

theorem tendsto_ofReal_nhdsGT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using (ne_of_gt (show (0 : ℝ) < u from hu))

/-- **The 3-4-1 argument.** If, for `σ > 1`, `L(σ + 2it, χ²)` coincides with a function `f`
continuous at `1 + 2it`, then `L(1 + it, χ) ≠ 0` (`χ = dchar p g A` non-principal). -/
theorem line_nonzero_core {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (t : ℝ) (f : ℂ → ℂ)
    (hf : ContinuousAt f ⟨1, 2 * t⟩)
    (hL2 : ∀ u : ℝ, 0 < u → LC p g (2 * A) ⟨1 + u, 2 * t⟩ = f ⟨1 + u, 2 * t⟩) :
    LFun p g A ⟨1, t⟩ ≠ 0 := by
  intro hz
  set L := LFun p g A
  set z1 : ℂ := ⟨1, t⟩ with hz1def
  set z2 : ℂ := ⟨1, 2 * t⟩ with hz2def
  have hd1 := CLDeriv.LFun_hasDerivAt Hp Hg Hord HA z1 (by simp [z1])
  have hB : Tendsto (fun u : ℝ => ‖L (z1 + u)‖ / u) (𝓝[>] 0) (𝓝 ‖deriv L z1‖) := by
    refine (hd1.tendsto_slope_zero.comp tendsto_ofReal_nhdsGT).norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (0 : ℝ) < u := hu
    simp only [Function.comp_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu']
    rw [show LFun p g A z1 = 0 from hz, sub_zero, div_eq_inv_mul]
  have hC : Tendsto (fun u : ℝ => ‖f (z2 + u)‖) (𝓝[>] 0) (𝓝 ‖f z2‖) := by
    have h0 : Tendsto (fun u : ℝ => z2 + (u : ℂ)) (𝓝[>] 0) (𝓝 z2) := by
      have := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).const_add z2).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    exact (hf.tendsto.comp h0).norm
  have hU : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hG : Tendsto (fun u : ℝ => 8 * (‖L (z1 + u)‖ / u) ^ 4 * ‖f (z2 + u)‖ * u) (𝓝[>] 0)
      (𝓝 0) := by
    have := (((hB.pow 4).const_mul 8).mul hC).mul hU
    simpa using this
  have hsmall := hG.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hbig : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ 8 * (‖L (z1 + u)‖ / u) ^ 4 * ‖f (z2 + u)‖ * u := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    obtain ⟨hu0, hu1⟩ := hu
    have hσ : 1 < 1 + u := by linarith
    have tfo := CTwistEuler341.tfo_LC p g A (1 + u) t Hp Hg Hord hσ
    have e1 : (⟨1 + u, t⟩ : ℂ) = z1 + u := Complex.ext (by simp [z1]) (by simp [z1])
    have e2 : (⟨1 + u, 2 * t⟩ : ℂ) = z2 + u := Complex.ext (by simp [z2]) (by simp [z2])
    rw [← CLHolo1.LFun_eq_LC Hp Hg Hord HA _ (by simpa using hσ), hL2 u hu0, e1, e2] at tfo
    have hA : ‖LC p g 0 ⟨1 + u, 0⟩‖ ≤ 2 / u := by
      have h1 := CLLineTools.norm_LC_le_zeta_cont p g 0 ⟨1 + u, 0⟩ (by simpa using hσ)
      have h2 := ZetaLineNonzero.zeta_cont_pole (1 + u) (by linarith) hσ.ne' hσ (by linarith)
      simp only at h1
      rw [show 1 + u - 1 = u by ring] at h2
      linarith
    set A := ‖LC p g 0 ⟨1 + u, 0⟩‖
    set B := ‖L (z1 + u)‖
    set C := ‖f (z2 + u)‖
    have hA0 : 0 ≤ A := norm_nonneg _
    have hB0 : 0 ≤ B := norm_nonneg _
    have hC0 : 0 ≤ C := norm_nonneg _
    have h3 : A ^ 3 ≤ (2 / u) ^ 3 := pow_le_pow_left₀ hA0 hA 3
    have hle : A ^ 3 * B ^ 4 * C ≤ (2 / u) ^ 3 * B ^ 4 * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) hC0
    have heq : (2 / u) ^ 3 * B ^ 4 * C = 8 * (B / u) ^ 4 * C * u := by
      field_simp
      ring
    linarith
  obtain ⟨u, h1, h2⟩ := (hsmall.and hbig).exists
  linarith

/-! ## 3. the Rocq theorems -/

/-- ORACLE: spectral-theory/CLLineNonzero.v : LFun_line_nonzero.
`L(1 + it, χ_A) ≠ 0` for every real `t`, provided `χ_A² = χ_B` is non-principal. -/
theorem LFun_line_nonzero (p g A B : ℕ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (HB : 0 < B ∧ B < p - 1)
    (HBeq : ∀ n, dchar p g (2 * A) n = dchar p g B n) (t : ℝ) : LFun p g A ⟨1, t⟩ ≠ 0 := by
  refine line_nonzero_core Hp Hg Hord HA t (LFun p g B)
    (CLDeriv.LFun_hasDerivAt Hp Hg Hord HB _ (by simp)).continuousAt fun u hu => ?_
  rw [LC_congr p g _ _ _ HBeq, CLHolo1.LFun_eq_LC Hp Hg Hord HB _ (by simp; linarith)]

/-- ORACLE: spectral-theory/CLLineNonzero.v : LFun_line_nonzero_mod.
The hypothesis on `χ²` as `0 < 2A mod (p − 1)`. -/
theorem LFun_line_nonzero_mod (p g A : ℕ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1)
    (HB : 0 < 2 * A % (p - 1) ∧ 2 * A % (p - 1) < p - 1) (t : ℝ) :
    LFun p g A ⟨1, t⟩ ≠ 0 :=
  LFun_line_nonzero p g A _ Hp Hg Hord HA HB
    (fun n => CLLineTools.dchar_index_mod p g _ n (by omega)) t

/-- ORACLE: spectral-theory/CLLineNonzero.v : LFun_one_nonzero.
`L(1, χ) ≠ 0` for non-real `χ` (`χ²` non-principal). -/
theorem LFun_one_nonzero (p g A : ℕ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1)
    (HB : 0 < 2 * A % (p - 1) ∧ 2 * A % (p - 1) < p - 1) : LFun p g A ⟨1, 0⟩ ≠ 0 :=
  LFun_line_nonzero_mod p g A Hp Hg Hord HA HB 0

/-! ## 4. beyond Rocq: `χ²` principal -/

/-- **`χ²` principal, `t ≠ 0`**: the third factor is `(1 − p^{−s}) ζ(s)`, continuous at
`1 + 2it`, so `L(1 + it, χ) ≠ 0`. -/
theorem LFun_line_nonzero_quadratic (p g A : ℕ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (H2 : 2 * A % (p - 1) = 0) (t : ℝ)
    (ht : t ≠ 0) : LFun p g A ⟨1, t⟩ ≠ 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Hp.ne_zero
  have hz2 : (⟨1, 2 * t⟩ : ℂ) ≠ 1 := fun h => ht (by
    simpa using congrArg Complex.im h)
  refine line_nonzero_core Hp Hg Hord HA t
    (fun s => (1 - (p : ℂ) ^ (-s)) * TDLean.Zeta.zetaCont s) ?_ fun u hu => ?_
  · refine ContinuousAt.mul (continuousAt_const.sub ?_)
      (TDLean.Zeta.differentiableAt_zetaCont (by simp) hz2).continuousAt
    exact continuousAt_neg.const_cpow (Or.inl hp0)
  · have hre : 1 < (⟨1 + u, 2 * t⟩ : ℂ).re := by simp; linarith
    have e : ∀ n, dchar p g (2 * A) n = dchar p g 0 n := fun n => by
      rw [CLLineTools.dchar_index_mod p g _ n (by omega), H2]
    simp only
    rw [LC_congr p g _ _ _ e, CLPrincipal.LC_zero_eq p g Hp.two_le _ hre,
      TDLean.Zeta.zetaCont_eq_zetaSeries hre]

/-- `χ_A² = χ_{2A}` pointwise. -/
theorem dchar_sq (p g A n : ℕ) : dchar p g A n ^ 2 = dchar p g (2 * A) n := by
  unfold dchar
  split_ifs
  · simp
  · rw [← pow_mul]; ring_nf

/-- If `χ²` is principal, `χ` is real (`Hreal` of `CRealChar`/`HyperbolaUpper`). -/
theorem Hreal_of_sq (p g A : ℕ) (Hp : p.Prime) (H2 : 2 * A % (p - 1) = 0) :
    ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n := by
  intro n
  by_cases hn : n % p = 0
  · simp [dchar, hn]
  · have hsq : dchar p g A n * dchar p g A n = 1 := by
      rw [← sq, dchar_sq, CLLineTools.dchar_index_mod p g _ n (by have := Hp.two_le; omega),
        H2, dchar, if_neg hn, zero_mul, pow_zero]
    rcases mul_self_eq_one_iff.1 hsq with h | h <;> rw [h] <;> simp

/-- **`L(1, χ)` (the continued `LFun`) is the hyperbola-method limit `Lchi1`** for real `χ`. -/
theorem LFun_one_eq_Lchi1 {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1)
    (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) :
    LFun p g A ⟨1, 0⟩ = (CharTailBound.Lchi1 p g A : ℂ) := by
  have h1 := (Cseries_cv_iff _ _).1 (CLHolo1.LFun_series Hp Hg Hord HA ⟨1, 0⟩ (by simp))
  have h1' := (tendsto_add_atTop_iff_nat 1).2 h1
  have h2 := CharTailBound.Lchi1_tendsto_Icc Hp Hg Hord HA Hreal
  refine tendsto_nhds_unique (h1'.congr fun N => ?_) h2
  have e1 : (⟨1, 0⟩ : ℂ) = 1 := Complex.ext (by simp) (by simp)
  induction N with
  | zero =>
    simp [Lterm, Gchi, e1, dchar_eq_dcharMC p g Hp Hg Hord, div_eq_mul_inv]
  | succ N ih =>
    rw [sum_range_succ, ih, Finset.sum_Icc_succ_top (show 1 ≤ N + 1 + 1 by omega)]
    congr 1
    rw [Lterm, Gchi, e1, dchar_eq_dcharMC p g Hp Hg Hord, cpow_neg_one, div_eq_mul_inv]

/-- **`χ²` principal, `t = 0`**: `L(1, χ) ≠ 0` for real non-principal `χ` (hyperbola). -/
theorem LFun_one_nonzero_real (p g A : ℕ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (H2 : 2 * A % (p - 1) = 0) :
    LFun p g A ⟨1, 0⟩ ≠ 0 := by
  have Hreal := Hreal_of_sq p g A Hp H2
  rw [LFun_one_eq_Lchi1 Hp Hg Hord HA Hreal]
  exact Complex.ofReal_ne_zero.2 (HyperbolaUpper.Lchi1_ne0 Hp Hg Hord HA Hreal)

/-- **`L(1 + it, χ) ≠ 0` for every non-principal `χ` mod a prime `p` and every real `t`**,
with no hypothesis on `χ²`. -/
theorem LFun_line_nonzero_all (p g A : ℕ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (t : ℝ) : LFun p g A ⟨1, t⟩ ≠ 0 := by
  have hp1 : 0 < p - 1 := by omega
  by_cases H2 : 2 * A % (p - 1) = 0
  · by_cases ht : t = 0
    · subst ht; exact LFun_one_nonzero_real p g A Hp Hg Hord HA H2
    · exact LFun_line_nonzero_quadratic p g A Hp Hg Hord HA H2 t ht
  · exact LFun_line_nonzero_mod p g A Hp Hg Hord HA ⟨Nat.pos_of_ne_zero H2, Nat.mod_lt _ hp1⟩ t

/-- **No zero of `L(s, χ)` on `Re s ≥ 1`** (`χ` non-principal mod a prime). -/
theorem LFun_ne_zero_of_one_le_re (p g A : ℕ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s : ℂ) (hs : 1 ≤ s.re) :
    LFun p g A s ≠ 0 := by
  rcases lt_or_eq_of_le hs with h | h
  · rw [CLHolo1.LFun_eq_LC Hp Hg Hord HA s h]
    exact CTwistedEuler.LC_ne_zero A Hp Hg Hord h
  · have := LFun_line_nonzero_all p g A Hp Hg Hord HA s.im
    rwa [show (⟨1, s.im⟩ : ℂ) = s from Complex.ext (by simp [← h]) rfl] at this

/-! ## 5. mathlib's Dirichlet characters -/

/-- **For every non-trivial `χ : DirichletCharacter ℂ p` (`p` prime) and `Re s ≥ 1`, every
limit of the partial sums of `Σ χ(n) n^{−s}` is nonzero** (`L(1 + it, χ) ≠ 0` included). -/
theorem dirichletCharacter_line_ne_zero (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) (L : ℂ)
    (hL : Tendsto (fun N => ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 L)) : L ≠ 0 := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  obtain ⟨A, hA, rfl⟩ := DirichletModP.exists_dcharMC_eq p g hp hg hord χ
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · exact absurd (CCharSumBound.dcharMC_zero_eq_one p g hp hg hord) hχ
    · exact h
  have h1 := (Cseries_cv_iff _ _).1
    (CLHolo1.LFun_series hp hg hord ⟨hA0, hA⟩ s (by linarith))
  have e : L = LFun p g A s := by
    refine tendsto_nhds_unique hL (h1.congr fun N => sum_congr rfl fun n _ => ?_)
    rw [Lterm, Gchi, dchar_eq_dcharMC p g hp hg hord]
  rw [e]
  exact LFun_ne_zero_of_one_le_re p g A hp hg hord ⟨hA0, hA⟩ s hs

/-- **Existence and non-vanishing**: for `χ ≠ 1` mod a prime `p` and `Re s ≥ 1`, the partial
sums of `Σ χ(n) n^{−s}` converge to a nonzero limit. -/
theorem exists_tendsto_ne_zero (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ∃ L, L ≠ 0 ∧ Tendsto (fun N => ∑ n ∈ range N,
      χ ((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := CLContinue.exists_tendsto_dirichletCharacter p hp χ hχ
    (show 0 < s.re by linarith)
  exact ⟨L, dirichletCharacter_line_ne_zero p hp χ hχ hs L hL, hL⟩

end TDLean.Spectral.CLLineNonzero

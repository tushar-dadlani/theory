/-
  TDLean.Spectral.PerronPsi

  ORACLE: spectral-theory/PerronPsi.v

  WHAT IS PROVED. The truncated Perron formula for Chebyshev's `ψ` at a half-integer
  (`perron_psi`, `perron_psi_integral`): for `N : ℕ`, `x = N + 1/2`, `c > 1`, `T > 0`,
  `D = Σ_{m≥1} Λ(m) m^{−c}` (convergent, `dseries_cv`), and `L` the sum of the per-term Perron
  series `Σ_n Λ(n) Vperron(x/n, c, T)`,
  `‖L − ψ(N)‖ ≤ 4(N+1) x^c/(π T) · D`; by `PerronIdentity.perron_identity`, `L` is
  `(2π)⁻¹ ∫_{−T}^{T} Φ(c+it) x^{c+it}/(c+it) dt`. Route (Rocq's): `ψ(N)` is the truncated
  indicator sum (`LTsum`, `Cpsum_LT_ge`); each term's error is at most `maj n` by
  `perron_gt1` below the diagonal and `perron_lt1` above it, with the diagonal estimate
  `|log(x/m)| ≥ 1/(2(N+1))` from `log y ≥ 1 − 1/y` (`gterm_bd`, `core_lb1/2`); sum and pass to
  the limit (`decomp`). Elementary helpers: `ln_le_lin`, `ln_ge_1_minus_inv`, `one_lt_div`,
  `div_lt_one`, `Cpsum_minus`, `psi_0`, `psi_S`, `xx_pos`. All 19 Rocq results and the
  definitions `xx`, `PT`, `LT`, `dser`, `maj` are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `Lam (S n)` is `Λ (n + 1)`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`), `psi` is `Chebyshev.psi` (`Σ_{1≤n≤N} Λ n`),
  `INR (S n)` is `(n : ℝ) + 1`, Rocq's `ln` is `Real.log` (all arguments positive), `Rpower`,
  `Un_cv`, `sum_f_R0` are `CoqReals`'s, `Cpsum`, `Cseries_cv` are `CSeries`'s, `Vperron` is
  `PerronVertical`'s (its proof argument `c ≠ 0` is `PerronIdentity.Hc Hc1`), `Cintf` of the
  continuous `Sfun` is `∫ t in -T..T` (`CIntegral2.Cintf_eq`). Rocq's `{ D | … }` is `∃ D`.
  The section variables `N c T Hc1 HT` become explicit arguments.

  MATHLIB IDENTIFICATIONS. `ln_le_lin`, `ln_ge_1_minus_inv` are `Real.log_le_sub_one_of_pos`,
  `Real.one_sub_inv_le_log_of_pos`; `psi N = TDLean.PNT.psi N` (`Chebyshev.psi_eq_PNT_psi`);
  the constant is `D = ∑' n, Λ(n+1) (n+1)^{−c}` (`dser_hasSum`). `perron_psi_logDeriv` states
  the result for `‖(2π)⁻¹ ∫_{−T}^{T} (−ζ'(s)/ζ(s)) x^s/s dt − ψ(N)‖`, `s = c + it`,
  `ζ = TDLean.Zeta.zetaSeries`, with `rpow` and the `tsum`.

  FINDINGS. All true as stated, none vacuous. This is the classical truncated Perron
  formula with error `O(N x^c/T)`; it says nothing about zeros of `ζ`, no contour is shifted
  past `Re s = 1`, and the error does not tend to `0` unless `T ≫ N x^c`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PerronIdentity
import TDLean.Spectral.PerronGt1
import TDLean.Spectral.PerronLt1
import TDLean.Spectral.PerronSeriesInt
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.PerronPsi

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CSeries
  TDLean.Spectral.PerronVertical TDLean.Spectral.CVonMangoldtSeries
open ArithmeticFunction
open TDLean.Spectral.Chebyshev (psi)

/-! ## 0. Elementary building blocks -/

/-- ORACLE: spectral-theory/PerronPsi.v : ln_le_lin. -/
theorem ln_le_lin (y : ℝ) (hy : 0 < y) : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy

/-- ORACLE: spectral-theory/PerronPsi.v : ln_ge_1_minus_inv. -/
theorem ln_ge_1_minus_inv (y : ℝ) (hy : 0 < y) : 1 - y⁻¹ ≤ Real.log y :=
  Real.one_sub_inv_le_log_of_pos hy

/-- ORACLE: spectral-theory/PerronPsi.v : one_lt_div. -/
theorem one_lt_div (a b : ℝ) (hb : 0 < b) (hba : b < a) : 1 < a / b :=
  (_root_.one_lt_div hb).2 hba

/-- ORACLE: spectral-theory/PerronPsi.v : div_lt_one. -/
theorem div_lt_one (a b : ℝ) (hb : 0 < b) (hab : a < b) : a / b < 1 :=
  (_root_.div_lt_one hb).2 hab

/-- ORACLE: spectral-theory/PerronPsi.v : core_lb1. -/
theorem core_lb1 (a Nr : ℝ) (hNr : 0 ≤ Nr) (ha : a ≤ Nr) :
    (2 * (Nr + 1))⁻¹ ≤ 1 - a / (Nr + 2⁻¹) := by
  have hx : 0 < Nr + 2⁻¹ := by positivity
  have key : 1 - a / (Nr + 2⁻¹) = (Nr + 2⁻¹ - a) / (Nr + 2⁻¹) := by field_simp
  rw [key, le_div_iff₀ hx, inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- ORACLE: spectral-theory/PerronPsi.v : core_lb2. -/
theorem core_lb2 (z Nr : ℝ) (hNr : 0 ≤ Nr) (hz : Nr + 1 ≤ z) :
    (2 * (Nr + 1))⁻¹ ≤ 1 - (Nr + 2⁻¹) / z := by
  have hz0 : 0 < z := by linarith
  have key : 1 - (Nr + 2⁻¹) / z = (z - (Nr + 2⁻¹)) / z := by field_simp
  rw [key, le_div_iff₀ hz0, inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- ORACLE: spectral-theory/PerronPsi.v : Cpsum_minus. -/
theorem Cpsum_minus (a b : ℕ → ℂ) (N : ℕ) :
    Cpsum (fun n => a n - b n) N = Cpsum a N - Cpsum b N := by
  rw [Cpsum_eq, Cpsum_eq, Cpsum_eq, sum_sub_distrib]

/-- ORACLE: spectral-theory/PerronPsi.v : psi_0. -/
theorem psi_0 : psi 0 = 0 := by simp [Chebyshev.psi]

/-- ORACLE: spectral-theory/PerronPsi.v : psi_S. -/
theorem psi_S (N : ℕ) : psi (N + 1) = psi N + Λ (N + 1) := by
  simp only [Chebyshev.psi]
  exact sum_Icc_succ_top (by omega) _

/-- The real series `n ↦ Λ(n+1) (n+1)^{−c}` (Rocq's `dser`). -/
theorem dser_le_blam (c : ℝ) (n : ℕ) :
    Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c) ≤ blam ⟨c, 0⟩ n := by
  have h := norm_pterm_le ⟨c, 0⟩ n
  rwa [Cmod_pterm] at h

theorem dser_nonneg (c : ℝ) (n : ℕ) : 0 ≤ Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c) :=
  mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le

/-- `Σ Λ(n+1) (n+1)^{−c}` is summable for `c > 1`, with sum its `tsum`. -/
theorem dser_hasSum (c : ℝ) (hc1 : 1 < c) :
    HasSum (fun n : ℕ => Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c))
      (∑' n : ℕ, Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c)) :=
  (Summable.of_nonneg_of_le (dser_nonneg c) (dser_le_blam c)
    (summable_blam ⟨c, 0⟩ hc1)).hasSum

/-- ORACLE: spectral-theory/PerronPsi.v : dseries_cv.
`Σ_{n≥1} Λ(n) n^{−c}` converges for `c > 1` (Rocq's sigma type is `∃`). -/
theorem dseries_cv (c : ℝ) (hc1 : 1 < c) :
    ∃ D, Un_cv (sum_f_R0 fun n => Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c)) D := by
  refine ⟨∑' n : ℕ, Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c), (Un_cv_iff _ _).2 ?_⟩
  have h := (tendsto_add_atTop_iff_nat 1).2 (dser_hasSum c hc1).tendsto_sum_nat
  exact h.congr fun M => (sum_f_R0_eq _ M).symm

/-! ## 1. The truncated Perron statement -/

/-- ORACLE: spectral-theory/PerronPsi.v : xx. The half-integer `x = N + 1/2`. -/
noncomputable def xx (N : ℕ) : ℝ := (N : ℝ) + 2⁻¹

/-- ORACLE: spectral-theory/PerronPsi.v : xx_pos. -/
theorem xx_pos (N : ℕ) : 0 < xx N := by unfold xx; positivity

/-- ORACLE: spectral-theory/PerronPsi.v : PT. The per-term Perron series
`Λ(n+1) · Vperron(x/(n+1), c, T)`. -/
noncomputable def PT (N : ℕ) (c T : ℝ) (Hc1 : 1 < c) (n : ℕ) : ℂ :=
  ((Λ (n + 1) : ℝ) : ℂ) * Vperron (xx N / ((n : ℝ) + 1)) c T (PerronIdentity.Hc Hc1)

/-- ORACLE: spectral-theory/PerronPsi.v : LT. The truncated indicator `Λ(n+1)·[n < N]`. -/
noncomputable def LT (N n : ℕ) : ℂ := if n < N then ((Λ (n + 1) : ℝ) : ℂ) else 0

/-- ORACLE: spectral-theory/PerronPsi.v : dser. `Λ(n+1) (n+1)^{−c}`. -/
noncomputable def dser (c : ℝ) (n : ℕ) : ℝ := Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c)

/-- ORACLE: spectral-theory/PerronPsi.v : maj. The per-term majorant. -/
noncomputable def maj (N : ℕ) (c T : ℝ) (n : ℕ) : ℝ :=
  4 * ((N : ℝ) + 1) * Rpower (xx N) c / (Real.pi * T) * dser c n

/-- ORACLE: spectral-theory/PerronPsi.v : LTsum. `Σ_{n≤M} LT n = ψ(min(M+1, N))`. -/
theorem LTsum (N M : ℕ) : Cpsum (LT N) M = ((psi (min (M + 1) N) : ℝ) : ℂ) := by
  induction M with
  | zero =>
    simp only [Cpsum, LT, zero_add]
    by_cases h : 0 < N
    · rw [if_pos h, min_eq_left (by omega), show (1 : ℕ) = 0 + 1 from rfl, psi_S, psi_0]
      simp
    · obtain rfl : N = 0 := by omega
      rw [if_neg h]; simp [psi_0]
  | succ M ih =>
    rw [Cpsum, ih, LT]
    by_cases h : M + 1 < N
    · rw [if_pos h, min_eq_left (by omega), min_eq_left (by omega), psi_S (M + 1)]
      push_cast; ring
    · rw [if_neg h, min_eq_right (by omega), min_eq_right (by omega)]; simp

/-- ORACLE: spectral-theory/PerronPsi.v : Cpsum_LT_ge. -/
theorem Cpsum_LT_ge (N M : ℕ) (hM : N ≤ M) : Cpsum (LT N) M = ((psi N : ℝ) : ℂ) := by
  rw [LTsum, min_eq_right (by omega)]

/-- ORACLE: spectral-theory/PerronPsi.v : gterm_bd.
The per-term error: `‖PT n − LT n‖ ≤ maj n` (`perron_gt1` for `n < N`, `perron_lt1` else). -/
theorem gterm_bd (N : ℕ) (c T : ℝ) (Hc1 : 1 < c) (HT : 0 < T) (n : ℕ) :
    ‖PT N c T Hc1 n - LT N n‖ ≤ maj N c T n := by
  have hc : 0 < c := by linarith
  have hSn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx := xx_pos N
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  set y := xx N / ((n : ℝ) + 1) with hy
  have hy0 : 0 < y := div_pos hx hSn
  have hrpq : Rpower y c = Rpower (xx N) c * Rpower ((n : ℝ) + 1) (-c) :=
    PerronIdentity.Rpower_div_base _ _ _ hx hSn
  have hL : 0 ≤ Λ (n + 1) := vonMangoldt_nonneg
  have hA : 0 ≤ 2 * Rpower y c / (Real.pi * T) := by
    have := PerronGt1.Rpower_pos y c; have := Real.pi_pos; positivity
  have hN2 : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  -- the target, once the logarithm is bounded below by `1/(2(N+1))`
  have hfin : Λ (n + 1) * (2 * Rpower y c / (Real.pi * T) * (2 * ((N : ℝ) + 1)))
      = maj N c T n := by
    rw [maj, dser, hrpq]; ring
  by_cases hb : n < N
  · -- below the diagonal: `y > 1`
    have hsnle : (n : ℝ) + 1 ≤ N := by exact_mod_cast hb
    have hy1 : 1 < y := one_lt_div _ _ hSn (by unfold xx; linarith)
    have hcore : (2 * ((N : ℝ) + 1))⁻¹ ≤ Real.log y := by
      refine (core_lb1 _ _ hN0 hsnle).trans ?_
      have h := ln_ge_1_minus_inv y hy0
      rwa [hy, inv_div] at h
    have hln : 0 < Real.log y := Real.log_pos hy1
    have hinv : (Real.log y)⁻¹ ≤ 2 * ((N : ℝ) + 1) := inv_le_of_inv_le₀ hN2 hcore
    have hdiff : PT N c T Hc1 n - LT N n
        = ((Λ (n + 1) : ℝ) : ℂ) * (Vperron y c T (PerronIdentity.Hc Hc1) - 1) := by
      rw [PT, LT, if_pos hb]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL, ← hfin]
    refine mul_le_mul_of_nonneg_left ?_ hL
    refine (PerronGt1.perron_gt1 y c T hy1 hc HT _).trans ?_
    rw [ln_of_pos hy0, div_mul_eq_div_div, div_eq_mul_inv (2 * Rpower y c / (Real.pi * T))]
    exact mul_le_mul_of_nonneg_left hinv hA
  · -- above the diagonal: `y < 1`
    have hsnge : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : N ≤ n := by omega
      exact_mod_cast Nat.succ_le_succ this
    have hy1 : y < 1 := div_lt_one _ _ hSn (by unfold xx; linarith)
    have hcore : (2 * ((N : ℝ) + 1))⁻¹ ≤ -Real.log y := by
      refine (core_lb2 _ _ hN0 hsnge).trans ?_
      have h := ln_ge_1_minus_inv y⁻¹ (inv_pos.2 hy0)
      rw [inv_inv, Real.log_inv] at h
      rw [hy] at h ⊢
      unfold xx at h ⊢
      linarith
    have hinv : (-Real.log y)⁻¹ ≤ 2 * ((N : ℝ) + 1) := inv_le_of_inv_le₀ hN2 hcore
    have hdiff : PT N c T Hc1 n - LT N n
        = ((Λ (n + 1) : ℝ) : ℂ) * Vperron y c T (PerronIdentity.Hc Hc1) := by
      rw [PT, LT, if_neg hb]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL, ← hfin]
    refine mul_le_mul_of_nonneg_left ?_ hL
    refine (PerronLt1.perron_lt1 y c T hy0 hy1 hc HT _).trans ?_
    rw [ln_of_pos hy0, div_mul_eq_div_div, div_eq_mul_inv (2 * Rpower y c / (Real.pi * T))]
    exact mul_le_mul_of_nonneg_left hinv hA

/-- ORACLE: spectral-theory/PerronPsi.v : decomp.
The `M`-th partial Perron sum minus `ψ(N)` is bounded by the majorant's partial sum. -/
theorem decomp (N : ℕ) (c T : ℝ) (Hc1 : 1 < c) (HT : 0 < T) (M : ℕ) (hM : N ≤ M) :
    ‖Cpsum (PT N c T Hc1) M - ((psi N : ℝ) : ℂ)‖ ≤ sum_f_R0 (maj N c T) M := by
  rw [← Cpsum_LT_ge N M hM, ← Cpsum_minus, Cpsum_eq, sum_f_R0_eq]
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => gterm_bd N c T Hc1 HT n)

/-- The majorant's partial sums converge to `4(N+1) x^c/(π T) · D`. -/
theorem maj_tendsto (N : ℕ) (c T D : ℝ) (HD : Un_cv (sum_f_R0 (dser c)) D) :
    Tendsto (sum_f_R0 (maj N c T)) atTop
      (𝓝 (4 * ((N : ℝ) + 1) * Rpower (xx N) c / (Real.pi * T) * D)) := by
  have h := ((Un_cv_iff _ _).1 HD).const_mul (4 * ((N : ℝ) + 1) * Rpower (xx N) c /
    (Real.pi * T))
  refine h.congr fun M => ?_
  rw [sum_f_R0_eq, sum_f_R0_eq, mul_sum]
  rfl

/-- ORACLE: spectral-theory/PerronPsi.v : perron_psi.
**The truncated Perron formula for `ψ`** at `x = N + 1/2`: if the per-term Perron series
sums to `L`, then `‖L − ψ(N)‖ ≤ 4(N+1) x^c/(π T) · D`, `D = Σ_{m≥1} Λ(m) m^{−c}`. -/
theorem perron_psi (N : ℕ) (c T : ℝ) (Hc1 : 1 < c) (HT : 0 < T) (L : ℂ)
    (HL : Cseries_cv (PT N c T Hc1) L) :
    ∃ D, Un_cv (sum_f_R0 fun n => Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c)) D ∧
      ‖L - ((psi N : ℝ) : ℂ)‖ ≤ 4 * ((N : ℝ) + 1) * Rpower (xx N) c / (Real.pi * T) * D := by
  obtain ⟨D, HD⟩ := dseries_cv c Hc1
  refine ⟨D, HD, ?_⟩
  have hL : Tendsto (fun M => ‖Cpsum (PT N c T Hc1) M - ((psi N : ℝ) : ℂ)‖) atTop
      (𝓝 ‖L - ((psi N : ℝ) : ℂ)‖) :=
    (((CUn_cv_iff _ _).1 HL).sub tendsto_const_nhds).norm
  exact le_of_tendsto_of_tendsto hL (maj_tendsto N c T D HD)
    (eventually_atTop.2 ⟨N, fun M hM => decomp N c T Hc1 HT M hM⟩)

/-- ORACLE: spectral-theory/PerronPsi.v : perron_psi_integral.
**Truncated Perron formula for `ψ`, integral form**: for `c > 1`, `T > 0`, `x = N + 1/2`,
`‖(2π)⁻¹ ∫_{−T}^{T} Φ(c+it) x^{c+it}/(c+it) dt − ψ(N)‖ ≤ 4(N+1) x^c/(π T) · D`. -/
theorem perron_psi_integral (N : ℕ) (c T : ℝ) (Hc1 : 1 < c) (HT : 0 < T) :
    ∃ D, Un_cv (sum_f_R0 fun n => Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c)) D ∧
      ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in -T..T, PerronIdentity.Sfun (xx N) c t)
          - ((psi N : ℝ) : ℂ)‖
        ≤ 4 * ((N : ℝ) + 1) * Rpower (xx N) c / (Real.pi * T) * D :=
  perron_psi N c T Hc1 HT _ (PerronIdentity.perron_identity (xx N) c T (xx_pos N) Hc1 HT)

/-- **mathlib form**: for `c > 1`, `T > 0`, `x = N + 1/2`, `s = c + it`,
`‖(2π)⁻¹ ∫_{−T}^{T} (−ζ'(s)/ζ(s)) x^s/s dt − ψ(N)‖ ≤ 4(N+1) x^c/(π T) · Σ' Λ(n+1)(n+1)^{−c}`,
with `ψ = TDLean.PNT.psi`, `ζ = TDLean.Zeta.zetaSeries`, `rpow`, `cpow`. -/
theorem perron_psi_logDeriv (N : ℕ) (c T : ℝ) (Hc1 : 1 < c) (HT : 0 < T) :
    ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in -T..T,
          -deriv TDLean.Zeta.zetaSeries ((c : ℂ) + t * I)
            / TDLean.Zeta.zetaSeries ((c : ℂ) + t * I)
          * (((N : ℝ) + 2⁻¹ : ℝ) : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))
        - ((TDLean.PNT.psi N : ℝ) : ℂ)‖
      ≤ 4 * ((N : ℝ) + 1) * ((N : ℝ) + 2⁻¹) ^ c / (Real.pi * T)
        * ∑' n : ℕ, Λ (n + 1) * ((n : ℝ) + 1) ^ (-c) := by
  obtain ⟨D, HD, hb⟩ := perron_psi_integral N c T Hc1 HT
  have hD : D = ∑' n : ℕ, Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c) := by
    refine tendsto_nhds_unique ((Un_cv_iff _ _).1 HD) ?_
    exact ((tendsto_add_atTop_iff_nat 1).2 (dser_hasSum c Hc1).tendsto_sum_nat).congr
      fun M => (sum_f_R0_eq _ M).symm
  have hts : (∑' n : ℕ, Λ (n + 1) * Rpower ((n : ℝ) + 1) (-c))
      = ∑' n : ℕ, Λ (n + 1) * ((n : ℝ) + 1) ^ (-c) :=
    tsum_congr fun n => by rw [Rpower_eq_rpow (by positivity)]
  have hint : (∫ t in -T..T, PerronIdentity.Sfun (xx N) c t)
      = ∫ t in -T..T, -deriv TDLean.Zeta.zetaSeries ((c : ℂ) + t * I)
            / TDLean.Zeta.zetaSeries ((c : ℂ) + t * I)
          * (((N : ℝ) + 2⁻¹ : ℝ) : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [PerronIdentity.Sfun_eq_logDeriv _ c t (xx_pos N) Hc1, xx, mul_div_assoc]
  rw [hint, Chebyshev.psi_eq_PNT_psi, hD, hts, Rpower_eq_rpow (xx_pos N)] at hb
  exact hb

end TDLean.Spectral.PerronPsi

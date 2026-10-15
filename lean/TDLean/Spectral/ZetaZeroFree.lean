/-
  TDLean.Spectral.ZetaZeroFree

  ORACLE: spectral-theory/ZetaZeroFree.v

  WHAT THE ROCQ FILE PROVES. An explicit zero-free region for ζ, uniform in the height, of de
  la Vallée Poussin shape with exponent 9. With
      `dg g = min (1/4) (1/log(|g|+3))`,
      `Mg g = e (log|g| + 4)² + 3e + 16e/dg g`,
      `Kg g = 16 · 343 (log(2|g|) + 10) · (Mg g)⁴`,
  `zeta_zero_free`: every zero `zF(β + ig) = 0` with `0 < β ≤ 1`, `|g| ≥ 2` has
  `β ≤ 1 − 27/(256 Kg g)`. `XiC_zero_free`: the same for every zero of `ξ` with `|Im| ≥ 2`;
  `zeta_depth_bound`: `depth(β + ig) ≤ log(256 Kg g/27)`. The proof joins
  `ZeroFreeRegion.region_of_zero'` (per-zero, conditional on a bound `M` for `ζ'` on the
  segment `[β, 1 + 81/(256K)] + ig`) with `ZetaDerivBoundExt.zeta_deriv_log_bound_ext`
  (`‖ζ'(s)‖ ≤ Mg g` on `1 − dg g ≤ Re s ≤ 2`, `|Im s| = |g| ≥ 2`, with `B = e`, which is
  admissible since `(|g|+3)^{dg g} ≤ e`). If `β < 1 − dg g` the conclusion holds trivially
  (`Kg_thin`: `27/(256 Kg) ≤ dg`). All 24 Rocq results are ported with their names.

  IS IT GENUINE? YES. Both inputs are fully proved in the repository, with no hypothesis
  left open: the derivative bound is proved uniformly for all `|Im s| ≥ 2` (wave 12/42
  `ZetaDerivBound(Ext)`), and the lower bound `(σ−1)³ ≤ 343 (log(2|t|)+10) |ζ(σ+it)|⁴` is the
  3-4-1 argument of `ZetaLowerBound`. Hence `zeta_zero_free_zetaCont`: unconditionally, for the
  repository's ζ (`TDLean.Zeta.zetaCont`; `zF = zetaCont` on `Re s > 0`, `s ≠ 1`):
      `ζ(β + ig) = 0, β > 0, |g| ≥ 2  ⟹  β ≤ 1 − 27/(256 Kg g)`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.

  BEYOND ROCQ: THE EXPLICIT log⁹ SHAPE.
  * `Kg_le`: `Kg g ≤ 5488 e⁴ (log(|g|+3) + 12)⁹` for `|g| ≥ 2` (`Mg g ≤ e (log(|g|+3) + 12)²`,
    `Mg_le`).
  * `zeta_zero_free_log9`: every zero of `ζ` with `β > 0`, `|g| ≥ 2` has
    `β ≤ 1 − 27 / (256 · 5488 · e⁴ · (log(|g|+3) + 12)⁹)`.
  * `zeta_zero_free_log9'`: for `|g| ≥ 3`, `β ≤ 1 − c / (log|g|)⁹` with
    `c = 27/(256 · 5488 · e⁴ · 14⁹) > 0` (`c ≈ 1.7 · 10⁻¹⁷`); `zeta_zero_free_region` packages
    it as `∃ c > 0`. `XiC_zero_free_two_sided`: the zeros of `ξ` with `|Im| ≥ 2` also have
    `Re ≥ 27/(256 Kg)` (functional equation `ξ(z) = ξ(1−z)`, `Kg(−g) = Kg g`).

  FINDINGS. All true as stated, none vacuous, names accurate: a genuine region uniform in
  `|t| ≥ 2`, unconditional. The width `c/log⁹|t|` is far from de la Vallée Poussin's
  `c/log|t|` (and the constant is astronomically small: `27/(256 Kg 2) ≈ 5·10⁻¹⁶`), so it
  does not give the classical PNT error term, but it is a zero-free region to the left of
  `Re s = 1` with explicit width, which the repository previously lacked (`ZeroFreeOpt`,
  `ZeroFreeRegion` alone prove none). Redundant hypotheses: `β ≤ 1` in `zeta_zero_free`
  (`β > 0` zeros of ζ have `β < 1`) and `2 ≤ |g|` in the size lemmas that hold for all `g`
  (`ln3_ge1`, `dg_pos`, `inv_dg_ge4`, `inv_dg_geL`, `rpower_dg`, `Mg_lower`, `Mg_big`,
  `Mg_pos`: `|g| + 3 ≥ 3 > e`); those are stated without it. `0 < β` is essential (`zF` is `0`
  on `Re s ≤ 0`). Nothing about RH.
-/
import TDLean.Spectral.ZeroFreeRegion
import TDLean.Spectral.ZetaDerivBoundExt
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.ZetaOpenStrip

namespace TDLean.Spectral.ZetaZeroFree

open Complex
open TDLean.Spectral.ZetaFn (zF)
open TDLean.Spectral.ZetaDeriv (zDF)
open TDLean.Spectral.CriticalDepth (depth)
open TDLean.Spectral.RiemannXiEntire (XiC)

/-! ## Two elementary facts about `exp` -/

/-- ORACLE: spectral-theory/ZetaZeroFree.v : exp_le'. `a ≤ b → eᵃ ≤ eᵇ`. -/
theorem exp_le' (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/ZetaZeroFree.v : two_lt_e. `2 < e`. -/
theorem two_lt_e : 2 < Real.exp 1 := by
  have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith

theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have := Real.exp_one_lt_d9; linarith

/-! ## The explicit constants -/

/-- ORACLE (definition): spectral-theory/ZetaZeroFree.v : dg. `min (1/4) (1/log(|g|+3))`. -/
noncomputable def dg (g : ℝ) : ℝ := min 4⁻¹ (Real.log (|g| + 3))⁻¹

/-- ORACLE (definition): spectral-theory/ZetaZeroFree.v : Mg.
`e (log|g| + 4)² + 3e + 16e/dg g`, the bound for `‖ζ'‖` on the segment. -/
noncomputable def Mg (g : ℝ) : ℝ :=
  Real.exp 1 * (Real.log |g| + 4) ^ 2 + 3 * Real.exp 1 + 16 * Real.exp 1 / dg g

/-- ORACLE (definition): spectral-theory/ZetaZeroFree.v : Kg.
`16 · 343 (log(2|g|) + 10) · (Mg g)⁴`. -/
noncomputable def Kg (g : ℝ) : ℝ := 16 * (343 * (Real.log (2 * |g|) + 10)) * Mg g ^ 4

/-! ## Size facts -/

/-- ORACLE: spectral-theory/ZetaZeroFree.v : ln3_ge1.
`1 ≤ log(|g| + 3)` (for every `g`; Rocq's `2 ≤ |g|` is not needed). -/
theorem ln3_ge1 (g : ℝ) : 1 ≤ Real.log (|g| + 3) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := exp_one_lt_three; have := abs_nonneg g; linarith

/-- ORACLE: spectral-theory/ZetaZeroFree.v : dg_pos. -/
theorem dg_pos (g : ℝ) : 0 < dg g := by
  have := ln3_ge1 g
  exact lt_min (by norm_num) (inv_pos.2 (by linarith))

/-- ORACLE: spectral-theory/ZetaZeroFree.v : dg_le4. -/
theorem dg_le4 (g : ℝ) : dg g ≤ 4⁻¹ := min_le_left _ _

/-- ORACLE: spectral-theory/ZetaZeroFree.v : dg_leL. -/
theorem dg_leL (g : ℝ) : dg g ≤ (Real.log (|g| + 3))⁻¹ := min_le_right _ _

/-- ORACLE: spectral-theory/ZetaZeroFree.v : inv_dg_ge4. -/
theorem inv_dg_ge4 (g : ℝ) : 4 ≤ (dg g)⁻¹ := by
  have h := inv_anti₀ (dg_pos g) (dg_le4 g)
  rwa [inv_inv] at h

/-- ORACLE: spectral-theory/ZetaZeroFree.v : inv_dg_geL. -/
theorem inv_dg_geL (g : ℝ) : Real.log (|g| + 3) ≤ (dg g)⁻¹ := by
  have h := inv_anti₀ (dg_pos g) (dg_leL g)
  rwa [inv_inv] at h

/-- `1/dg g = max 4 (log(|g|+3)) ≤ log(|g|+3) + 4`. -/
theorem inv_dg_le (g : ℝ) : (dg g)⁻¹ ≤ Real.log (|g| + 3) + 4 := by
  have hL := ln3_ge1 g
  rcases le_total (4 : ℝ)⁻¹ (Real.log (|g| + 3))⁻¹ with h | h
  · rw [dg, min_eq_left h, inv_inv]; linarith
  · rw [dg, min_eq_right h, inv_inv]; linarith

/-- ORACLE: spectral-theory/ZetaZeroFree.v : rpower_dg.
`(|g| + 3)^{dg g} ≤ e` (Rocq's `Rpower` is `rpow` here, `CoqReals.Rpower_eq_rpow`). -/
theorem rpower_dg (g : ℝ) : (|g| + 3) ^ dg g ≤ Real.exp 1 := by
  have hL := ln3_ge1 g
  rw [Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_le_exp.2 ?_
  calc Real.log (|g| + 3) * dg g ≤ Real.log (|g| + 3) * (Real.log (|g| + 3))⁻¹ :=
        mul_le_mul_of_nonneg_left (dg_leL g) (by linarith)
    _ = 1 := mul_inv_cancel₀ (by linarith)

/-- ORACLE: spectral-theory/ZetaZeroFree.v : Mg_lower. `16e/dg g ≤ Mg g`. -/
theorem Mg_lower (g : ℝ) : 16 * Real.exp 1 / dg g ≤ Mg g := by
  unfold Mg
  have := Real.exp_pos 1
  have : 0 ≤ Real.exp 1 * (Real.log |g| + 4) ^ 2 := by positivity
  linarith

/-- ORACLE: spectral-theory/ZetaZeroFree.v : Mg_big. `128 ≤ Mg g`. -/
theorem Mg_big (g : ℝ) : 128 ≤ Mg g := by
  refine le_trans ?_ (Mg_lower g)
  rw [div_eq_mul_inv]
  have := inv_dg_ge4 g; have := two_lt_e
  nlinarith

/-- ORACLE: spectral-theory/ZetaZeroFree.v : Mg_pos. -/
theorem Mg_pos (g : ℝ) : 0 < Mg g := by linarith [Mg_big g]

/-- ORACLE: spectral-theory/ZetaZeroFree.v : ln2g_nonneg. -/
theorem ln2g_nonneg (g : ℝ) (Hg : 2 ≤ |g|) : 0 ≤ Real.log (2 * |g|) :=
  Real.log_nonneg (by linarith)

/-- ORACLE: spectral-theory/ZetaZeroFree.v : Kg_dg_big.
`1 ≤ Kg g · dg g`: uniform although `dg g → 0`. -/
theorem Kg_dg_big (g : ℝ) (Hg : 2 ≤ |g|) : 1 ≤ Kg g * dg g := by
  have HL := ln2g_nonneg g Hg
  have Hd := dg_pos g
  have He := two_lt_e
  have HMb := Mg_big g
  have S1 : 16 * Real.exp 1 ≤ Mg g * dg g := by
    have E : 16 * Real.exp 1 / dg g * dg g = 16 * Real.exp 1 := by field_simp
    rw [← E]; exact mul_le_mul_of_nonneg_right (Mg_lower g) Hd.le
  have S2 : (128 : ℝ) ^ 3 ≤ Mg g ^ 3 := pow_le_pow_left₀ (by norm_num) HMb 3
  have S4 : (128 : ℝ) ^ 3 * (16 * Real.exp 1) ≤ Mg g ^ 4 * dg g := by
    rw [show Mg g ^ 4 * dg g = Mg g ^ 3 * (Mg g * dg g) by ring]
    exact mul_le_mul S2 S1 (by positivity) (by positivity)
  have HA : 54880 ≤ 16 * (343 * (Real.log (2 * |g|) + 10)) := by linarith
  have EK : Kg g * dg g = 16 * (343 * (Real.log (2 * |g|) + 10)) * (Mg g ^ 4 * dg g) := by
    unfold Kg; ring
  rw [EK]
  have h0 : (0 : ℝ) ≤ Mg g ^ 4 * dg g := by positivity
  nlinarith

/-- ORACLE: spectral-theory/ZetaZeroFree.v : Kg_pos. -/
theorem Kg_pos (g : ℝ) (Hg : 2 ≤ |g|) : 0 < Kg g := by
  have := ln2g_nonneg g Hg; have := Mg_pos g
  unfold Kg; positivity

/-- ORACLE: spectral-theory/ZetaZeroFree.v : Kg_ge4. -/
theorem Kg_ge4 (g : ℝ) (Hg : 2 ≤ |g|) : 4 ≤ Kg g := by
  have HD := Kg_dg_big g Hg; have HK := Kg_pos g Hg
  have Hd := dg_pos g; have H4 := dg_le4 g
  nlinarith

/-- ORACLE: spectral-theory/ZetaZeroFree.v : Kg_81. `81/(256 Kg g) ≤ 1`. -/
theorem Kg_81 (g : ℝ) (Hg : 2 ≤ |g|) : 81 / (256 * Kg g) ≤ 1 := by
  have := Kg_ge4 g Hg
  rw [div_le_one (by linarith)]; linarith

/-- ORACLE: spectral-theory/ZetaZeroFree.v : Kg_thin. `27/(256 Kg g) ≤ dg g`. -/
theorem Kg_thin (g : ℝ) (Hg : 2 ≤ |g|) : 27 / (256 * Kg g) ≤ dg g := by
  have HD := Kg_dg_big g Hg; have HK := Kg_pos g Hg
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-- ORACLE: spectral-theory/ZetaZeroFree.v : deriv_bound_seg.
`‖ζ'(x + ig)‖ ≤ Mg g` for `1 − dg g ≤ x ≤ 2`, `|g| ≥ 2` (`zeta_deriv_log_bound_ext`, `B = e`). -/
theorem deriv_bound_seg (g : ℝ) (Hg : 2 ≤ |g|) (x : ℝ) (Hlo : 1 - dg g ≤ x) (Hhi : x ≤ 2) :
    ‖zDF ⟨x, g⟩‖ ≤ Mg g := by
  have Hd := dg_pos g
  have He := Real.exp_pos 1
  have Hb := ZetaDerivBoundExt.zeta_deriv_log_bound_ext ⟨x, g⟩ (dg g) (Real.exp 1) Hd
    (dg_le4 g) Hlo Hhi Hg (by linarith [two_lt_e]) (rpower_dg g)
  refine Hb.trans (le_of_eq ?_)
  simp only [Mg]
  field_simp

/-! ## The zero-free region -/

/-- ORACLE: spectral-theory/ZetaZeroFree.v : zeta_zero_free.
**Zero-free region.** `zF(β + ig) = 0`, `0 < β ≤ 1`, `|g| ≥ 2` give `β ≤ 1 − 27/(256 Kg g)`;
`Kg g = O(log⁹|g|)` (`Kg_le`). Unconditional. -/
theorem zeta_zero_free (beta g : ℝ) (Hg : 2 ≤ |g|) (Hb0 : 0 < beta) (Hb1 : beta ≤ 1)
    (Hzero : zF ⟨beta, g⟩ = 0) : beta ≤ 1 - 27 / (256 * Kg g) := by
  rcases le_or_gt (1 - dg g) beta with Hmain | Htriv
  · have H81 := Kg_81 g Hg
    refine ZeroFreeRegion.region_of_zero' beta g (Mg g) (Kg g) (Mg_pos g) (by linarith) Hb0
      Hb1 rfl Hzero H81 fun x hx => deriv_bound_seg g Hg x (by linarith [hx.1])
        (by linarith [hx.2])
  · linarith [Kg_thin g Hg]

/-- ORACLE: spectral-theory/ZetaZeroFree.v : zeta_depth_bound.
The same as a depth bound: `depth(β + ig) ≤ log(256 Kg g/27)`. -/
theorem zeta_depth_bound (beta g : ℝ) (Hg : 2 ≤ |g|) (Hb0 : 0 < beta) (Hb1 : beta ≤ 1)
    (Hzero : zF ⟨beta, g⟩ = 0) : depth ⟨beta, g⟩ ≤ Real.log (256 * Kg g / 27) := by
  have HK := Kg_pos g Hg
  have H4 := Kg_ge4 g Hg
  exact ZeroFreeOpt.depth_of_quartic ⟨beta, g⟩ (Kg g) HK (by linarith) Hb0
    (zeta_zero_free beta g Hg Hb0 Hb1 Hzero)

/-- ORACLE: spectral-theory/ZetaZeroFree.v : zeta_zero_free_nontrivial.
The excluded width `27/(256 Kg g)` is positive: a genuine constraint, not `β ≤ 1`. -/
theorem zeta_zero_free_nontrivial (g : ℝ) (Hg : 2 ≤ |g|) : 0 < 27 / (256 * Kg g) := by
  have := Kg_pos g Hg; positivity

/-! ## The same for the zeros of `ξ` -/

/-- ORACLE: spectral-theory/ZetaZeroFree.v : mkC_eta. `⟨Re z, Im z⟩ = z`. -/
theorem mkC_eta (z : ℂ) : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z

/-- ORACLE: spectral-theory/ZetaZeroFree.v : XiC_zero_free.
Every zero `z` of `ξ` with `|Im z| ≥ 2` has `Re z ≤ 1 − 27/(256 Kg (Im z))`. -/
theorem XiC_zero_free (z : ℂ) (HXi : XiC z = 0) (Hg : 2 ≤ |z.im|) :
    z.re ≤ 1 - 27 / (256 * Kg z.im) := by
  obtain ⟨Hlo, Hhi⟩ := ZetaOpenStrip.XiC_zeros_in_open_strip z HXi
  have H1 : 1 - z ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have Hz := (GammaCNe0.XiC_zero_iff_zetaC_zero_final z Hlo H1 Hhi).1 HXi
  have HzF : zF ⟨z.re, z.im⟩ = 0 := by rw [mkC_eta, ZetaFn.zF_eq z Hlo H1]; exact Hz
  exact zeta_zero_free z.re z.im Hg Hlo Hhi.le HzF

/-! ## Beyond Rocq: the repository's ζ, the explicit `log⁹` shape -/

theorem inDom_of (beta g : ℝ) (Hb0 : 0 < beta) (Hg : 2 ≤ |g|) : ZetaFn.inDom ⟨beta, g⟩ :=
  ZeroFreeRegion.inDom_mk beta g Hb0 (by rintro rfl; simp at Hg; linarith)

/-- **Zero-free region for `TDLean.Zeta.zetaCont`**, unconditional: `ζ(β + ig) = 0`, `β > 0`,
`|g| ≥ 2` give `β ≤ 1 − 27/(256 Kg g)` (no `β ≤ 1` hypothesis). -/
theorem zeta_zero_free_zetaCont (beta g : ℝ) (Hg : 2 ≤ |g|) (Hb0 : 0 < beta)
    (Hzero : TDLean.Zeta.zetaCont ⟨beta, g⟩ = 0) : beta ≤ 1 - 27 / (256 * Kg g) := by
  have Hb1 := ZetaOpenStrip.zetaCont_zero_re_lt_one (s := ⟨beta, g⟩) Hb0 Hzero
  refine zeta_zero_free beta g Hg Hb0 Hb1.le ?_
  rw [ZetaFn.zF_eq_zetaCont (inDom_of beta g Hb0 Hg)]; exact Hzero

/-- `Mg g ≤ e (log(|g|+3) + 12)²` for `|g| ≥ 2`. -/
theorem Mg_le (g : ℝ) (Hg : 2 ≤ |g|) : Mg g ≤ Real.exp 1 * (Real.log (|g| + 3) + 12) ^ 2 := by
  set L := Real.log (|g| + 3) with hL
  have He := Real.exp_pos 1
  have hlg0 : 0 ≤ Real.log |g| := Real.log_nonneg (by linarith)
  have hlgL : Real.log |g| ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hsq : (Real.log |g| + 4) ^ 2 ≤ (L + 4) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hinv := inv_dg_le g
  unfold Mg
  rw [div_eq_mul_inv]
  have h1 : Real.exp 1 * (Real.log |g| + 4) ^ 2 ≤ Real.exp 1 * (L + 4) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq He.le
  have h2 : 16 * Real.exp 1 * (dg g)⁻¹ ≤ 16 * Real.exp 1 * (L + 4) :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  nlinarith

/-- **`Kg g = O(log⁹ |g|)`**: `Kg g ≤ 5488 e⁴ (log(|g|+3) + 12)⁹` for `|g| ≥ 2`. -/
theorem Kg_le (g : ℝ) (Hg : 2 ≤ |g|) :
    Kg g ≤ 5488 * Real.exp 1 ^ 4 * (Real.log (|g| + 3) + 12) ^ 9 := by
  set L := Real.log (|g| + 3) with hL
  have HL1 : 1 ≤ L := ln3_ge1 g
  have He := Real.exp_pos 1
  have hl2 : Real.log (2 * |g|) ≤ L + 1 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact two_lt_e
    have : Real.log |g| ≤ L := Real.log_le_log (by linarith) (by linarith)
    linarith
  have hl20 := ln2g_nonneg g Hg
  have HM4 : Mg g ^ 4 ≤ (Real.exp 1 * (L + 12) ^ 2) ^ 4 :=
    pow_le_pow_left₀ (Mg_pos g).le (Mg_le g Hg) 4
  have hA : 16 * (343 * (Real.log (2 * |g|) + 10)) ≤ 5488 * (L + 12) := by linarith
  unfold Kg
  calc 16 * (343 * (Real.log (2 * |g|) + 10)) * Mg g ^ 4
      ≤ 5488 * (L + 12) * (Real.exp 1 * (L + 12) ^ 2) ^ 4 :=
        mul_le_mul hA HM4 (by positivity) (by positivity)
    _ = 5488 * Real.exp 1 ^ 4 * (L + 12) ^ 9 := by ring

/-- **Zero-free region, explicit `log⁹` form**: for `β > 0`, `|g| ≥ 2`, `ζ(β + ig) = 0` gives
`β ≤ 1 − 27/(256 · 5488 · e⁴ · (log(|g|+3) + 12)⁹)`. -/
theorem zeta_zero_free_log9 (beta g : ℝ) (Hg : 2 ≤ |g|) (Hb0 : 0 < beta)
    (Hzero : TDLean.Zeta.zetaCont ⟨beta, g⟩ = 0) :
    beta ≤ 1 - 27 / (256 * (5488 * Real.exp 1 ^ 4 * (Real.log (|g| + 3) + 12) ^ 9)) := by
  have H := zeta_zero_free_zetaCont beta g Hg Hb0 Hzero
  have HK := Kg_pos g Hg
  have HKle := Kg_le g Hg
  have : 27 / (256 * (5488 * Real.exp 1 ^ 4 * (Real.log (|g| + 3) + 12) ^ 9))
      ≤ 27 / (256 * Kg g) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- The explicit constant `c = 27/(256 · 5488 · e⁴ · 14⁹)` of `zeta_zero_free_log9'`. -/
noncomputable def cZF : ℝ := 27 / (256 * (5488 * Real.exp 1 ^ 4 * 14 ^ 9))

theorem cZF_pos : 0 < cZF := by unfold cZF; positivity

/-- **Zero-free region `β ≤ 1 − c/log⁹|g|`**, `c = cZF`, for every zero `β + ig` of ζ with
`β > 0` and `|g| ≥ 3`. Unconditional. -/
theorem zeta_zero_free_log9' (beta g : ℝ) (Hg : 3 ≤ |g|) (Hb0 : 0 < beta)
    (Hzero : TDLean.Zeta.zetaCont ⟨beta, g⟩ = 0) :
    beta ≤ 1 - cZF / Real.log |g| ^ 9 := by
  have H := zeta_zero_free_log9 beta g (by linarith) Hb0 Hzero
  set l := Real.log |g| with hl
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_three]
  have hL : Real.log (|g| + 3) + 12 ≤ 14 * l := by
    have h1 : Real.log (|g| + 3) ≤ Real.log (2 * |g|) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact two_lt_e
    linarith
  have hL0 : 0 < Real.log (|g| + 3) + 12 := by linarith [ln3_ge1 g]
  have h9 : (Real.log (|g| + 3) + 12) ^ 9 ≤ (14 * l) ^ 9 := pow_le_pow_left₀ hL0.le hL 9
  have He := Real.exp_pos 1
  have hc : cZF / l ^ 9
      = 27 / (256 * (5488 * Real.exp 1 ^ 4 * (14 * l) ^ 9)) := by
    unfold cZF; rw [mul_pow]; field_simp
  have : 27 / (256 * (5488 * Real.exp 1 ^ 4 * (14 * l) ^ 9))
      ≤ 27 / (256 * (5488 * Real.exp 1 ^ 4 * (Real.log (|g| + 3) + 12) ^ 9)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by gcongr)
  rw [hc]; linarith

/-- **A zero-free region `σ > 1 − c/log⁹|t|`, `|t| ≥ 3`**, existential form. -/
theorem zeta_zero_free_region : ∃ c : ℝ, 0 < c ∧ ∀ beta g : ℝ, 3 ≤ |g| → 0 < beta →
    TDLean.Zeta.zetaCont ⟨beta, g⟩ = 0 → beta ≤ 1 - c / Real.log |g| ^ 9 :=
  ⟨cZF, cZF_pos, zeta_zero_free_log9'⟩

/-- The zeros of `ξ` with `|Im z| ≥ 2` lie in `27/(256 Kg) ≤ Re z ≤ 1 − 27/(256 Kg)`
(`Kg = Kg (Im z)`), by `ξ(z) = ξ(1 − z)`. -/
theorem XiC_zero_free_two_sided (z : ℂ) (HXi : XiC z = 0) (Hg : 2 ≤ |z.im|) :
    27 / (256 * Kg z.im) ≤ z.re ∧ z.re ≤ 1 - 27 / (256 * Kg z.im) := by
  refine ⟨?_, XiC_zero_free z HXi Hg⟩
  have H1 : XiC (1 - z) = 0 := by rw [← RiemannXiEntire.XiC_symmetric]; exact HXi
  have Hg' : 2 ≤ |(1 - z).im| := by simpa using Hg
  have H := XiC_zero_free (1 - z) H1 Hg'
  have hK : Kg (1 - z).im = Kg z.im := by simp [Kg, Mg, dg]
  rw [hK] at H
  simp at H
  linarith

end TDLean.Spectral.ZetaZeroFree

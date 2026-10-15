/-
  TDLean.Spectral.ZeroFreeOpt

  ORACLE: spectral-theory/ZeroFreeOpt.v

  WHAT IS PROVED. All 4 Rocq results. Two pieces of real-variable arithmetic, no ζ:
  * `quartic_opt`: for `K > 0`, `u ≥ 0`, `δ = 81/(256K)`, `δ³ ≤ K (u + δ)⁴ → 27/(256K) ≤ u`.
    The inequality is exact at the endpoint: `K (108/(256K))⁴ = (81/(256K))³`
    (`quartic_key`, from `108⁴ = 81³ · 256`), so the bound is sharp (`quartic_opt_sharp`).
  * `depth_of_region`: for `0 < w ≤ ½`, `0 < Re z ≤ 1 − w`, `depth z ≤ log (1/w)`
    (`depth` = `CriticalDepth.depth`, `log` of the logit of `Re z`); `depth_of_quartic` is the
    case `w = 27/(256K)`. `ln_le_loc` is monotonicity of `Real.log` (`Real.log_le_log`).

  NO ZERO-FREE REGION IS PROVED. The Rocq header describes how `quartic_opt` would feed a
  de la Vallée Poussin region (via `CHorizMVT.horiz_mvt` and the 3-4-1 inequality with
  `K = 16 A M⁴`), but the file neither imports `CHorizMVT` nor mentions ζ in any statement;
  `depth_of_region` has the region `Re z ≤ 1 − w` as a hypothesis. Its remark "K ~ ln⁹ T
  gives depth ≤ 9 ln ln T + O(1)" is commentary, not a theorem. What the repository has for
  ζ remains non-vanishing on `Re ≥ 1`; this module adds nothing about zeros of ζ or RH.

  BEYOND ROCQ.
  * `quartic_key`, `quartic_opt_sharp`: equality at `u = 27/(256K)` (the constant is optimal
    for this choice of `δ`).
  * `quartic_opt_iff`: for `K > 0`, `u ≥ 0`, `δ³ ≤ K (u + δ)⁴ ↔ 27/(256K) ≤ u`.
  * `consecutive_exact`: the header's general identity, for every `p ≥ 1` and `K > 0`:
    `D = (p/(p+1))^(p+1)/K`, `U = D/p` satisfy `K (D + U)^(p+1) = D^p` (q = p + 1).

  FINDINGS. All true as stated, none vacuous; the name `ZeroFreeOpt` and the header overstate:
  only the arithmetic of the optimisation and a coordinate change are proved.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CriticalDepth

namespace TDLean.Spectral.ZeroFreeOpt

open TDLean.Spectral.CriticalDepth (logit depth logit_le_iff)

/-! ## A. the optimisation -/

/-- The exact meeting point: `K (108/(256K))⁴ = (81/(256K))³` (`108⁴ = 81³ · 256`). -/
theorem quartic_key (K : ℝ) (HK : 0 < K) :
    K * (108 / (256 * K)) ^ 4 = (81 / (256 * K)) ^ 3 := by
  field_simp; norm_num

/-- ORACLE: spectral-theory/ZeroFreeOpt.v : quartic_opt.
For `K > 0`, `u ≥ 0`: `(81/(256K))³ ≤ K (u + 81/(256K))⁴ → 27/(256K) ≤ u`. -/
theorem quartic_opt (u K : ℝ) (HK : 0 < K) (Hu : 0 ≤ u)
    (H : (81 / (256 * K)) ^ 3 ≤ K * (u + 81 / (256 * K)) ^ 4) : 27 / (256 * K) ≤ u := by
  by_contra hlt
  push_neg at hlt
  have HD : 0 < 81 / (256 * K) := by positivity
  have Hsum : u + 81 / (256 * K) < 108 / (256 * K) := by
    have : 27 / (256 * K) + 81 / (256 * K) = 108 / (256 * K) := by field_simp; norm_num
    linarith
  have H4 : (u + 81 / (256 * K)) ^ 4 < (108 / (256 * K)) ^ 4 :=
    pow_lt_pow_left₀ Hsum (by linarith) (by norm_num)
  have := mul_lt_mul_of_pos_left H4 HK
  rw [quartic_key K HK] at this
  linarith

/-- **Sharpness**: at `u = 27/(256K)` the hypothesis of `quartic_opt` holds with equality. -/
theorem quartic_opt_sharp (K : ℝ) (HK : 0 < K) :
    K * (27 / (256 * K) + 81 / (256 * K)) ^ 4 = (81 / (256 * K)) ^ 3 := by
  rw [← quartic_key K HK]; congr 2; field_simp; norm_num

/-- **The optimisation as an equivalence**: for `K > 0`, `u ≥ 0`,
`(81/(256K))³ ≤ K (u + 81/(256K))⁴ ↔ 27/(256K) ≤ u`. -/
theorem quartic_opt_iff (u K : ℝ) (HK : 0 < K) (Hu : 0 ≤ u) :
    (81 / (256 * K)) ^ 3 ≤ K * (u + 81 / (256 * K)) ^ 4 ↔ 27 / (256 * K) ≤ u := by
  refine ⟨quartic_opt u K HK Hu, fun h => ?_⟩
  rw [← quartic_opt_sharp K HK]
  have h0 : 0 ≤ 27 / (256 * K) + 81 / (256 * K) := by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) 4) HK.le

/-- **The header's exactness for consecutive exponents** (`q = p + 1`): with
`D = (p/(p+1))^(p+1)/K` and `U = D/p`, `K (D + U)^(p+1) = D^p`, for every `p ≥ 1`, `K > 0`. -/
theorem consecutive_exact (p : ℕ) (hp : 1 ≤ p) (K : ℝ) (HK : 0 < K) :
    let D := ((p : ℝ) / (p + 1)) ^ (p + 1) / K
    K * (D + D / p) ^ (p + 1) = D ^ p := by
  intro D
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set r : ℝ := (p : ℝ) / (p + 1) with hr
  have hr1 : r * ((p + 1) / p) = 1 := by rw [hr]; field_simp
  have hsum : D + D / p = r ^ p / K := by
    have : D + D / p = r ^ p * (r * ((p + 1) / p)) / K := by
      simp only [D]; field_simp; ring
    rw [this, hr1, mul_one]
  have hD : D = r ^ (p + 1) / K := rfl
  rw [hsum, hD]
  clear_value r
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, pow_succ K p]
  field_simp
  ring

/-! ## B. a region is a depth bound -/

/-- ORACLE: spectral-theory/ZeroFreeOpt.v : ln_le_loc. (`Real.log_le_log`.) -/
theorem ln_le_loc (x y : ℝ) (Hx : 0 < x) (Hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log Hx Hxy

/-- ORACLE: spectral-theory/ZeroFreeOpt.v : depth_of_region.
For `0 < w ≤ ½` and `0 < Re z ≤ 1 − w`: `depth z ≤ log (1/w)`. The region is a hypothesis. -/
theorem depth_of_region (z : ℂ) (w : ℝ) (Hw0 : 0 < w) (Hw2 : w ≤ 2⁻¹) (Hz0 : 0 < z.re)
    (Hz1 : z.re ≤ 1 - w) : depth z ≤ Real.log w⁻¹ := by
  have Hstep : depth z ≤ logit (1 - w) :=
    (logit_le_iff z.re (1 - w) ⟨Hz0, by linarith⟩ ⟨by linarith, by linarith⟩).2 Hz1
  refine Hstep.trans ?_
  rw [logit, sub_sub_cancel]
  refine ln_le_loc _ _ (div_pos (by linarith) Hw0) ?_
  rw [div_eq_mul_inv]
  have := inv_pos.2 Hw0
  nlinarith

/-- ORACLE: spectral-theory/ZeroFreeOpt.v : depth_of_quartic.
For `K > 0`, `54 ≤ 256K`, `0 < Re z ≤ 1 − 27/(256K)`: `depth z ≤ log (256K/27)`. -/
theorem depth_of_quartic (z : ℂ) (K : ℝ) (HK : 0 < K) (H54 : 54 ≤ 256 * K) (Hz0 : 0 < z.re)
    (Hz1 : z.re ≤ 1 - 27 / (256 * K)) : depth z ≤ Real.log (256 * K / 27) := by
  have Hw0 : 0 < 27 / (256 * K) := by positivity
  have Hw2 : 27 / (256 * K) ≤ 2⁻¹ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have H := depth_of_region z _ Hw0 Hw2 Hz0 Hz1
  rwa [inv_div] at H

end TDLean.Spectral.ZeroFreeOpt

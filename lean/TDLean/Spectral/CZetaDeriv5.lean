/-
  TDLean.Spectral.CZetaDeriv5

  ORACLE: spectral-theory/CZetaDeriv5.v

  WHAT IS PROVED. All three Rocq results (and the definitions `d3k`, `d3sGC`, `d3gtermC`):
  the third `s`-derivative of the Euler–Maclaurin term. `∂ₛ d2k(−s) x = d3k s x =
  (log x)² · dsk s x = −(log x)³ x^{−s}` (`d2k_Copp_sderiv`); `∂ₛ d2sGC s x = d3sGC s x
  = −L³AB + 3L²AB² − 6LAB³ + 6AB⁴` with `L = log x`, `A = x^{1−s}`, `B = 1/(1−s)`
  (`d2sGC_sderiv`, `s ≠ 1`); and so `∂ₛ d2gtermC s n = d3gtermC s n` (`d2gtermC_sderiv`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. `is_Cderiv` is `HasDerivAt` (`Holomorphic`), the
  calculus is mathlib's (`HasDerivAt.mul`, `.const_mul`), from `CZetaDeriv2`'s kernel
  derivatives `gC_sderiv`, `A_sderiv`/`CBaseDeriv2.Cpw_one_sub_hasDerivAt_s`, `B_sderiv`.
  Beyond Rocq, the name is a theorem: `d3gtermC s n` is the third `s`-derivative of the
  repository's ζ term, `deriv (deriv (deriv (TDLean.Zeta.zetaDiff · n))) s = d3gtermC s n`
  for `s ≠ 1` (`deriv3_zetaDiff_eq_d3gtermC`, from `CZetaTerm2.d2gtermC_eq_deriv_deriv_zetaDiff`).

  FINDINGS. All true. The hypotheses `0 < x` of `d2k_Copp_sderiv` and `d2sGC_sderiv` are
  unnecessary (Rocq's `Cpw x w = exp (w · ln x)` is entire in `w` for every real `x`) and are
  dropped; only `s ≠ 1` is used. The file proves no bound or convergence for `∑ d3gtermC`.
  Axioms: the standard three.
-/
import TDLean.Spectral.CZetaDeriv2

namespace TDLean.Spectral.CZetaDeriv5

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CBaseDeriv TDLean.Spectral.CBaseDeriv2 TDLean.Spectral.CZetaTerm2
  TDLean.Spectral.CZetaDeriv2

/-- ORACLE (definition): spectral-theory/CZetaDeriv5.v : d3k. `(log x)² · dsk s x`. -/
noncomputable def d3k (s : ℂ) (x : ℝ) : ℂ := ((ln x * ln x : ℝ) : ℂ) * dsk s x

/-- ORACLE: spectral-theory/CZetaDeriv5.v : d2k_Copp_sderiv. (Every real `x`.) -/
theorem d2k_Copp_sderiv (s : ℂ) (x : ℝ) : HasDerivAt (fun w => d2k (-w) x) (d3k s x) s :=
  (gC_sderiv s x).const_mul ((ln x * ln x : ℝ) : ℂ)

/-- ORACLE (definition): spectral-theory/CZetaDeriv5.v : d3sGC.
`−L³AB + 3L²AB² − 6LAB³ + 6AB⁴`. -/
noncomputable def d3sGC (s : ℂ) (x : ℝ) : ℂ :=
  ((((-(ln x * ln x * ln x) : ℝ) : ℂ) * (Cpw x (1 - s) * (1 - s)⁻¹)
    + ((3 * (ln x * ln x) : ℝ) : ℂ) * (Cpw x (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹)))
    + ((-6 * ln x : ℝ) : ℂ) * (Cpw x (1 - s) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹))))
    + ((6 : ℝ) : ℂ) * (Cpw x (1 - s) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹))))

/-- ORACLE: spectral-theory/CZetaDeriv5.v : d2sGC_sderiv. (Every real `x`; `s ≠ 1`.) -/
theorem d2sGC_sderiv (s : ℂ) (x : ℝ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun w => d2sGC w x) (d3sGC s x) s := by
  have hA := Cpw_one_sub_hasDerivAt_s s x
  have hB := inv_one_sub_hasDerivAt_s s hs
  have h := (((hA.mul hB).const_mul ((ln x * ln x : ℝ) : ℂ)).add
    ((hA.mul (hB.mul hB)).const_mul ((-2 * ln x : ℝ) : ℂ))).add
    ((hA.mul (hB.mul (hB.mul hB))).const_mul ((2 : ℝ) : ℂ))
  unfold d2sGC
  convert h using 1
  simp only [d3sGC, Pi.mul_apply]; push_cast; ring

/-- ORACLE (definition): spectral-theory/CZetaDeriv5.v : d3gtermC. -/
noncomputable def d3gtermC (s : ℂ) (n : ℕ) : ℂ :=
  d3k s ((n : ℝ) + 1) - (d3sGC s ((n : ℝ) + 2) - d3sGC s ((n : ℝ) + 1))

/-- ORACLE: spectral-theory/CZetaDeriv5.v : d2gtermC_sderiv. -/
theorem d2gtermC_sderiv (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun w => d2gtermC w n) (d3gtermC s n) s :=
  (d2k_Copp_sderiv s _).sub ((d2sGC_sderiv s _ hs).sub (d2sGC_sderiv s _ hs))

/-- `d3gtermC s n` is the third `s`-derivative of the repository's ζ term `zetaDiff · n`
(`s ≠ 1`). -/
theorem deriv3_zetaDiff_eq_d3gtermC (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    deriv (deriv (deriv fun w => TDLean.Zeta.zetaDiff w n)) s = d3gtermC s n := by
  have he : deriv (deriv fun w => TDLean.Zeta.zetaDiff w n) =ᶠ[𝓝 s] fun w => d2gtermC w n :=
    (eventually_ne_one hs).mono fun w hw => d2gtermC_eq_deriv_deriv_zetaDiff w n hw
  rw [he.deriv_eq]; exact (d2gtermC_sderiv s n hs).deriv

end TDLean.Spectral.CZetaDeriv5

/-
  TDLean.Spectral.CZetaDeriv2

  ORACLE: spectral-theory/CZetaDeriv2.v

  WHAT THE ROCQ FILE PROVES. Explicit first and second `s`-derivatives of the Euler–Maclaurin
  term `gtermC s n = (n+1)^{−s} − (GC s (n+2) − GC s (n+1))`, `GC s x = x^{1−s}/(1−s)`
  (`CZetaTerm`). For the power kernel: `∂ₛ x^{−s} = dsk s x = −log x · x^{−s}`
  (`gC_sderiv`) and `∂ₛ dsk s x = d2k(−s) x = (log x)² x^{−s}` (`dsk_sderiv`). For the
  antiderivative kernel `A·B`, `A = x^{1−s}`, `B = 1/(1−s)`: `∂ₛ A = −log x · A`
  (`A_sderiv`), `∂ₛ B = B²` (`B_sderiv`, `s ≠ 1`), `∂ₛ GC = dsGC = −log x·A·B + A·B²`
  (`GC_sderiv`) and `∂ₛ dsGC = d2sGC` (`dsGC_sderiv`, `CBaseDeriv2`). Assembled:
  `∂ₛ gtermC = dgtermC` (`gtermC_sderiv`) and `∂ₛ dgtermC = d2gtermC` (`dgtermC_sderiv`),
  the structural term of `CZetaTerm2`. Helper: `is_Cderiv_eq` (rewrite the derivative value).

  MATHLIB / REPOSITORY IDENTIFICATIONS. `is_Cderiv = HasDerivAt` (`Holomorphic`); Rocq's
  `Cpw x w = (x : ℂ)^w` for `x > 0` (`CexpFull.Cpw_eq_cpow`). Rocq's `dsGC` and `dgtermC` are
  `CZetaTerm2`'s `CBaseDeriv2.d1sGC` and `CZetaTerm2.d1gtermC` (`dsGC_eq_d1sGC`,
  `dgtermC_eq_d1gtermC`). Through `CZetaTerm.gtermC_eq_zetaDiff`, they are the derivatives of
  the repository's ζ term: `deriv (TDLean.Zeta.zetaDiff · n) s = dgtermC s n` and
  `deriv (deriv (zetaDiff · n)) s = d2gtermC s n` for `s ≠ 1` (`deriv_zetaDiff_eq_dgtermC`,
  `deriv_deriv_zetaDiff_eq_d2gtermC`; the latter is `CZetaTerm2`'s).

  FINDINGS. All true as stated. The hypotheses `0 < x` in `gC_sderiv`, `dsk_sderiv`,
  `A_sderiv`, `GC_sderiv`, `dsGC_sderiv` are unnecessary: with Rocq's convention
  `Cpw x w = exp (w · ln x)` (`ln x = 0` for `x ≤ 0`) every kernel is entire in `s` for every
  real `x`; the Lean statements drop them (strictly stronger). Only `s ≠ 1` (for `1/(1−s)`)
  is used. `gtermC_sderiv` and `dgtermC_sderiv` were already proved inside `CZetaTerm2`
  (`gtermC_hasDerivAt_s`, `d1gtermC_hasDerivAt_s`); they are reused here.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaTerm2
import TDLean.Spectral.CDeriv

namespace TDLean.Spectral.CZetaDeriv2

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CBaseDeriv TDLean.Spectral.CBaseDeriv2 TDLean.Spectral.CZetaTerm
  TDLean.Spectral.CZetaTerm2

/-! ## The power kernel `x^{−s}` -/

/-- ORACLE (definition): spectral-theory/CZetaDeriv2.v : dsk. `−log x · x^{−s}`. -/
noncomputable def dsk (s : ℂ) (x : ℝ) : ℂ := -1 * ((ln x : ℂ) * Cpw x (-s))

/-- ORACLE: spectral-theory/CZetaDeriv2.v : gC_sderiv. (Every real `x`.) -/
theorem gC_sderiv (s : ℂ) (x : ℝ) : HasDerivAt (fun w => Cpw x (-w)) (dsk s x) s := by
  simpa [dsk] using Cpw_neg_hasDerivAt_s x s

/-- ORACLE: spectral-theory/CZetaDeriv2.v : dsk_sderiv. (Every real `x`.) -/
theorem dsk_sderiv (s : ℂ) (x : ℝ) : HasDerivAt (fun w => dsk w x) (d2k (-s) x) s := by
  have := ((gC_sderiv s x).const_mul (ln x : ℂ)).const_mul (-1 : ℂ)
  convert this using 1
  simp only [d2k, dsk]; push_cast; ring

/-! ## The antiderivative kernel `x^{1−s}/(1−s)` -/

/-- ORACLE: spectral-theory/CZetaDeriv2.v : is_Cderiv_eq. -/
theorem is_Cderiv_eq (F : ℂ → ℂ) (z d d' : ℂ) (h : HasDerivAt F d z) (he : d = d') :
    HasDerivAt F d' z := he ▸ h

/-- ORACLE: spectral-theory/CZetaDeriv2.v : A_sderiv. (Every real `x`.) -/
theorem A_sderiv (s : ℂ) (x : ℝ) :
    HasDerivAt (fun w => Cpw x (1 - w)) (((-ln x : ℝ) : ℂ) * Cpw x (1 - s)) s := by
  convert Cpw_one_sub_hasDerivAt_s s x using 1; push_cast; ring

/-- ORACLE: spectral-theory/CZetaDeriv2.v : B_sderiv. -/
theorem B_sderiv (s : ℂ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun w => (1 - w)⁻¹) ((1 - s)⁻¹ * (1 - s)⁻¹) s :=
  inv_one_sub_hasDerivAt_s s hs

/-- ORACLE (definition): spectral-theory/CZetaDeriv2.v : dsGC. -/
noncomputable def dsGC (s : ℂ) (x : ℝ) : ℂ :=
  ((-ln x : ℝ) : ℂ) * (Cpw x (1 - s) * (1 - s)⁻¹) + Cpw x (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹)

/-- Rocq's `dsGC` is `CBaseDeriv2.d1sGC`. -/
theorem dsGC_eq_d1sGC (s : ℂ) (x : ℝ) : dsGC s x = d1sGC s x := by
  simp only [dsGC, d1sGC]; push_cast; ring

/-- ORACLE: spectral-theory/CZetaDeriv2.v : GC_sderiv. (Every real `x`.) -/
theorem GC_sderiv (s : ℂ) (x : ℝ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun w => GC w x) (dsGC s x) s := by
  rw [dsGC_eq_d1sGC]; exact GC_hasDerivAt_s s x hs

/-- ORACLE: spectral-theory/CZetaDeriv2.v : dsGC_sderiv. (Every real `x`.) -/
theorem dsGC_sderiv (s : ℂ) (x : ℝ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun w => dsGC w x) (d2sGC s x) s := by
  have he : (fun w => dsGC w x) = fun w => d1sGC w x := funext fun w => dsGC_eq_d1sGC w x
  rw [he]; exact d1sGC_hasDerivAt_s s x hs

/-! ## Assembly -/

/-- ORACLE (definition): spectral-theory/CZetaDeriv2.v : dgtermC. -/
noncomputable def dgtermC (s : ℂ) (n : ℕ) : ℂ :=
  dsk s ((n : ℝ) + 1) - (dsGC s ((n : ℝ) + 2) - dsGC s ((n : ℝ) + 1))

/-- Rocq's `dgtermC` is `CZetaTerm2.d1gtermC`. -/
theorem dgtermC_eq_d1gtermC (s : ℂ) (n : ℕ) : dgtermC s n = d1gtermC s n := by
  simp only [dgtermC, d1gtermC, dsGC_eq_d1sGC, dsk]; ring

/-- ORACLE: spectral-theory/CZetaDeriv2.v : gtermC_sderiv. -/
theorem gtermC_sderiv (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun w => gtermC w n) (dgtermC s n) s := by
  rw [dgtermC_eq_d1gtermC]; exact gtermC_hasDerivAt_s s n hs

/-- ORACLE: spectral-theory/CZetaDeriv2.v : dgtermC_sderiv. The second `s`-derivative of
    `gtermC` is the structural `d2gtermC`. -/
theorem dgtermC_sderiv (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun w => dgtermC w n) (d2gtermC s n) s := by
  have he : (fun w => dgtermC w n) = fun w => d1gtermC w n :=
    funext fun w => dgtermC_eq_d1gtermC w n
  rw [he]; exact d1gtermC_hasDerivAt_s s n hs

/-! ## The repository's ζ term -/

/-- `dgtermC s n` is the `s`-derivative of the repository's `TDLean.Zeta.zetaDiff · n`
    (`s ≠ 1`). -/
theorem deriv_zetaDiff_eq_dgtermC (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    deriv (fun w => TDLean.Zeta.zetaDiff w n) s = dgtermC s n := by
  have he : (fun s => TDLean.Zeta.zetaDiff s n) =ᶠ[𝓝 s] fun s => gtermC s n :=
    (eventually_ne_one hs).mono fun w hw =>
      (gtermC_eq_zetaDiff w (fun h => hw (by rw [h]; ring)) n).symm
  rw [he.deriv_eq]; exact (gtermC_sderiv s n hs).deriv

/-- And `d2gtermC s n` is its second derivative (`CZetaTerm2`). -/
theorem deriv_deriv_zetaDiff_eq_d2gtermC (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    deriv (deriv fun w => TDLean.Zeta.zetaDiff w n) s = d2gtermC s n :=
  d2gtermC_eq_deriv_deriv_zetaDiff s n hs

end TDLean.Spectral.CZetaDeriv2

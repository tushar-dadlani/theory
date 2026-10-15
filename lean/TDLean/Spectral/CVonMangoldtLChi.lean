/-
  TDLean.Spectral.CVonMangoldtLChi

  ORACLE: spectral-theory/CVonMangoldtLChi.v

  WHAT IS PROVED. All six Rocq results and the definition `bchi`. With `χ = dchar p g A`
  (`p` prime, `g` a primitive root) and `Re s > 1`: the partial sums over `seq 1 N` of
  `Λ(n) χ(n) n^{−s}` and `χ(n) n^{−s}` converge to `Phi(s, χ)` and to any limit `L` of the
  `L`-series (`achi_cv`, `bchi_cv`), the second absolutely (`bchi_abs_cv`, via
  `‖χ(n) n^{−s}‖ ≤ n^{−σ}`), the convolution coefficient collapses to `log n · χ(n) n^{−s}`
  (`conv_term_chi`: `Σ_{d∣n} Λ(d) = log n` and complete multiplicativity of `χ(n) n^{−s}`), and
  so `Σ_{n ≤ N} log n · χ(n) n^{−s} → Phi(s, χ) · L` (`phi_L_eq`, by
  `CDirichletProduct.cdirichlet_product`).

  TRANSCRIPTION. `Phichi`, `achi`, `pchi`, `achi_abs_cv` are `CVonMangoldtChi`'s (Rocq's
  `Phichi` carries the proofs `Hg Hord Hs`; Lean's is `Σ' pchi`, with no proof argument);
  `Gchi`, `Lterm` are from `CTwistedCoeff`, `CLSeries`; `Cls`, `Rls` are the list sums;
  `seq 1 N` is `List.range' 1 N`; `CUn_cv`/`Un_cv` are `Tendsto`; Rocq's `{T | …}` is `∃ T`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `phi_L_eq_LC`: the unconditional form with `L = CLSeries.LC p g A s`.
  * `hasSum_deriv_LC`: `L'(s, χ) = −Σ log(n+1) χ(n+1)(n+1)^{−s}` (termwise differentiation,
    mathlib's `hasSum_deriv_of_summable_norm`), hence **`Phi(s, χ) · L(s, χ) = −L'(s, χ)`**
    (`Phichi_mul_LC_eq_neg_deriv`), the identification `CVonMangoldtChi` left open, and
    **`Phi(s, χ) = −L'(s, χ)/L(s, χ)`** (`Phichi_eq_neg_logDeriv`, using
    `CTwistedEuler.LC_ne_zero`).
  * `vonMangoldt_dcharMC_eq_neg_logDeriv`: the same with the mathlib Dirichlet character,
    `Σ' Λ(n) χ(n)/n^s = −(d/ds Σ' χ(n)/n^s) / Σ' χ(n)/n^s` (mathlib's `LSeries` is banned).

  FINDINGS. All true as stated, none vacuous. `phi_L_eq`'s hypothesis `Cseries_cv Lterm L`
  is always satisfiable (`L = LC`). `bchi_cv`, `bchi_abs_cv`, `achi_cv` hold for every
  `p, g, A`; `p` prime and `g` a primitive root are used only by `conv_term_chi` (complete
  multiplicativity). The header's "Phi · L = Σ χ(n) ln n n^{−s}" is exactly what is proved;
  the identification with `−L'` is not in the Rocq file (it is `Phichi_mul_LC_eq_neg_deriv`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CVonMangoldtChi
import TDLean.Spectral.CTwistedEuler
import TDLean.Zeta.Holo
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace TDLean.Spectral.CVonMangoldtLChi

open Complex Finset Filter Topology Metric ArithmeticFunction
open TDLean.Spectral.CSeries (Cseries_cv)
open TDLean.Spectral.CListSum (Cls Cls_ext)
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.VonMangoldtGlobal (divisors)
open TDLean.Spectral.CTwistedCoeff (Gchi)
open TDLean.Spectral.CLSeries (Lterm LC)
open TDLean.Spectral.CVonMangoldtChi (achi pchi Phichi)

section LChi

variable (p g A : ℕ) (s : ℂ)

/-- ORACLE: spectral-theory/CVonMangoldtLChi.v : bchi. `χ(n) n^{−s}`. -/
noncomputable def bchi (n : ℕ) : ℂ := Gchi p g A s n

/-- ORACLE: spectral-theory/CVonMangoldtLChi.v : bchi_S. -/
theorem bchi_S (k : ℕ) : bchi p g A s (k + 1) = Lterm p g A s k := rfl

/-- ORACLE: spectral-theory/CVonMangoldtLChi.v : achi_cv.
`Σ_{n ∈ seq 1 N} Λ(n) χ(n) n^{−s} → Phi(s, χ)`. -/
theorem achi_cv (hs : 1 < s.re) :
    Tendsto (fun N => Cls (List.range' 1 N) (achi p g A s)) atTop (𝓝 (Phichi p g A s)) :=
  CVonMangoldtZeta.Cls_tendsto_of_Cseries _ _ (CVonMangoldtChi.Phichi_spec p g A s hs)

/-- ORACLE: spectral-theory/CVonMangoldtLChi.v : bchi_cv. -/
theorem bchi_cv (L : ℂ) (HL : Cseries_cv (Lterm p g A s) L) :
    Tendsto (fun N => Cls (List.range' 1 N) (bchi p g A s)) atTop (𝓝 L) :=
  CVonMangoldtZeta.Cls_tendsto_of_Cseries _ _ HL

/-- ORACLE: spectral-theory/CVonMangoldtLChi.v : bchi_abs_cv.
Absolute convergence of the `L`-side (an inequality `‖χ(n) n^{−s}‖ ≤ n^{−σ}`). -/
theorem bchi_abs_cv (hs : 1 < s.re) :
    ∃ T, Tendsto (fun N => Rls (List.range' 1 N) (fun m => ‖bchi p g A s m‖)) atTop (𝓝 T) :=
  CVonMangoldtZeta.Rls_abs_cv _ (CLSeries.summable_norm_Lterm p g A s hs)

variable {p g}

/-- ORACLE: spectral-theory/CVonMangoldtLChi.v : conv_term_chi.
`Σ_{d ∣ n} Λ(d) χ(d) d^{−s} · χ(n/d) (n/d)^{−s} = log n · χ(n) n^{−s}` for `n ≥ 1`. -/
theorem conv_term_chi (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (n : ℕ) (hn : 1 ≤ n) :
    Cls (divisors n) (fun d => achi p g A s d * bchi p g A s (n / d))
      = (Real.log n : ℂ) * Gchi p g A s n :=
  CVonMangoldtChi.conv_term_chi p g A s hp hg hord n hn

/-- ORACLE: spectral-theory/CVonMangoldtLChi.v : phi_L_eq.
**`Σ_{n ≤ N} log n · χ(n) n^{−s} → Phi(s, χ) · L`** for any limit `L` of the `L`-series. -/
theorem phi_L_eq (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (hs : 1 < s.re) (L : ℂ)
    (HL : Cseries_cv (Lterm p g A s) L) :
    Tendsto (fun N => Cls (List.range' 1 N) (fun n => (Real.log n : ℂ) * Gchi p g A s n))
      atTop (𝓝 (Phichi p g A s * L)) := by
  obtain ⟨TA, HTA⟩ := CVonMangoldtChi.achi_abs_cv p g A s hs
  obtain ⟨TB, HTB⟩ := bchi_abs_cv p g A s hs
  have Hcp := CDirichletProduct.cdirichlet_product (achi p g A s) (bchi p g A s) _ L TA TB
    (achi_cv p g A s hs) (bchi_cv p g A s L HL) HTA HTB
  refine Hcp.congr fun N => Cls_ext _ _ _ fun n hn => ?_
  exact conv_term_chi A s hp hg hord n (by rw [List.mem_range'_1] at hn; omega)

/-! ## Beyond Rocq -/

/-- `phi_L_eq` unconditionally, with `L = L(s, χ) = CLSeries.LC`. -/
theorem phi_L_eq_LC (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (hs : 1 < s.re) :
    Tendsto (fun N => Cls (List.range' 1 N) (fun n => (Real.log n : ℂ) * Gchi p g A s n))
      atTop (𝓝 (Phichi p g A s * LC p g A s)) :=
  phi_L_eq A s hp hg hord hs _ (CLSeries.L_is_series_coq p g A s hs)

variable (p g) in
/-- Termwise derivative of `w ↦ χ(n+1) (n+1)^{−w}`. -/
theorem hasDerivAt_Lterm (n : ℕ) :
    HasDerivAt (fun w => Lterm p g A w n)
      (-(Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * Lterm p g A s n) s := by
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := (TDLean.Zeta.hasDerivAt_cpow_neg_exponent hx s).const_mul
    (DirichletModP.dchar p g A (n + 1))
  have e : ((((n + 1 : ℕ) : ℝ)) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  simp only [e] at h
  convert h using 1
  simp only [Lterm, Gchi]; ring

variable (p g) in
/-- **`L'(s, χ) = −Σ_n log(n+1) χ(n+1) (n+1)^{−s}`** for `Re s > 1` (termwise). -/
theorem hasSum_deriv_LC (hs : 1 < s.re) :
    HasSum (fun n => -(Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * Lterm p g A s n)
      (deriv (fun w => LC p g A w) s) := by
  set σ₀ : ℝ := (1 + s.re) / 2 with hσ₀
  have hσ₀1 : 1 < σ₀ := by simp only [hσ₀]; linarith
  set ρ : ℝ := (s.re - 1) / 2 with hρdef
  have hρ : 0 < ρ := by simp only [hρdef]; linarith
  have hball_re : ∀ w ∈ ball s ρ, σ₀ ≤ w.re := by
    intro w hw
    have hd : ‖w - s‖ < ρ := by rw [← dist_eq_norm]; exact mem_ball.mp hw
    have habs : |w.re - s.re| < ρ :=
      calc |w.re - s.re| = |(w - s).re| := by simp
        _ ≤ ‖w - s‖ := Complex.abs_re_le_norm _
        _ < ρ := hd
    have := (abs_lt.mp habs).1
    simp only [hσ₀, hρdef] at this ⊢
    linarith
  have hbd : ∀ (n : ℕ) (w : ℂ), w ∈ ball s ρ →
      ‖Lterm p g A w n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ₀) := fun n w hw =>
    (CLSeries.Lterm_bound p g A w n).trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_pos n) (by linarith [hball_re w hw]))
  have hres := hasSum_deriv_of_summable_norm (CLSeries.summable_majorant hσ₀1)
    (fun n => fun w _ => (hasDerivAt_Lterm p g A w n).differentiableAt.differentiableWithinAt)
    isOpen_ball hbd (mem_ball_self hρ)
  simpa only [(hasDerivAt_Lterm p g A s _).deriv] using hres

/-- **`Phi(s, χ) · L(s, χ) = −L'(s, χ)`** for `Re s > 1`. -/
theorem Phichi_mul_LC_eq_neg_deriv (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (hs : 1 < s.re) :
    Phichi p g A s * LC p g A s = -deriv (fun w => LC p g A w) s := by
  rw [CVonMangoldtChi.Phichi_mul_LC p g A s hp hg hord hs,
    ← (hasSum_deriv_LC p g A s hs).tsum_eq, ← tsum_neg]
  simp only [neg_mul, neg_neg]

/-- **`Phi(s, χ) = −L'(s, χ)/L(s, χ)`** for `Re s > 1`. -/
theorem Phichi_eq_neg_logDeriv (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (hs : 1 < s.re) :
    Phichi p g A s = -deriv (fun w => LC p g A w) s / LC p g A s := by
  rw [eq_div_iff (CTwistedEuler.LC_ne_zero A hp hg hord hs),
    Phichi_mul_LC_eq_neg_deriv A s hp hg hord hs]

/-- **`Σ' Λ(n) χ(n)/n^s = −L'(s, χ)/L(s, χ)`** with `L(w, χ) = Σ' χ(n)/n^w` and `χ = dcharMC`
(a mathlib Dirichlet character mod the prime `p`), `Re s > 1`. -/
theorem vonMangoldt_dcharMC_eq_neg_logDeriv (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (hs : 1 < s.re) :
    ∑' n : ℕ, (Λ n : ℂ) * DirichletModP.dcharMC p g hp hg hord A n / (n : ℂ) ^ s
      = -deriv (fun w => ∑' n : ℕ, DirichletModP.dcharMC p g hp hg hord A n / (n : ℂ) ^ w) s
        / ∑' n : ℕ, DirichletModP.dcharMC p g hp hg hord A n / (n : ℂ) ^ s := by
  have hev : (fun w => LC p g A w) =ᶠ[𝓝 s]
      fun w => ∑' n : ℕ, DirichletModP.dcharMC p g hp hg hord A n / (n : ℂ) ^ w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    exact CLSeries.LC_eq_tsum_dcharMC p g A w hp hg hord hw
  rw [← CVonMangoldtChi.Phichi_eq_tsum_dcharMC p g A s hp hg hord hs, ← hev.deriv_eq,
    ← CLSeries.LC_eq_tsum_dcharMC p g A s hp hg hord hs]
  exact Phichi_eq_neg_logDeriv A s hp hg hord hs

end LChi

end TDLean.Spectral.CVonMangoldtLChi

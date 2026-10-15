/-
  TDLean.Spectral.CLSeries

  ORACLE: spectral-theory/CLSeries.v

  WHAT IS PROVED. All Rocq results (`Lterm_bound`, `L_is_series`, `L_unique`) and the
  definitions `Lterm`, `LC_ex`, `LC`. With `χ = dchar p g a` and `Re s > 1`, the Dirichlet
  series `L(s, χ) = Σ_{n ≥ 1} χ(n) n^{−s}` converges: its terms are bounded by `n^{−Re s}`
  (`Lterm_bound`, from `CTwistedCoeff.Gchi_mod_le`), the partial sums converge (`LC_ex`), to
  `LC` (`L_is_series`), and the limit is unique (`L_unique`).

  TRANSCRIPTION. Rocq's `Cseries_cv a S` is `Tendsto (fun N ↦ Σ_{i < N} a i) atTop (𝓝 S)`
  (`CSeries.Cseries_cv_iff`; `L_is_series_coq` is the literal form). Rocq's `LC` is
  `proj1_sig` of a sigma built from the proof of `1 < Re s`, so it depends on that proof term.
  Here `LC := Σ' n, Lterm n` is defined for every `s` with no proof argument (mathlib's `tsum`;
  it is `0` when the series is not summable) and `L_is_series`, `L_unique` hold for
  `Re s > 1`. This is the honest version of Rocq's design note: there is nothing to reconcile.

  MATHLIB IDENTIFICATIONS (beyond Rocq). `LC_hasSum`: `HasSum Lterm LC` (absolute,
  `summable_norm_Lterm`). `LC_eq_tsum_dcharMC`: for `p` prime and `g` a primitive root,
  `LC = Σ'_{n} χ(n) / n^s` with `χ = dcharMC … : DirichletCharacter ℂ p` (mathlib's
  `LSeries` is banned, so this is the strongest identification available).

  FINDINGS. All true as stated, none vacuous. None of the section hypotheses on `p`, `g`
  (`p` prime, `1 ≤ g ≤ p − 1`, `ord p g = p − 1`) is needed for convergence: `‖χ(n)‖ ≤ 1`
  holds for every `p, g, a` (`CharModulus.Cmod_dchar_le`); they are used only for
  `LC_eq_tsum_dcharMC`. `Lterm_bound` needs no hypothesis at all.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CPowBase
import TDLean.Spectral.CSeries
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.DirichletModP
import TDLean.Spectral.CharModulus
import TDLean.Spectral.CTwistedCoeff

namespace TDLean.Spectral.CLSeries

open Filter Topology Finset
open TDLean.Spectral.CTwistedCoeff (Gchi Gchi_mod_le Gchi_eq_dcharMC summable_Gchi)
open TDLean.Spectral.DirichletModP (dchar dcharMC dchar_zero)

variable (p g a : ℕ) (s : ℂ)

/-- ORACLE: spectral-theory/CLSeries.v : Lterm. `χ(n+1) (n+1)^{−s}`. -/
noncomputable def Lterm (n : ℕ) : ℂ := Gchi p g a s (n + 1)

/-- ORACLE: spectral-theory/CLSeries.v : Lterm_bound.
`‖χ(n+1) (n+1)^{−s}‖ ≤ (n+1)^{−Re s}`; no hypothesis is needed. -/
theorem Lterm_bound (n : ℕ) : ‖Lterm p g a s n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
  have h := Gchi_mod_le (p := p) (g := g) a s (n + 1)
  rwa [Ell2Zeta.z, if_neg (Nat.succ_ne_zero n)] at h

/-- The majorant `Σ (n+1)^{−σ}` converges for `σ > 1`. -/
theorem summable_majorant {sig : ℝ} (hs : 1 < sig) :
    Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-sig) := by
  have := CZetaTerm.summable_pseries sig hs
  simpa only [Nat.cast_succ] using this

/-- For `Re s > 1` the `L`-series converges absolutely. -/
theorem summable_norm_Lterm (hs : 1 < s.re) : Summable fun n => ‖Lterm p g a s n‖ :=
  (summable_majorant hs).of_nonneg_of_le (fun _ => norm_nonneg _) (Lterm_bound p g a s)

/-- ORACLE: spectral-theory/CLSeries.v : LC_ex.
For `Re s > 1` the partial sums of `Σ χ(n) n^{−s}` converge (`CSeries.Cseries_abs_cv`). -/
theorem LC_ex (hs : 1 < s.re) :
    ∃ L, Tendsto (fun N => ∑ i ∈ range N, Lterm p g a s i) atTop (𝓝 L) :=
  CSeries.Cseries_abs_cv (Lterm_bound p g a s)
    ⟨_, (summable_majorant hs).hasSum.tendsto_sum_nat⟩

/-- ORACLE: spectral-theory/CLSeries.v : LC.
`L(s, χ) = Σ' n, χ(n+1) (n+1)^{−s}` (no dependence on a proof of `Re s > 1`). -/
noncomputable def LC : ℂ := ∑' n, Lterm p g a s n

/-- `HasSum Lterm LC` for `Re s > 1`. -/
theorem LC_hasSum (hs : 1 < s.re) : HasSum (Lterm p g a s) (LC p g a s) :=
  (summable_norm_Lterm p g a s hs).of_norm.hasSum

/-- ORACLE: spectral-theory/CLSeries.v : L_is_series. The partial sums converge to `LC`. -/
theorem L_is_series (hs : 1 < s.re) :
    Tendsto (fun N => ∑ i ∈ range N, Lterm p g a s i) atTop (𝓝 (LC p g a s)) :=
  (LC_hasSum p g a s hs).tendsto_sum_nat

/-- `L_is_series` with Rocq's `Cseries_cv`. -/
theorem L_is_series_coq (hs : 1 < s.re) : CSeries.Cseries_cv (Lterm p g a s) (LC p g a s) :=
  (CSeries.Cseries_cv_iff _ _).2 (L_is_series p g a s hs)

/-- ORACLE: spectral-theory/CLSeries.v : L_unique. -/
theorem L_unique (hs : 1 < s.re) (L : ℂ)
    (hL : Tendsto (fun N => ∑ i ∈ range N, Lterm p g a s i) atTop (𝓝 L)) : L = LC p g a s :=
  tendsto_nhds_unique hL (L_is_series p g a s hs)

/-- **`LC` is the Dirichlet series of the mathlib Dirichlet character** `dcharMC`:
`L(s, χ) = Σ'_{n ∈ ℕ} χ(n) / n^s` (the `n = 0` term is `0`). -/
theorem LC_eq_tsum_dcharMC (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (hs : 1 < s.re) :
    LC p g a s = ∑' n : ℕ, dcharMC p g hp hg hord a n / (n : ℂ) ^ s := by
  have hsum : Summable (Gchi p g a s) := (summable_Gchi a s hs).of_norm
  have h0 : Gchi p g a s 0 = 0 := by simp [Gchi, dchar_zero p g a 0 (dvd_zero p)]
  rw [← tsum_congr (Gchi_eq_dcharMC a s hp hg hord), hsum.tsum_eq_zero_add, h0, zero_add]
  rfl

end TDLean.Spectral.CLSeries

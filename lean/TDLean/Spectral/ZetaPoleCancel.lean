/-
  TDLean.Spectral.ZetaPoleCancel

  ORACLE: spectral-theory/ZetaPoleCancel.v

  WHAT IS PROVED. With the total `ζ = ZetaFn.zF`, `ζ' = ZetaDeriv.zDF`: `B(s) = (s−1)ζ(s)`
  (`Bfn`) has derivative `B' = ζ + (s−1)ζ'` (`Bderiv`) on `inDom = {Re s > 0, s ≠ 1}`
  (`B_deriv`), and `B'` has derivative `2ζ' + (s−1)ζ''` (`Bderiv2`, `Bderiv_deriv`);
  `PhiMinus = −B'/B` is complex-differentiable at every point of the domain where `ζ ≠ 0`
  (`phi_minus_holo`), in particular at every `1 + it`, `t ≠ 0` (`phi_minus_line_holo`); for
  `Re s > 1`, `zDF s = Σ dcterm s n` (`zDF_eq_dcterm`) and `PhiMinus s = Phi s − 1/(s−1)`
  (`phi_minus_eq`). All 5 Rocq results and the 4 definitions are ported.

  TRANSCRIPTION. `Phi s H` is `CVonMangoldtSeries.Phi s`; `proj1_sig (dcterm_cv s H)` is
  `∑' n, dcterm s n`; `is_Cderiv` is `Holomorphic.is_Cderiv` (`↔ HasDerivAt`, exact).

  MATHLIB / REPOSITORY IDENTIFICATIONS (ζ = `TDLean.Zeta.zetaCont`, `γ` Euler–Mascheroni).
  * `Bfn = TDLean.Zeta.zetaPoleFactor = 1 + (s−1)·zetaDiffSum` on the domain
    (`Bfn_eq_poleFactor`), and `Bderiv = poleFactorDeriv` (`Bderiv_eq`), the derivative of
    `zetaPoleFactor` on all of `Re s > 0` (`hasDerivAt_poleFactor`).
  * `PhiMinus = −ζ'/ζ − 1/(s−1)` on the domain where `ζ ≠ 0` (`PhiMinus_eq_logDeriv_sub`);
    `DifferentiableOn ℂ PhiMinus ZetaInvHolo.zeroFreeSet` (`differentiableOn_PhiMinus`), an
    open set containing `{Re s ≥ 1} \ {1}` — the "open neighbourhood" of the header.
  * The cancellation at the pole itself, which Rocq does not state: `PhiMinus s → −γ` as
    `s → 1` (`tendsto_PhiMinus_one`), and `poleCancel = −B'/B` built from `zetaPoleFactor` is
    complex-differentiable at `1` (`differentiableAt_poleCancel_one`) with value `−γ`.

  FINDINGS. All true as stated, none vacuous. The Rocq `PhiMinus` is **not** the holomorphic
  continuation through `s = 1`: since `zF 1 = 0`, `PhiMinus 1 = 0` (`PhiMinus_one`), while its
  limit is `−γ ≠ 0`, so `PhiMinus` is discontinuous at `1` (`PhiMinus_not_continuousAt_one`);
  the header's "exactly cancelled" is honest only off `s = 1` or for `poleCancel`. The
  hypotheses `0 < Re s`, `1 − s ≠ 0` of `zDF_eq_dcterm`/`phi_minus_eq` follow from `1 < Re s`.
  Nothing about zeros of ζ beyond `Re s ≥ 1`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaInvHolo
import TDLean.Spectral.ZetaDeriv
import TDLean.Spectral.CVonMangoldtZeta
import TDLean.Zeta.NonVanishing
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace TDLean.Spectral.ZetaPoleCancel

open Complex Filter Topology Set TDLean.Spectral.Holomorphic TDLean.Spectral.ZetaFn
  TDLean.Spectral.ZetaDeriv
open TDLean.Spectral.CVonMangoldtSeries (Phi)
open TDLean.Spectral.CZetaDerivDirichlet (dcterm)

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : Bfn. `B(s) = (s − 1) ζ(s)`. -/
noncomputable def Bfn (s : ℂ) : ℂ := (s - 1) * zF s

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : Bderiv. `B'(s) = ζ(s) + (s − 1) ζ'(s)`. -/
noncomputable def Bderiv (s : ℂ) : ℂ := zF s + (s - 1) * zDF s

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : Bderiv2. `B''(s) = 2ζ'(s) + (s − 1) ζ''(s)`. -/
noncomputable def Bderiv2 (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : ℂ :=
  (zDF s + zDF s) + (s - 1) * zD2 s H0 H1

/-- `B_deriv` in mathlib's form. -/
theorem Bfn_hasDerivAt {z : ℂ} (hz : inDom z) : HasDerivAt Bfn (Bderiv z) z := by
  have h := ((hasDerivAt_id z).sub_const (1 : ℂ)).mul (zF_hasDerivAt' hz)
  convert h using 1
  simp [Bderiv]

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : B_deriv. -/
theorem B_deriv (z : ℂ) (hz : inDom z) : is_Cderiv Bfn z (Bderiv z) :=
  (is_Cderiv_iff_hasDerivAt _ _ _).2 (Bfn_hasDerivAt hz)

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : Bderiv_deriv. -/
theorem Bderiv_deriv (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    is_Cderiv (fun w => Bderiv w) z (Bderiv2 z H0 H1) := by
  rw [is_Cderiv_iff_hasDerivAt]
  have h := (zF_hasDerivAt' ⟨H0, H1⟩).add
    (((hasDerivAt_id z).sub_const (1 : ℂ)).mul (zDF_hasDerivAt z H0 H1))
  convert h using 1
  simp only [Bderiv2, id_eq]; ring

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : PhiMinus. `−B'/B`. -/
noncomputable def PhiMinus (s : ℂ) : ℂ := -(Bderiv s * (Bfn s)⁻¹)

theorem sub_one_ne_zero {z : ℂ} (H1 : 1 - z ≠ 0) : z - 1 ≠ 0 := fun h =>
  H1 (by linear_combination -h)

/-- `phi_minus_holo` in mathlib's form. -/
theorem PhiMinus_hasDerivAt (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) (hnz : zF z ≠ 0) :
    HasDerivAt PhiMinus
      (-((Bderiv2 z H0 H1 * Bfn z - Bderiv z * Bderiv z) / Bfn z ^ 2)) z := by
  have hB : Bfn z ≠ 0 := mul_ne_zero (sub_one_ne_zero H1) hnz
  have hd := ((is_Cderiv_iff_hasDerivAt _ _ _).1 (Bderiv_deriv z H0 H1)).div
    (Bfn_hasDerivAt ⟨H0, H1⟩) hB
  have : PhiMinus = fun w => -(Bderiv w / Bfn w) := by
    funext w; simp [PhiMinus, div_eq_mul_inv]
  rw [this]; exact hd.neg

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : phi_minus_holo.
`PhiMinus` is complex-differentiable at every point of the domain where `ζ ≠ 0`. -/
theorem phi_minus_holo (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) (hnz : zF z ≠ 0) :
    ∃ d, is_Cderiv PhiMinus z d :=
  ⟨_, (is_Cderiv_iff_hasDerivAt _ _ _).2 (PhiMinus_hasDerivAt z H0 H1 hnz)⟩

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : phi_minus_line_holo.
`PhiMinus` is complex-differentiable at `1 + it`, `t ≠ 0`. -/
theorem phi_minus_line_holo (t : ℝ) (ht : t ≠ 0) : ∃ d, is_Cderiv PhiMinus ⟨1, t⟩ d := by
  obtain ⟨H0, H1⟩ := ZetaInvHolo.line_inDom t ht
  exact phi_minus_holo _ H0 H1 (ZetaInvHolo.zF_line_nonzero t ht)

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : zDF_eq_dcterm.
`ζ'(s) = Σ_{n ≥ 1} (−log n) n^{−s}` for `Re s > 1`. -/
theorem zDF_eq_dcterm (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H : 1 < s.re) :
    zDF s = ∑' n, dcterm s n := by
  rw [zDF_eq_deriv ⟨H0, H1⟩,
    (CZetaDerivDirichlet.hasSum_dcterm_deriv_zetaCont s H).tsum_eq]

/-- ORACLE: spectral-theory/ZetaPoleCancel.v : phi_minus_eq.
`PhiMinus s = Phi s − 1/(s − 1)` for `Re s > 1`. -/
theorem phi_minus_eq (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H : 1 < s.re) :
    PhiMinus s = Phi s - (s - 1)⁻¹ := by
  have hs1 := sub_one_ne_zero H1
  have hz := CEulerProductZeta.zetaC_nonzero s H H0 H1
  rw [PhiMinus, Bderiv, Bfn, zF_eq s H0 H1, zDF_eq_dcterm s H0 H1 H,
    CVonMangoldtZeta.phi_eq_neg_zeta_ratio s H0 H1 H]
  field_simp
  ring

/-! ## Beyond Rocq: `B` is `zetaPoleFactor`, and the pole at `s = 1` -/

/-- The derivative of `zetaPoleFactor = 1 + (s−1)·zetaDiffSum`. -/
noncomputable def poleFactorDeriv (s : ℂ) : ℂ :=
  TDLean.Zeta.zetaDiffSum s + (s - 1) * deriv TDLean.Zeta.zetaDiffSum s

theorem isOpen_halfplane0 : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const continuous_re

theorem differentiableAt_zetaDiffSum' {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ TDLean.Zeta.zetaDiffSum s :=
  TDLean.Zeta.differentiableOn_zetaDiffSum.differentiableAt (isOpen_halfplane0.mem_nhds hs)

theorem differentiableAt_deriv_zetaDiffSum {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (deriv TDLean.Zeta.zetaDiffSum) s :=
  (TDLean.Zeta.differentiableOn_zetaDiffSum.deriv isOpen_halfplane0).differentiableAt
    (isOpen_halfplane0.mem_nhds hs)

theorem hasDerivAt_poleFactor {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt TDLean.Zeta.zetaPoleFactor (poleFactorDeriv s) s := by
  have h := (hasDerivAt_const s (1 : ℂ)).add (((hasDerivAt_id s).sub_const (1 : ℂ)).mul
    (differentiableAt_zetaDiffSum' hs).hasDerivAt)
  have e : TDLean.Zeta.zetaPoleFactor =
      fun w => 1 + (id w - 1) * TDLean.Zeta.zetaDiffSum w := rfl
  rw [e]; convert h using 1; simp [poleFactorDeriv]

/-- On the domain, `B(s) = (s−1)ζ(s)` is `zetaPoleFactor s`. -/
theorem Bfn_eq_poleFactor {s : ℂ} (hs : inDom s) : Bfn s = TDLean.Zeta.zetaPoleFactor s := by
  have hs1 := sub_one_ne_zero hs.2
  rw [Bfn, zF_eq_zetaCont hs, TDLean.Zeta.zetaCont, TDLean.Zeta.zetaPoleFactor]
  field_simp

/-- On the domain, `B' = ζ + (s−1)ζ'` is the derivative of `zetaPoleFactor`. -/
theorem Bderiv_eq {s : ℂ} (hs : inDom s) : Bderiv s = poleFactorDeriv s := by
  have h1 : HasDerivAt TDLean.Zeta.zetaPoleFactor (Bderiv s) s := by
    refine (Bfn_hasDerivAt hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_inDomSet.mem_nhds (show s ∈ inDomSet from hs)] with w hw
    exact (Bfn_eq_poleFactor hw).symm
  exact h1.unique (hasDerivAt_poleFactor hs.1)

/-- **`PhiMinus = −ζ'/ζ − 1/(s−1)`** on the domain where `ζ ≠ 0`. -/
theorem PhiMinus_eq_logDeriv_sub {s : ℂ} (hs : s ∈ ZetaInvHolo.zeroFreeSet) :
    PhiMinus s = -deriv TDLean.Zeta.zetaCont s / TDLean.Zeta.zetaCont s - (s - 1)⁻¹ := by
  have hs1 := sub_one_ne_zero hs.1.2
  have hz := hs.2
  rw [PhiMinus, Bderiv, Bfn, zF_eq_zetaCont hs.1, zDF_eq_deriv hs.1]
  field_simp
  ring

/-- `PhiMinus` is holomorphic on the open set `zeroFreeSet ⊇ {Re s ≥ 1} \ {1}`. -/
theorem differentiableOn_PhiMinus :
    DifferentiableOn ℂ PhiMinus ZetaInvHolo.zeroFreeSet := fun z hz => by
  have hnz : zF z ≠ 0 := by rw [zF_eq_zetaCont hz.1]; exact hz.2
  exact (PhiMinus_hasDerivAt z hz.1.1 hz.1.2 hnz).differentiableAt.differentiableWithinAt

/-- The honest `−B'/B`, with `B = zetaPoleFactor` defined through `s = 1`. -/
noncomputable def poleCancel (s : ℂ) : ℂ := -(poleFactorDeriv s / TDLean.Zeta.zetaPoleFactor s)

theorem PhiMinus_eq_poleCancel {s : ℂ} (hs : inDom s) : PhiMinus s = poleCancel s := by
  rw [PhiMinus, poleCancel, Bderiv_eq hs, Bfn_eq_poleFactor hs, div_eq_mul_inv]

theorem poleCancel_one : poleCancel 1 = -(Real.eulerMascheroniConstant : ℂ) := by
  simp [poleCancel, poleFactorDeriv, TDLean.Zeta.zetaPoleFactor_one,
    CZetaRegular3.zetaDiffSum_one_eq_eulerMascheroni]

/-- **The pole is cancelled at `s = 1`**: `−B'/B` is complex-differentiable at `1`. -/
theorem differentiableAt_poleCancel_one : DifferentiableAt ℂ poleCancel 1 := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hG' : DifferentiableAt ℂ poleFactorDeriv 1 :=
    (differentiableAt_zetaDiffSum' h1).add
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_deriv_zetaDiffSum h1))
  exact (hG'.div (hasDerivAt_poleFactor h1).differentiableAt
    (by rw [TDLean.Zeta.zetaPoleFactor_one]; exact one_ne_zero)).neg

/-- **`PhiMinus s → −γ` as `s → 1`**. -/
theorem tendsto_PhiMinus_one :
    Tendsto PhiMinus (𝓝[≠] 1) (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
  have hc := differentiableAt_poleCancel_one.continuousAt.tendsto
  rw [poleCancel_one] at hc
  refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  have hre : ∀ᶠ s in 𝓝[≠] (1 : ℂ), 0 < s.re :=
    nhdsWithin_le_nhds (isOpen_halfplane0.mem_nhds (by simp))
  filter_upwards [hre, self_mem_nhdsWithin] with s hs hs1
  exact (PhiMinus_eq_poleCancel ((inDom_iff s).2 ⟨hs, hs1⟩)).symm

/-- Rocq's `PhiMinus` at the pole: `zF 1 = 0`, so `PhiMinus 1 = 0`. -/
theorem PhiMinus_one : PhiMinus 1 = 0 := by
  simp [PhiMinus, Bderiv, Bfn, zF]

/-- Rocq's `PhiMinus` is discontinuous at `1` (value `0`, limit `−γ ≠ 0`). -/
theorem PhiMinus_not_continuousAt_one : ¬ ContinuousAt PhiMinus 1 := by
  intro hc
  have h := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) tendsto_PhiMinus_one
  rw [PhiMinus_one, eq_comm, neg_eq_zero, Complex.ofReal_eq_zero] at h
  linarith [Real.one_half_lt_eulerMascheroniConstant]

end TDLean.Spectral.ZetaPoleCancel

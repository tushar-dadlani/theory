/-
  TDLean.Spectral.ZetaDeriv

  ORACLE: spectral-theory/ZetaDeriv.v

  WHAT IS PROVED. Rocq packages ζ' as a total function, like `ZetaFn.zF` for ζ:
  `zDF s = −1/(s−1)² + ∑ dgtermC s n` on `inDom = {Re s > 0, s ≠ 1}` and `0` elsewhere, and
  the second-derivative value `zD2 s = 2/(s−1)³ + ∑ d2gtermC s n` (with domain proofs). It
  proves
  * `head_deriv2`: `d/dw [−1/(w−1)²] = 2/(w−1)³` at `z ≠ 1`;
  * `dgtermC_cv_irrel`, `zDF_eq`: the chosen limit is proof-independent, `zDF` is the formula
    on the domain;
  * `nbhd_domain`: `|h| < Re z`, `|h| < |1 − z|` keep `z + h` in the domain;
  * `zF_deriv`: `zF` has derivative `zDF z` at every `z ∈ inDom` (ε–δ `is_Cderiv`);
  * `zDF_deriv`: `zDF` has derivative `zD2 z` at every `z ∈ inDom`.
  All 6 Rocq results and the definitions `Dhead`, `Dhead2`, `zDF`, `zD2` are ported.

  TRANSCRIPTION. `C` is `ℂ`, `Cminus C1 s ≠ C0` is `1 − s ≠ 0`; `is_Cderiv` is wave 1's
  `Holomorphic.is_Cderiv` (`is_Cderiv_iff_hasDerivAt`, exact); `proj1_sig (dgtermC_cv …)` is
  `Classical.choose`. The `match` on `Rlt_dec`/`Ceq_dec2` is a classical `dite`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. With ζ the repository's `TDLean.Zeta.zetaCont`:
  * `zDF z = deriv zetaCont z` on the domain (`zDF_eq_deriv`, via wave 9's
    `CZetaHolo.zetaC_holo_D_eq_deriv`), `zDF = inDomSet.indicator (deriv zetaCont)`
    (`zDF_eq_indicator`);
  * `zD2 z = deriv (deriv zetaCont) z` (`zD2_eq_deriv_deriv`, via wave 9's
    `CZetaHolo2.choose_d2gtermC_cv` and wave 7's `CZetaDeriv4.deriv_deriv_zetaCont`);
  * `zF_deriv` is `HasDerivAt zF (deriv zetaCont z) z` (`zF_hasDerivAt'`), `zDF_deriv` is
    `HasDerivAt zDF (deriv (deriv zetaCont) z) z` (`zDF_hasDerivAt`); `zDF` is
    `DifferentiableOn ℂ` on `inDomSet` (`zDF_differentiableOn`);
  * `head_deriv2` is `HasDerivAt (fun w => −((w−1)²)⁻¹) (2/(z−1)³) z` (`hasDerivAt_Dhead`).

  FINDINGS. All true as stated, nothing vacuous. `dgtermC_cv_irrel` is `rfl` in Lean (proof
  irrelevance is definitional); Rocq needs limit uniqueness. `zDF` is not ζ' off the domain:
  it is `0` on `Re s ≤ 0` and at `s = 1` (`zDF_one`). Nothing about zeros of ζ or ζ'.
  Rocq: closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.CZetaHolo2

namespace TDLean.Spectral.ZetaDeriv

open Complex Filter Topology Set TDLean.Spectral.CZeta TDLean.Spectral.Holomorphic
  TDLean.Spectral.ZetaFn TDLean.Spectral.CZetaDeriv2 TDLean.Spectral.CZetaTerm2

/-- ORACLE: spectral-theory/ZetaDeriv.v : Dhead. `1 · (−((s−1)(s−1))⁻¹)`, the derivative of
the pole term `1/(s−1)`. -/
noncomputable def Dhead (s : ℂ) : ℂ := 1 * -((s - 1) * (s - 1))⁻¹

/-- ORACLE: spectral-theory/ZetaDeriv.v : Dhead2. `(1+1)·((s−1)(s−1)(s−1))⁻¹`. -/
noncomputable def Dhead2 (s : ℂ) : ℂ := (1 + 1) * ((s - 1) * ((s - 1) * (s - 1)))⁻¹

theorem Dhead_eq (s : ℂ) : Dhead s = -((s - 1) ^ 2)⁻¹ := by rw [Dhead, sq, one_mul]

theorem Dhead2_eq (s : ℂ) : Dhead2 s = 2 / (s - 1) ^ 3 := by
  rw [Dhead2, show (s - 1) * ((s - 1) * (s - 1)) = (s - 1) ^ 3 by ring, one_add_one_eq_two,
    div_eq_mul_inv]

/-- `head_deriv2` in mathlib's form. -/
theorem hasDerivAt_Dhead (z : ℂ) (hz : z - 1 ≠ 0) : HasDerivAt Dhead (Dhead2 z) z := by
  have h := ((((hasDerivAt_id z).sub_const (1 : ℂ)).pow 2).inv (pow_ne_zero 2 hz)).neg
  rw [show Dhead = fun w => -((w - 1) ^ 2)⁻¹ from funext Dhead_eq, Dhead2_eq]
  convert h using 1
  simp only [id_eq, Pi.pow_apply]; field_simp; ring

/-- ORACLE: spectral-theory/ZetaDeriv.v : head_deriv2.
`d/dw [−1/(w−1)²] = 2/(w−1)³` at `z ≠ 1`. -/
theorem head_deriv2 (z : ℂ) (hz : z - 1 ≠ 0) : is_Cderiv (fun w => Dhead w) z (Dhead2 z) :=
  (is_Cderiv_iff_hasDerivAt _ _ _).2 (hasDerivAt_Dhead z hz)

/-- ORACLE: spectral-theory/ZetaDeriv.v : zDF.
`Dhead s + ∑ dgtermC s n` on the domain, `0` elsewhere. -/
noncomputable def zDF (s : ℂ) : ℂ :=
  open Classical in
  if h0 : 0 < s.re then
    (if h1 : 1 - s = 0 then 0 else Dhead s + Classical.choose (CZetaDeriv3.dgtermC_cv s h0 h1))
  else 0

/-- ORACLE: spectral-theory/ZetaDeriv.v : dgtermC_cv_irrel.
The chosen limit does not depend on the domain proofs (definitional in Lean). -/
theorem dgtermC_cv_irrel (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H0' : 0 < s.re)
    (H1' : 1 - s ≠ 0) :
    Classical.choose (CZetaDeriv3.dgtermC_cv s H0 H1) =
      Classical.choose (CZetaDeriv3.dgtermC_cv s H0' H1') := rfl

/-- ORACLE: spectral-theory/ZetaDeriv.v : zDF_eq. -/
theorem zDF_eq (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    zDF s = Dhead s + Classical.choose (CZetaDeriv3.dgtermC_cv s H0 H1) := by
  simp only [zDF, dif_pos H0, dif_neg H1]

/-- ORACLE: spectral-theory/ZetaDeriv.v : zD2.
The value `ζ''(s) = Dhead2 s + ∑ d2gtermC s n`. -/
noncomputable def zD2 (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : ℂ :=
  Dhead2 s + Classical.choose (CZetaDeriv4.d2gtermC_cv s H0 H1)

/-- ORACLE: spectral-theory/ZetaDeriv.v : nbhd_domain. -/
theorem nbhd_domain (z h : ℂ) (_H0 : 0 < z.re) (_H1 : 1 - z ≠ 0) (HhRe : ‖h‖ < z.re)
    (Hhc : ‖h‖ < ‖1 - z‖) : 0 < (z + h).re ∧ 1 - (z + h) ≠ 0 := by
  refine ⟨?_, fun hc => ?_⟩
  · have := Complex.abs_re_le_norm h
    rw [add_re]; linarith [neg_abs_le h.re]
  · have : 1 - z = h := by linear_combination hc
    rw [this] at Hhc; exact lt_irrefl _ Hhc

/-! ## Identification with the repository's ζ -/

/-- On the domain `zDF` is `ζ' = deriv TDLean.Zeta.zetaCont`. -/
theorem zDF_eq_deriv {z : ℂ} (hz : inDom z) : zDF z = deriv TDLean.Zeta.zetaCont z := by
  rw [zDF_eq z hz.1 hz.2, Dhead, CZetaHolo.zetaC_holo_D_eq_deriv z hz.1 hz.2]

/-- `zDF` is `ζ'` restricted (by `0`) to the domain. -/
theorem zDF_eq_indicator : zDF = inDomSet.indicator (deriv TDLean.Zeta.zetaCont) := by
  funext s
  by_cases hs : inDom s
  · rw [indicator_of_mem (show s ∈ inDomSet from hs), zDF_eq_deriv hs]
  · rw [indicator_of_notMem (show s ∉ inDomSet from hs)]
    simp only [zDF]
    split_ifs with h0 h1
    · rfl
    · exact absurd ⟨h0, h1⟩ hs
    · rfl

/-- Off the domain `zDF` is `0`, e.g. at the pole. -/
theorem zDF_one : zDF 1 = 0 := by simp [zDF]

/-- `zD2 z = ζ''(z)`. -/
theorem zD2_eq_deriv_deriv (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    zD2 z H0 H1 = deriv (deriv TDLean.Zeta.zetaCont) z := by
  rw [zD2, CZetaHolo2.choose_d2gtermC_cv z H0 H1, CZetaDeriv4.deriv_deriv_zetaCont z H0 H1,
    Dhead2_eq, (CZetaDeriv4.hasSum_d2gtermC z H0 H1).tsum_eq]

/-! ## The two derivative theorems -/

/-- `zF_deriv` in mathlib's form: `HasDerivAt zF (ζ'(z)) z` on the domain. -/
theorem zF_hasDerivAt' {z : ℂ} (hz : inDom z) : HasDerivAt zF (zDF z) z := by
  rw [zDF_eq_deriv hz]; exact zF_hasDerivAt hz

/-- ORACLE: spectral-theory/ZetaDeriv.v : zF_deriv.
`ζ' = zDF`: `zF` has derivative `zDF z` at every point of the domain. -/
theorem zF_deriv (z : ℂ) (hz : inDom z) : is_Cderiv zF z (zDF z) :=
  (is_Cderiv_iff_hasDerivAt _ _ _).2 (zF_hasDerivAt' hz)

/-- `zDF_deriv` in mathlib's form: `HasDerivAt zDF (ζ''(z)) z` on the domain. -/
theorem zDF_hasDerivAt (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    HasDerivAt zDF (zD2 z H0 H1) z := by
  have hz : z ∈ inDomSet := ⟨H0, H1⟩
  have h := CZetaHolo2.deriv_zetaCont_hasDerivAt z H0 H1
  rw [← CZetaDeriv4.deriv_deriv_zetaCont z H0 H1, ← zD2_eq_deriv_deriv z H0 H1] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_inDomSet.mem_nhds hz] with s hs
  exact zDF_eq_deriv hs

/-- ORACLE: spectral-theory/ZetaDeriv.v : zDF_deriv.
`ζ''` exists: `zDF` has derivative `zD2 z` at every point of the domain. -/
theorem zDF_deriv (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) : is_Cderiv zDF z (zD2 z H0 H1) :=
  (is_Cderiv_iff_hasDerivAt _ _ _).2 (zDF_hasDerivAt z H0 H1)

/-- `zDF` is holomorphic on the (open) domain. -/
theorem zDF_differentiableOn : DifferentiableOn ℂ zDF inDomSet := fun z hz =>
  (zDF_hasDerivAt z hz.1 hz.2).differentiableAt.differentiableWithinAt

end TDLean.Spectral.ZetaDeriv

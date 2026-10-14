/-
  TDLean.Spectral.RectWinding

  ORACLE: spectral-theory/RectWinding.v

  WHAT IS PROVED. All twenty-four Rocq results. For an axis-parallel segment, with the affine
  coordinate `Ld p q s = p + s (q - p)` and `Den k p q s = Ld² + k²` (`Ld_0`, `Ld_1`,
  `Den_pos`, `Ld_deriv`, `Den_deriv`):
  * vertical segment `a + ip → a + iq`, `a ≠ 0` (`segv`, `segv'`, `Cnorm2v`, `vchord_Re`,
    `vchord_Im`): the real part of `(seg)⁻¹ seg'` has antiderivative `½ log Den` (`GReg`,
    `GReg_deriv`), the imaginary part `arctan (Ld / a)` (`Ginng`, `Ginng_deriv`,
    `one_plus_innerg`, `GImv`, `GImv_deriv`), so
    `∫₀¹ dz/z = ½ log(q² + a²) − ½ log(p² + a²) + i (arctan(q/a) − arctan(p/a))`
    (`vseg_winding`);
  * horizontal segment `p + ib → q + ib`, `b ≠ 0` (`segh`, `segh'`, `Cnorm2h`, `hchord_Re`,
    `hchord_Im`, `GImh`, `GImh_deriv`): the same with imaginary part
    `−(arctan(q/b) − arctan(p/b))` (`hseg_winding`);
  * `arctan x + arctan (1/x) = π/2` for `x > 0` (`atan_compl`);
  * `rect_winding`: for `0 < c, U, T`, the four edges `c − iT → c + iT → −U + iT → −U − iT →
    c − iT` give `∮ dz/z = 2πi`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq's `pathint`, `seg`, `seg'`, `Cnorm2`, `atan`,
  `derivable_pt_lim` are `CPathIntegral.pathint` (an interval integral for continuous
  integrands), `seg`/`seg'`, `Complex.normSq`, `Real.arctan`, `HasDerivAt` (DICTIONARY.md).
  * Each edge is `TDLean.Newman.chordIntegral (·⁻¹)` (`CSegInt.seg_int_eq_chordIntegral`), so
    `rect_winding_chordIntegral`: the four chord integrals of `z⁻¹` sum to `2πi`.
  * A horizontal (vertical) segment integral is mathlib's `∫ x in p..q, f (x + b i)`
    (`i • ∫ y in p..q, f (a + y i)`) — `hseg_eq_integral`, `vseg_eq_integral`, by
    `intervalIntegral.smul_integral_comp_add_mul` — so `rect_winding_boundary` states the
    result in exactly the boundary form of mathlib's
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with `z = −U − iT`,
    `w = c + iT`, `f = (·)⁻¹`: there it is `0` for `f` holomorphic on the rectangle; here
    (pole at `0` inside) it is `2πi`.
  * `rect_winding_eq_circleIntegral`: the rectangle integral equals `∮ z in C(0, r), z⁻¹` for
    every `r ≠ 0` (`CWinding.winding_circleIntegral`).
  Coq's `ln` is `Real.log` here: every argument is `x² + k²` with `k ≠ 0`, hence positive.

  FINDINGS. All true as stated, none vacuous. The `Ccont` witnesses of `vseg_winding`,
  `hseg_winding`, `rect_winding` are not needed (the integrands are continuous because the
  segments avoid `0`) and are dropped. `Ginng_deriv` holds without `k ≠ 0` over mathlib
  (`x / 0 = 0`); the hypothesis is kept to match Rocq. Axioms: the standard three.
-/
import TDLean.Spectral.CTruncWind

namespace TDLean.Spectral.RectWinding

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral

/-! ## Shared denominator machinery -/

/-- ORACLE: spectral-theory/RectWinding.v : Ld. The affine coordinate along a segment. -/
def Ld (p q s : ℝ) : ℝ := p + s * (q - p)

/-- ORACLE: spectral-theory/RectWinding.v : Den. `Ld² + k²`. -/
def Den (k p q s : ℝ) : ℝ := Ld p q s * Ld p q s + k * k

/-- ORACLE: spectral-theory/RectWinding.v : Ld_0. -/
theorem Ld_0 (p q : ℝ) : Ld p q 0 = p := by simp [Ld]

/-- ORACLE: spectral-theory/RectWinding.v : Ld_1. -/
theorem Ld_1 (p q : ℝ) : Ld p q 1 = q := by simp [Ld]

/-- ORACLE: spectral-theory/RectWinding.v : Den_pos. -/
theorem Den_pos (k p q s : ℝ) (Hk : k ≠ 0) : 0 < Den k p q s := by
  unfold Den
  have := mul_self_pos.2 Hk
  nlinarith [mul_self_nonneg (Ld p q s)]

/-- ORACLE: spectral-theory/RectWinding.v : Ld_deriv. -/
theorem Ld_deriv (p q s : ℝ) : HasDerivAt (Ld p q) (q - p) s := by
  have := ((hasDerivAt_id s).mul_const (q - p)).const_add p
  simp only [id, one_mul] at this
  exact this

/-- ORACLE: spectral-theory/RectWinding.v : Den_deriv. -/
theorem Den_deriv (k p q s : ℝ) :
    HasDerivAt (Den k p q) (2 * Ld p q s * (q - p)) s := by
  have := ((Ld_deriv p q s).mul (Ld_deriv p q s)).add_const (k * k)
  convert this using 1; ring

/-- ORACLE: spectral-theory/RectWinding.v : GReg. `½ log Den` (Coq `ln` = `Real.log`). -/
noncomputable def GReg (k p q s : ℝ) : ℝ := 2⁻¹ * Real.log (Den k p q s)

/-- ORACLE: spectral-theory/RectWinding.v : GReg_deriv. -/
theorem GReg_deriv (k p q s : ℝ) (Hk : k ≠ 0) :
    HasDerivAt (GReg k p q) (Ld p q s * (q - p) / Den k p q s) s := by
  have hN := (Den_pos k p q s Hk).ne'
  have := ((Den_deriv k p q s).log hN).const_mul 2⁻¹
  convert this using 1
  field_simp

/-- ORACLE: spectral-theory/RectWinding.v : Ginng. -/
noncomputable def Ginng (k p q s : ℝ) : ℝ := Ld p q s / k

/-- ORACLE: spectral-theory/RectWinding.v : Ginng_deriv. (`k ≠ 0` is not needed over
    mathlib.) -/
theorem Ginng_deriv (k p q s : ℝ) (_Hk : k ≠ 0) :
    HasDerivAt (Ginng k p q) ((q - p) / k) s :=
  (Ld_deriv p q s).div_const k

/-- ORACLE: spectral-theory/RectWinding.v : one_plus_innerg. -/
theorem one_plus_innerg (k p q s : ℝ) (Hk : k ≠ 0) :
    1 + Ginng k p q s ^ 2 = Den k p q s / (k * k) := by
  unfold Ginng Den
  field_simp
  ring

/-! ## Vertical segment `a + ip → a + iq` -/

/-- ORACLE: spectral-theory/RectWinding.v : GImv. -/
noncomputable def GImv (a p q s : ℝ) : ℝ := Real.arctan (Ginng a p q s)

/-- ORACLE: spectral-theory/RectWinding.v : GImv_deriv. -/
theorem GImv_deriv (a p q s : ℝ) (Ha : a ≠ 0) :
    HasDerivAt (GImv a p q) (a * (q - p) / Den a p q s) s := by
  have h := (Ginng_deriv a p q s Ha).arctan
  convert h using 1
  have hN := (Den_pos a p q s Ha).ne'
  rw [one_plus_innerg a p q s Ha]
  field_simp

/-- ORACLE: spectral-theory/RectWinding.v : segv. -/
theorem segv (a p q s : ℝ) : seg ⟨a, p⟩ ⟨a, q⟩ s = ⟨a, Ld p q s⟩ := by
  apply Complex.ext <;> simp [seg, Ld]

/-- ORACLE: spectral-theory/RectWinding.v : segv'. -/
theorem segv' (a p q s : ℝ) : seg' ⟨a, p⟩ ⟨a, q⟩ s = ⟨0, q - p⟩ := by
  apply Complex.ext <;> simp [seg']

/-- ORACLE: spectral-theory/RectWinding.v : Cnorm2v. -/
theorem Cnorm2v (a p q s : ℝ) : normSq ⟨a, Ld p q s⟩ = Den a p q s := by
  simp [normSq_mk, Den]; ring

theorem vchord_integrand (a p q s : ℝ) (Ha : a ≠ 0) :
    (seg ⟨a, p⟩ ⟨a, q⟩ s)⁻¹ * seg' ⟨a, p⟩ ⟨a, q⟩ s
      = ⟨Ld p q s * (q - p) / Den a p q s, a * (q - p) / Den a p q s⟩ := by
  rw [segv, segv', inv_def, Cnorm2v]
  have hN := (Den_pos a p q s Ha).ne'
  apply Complex.ext <;> simp <;> field_simp

/-- ORACLE: spectral-theory/RectWinding.v : vchord_Re. -/
theorem vchord_Re (a p q s : ℝ) (Ha : a ≠ 0) :
    ((seg ⟨a, p⟩ ⟨a, q⟩ s)⁻¹ * seg' ⟨a, p⟩ ⟨a, q⟩ s).re
      = Ld p q s * (q - p) / Den a p q s := by
  rw [vchord_integrand a p q s Ha]

/-- ORACLE: spectral-theory/RectWinding.v : vchord_Im. -/
theorem vchord_Im (a p q s : ℝ) (Ha : a ≠ 0) :
    ((seg ⟨a, p⟩ ⟨a, q⟩ s)⁻¹ * seg' ⟨a, p⟩ ⟨a, q⟩ s).im = a * (q - p) / Den a p q s := by
  rw [vchord_integrand a p q s Ha]

theorem vseg_ne (a p q s : ℝ) (Ha : a ≠ 0) : seg ⟨a, p⟩ ⟨a, q⟩ s ≠ 0 := fun h =>
  Ha (by simpa [segv] using congrArg re h)

theorem vseg_cont_inv (a p q : ℝ) (Ha : a ≠ 0) :
    Continuous fun u => (seg ⟨a, p⟩ ⟨a, q⟩ u)⁻¹ :=
  (Ccont_seg _ _).inv₀ fun u => vseg_ne a p q u Ha

theorem vseg_cont (a p q : ℝ) (Ha : a ≠ 0) :
    Continuous fun u => (seg ⟨a, p⟩ ⟨a, q⟩ u)⁻¹ * seg' ⟨a, p⟩ ⟨a, q⟩ u :=
  (vseg_cont_inv a p q Ha).mul (Ccont_seg' _ _)

/-- ORACLE: spectral-theory/RectWinding.v : vseg_winding.
    `∫ dz/z` along `a + ip → a + iq`, `a ≠ 0`. (The Rocq `Ccont` witness is not needed.) -/
theorem vseg_winding (a p q : ℝ) (Ha : a ≠ 0) :
    pathint (seg ⟨a, p⟩ ⟨a, q⟩) (seg' ⟨a, p⟩ ⟨a, q⟩) (fun z => z⁻¹) 0 1
      = ⟨2⁻¹ * Real.log (q * q + a * a) - 2⁻¹ * Real.log (p * p + a * a),
          Real.arctan (q / a) - Real.arctan (p / a)⟩ := by
  rw [pathint_eq ((Ccont_iff _).2 (vseg_cont a p q Ha))]
  have hG : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (GReg a p q s : ℂ) + (GImv a p q s : ℂ) * I)
        ((seg ⟨a, p⟩ ⟨a, q⟩ s)⁻¹ * seg' ⟨a, p⟩ ⟨a, q⟩ s) s := by
    intro s _
    rw [vchord_integrand a p q s Ha]
    have := (GReg_deriv a p q s Ha).ofReal_comp.add
      ((GImv_deriv a p q s Ha).ofReal_comp.mul_const I)
    convert this using 1
    apply Complex.ext <;> simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((vseg_cont a p q Ha).intervalIntegrable 0 1)]
  apply Complex.ext
  · simp [GReg, Den, Ld_0, Ld_1]
  · simp [GImv, Ginng, Ld_0, Ld_1]

/-! ## Horizontal segment `p + ib → q + ib` -/

/-- ORACLE: spectral-theory/RectWinding.v : GImh. -/
noncomputable def GImh (b p q s : ℝ) : ℝ := -Real.arctan (Ginng b p q s)

/-- ORACLE: spectral-theory/RectWinding.v : GImh_deriv. -/
theorem GImh_deriv (b p q s : ℝ) (Hb : b ≠ 0) :
    HasDerivAt (GImh b p q) (-b * (q - p) / Den b p q s) s := by
  have h := (Ginng_deriv b p q s Hb).arctan.neg
  convert h using 1
  have hN := (Den_pos b p q s Hb).ne'
  rw [one_plus_innerg b p q s Hb]
  field_simp

/-- ORACLE: spectral-theory/RectWinding.v : segh. -/
theorem segh (p q b s : ℝ) : seg ⟨p, b⟩ ⟨q, b⟩ s = ⟨Ld p q s, b⟩ := by
  apply Complex.ext <;> simp [seg, Ld]

/-- ORACLE: spectral-theory/RectWinding.v : segh'. -/
theorem segh' (p q b s : ℝ) : seg' ⟨p, b⟩ ⟨q, b⟩ s = ⟨q - p, 0⟩ := by
  apply Complex.ext <;> simp [seg']

/-- ORACLE: spectral-theory/RectWinding.v : Cnorm2h. -/
theorem Cnorm2h (p q b s : ℝ) : normSq ⟨Ld p q s, b⟩ = Den b p q s := by
  simp [normSq_mk, Den]

theorem hchord_integrand (p q b s : ℝ) (Hb : b ≠ 0) :
    (seg ⟨p, b⟩ ⟨q, b⟩ s)⁻¹ * seg' ⟨p, b⟩ ⟨q, b⟩ s
      = ⟨Ld p q s * (q - p) / Den b p q s, -b * (q - p) / Den b p q s⟩ := by
  rw [segh, segh', inv_def, Cnorm2h]
  have hN := (Den_pos b p q s Hb).ne'
  apply Complex.ext <;> simp <;> field_simp

/-- ORACLE: spectral-theory/RectWinding.v : hchord_Re. -/
theorem hchord_Re (p q b s : ℝ) (Hb : b ≠ 0) :
    ((seg ⟨p, b⟩ ⟨q, b⟩ s)⁻¹ * seg' ⟨p, b⟩ ⟨q, b⟩ s).re
      = Ld p q s * (q - p) / Den b p q s := by
  rw [hchord_integrand p q b s Hb]

/-- ORACLE: spectral-theory/RectWinding.v : hchord_Im. -/
theorem hchord_Im (p q b s : ℝ) (Hb : b ≠ 0) :
    ((seg ⟨p, b⟩ ⟨q, b⟩ s)⁻¹ * seg' ⟨p, b⟩ ⟨q, b⟩ s).im = -b * (q - p) / Den b p q s := by
  rw [hchord_integrand p q b s Hb]

theorem hseg_ne (p q b s : ℝ) (Hb : b ≠ 0) : seg ⟨p, b⟩ ⟨q, b⟩ s ≠ 0 := fun h =>
  Hb (by simpa [segh] using congrArg im h)

theorem hseg_cont_inv (p q b : ℝ) (Hb : b ≠ 0) :
    Continuous fun u => (seg ⟨p, b⟩ ⟨q, b⟩ u)⁻¹ :=
  (Ccont_seg _ _).inv₀ fun u => hseg_ne p q b u Hb

theorem hseg_cont (p q b : ℝ) (Hb : b ≠ 0) :
    Continuous fun u => (seg ⟨p, b⟩ ⟨q, b⟩ u)⁻¹ * seg' ⟨p, b⟩ ⟨q, b⟩ u :=
  (hseg_cont_inv p q b Hb).mul (Ccont_seg' _ _)

/-- ORACLE: spectral-theory/RectWinding.v : hseg_winding.
    `∫ dz/z` along `p + ib → q + ib`, `b ≠ 0`. (The Rocq `Ccont` witness is not needed.) -/
theorem hseg_winding (p q b : ℝ) (Hb : b ≠ 0) :
    pathint (seg ⟨p, b⟩ ⟨q, b⟩) (seg' ⟨p, b⟩ ⟨q, b⟩) (fun z => z⁻¹) 0 1
      = ⟨2⁻¹ * Real.log (q * q + b * b) - 2⁻¹ * Real.log (p * p + b * b),
          -(Real.arctan (q / b) - Real.arctan (p / b))⟩ := by
  rw [pathint_eq ((Ccont_iff _).2 (hseg_cont p q b Hb))]
  have hG : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (GReg b p q s : ℂ) + (GImh b p q s : ℂ) * I)
        ((seg ⟨p, b⟩ ⟨q, b⟩ s)⁻¹ * seg' ⟨p, b⟩ ⟨q, b⟩ s) s := by
    intro s _
    rw [hchord_integrand p q b s Hb]
    have := (GReg_deriv b p q s Hb).ofReal_comp.add
      ((GImh_deriv b p q s Hb).ofReal_comp.mul_const I)
    convert this using 1
    apply Complex.ext <;> simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((hseg_cont p q b Hb).intervalIntegrable 0 1)]
  apply Complex.ext
  · simp [GReg, Den, Ld_0, Ld_1]
  · simp [GImh, Ginng, Ld_0, Ld_1]; ring

/-! ## The rectangle -/

/-- ORACLE: spectral-theory/RectWinding.v : atan_compl. -/
theorem atan_compl (x : ℝ) (hx : 0 < x) : Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  rw [Real.arctan_inv_of_pos hx]; ring

/-- ORACLE: spectral-theory/RectWinding.v : rect_winding.
    `∮ dz/z = 2πi` over the rectangle `c − iT → c + iT → −U + iT → −U − iT → c − iT`,
    `0 < c, U, T`. (The four Rocq `Ccont` witnesses are not needed.) -/
theorem rect_winding (c U T : ℝ) (Hc : 0 < c) (HU : 0 < U) (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => z⁻¹) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-U, T⟩) (seg' ⟨c, T⟩ ⟨-U, T⟩) (fun z => z⁻¹) 0 1
      + (pathint (seg ⟨-U, T⟩ ⟨-U, -T⟩) (seg' ⟨-U, T⟩ ⟨-U, -T⟩) (fun z => z⁻¹) 0 1
      + pathint (seg ⟨-U, -T⟩ ⟨c, -T⟩) (seg' ⟨-U, -T⟩ ⟨c, -T⟩) (fun z => z⁻¹) 0 1))
      = ⟨0, 2 * Real.pi⟩ := by
  rw [vseg_winding c (-T) T Hc.ne', hseg_winding c (-U) T HT.ne',
    vseg_winding (-U) T (-T) (by linarith), hseg_winding (-U) c (-T) (by linarith)]
  have h1 := atan_compl (T / c) (div_pos HT Hc)
  have h2 := atan_compl (U / T) (div_pos HU HT)
  rw [inv_div] at h1 h2
  apply Complex.ext
  · simp only [add_re]; ring_nf
  · simp only [add_im, neg_div, div_neg, neg_neg, Real.arctan_neg]
    rw [show T / U = (U / T)⁻¹ by rw [inv_div]] at *
    linarith

/-! ## Identifications -/

/-- The rectangle as four `TDLean.Newman.chordIntegral`s of `z⁻¹`. -/
theorem rect_winding_chordIntegral (c U T : ℝ) (Hc : 0 < c) (HU : 0 < U) (HT : 0 < T) :
    TDLean.Newman.chordIntegral (fun z => z⁻¹) ⟨c, -T⟩ ⟨c, T⟩
      + (TDLean.Newman.chordIntegral (fun z => z⁻¹) ⟨c, T⟩ ⟨-U, T⟩
      + (TDLean.Newman.chordIntegral (fun z => z⁻¹) ⟨-U, T⟩ ⟨-U, -T⟩
      + TDLean.Newman.chordIntegral (fun z => z⁻¹) ⟨-U, -T⟩ ⟨c, -T⟩))
      = 2 * Real.pi * I := by
  have hU : -U ≠ 0 := by linarith
  have hT : -T ≠ 0 := by linarith
  rw [← CSegInt.seg_int_eq_chordIntegral (vseg_cont_inv c (-T) T Hc.ne'),
    ← CSegInt.seg_int_eq_chordIntegral (hseg_cont_inv c (-U) T HT.ne'),
    ← CSegInt.seg_int_eq_chordIntegral (vseg_cont_inv (-U) T (-T) hU),
    ← CSegInt.seg_int_eq_chordIntegral (hseg_cont_inv (-U) c (-T) hT)]
  simp only [CSegInt.seg_int]
  rw [rect_winding c U T Hc HU HT]
  apply Complex.ext <;> simp

/-- A horizontal segment integral is mathlib's `∫ x in p..q, f (x + b i)`. -/
theorem hseg_eq_integral (f : ℂ → ℂ) (p q b : ℝ)
    (hf : Continuous fun u => f (seg ⟨p, b⟩ ⟨q, b⟩ u)) :
    pathint (seg ⟨p, b⟩ ⟨q, b⟩) (seg' ⟨p, b⟩ ⟨q, b⟩) f 0 1
      = ∫ x in p..q, f (x + b * I) := by
  rw [pathint_eq ((Ccont_iff _).2 (hf.mul (Ccont_seg' _ _)))]
  have e : ∀ u : ℝ, f (seg ⟨p, b⟩ ⟨q, b⟩ u) * seg' ⟨p, b⟩ ⟨q, b⟩ u
      = (q - p) • f (((p + (q - p) * u : ℝ) : ℂ) + b * I) := by
    intro u
    have hs : seg ⟨p, b⟩ ⟨q, b⟩ u = ((p + (q - p) * u : ℝ) : ℂ) + b * I := by
      apply Complex.ext <;> simp [seg, mul_comm]
    rw [hs, segh', Complex.real_smul, mul_comm]
    congr 1
  simp_rw [e]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun x : ℝ => f (x + b * I)) (q - p) p
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  rw [← h, ← intervalIntegral.integral_smul]
  rfl

/-- A vertical segment integral is mathlib's `i • ∫ y in p..q, f (a + y i)`. -/
theorem vseg_eq_integral (f : ℂ → ℂ) (a p q : ℝ)
    (hf : Continuous fun u => f (seg ⟨a, p⟩ ⟨a, q⟩ u)) :
    pathint (seg ⟨a, p⟩ ⟨a, q⟩) (seg' ⟨a, p⟩ ⟨a, q⟩) f 0 1
      = I • ∫ y in p..q, f (a + y * I) := by
  rw [pathint_eq ((Ccont_iff _).2 (hf.mul (Ccont_seg' _ _)))]
  have e : ∀ u : ℝ, f (seg ⟨a, p⟩ ⟨a, q⟩ u) * seg' ⟨a, p⟩ ⟨a, q⟩ u
      = I • ((q - p) • f (a + ((p + (q - p) * u : ℝ) : ℂ) * I)) := by
    intro u
    have hs : seg ⟨a, p⟩ ⟨a, q⟩ u = a + ((p + (q - p) * u : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [seg, mul_comm]
    rw [hs, segv', Complex.real_smul, smul_eq_mul]
    have : (⟨0, q - p⟩ : ℂ) = I * ((q - p : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [this]; push_cast; ring
  simp_rw [e]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun y : ℝ => f (a + y * I)) (q - p) p
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  rw [← h, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  rfl

/-- `rect_winding` in the boundary form of mathlib's
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, `z = −U − iT`, `w = c + iT`,
    `f = (·)⁻¹`: the pole at `0` inside the rectangle gives `2πi` instead of `0`. -/
theorem rect_winding_boundary (c U T : ℝ) (Hc : 0 < c) (HU : 0 < U) (HT : 0 < T) :
    let z : ℂ := ⟨-U, -T⟩
    let w : ℂ := ⟨c, T⟩
    (∫ x : ℝ in z.re..w.re, (x + z.im * I)⁻¹) - (∫ x : ℝ in z.re..w.re, (x + w.im * I)⁻¹)
      + I • (∫ y : ℝ in z.im..w.im, (w.re + y * I)⁻¹)
      - I • (∫ y : ℝ in z.im..w.im, (z.re + y * I)⁻¹) = 2 * Real.pi * I := by
  intro z w
  have hU : -U ≠ 0 := by linarith
  have hT : -T ≠ 0 := by linarith
  simp only [z, w]
  rw [← hseg_eq_integral (fun z => z⁻¹) (-U) c (-T) (hseg_cont_inv _ _ _ hT),
    ← hseg_eq_integral (fun z => z⁻¹) (-U) c T (hseg_cont_inv _ _ _ HT.ne'),
    ← vseg_eq_integral (fun z => z⁻¹) c (-T) T (vseg_cont_inv _ _ _ Hc.ne'),
    ← vseg_eq_integral (fun z => z⁻¹) (-U) (-T) T (vseg_cont_inv _ _ _ hU),
    hseg_winding _ _ _ hT, hseg_winding _ _ _ HT.ne', vseg_winding _ _ _ Hc.ne',
    vseg_winding _ _ _ hU]
  have h1 := atan_compl (T / c) (div_pos HT Hc)
  have h2 := atan_compl (U / T) (div_pos HU HT)
  rw [inv_div] at h1 h2
  apply Complex.ext
  · simp
  · have e : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp
    rw [e]
    simp only [add_im, sub_im, neg_div, div_neg, neg_neg, Real.arctan_neg]
    rw [show T / U = (U / T)⁻¹ by rw [inv_div]] at *
    linarith

/-- The rectangle integral of `z⁻¹` equals `∮ z in C(0, r), z⁻¹` for every `r ≠ 0`. -/
theorem rect_winding_eq_circleIntegral (c U T r : ℝ) (Hc : 0 < c) (HU : 0 < U) (HT : 0 < T)
    (hr : r ≠ 0) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => z⁻¹) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-U, T⟩) (seg' ⟨c, T⟩ ⟨-U, T⟩) (fun z => z⁻¹) 0 1
      + (pathint (seg ⟨-U, T⟩ ⟨-U, -T⟩) (seg' ⟨-U, T⟩ ⟨-U, -T⟩) (fun z => z⁻¹) 0 1
      + pathint (seg ⟨-U, -T⟩ ⟨c, -T⟩) (seg' ⟨-U, -T⟩ ⟨c, -T⟩) (fun z => z⁻¹) 0 1))
      = ∮ z in C(0, r), z⁻¹ := by
  rw [rect_winding c U T Hc HU HT, CWinding.winding_circleIntegral r hr]
  apply Complex.ext <;> simp

end TDLean.Spectral.RectWinding

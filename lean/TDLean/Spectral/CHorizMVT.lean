/-
  TDLean.Spectral.CHorizMVT

  ORACLE: spectral-theory/CHorizMVT.v

  WHAT IS PROVED. All seven Rocq results: `|Re w|, |Im w| ≤ |w|`; a division bound;
  `(x + g i) + h = (x + h) + g i`; complex differentiability at `x + g i` gives real
  differentiability of `t ↦ Re f (t + g i)` and `t ↦ Im f (t + g i)` at `x` with derivatives
  `Re f'`, `Im f'` (`is_Cderiv_real_dir_Re/_Im`); and the horizontal mean-value estimate
  `horiz_mvt`: if `f` has derivative `fd` with `|fd| ≤ M` along the horizontal segment from
  `b + g i` to `a + g i`, then `|f(a + g i) - f(b + g i)| ≤ 2 (a - b) M`.

  MATHLIB IDENTIFICATIONS. `is_Cderiv ↔ HasDerivAt` (Holomorphic), `derivable_pt_lim ↔
  HasDerivAt` (CoqReals), `Cmod = ‖·‖`, `mkC x g = ⟨x, g⟩ = x + g I`. The directional
  derivatives are `HasDerivAt.comp_ofReal` followed by `reCLM`/`imCLM`. The mean-value
  estimate is mathlib's vector-valued `norm_image_sub_le_of_norm_deriv_le_segment'` applied
  to `t ↦ f (t + g i) : ℝ → ℂ`.

  FINDINGS. The factor `2` in `horiz_mvt` is an artifact of applying the real MVT to `Re`
  and `Im` separately: the sharp bound `|f(a + g i) - f(b + g i)| ≤ (a - b) M` holds
  (`horiz_mvt_sharp`; the mean-value inequality for vector-valued maps needs no single
  intermediate point), and `horiz_mvt` is derived from it. The hypothesis `0 ≤ M` is then
  unnecessary for the sharp form (it follows from the bound at any point of the segment).
  Otherwise all results are true as stated. Axioms: the standard three.
-/
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

namespace TDLean.Spectral.CHorizMVT

open Complex Set

/-! ## A. components are dominated by the modulus -/

/-- ORACLE: spectral-theory/CHorizMVT.v : Re_le_Cmod. -/
theorem Re_le_Cmod (w : ℂ) : |w.re| ≤ ‖w‖ := abs_re_le_norm w

/-- ORACLE: spectral-theory/CHorizMVT.v : Im_le_Cmod'. -/
theorem Im_le_Cmod' (w : ℂ) : |w.im| ≤ ‖w‖ := abs_im_le_norm w

/-- ORACLE: spectral-theory/CHorizMVT.v : abs_div_le. -/
theorem abs_div_le (A h e : ℝ) (hh : h ≠ 0) (hA : |A| ≤ e * |h|) : |A / h| ≤ e := by
  rw [abs_div]; exact (div_le_iff₀ (abs_pos.2 hh)).2 hA

/-- ORACLE: spectral-theory/CHorizMVT.v : shift_real. -/
theorem shift_real (x g h : ℝ) : (⟨x, g⟩ : ℂ) + (h : ℂ) = ⟨x + h, g⟩ := by
  apply Complex.ext <;> simp

/-! ## B. complex derivative ⟹ horizontal real derivative -/

/-- The horizontal line `t ↦ t + g i` through a point of differentiability. -/
theorem hasDerivAt_horiz {f : ℂ → ℂ} {x g : ℝ} {d : ℂ} (hd : HasDerivAt f d ⟨x, g⟩) :
    HasDerivAt (fun t : ℝ => f ⟨t, g⟩) d x := by
  have hl : HasDerivAt (fun w : ℂ => w + g * I) 1 (x : ℂ) := (hasDerivAt_id _).add_const _
  have hd' : HasDerivAt f d ((x : ℂ) + g * I) := by rwa [← mk_eq_add_mul_I]
  have := (hd'.comp (x : ℂ) hl).comp_ofReal
  simpa [← mk_eq_add_mul_I] using this

/-- ORACLE: spectral-theory/CHorizMVT.v : is_Cderiv_real_dir_Re. -/
theorem is_Cderiv_real_dir_Re (f : ℂ → ℂ) (x g : ℝ) (d : ℂ) (hd : HasDerivAt f d ⟨x, g⟩) :
    HasDerivAt (fun t : ℝ => (f ⟨t, g⟩).re) d.re x := by
  simpa using reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_horiz hd)

/-- ORACLE: spectral-theory/CHorizMVT.v : is_Cderiv_real_dir_Im. -/
theorem is_Cderiv_real_dir_Im (f : ℂ → ℂ) (x g : ℝ) (d : ℂ) (hd : HasDerivAt f d ⟨x, g⟩) :
    HasDerivAt (fun t : ℝ => (f ⟨t, g⟩).im) d.im x := by
  simpa using imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_horiz hd)

/-! ## C. the horizontal mean-value estimate -/

/-- Sharp form (not in Rocq): `|f(a + g i) - f(b + g i)| ≤ (a - b) M`. -/
theorem horiz_mvt_sharp (f fd : ℂ → ℂ) (b a g M : ℝ) (hba : b ≤ a)
    (hder : ∀ x, b ≤ x ∧ x ≤ a → HasDerivAt f (fd ⟨x, g⟩) ⟨x, g⟩)
    (hbd : ∀ x, b ≤ x ∧ x ≤ a → ‖fd ⟨x, g⟩‖ ≤ M) :
    ‖f ⟨a, g⟩ - f ⟨b, g⟩‖ ≤ (a - b) * M := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => f ⟨t, g⟩)
    (f' := fun t => fd ⟨t, g⟩) (C := M)
    (fun x hx => (hasDerivAt_horiz (hder x hx)).hasDerivWithinAt)
    (fun x hx => hbd x ⟨hx.1, hx.2.le⟩) a ⟨hba, le_rfl⟩
  simpa [mul_comm] using this

/-- ORACLE: spectral-theory/CHorizMVT.v : horiz_mvt.
`|f(a + g i) - f(b + g i)| ≤ 2 (a - b) M` when `|f'| ≤ M` on the horizontal segment
(the factor `2` is not needed: `horiz_mvt_sharp`). -/
theorem horiz_mvt (f fd : ℂ → ℂ) (b a g M : ℝ) (hba : b ≤ a) (hM : 0 ≤ M)
    (hder : ∀ x, b ≤ x ∧ x ≤ a → HasDerivAt f (fd ⟨x, g⟩) ⟨x, g⟩)
    (hbd : ∀ x, b ≤ x ∧ x ≤ a → ‖fd ⟨x, g⟩‖ ≤ M) :
    ‖f ⟨a, g⟩ - f ⟨b, g⟩‖ ≤ 2 * (a - b) * M := by
  have := horiz_mvt_sharp f fd b a g M hba hder hbd
  nlinarith [mul_nonneg (sub_nonneg.2 hba) hM]

end TDLean.Spectral.CHorizMVT

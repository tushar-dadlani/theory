/-
  TDLean.Spectral.NewmanGExt

  ORACLE: spectral-theory/NewmanGExt.v

  WHAT THE ROCQ FILE PROVES. Newman's transform written through the pole-cancelled
  `PhiMinusT` (`ZetaPoleCancel2`): `gext z = (PhiMinusT (z+1) − 1)·(z+1)⁻¹`.
  * `gext_holo`: holomorphic at `z` when `Re (z+1) > 0` and `BfnT (z+1) ≠ 0`;
  * `gext_at0`: holomorphic at `z = 0` (`BfnT 1 = 1`);
  * `gext_eq`: for `Re (z+1) > 1`, `gext z = (z+1)⁻¹ Φ(z+1) − z⁻¹` (`Φ = Σ Λ(n) n^{−s}`,
    `CVonMangoldtSeries.Phi`; Rocq's proof argument `H1` disappears);
  * `Csurj` (`c = ⟨Re c, Im c⟩`), `BfnT_ne0_re_ge1` (`BfnT s ≠ 0` on `Re s ≥ 1`: at `1`,
    for `Re s > 1` by the Euler product, on `Re s = 1` by ζ's non-vanishing on the line);
  * `gext_holo_re_ge0`: holomorphic at every `z` with `Re z ≥ 0`.
  All 6 Rocq results and the definition `gext` are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `gext_eq_gNewman`: on `Re z > −1`, `gext` is `TDLean.PNT.gNewman`, the `g` of the
    complete Newman proof of the PNT (`TDLean.PNT.*`); `gext_eq_laplace`: on `Re z > 0` it is
    the Laplace transform `∫_0^∞ (ψ(e^t)e^{−t} − 1) e^{−zt} dt` (`TDLean.PNT.gNewman_eq`).
  * `differentiableOn_gext`: `gext` is holomorphic on the open set `TDLean.PNT.gRegion`,
    which contains `Re z ≥ 0` (`rightHalfplane_subset_gRegion`) — the neighbourhood
    Newman's contour consumes. `gext_zero`: `gext 0 = −γ − 1` (Euler–Mascheroni).
  * `BfnT_ne0_re_ge1` is `TDLean.Zeta.zetaPoleFactor_ne_zero` (`BfnT = zetaPoleFactor` on
    `Re s > 0`, `BfnT_eq_zetaPoleFactor`).

  FINDINGS. All true as stated, none vacuous. "Holomorphic on a neighbourhood of the closed
  right half-plane" is pointwise holomorphy at each `Re z ≥ 0` (which already implies it on
  an open neighbourhood); the open set is made explicit by `differentiableOn_gext`. The file
  proves no contour estimate or Tauberian step; those are in `TDLean.Newman.*`/`TDLean.PNT.*`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaPoleCancel2
import TDLean.Spectral.ExplicitFormulaXiLogDeriv
import TDLean.Spectral.ZetaInvHolo
import TDLean.PNT.Region

namespace TDLean.Spectral.NewmanGExt

open Complex
open TDLean.Spectral.ZetaFn (zF)
open TDLean.Spectral.CVonMangoldtSeries (Phi)
open TDLean.Spectral.CZetaRegular6 (BfnT BfnT_at1 BfnT_eq)
open TDLean.Spectral.ZetaPoleCancel2 (PhiMinusT phi_minusT_holo phi_minusT_eq)

/-- ORACLE: spectral-theory/NewmanGExt.v : gext. `(PhiMinusT (z+1) − 1)·(z+1)⁻¹`. -/
noncomputable def gext (z : ℂ) : ℂ := (PhiMinusT (z + 1) - 1) * (z + 1)⁻¹

/-- ORACLE: spectral-theory/NewmanGExt.v : gext_holo.
Holomorphic wherever `PhiMinusT (· + 1)` is: `Re (z+1) > 0` and `BfnT (z+1) ≠ 0`. -/
theorem gext_holo (z : ℂ) (hRe : 0 < (z + 1).re) (hne : BfnT (z + 1) ≠ 0) :
    ∃ d, HasDerivAt gext d z := by
  have hz1 : z + 1 ≠ 0 := fun h => by rw [h] at hRe; simp at hRe
  obtain ⟨dP, hdP⟩ := phi_minusT_holo (z + 1) hRe hne
  have hP : HasDerivAt (fun u => PhiMinusT (u + 1)) dP z := by
    simpa using hdP.comp_add_const z 1
  have hI : HasDerivAt (fun u : ℂ => (u + 1)⁻¹) (-(1 : ℂ) / (z + 1) ^ 2) z := by
    simpa using ((hasDerivAt_id z).add_const (1 : ℂ)).inv hz1
  exact ⟨_, (hP.sub_const 1).mul hI⟩

/-- ORACLE: spectral-theory/NewmanGExt.v : gext_at0. Holomorphic at `z = 0` (`s = 1`). -/
theorem gext_at0 : ∃ d, HasDerivAt gext d 0 :=
  gext_holo 0 (by simp) (by rw [zero_add, BfnT_at1]; exact one_ne_zero)

/-- ORACLE: spectral-theory/NewmanGExt.v : gext_eq.
For `Re (z+1) > 1`: `gext z = (z+1)⁻¹ Φ(z+1) − z⁻¹`, `Φ = Σ Λ(n) n^{−s}`. -/
theorem gext_eq (z : ℂ) (H1 : 1 < (z + 1).re) :
    gext z = (z + 1)⁻¹ * Phi (z + 1) - z⁻¹ := by
  have HzRe : 0 < z.re := by simp at H1; linarith
  have Hz0 : z ≠ 0 := fun h => by rw [h] at HzRe; simp at HzRe
  have Hs0 : 0 < (z + 1).re := by linarith
  have Hs1 : 1 - (z + 1) ≠ 0 := by
    rw [show 1 - (z + 1) = -z by ring]; exact neg_ne_zero.2 Hz0
  have Hz1 : z + 1 ≠ 0 := fun h => by rw [h] at Hs0; simp at Hs0
  rw [gext, phi_minusT_eq (z + 1) Hs0 Hs1,
    ZetaPoleCancel.phi_minus_eq (z + 1) Hs0 Hs1 H1, show z + 1 - 1 = z by ring]
  field_simp
  ring

/-- ORACLE: spectral-theory/NewmanGExt.v : Csurj. -/
theorem Csurj (c : ℂ) : c = ⟨c.re, c.im⟩ := rfl

/-- `BfnT` is `TDLean.Zeta.zetaPoleFactor = 1 + (s − 1)·zetaDiffSum s` on `Re s > 0`. -/
theorem BfnT_eq_zetaPoleFactor (s : ℂ) (hs : 0 < s.re) :
    BfnT s = TDLean.Zeta.zetaPoleFactor s := by
  rw [CZetaRegular6.BfnT_eq_Breg s hs]; rfl

/-- ORACLE: spectral-theory/NewmanGExt.v : BfnT_ne0_re_ge1.
`BfnT s ≠ 0` on `Re s ≥ 1`: at `s = 1`, by the Euler product for `Re s > 1`, and by
non-vanishing of ζ on `Re s = 1`. -/
theorem BfnT_ne0_re_ge1 (s : ℂ) (hs : 1 ≤ s.re) : BfnT s ≠ 0 := by
  by_cases he : s = 1
  · rw [he, BfnT_at1]; exact one_ne_zero
  have H1 := ZetaPoleCancel2.ne_C1_sub s he
  rw [BfnT_eq s (by linarith) H1]
  refine mul_ne_zero (ZetaPoleCancel2.ne_C1_sub' s he) ?_
  rcases hs.lt_or_eq with hlt | heq
  · exact ExplicitFormulaXiLogDeriv.zF_ne0_gt1 s hlt
  · have hs' : s = ⟨1, s.im⟩ := by rw [Csurj s]; simp [← heq]
    have him : s.im ≠ 0 := fun h => he (by rw [hs', h]; rfl)
    rw [hs']; exact ZetaInvHolo.zF_line_nonzero _ him

/-- ORACLE: spectral-theory/NewmanGExt.v : gext_holo_re_ge0.
`gext` is holomorphic at every point of the closed right half-plane `Re z ≥ 0`. -/
theorem gext_holo_re_ge0 (z : ℂ) (hz : 0 ≤ z.re) : ∃ d, HasDerivAt gext d z :=
  gext_holo z (by simp; linarith) (BfnT_ne0_re_ge1 _ (by simp; linarith))

/-! ## Beyond Rocq: `gext` is Newman's `g` of `TDLean.PNT` -/

/-- **`gext` is `TDLean.PNT.gNewman`** on `Re z > −1` (the `g` of the complete Newman PNT). -/
theorem gext_eq_gNewman (z : ℂ) (hz : 0 < (z + 1).re) : gext z = TDLean.PNT.gNewman z := by
  rw [gext, TDLean.PNT.gNewman, ZetaPoleCancel2.PhiMinusT_eq_poleCancel _ hz,
    ZetaPoleCancel.poleCancel, TDLean.Zeta.PhiMinus, logDeriv_apply,
    (ZetaPoleCancel.hasDerivAt_poleFactor hz).deriv]
  simp only [div_eq_mul_inv]

/-- On `Re z > 0`, `gext` is the Laplace transform of Newman's `f(t) = ψ(e^t)e^{−t} − 1`. -/
theorem gext_eq_laplace (z : ℂ) (hz : 0 < z.re) :
    gext z = ∫ t in Set.Ioi (0 : ℝ), TDLean.PNT.fNewmanC t * Complex.exp (-z * (t : ℂ)) := by
  rw [gext_eq_gNewman z (by simp; linarith), TDLean.PNT.gNewman_eq hz]

/-- `gext` agrees with `gNewman` on the open set `gRegion`. -/
theorem gext_eqOn_gRegion : Set.EqOn gext TDLean.PNT.gNewman TDLean.PNT.gRegion :=
  fun _ hz => gext_eq_gNewman _ hz.1

/-- **`gext` is holomorphic on the open set `TDLean.PNT.gRegion ⊇ {Re z ≥ 0}`.** -/
theorem differentiableOn_gext : DifferentiableOn ℂ gext TDLean.PNT.gRegion :=
  TDLean.PNT.differentiableOn_gNewman.congr gext_eqOn_gRegion

/-- The closed right half-plane lies in the open set `gRegion`. -/
theorem rightHalfplane_subset_gRegion : {z : ℂ | 0 ≤ z.re} ⊆ TDLean.PNT.gRegion :=
  TDLean.PNT.rightHalfplane_subset_gRegion

/-- `gext 0 = −γ − 1`. -/
theorem gext_zero : gext 0 = -(Real.eulerMascheroniConstant : ℂ) - 1 := by
  rw [gext, zero_add, ZetaPoleCancel2.PhiMinusT_one]; simp

end TDLean.Spectral.NewmanGExt

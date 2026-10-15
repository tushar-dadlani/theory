/-
  TDLean.Spectral.RiemannXiEntire

  ORACLE: spectral-theory/RiemannXiEntire.v

  WHAT THE ROCQ FILE PROVES. With `TC` the entire θ-tail Mellin integral
  (`ThetaTailEntire.TC`) it defines, in an affine-combinator shape,
    `XiC z = ½ + ½ · z · (z − 1) · (TC z + TC (1 − z))`
  and proves: `XiC` is entire (`XiC_entire`, a chain of derivative rules from `TC_entire`),
  `XiC z = XiC (1 − z)` (`XiC_symmetric`, ring algebra), and on the real line
  `XiC s = ½ + ½ s (s − 1)(T s + T (1 − s))` (`XiC_agree`, from `TC_agree`).
  All 3 Rocq results and the definition `XiC` are ported with their names.

  TRANSCRIPTION. `HolomorphicOn F (fun _ => True)` is `Holomorphic.HolomorphicOn` (bridge
  `HolomorphicOn_iff`: every point is a point of complex differentiability); `RtoC` is the
  coercion `ℝ → ℂ`; `Cadd`, `Cmul`, `Copp`, `C0`, `C1` are `+ * - 0 1`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `XiC_eq_xi`: `XiC = TDLean.FE.xi`, the repository's Riemann `ξ` (via
    `ThetaTailEntire.TC_eq_mellinTail`), so `XiC` is `Differentiable ℂ` (`differentiable_XiC`).
  * `XiC_eq_completedZeta`: `XiC z = z(z − 1)/2 · Λ(z)` for `z ≠ 0, 1`
    (`Λ = TDLean.FE.completedZeta`), so it is `ξ` in Riemann's sense.
  * `XiC_eq_zero_iff`: the zeros of `XiC` are exactly the zeros of `Λ` (`XiC 0 = XiC 1 = ½`);
    every zero lies in the closed strip `0 ≤ Re z ≤ 1` (`XiC_zeros_in_strip`). Nothing here
    exhibits a zero or locates one on the critical line.

  FINDINGS. All true as stated, none vacuous. `XiC_symmetric` is pure algebra in `TC` (it
  would hold for any function in place of `TC`); the content that makes it ζ's functional
  equation is the identification `XiC = ξ` above. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.ThetaTailEntire
import TDLean.FE.Xi

namespace TDLean.Spectral.RiemannXiEntire

open Complex TDLean.Spectral.ThetaTailEntire
open TDLean.Spectral.MellinTail (T)

/-- ORACLE (definition): spectral-theory/RiemannXiEntire.v : XiC.
`½ + (0·z + ½)·(1·z + 0)·(1·z − 1)·(TC z + TC (−1·z + 1))`, the Rocq affine shape. -/
noncomputable def XiC (z : ℂ) : ℂ :=
  ((2⁻¹ : ℝ) : ℂ) + (0 * z + ((2⁻¹ : ℝ) : ℂ)) *
    ((1 * z + 0) * ((1 * z + -1) * (TC z + TC (-1 * z + 1))))

/-- `XiC z = ½ + ½ z (z − 1)(TC z + TC (1 − z))`. -/
theorem XiC_eq (z : ℂ) : XiC z = 1 / 2 + 1 / 2 * z * (z - 1) * (TC z + TC (1 - z)) := by
  rw [XiC, show -1 * z + 1 = 1 - z by ring]; push_cast; ring

/-- **`XiC` is the repository's Riemann `ξ`** (`TDLean.FE.xi`). -/
theorem XiC_eq_xi : XiC = TDLean.FE.xi := by
  funext z
  rw [XiC_eq, TDLean.FE.xi, TC_eq_mellinTail, TC_eq_mellinTail]
  ring

/-- `XiC` is entire (mathlib form). -/
theorem differentiable_XiC : Differentiable ℂ XiC := by
  rw [XiC_eq_xi]; exact TDLean.FE.differentiable_xi

/-- ORACLE: spectral-theory/RiemannXiEntire.v : XiC_entire.
`XiC` is complex-differentiable at every point. -/
theorem XiC_entire : Holomorphic.HolomorphicOn XiC fun _ => True :=
  (Holomorphic.HolomorphicOn_iff _ _).2 fun z _ => differentiable_XiC z

/-- ORACLE: spectral-theory/RiemannXiEntire.v : XiC_symmetric. `XiC z = XiC (1 − z)`. -/
theorem XiC_symmetric (z : ℂ) : XiC z = XiC (1 - z) := by
  rw [XiC_eq, XiC_eq, show (1 : ℂ) - (1 - z) = z by ring]; ring

/-- ORACLE: spectral-theory/RiemannXiEntire.v : XiC_agree.
On the real line `XiC s = ½ + ½ (s ((s − 1)(T s + T (1 − s))))`. -/
theorem XiC_agree (s : ℝ) :
    XiC (s : ℂ) = ((2⁻¹ + 2⁻¹ * (s * ((s - 1) * (T s + T (1 - s)))) : ℝ) : ℂ) := by
  rw [XiC_eq, show (1 : ℂ) - s = ((1 - s : ℝ) : ℂ) by push_cast; rfl, TC_agree, TC_agree]
  push_cast; ring

/-- Off `{0, 1}`, `XiC z = z(z − 1)/2 · Λ(z)` with `Λ = TDLean.FE.completedZeta`. -/
theorem XiC_eq_completedZeta {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    XiC z = z * (z - 1) / 2 * TDLean.FE.completedZeta z := by
  rw [XiC_eq_xi, TDLean.FE.xi_eq h0 h1]

/-- `XiC 0 = XiC 1 = ½`. -/
theorem XiC_zero_one : XiC 0 = 1 / 2 ∧ XiC 1 = 1 / 2 := by
  rw [XiC_eq_xi]; exact ⟨TDLean.FE.xi_zero, TDLean.FE.xi_one⟩

/-- The zeros of `XiC` are exactly the zeros of `Λ` (off the poles `0, 1` of `Λ`). -/
theorem XiC_eq_zero_iff {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    XiC z = 0 ↔ TDLean.FE.completedZeta z = 0 := by
  rw [XiC_eq_xi]; exact TDLean.FE.xi_eq_zero_iff h0 h1

/-- Every zero of `XiC` lies in the closed strip `0 ≤ Re z ≤ 1`. -/
theorem XiC_zeros_in_strip {z : ℂ} (h : XiC z = 0) : 0 ≤ z.re ∧ z.re ≤ 1 := by
  rw [XiC_eq_xi] at h; exact TDLean.FE.xi_zeros_in_strip h

end TDLean.Spectral.RiemannXiEntire

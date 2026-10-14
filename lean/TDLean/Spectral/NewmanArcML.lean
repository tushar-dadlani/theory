/-
  TDLean.Spectral.NewmanArcML

  ORACLE: spectral-theory/NewmanArcML.v

  WHAT IS PROVED. Both Rocq results, stated over mathlib's arc (`arc r = circleMap 0 r`,
  `arc' r = deriv (circleMap 0 r)`, `CPathIntegral.arc_eq_circleMap`):
  * `arc_ML`: if `‖f (circleMap 0 r u)‖ ≤ M` on `[a, b]` (`0 ≤ r`, `a ≤ b`), then
    `‖∫ u in a..b, f (circleMap 0 r u) * deriv (circleMap 0 r) u‖ ≤ 2 (M r)(b - a)`;
  * `newman_arc_ML`: a pointwise bound `4B/R²` on the right half-circle
    `u ∈ [-π/2, π/2]` gives `‖TDLean.Newman.arcIntegral f R (π/2)‖ ≤ 8πB/R`.
  `arc_ML_pathint` / `newman_arc_ML_pathint` are the Rocq statements literally, on
  `CPathIntegral.pathint (arc r) (arc' r)` with Rocq's continuity hypothesis.

  MATHLIB IDENTIFICATION. The integral is `intervalIntegral`; the right half-circle integral
  is the repository's `TDLean.Newman.arcIntegral f R (π/2)` (`pathint_arc_eq_arcIntegral`);
  `arc_ML_sharp` is `TDLean.Newman.norm_arcIntegral_le` /
  `intervalIntegral.norm_integral_le_of_norm_le_const`.

  FINDINGS. Both true. As everywhere in this layer the factor `2` is an artifact of the
  Rocq Re/Im split: sharp forms `arc_ML_sharp` (`M r (b - a)`) and `newman_arc_ML_sharp`
  (`4πB/R`). The Lean statements need no continuity of the integrand (the Lebesgue integral
  of a non-integrable function is `0`, and the bound still holds). Lean: `[propext,
  Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPathIntegral

namespace TDLean.Spectral.NewmanArcML

open Complex Real TDLean.Spectral.CPathIntegral TDLean.Spectral.CIntegral2

/-- The sharp ML bound on an arc. -/
theorem arc_ML_sharp (f : ℂ → ℂ) (r a b M : ℝ) (hr : 0 ≤ r) (hab : a ≤ b)
    (hbd : ∀ u, a ≤ u → u ≤ b → ‖f (circleMap 0 r u)‖ ≤ M) :
    ‖∫ u in a..b, f (circleMap 0 r u) * deriv (circleMap 0 r) u‖ ≤ M * r * (b - a) :=
  pathint_ML_sharp _ _ f a b (M * r) hab fun u h1 h2 => by
    rw [norm_mul, Cmod_arc' r u hr]
    exact mul_le_mul_of_nonneg_right (hbd u h1 h2) hr

/-- ORACLE: spectral-theory/NewmanArcML.v : arc_ML. The ML inequality on a circular arc
(Rocq factor `2`; sharp form `arc_ML_sharp`). -/
theorem arc_ML (f : ℂ → ℂ) (r a b M : ℝ) (hr : 0 ≤ r) (hab : a ≤ b)
    (hbd : ∀ u, a ≤ u → u ≤ b → ‖f (circleMap 0 r u)‖ ≤ M) :
    ‖∫ u in a..b, f (circleMap 0 r u) * deriv (circleMap 0 r) u‖ ≤ 2 * (M * r) * (b - a) := by
  have h := arc_ML_sharp f r a b M hr hab hbd
  have : 0 ≤ M * r * (b - a) := (norm_nonneg _).trans h
  linarith

/-- `arc_ML` on the Rocq `pathint (arc r) (arc' r)`, with Rocq's continuity hypothesis. -/
theorem arc_ML_pathint (f : ℂ → ℂ) (r a b M : ℝ)
    (hf : Continuous fun u => f (arc r u) * arc' r u) (hr : 0 ≤ r) (hab : a ≤ b)
    (hbd : ∀ u, a ≤ u → u ≤ b → ‖f (arc r u)‖ ≤ M) :
    ‖pathint (arc r) (arc' r) f a b‖ ≤ 2 * (M * r) * (b - a) := by
  rw [pathint_eq ((Ccont_iff _).2 hf), arc_eq_circleMap, arc'_eq_deriv_circleMap]
  exact arc_ML f r a b M hr hab (by simpa [arc_eq_circleMap] using hbd)

/-- The sharp right-half-circle bound `4πB/R`. -/
theorem newman_arc_ML_sharp (f : ℂ → ℂ) (R B : ℝ) (hR : 0 < R)
    (hbd : ∀ u, -(π / 2) ≤ u → u ≤ π / 2 → ‖f (circleMap 0 R u)‖ ≤ 4 * B / (R * R)) :
    ‖TDLean.Newman.arcIntegral f R (π / 2)‖ ≤ 4 * π * B / R := by
  have h := arc_ML_sharp f R (-(π / 2)) (π / 2) _ hR.le (by linarith [pi_pos]) hbd
  rw [TDLean.Newman.arcIntegral]
  simp only [mul_comm (deriv (circleMap 0 R) _)]
  calc _ ≤ _ := h
    _ = 4 * π * B / R := by field_simp; ring

/-- ORACLE: spectral-theory/NewmanArcML.v : newman_arc_ML. The `O(B/R)` right-half-circle
bound: `‖∫_{arc R, -π/2..π/2} f‖ ≤ 8πB/R` (sharp: `4πB/R`, `newman_arc_ML_sharp`). -/
theorem newman_arc_ML (f : ℂ → ℂ) (R B : ℝ) (hR : 0 < R)
    (hbd : ∀ u, -(π / 2) ≤ u → u ≤ π / 2 → ‖f (circleMap 0 R u)‖ ≤ 4 * B / (R * R)) :
    ‖TDLean.Newman.arcIntegral f R (π / 2)‖ ≤ 8 * π * B / R := by
  have h := newman_arc_ML_sharp f R B hR hbd
  have h0 : 0 ≤ 4 * π * B / R := (norm_nonneg _).trans h
  have : 8 * π * B / R = 2 * (4 * π * B / R) := by ring
  linarith

/-- `newman_arc_ML` on the Rocq `pathint`, with Rocq's continuity hypothesis. -/
theorem newman_arc_ML_pathint (f : ℂ → ℂ) (R B : ℝ)
    (hf : Continuous fun u => f (arc R u) * arc' R u) (hR : 0 < R)
    (hbd : ∀ u, -(π / 2) ≤ u → u ≤ π / 2 → ‖f (arc R u)‖ ≤ 4 * B / (R * R)) :
    ‖pathint (arc R) (arc' R) f (-(π / 2)) (π / 2)‖ ≤ 8 * π * B / R := by
  rw [pathint_arc_eq_arcIntegral R _ f hf]
  exact newman_arc_ML f R B hR (by simpa [arc_eq_circleMap] using hbd)

end TDLean.Spectral.NewmanArcML

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The Birch and Swinnerton-Dyer conjecture

The Clay statement (A. Wiles, *The Birch and Swinnerton-Dyer conjecture*): for an elliptic curve
`E` over `ℚ`, the Taylor expansion of `L(E, s)` at `s = 1` has the form `c (s − 1)^r + …` with
`c ≠ 0` and `r` the rank of `E(ℚ)`.

Everything below is built from mathlib's Weierstrass curves; mathlib has no L-function of an
elliptic curve, so it is defined here from point counts.

* `IsModelOf W E`: `W` has integer coefficients and is `ℚ`-isomorphic to `E` (mathlib's
  `VariableChange` action).
* `IsMinimalModel W E`: `W` is a model whose discriminant has minimal `p`-adic valuation among
  all integral models, at every prime simultaneously (a global minimal model; over `ℚ` it exists,
  by Tate's algorithm and class number one; not proved here).
* `pointCount W p = #Ẽ(𝔽_p)`: the projective points of the reduction mod `p`, counted literally,
  the point at infinity and a singular point included.
* `ap W p = p + 1 − #Ẽ(𝔽_p)`. Counting the singular point makes this one formula give the
  standard values at bad primes too: `1` (split multiplicative), `−1` (non-split), `0`
  (additive), since the nonsingular locus has `p − 1`, `p + 1`, `p` points.
* Local factors `(1 − a_p p^{−s} + 1_{p ∤ Δ} p^{1−2s})^{−1}`; `apk W p k` are the coefficients of
  their expansions, `an W n = Π_{pᵏ ‖ n} apk W p k`, and `L W s = Σ aₙ n^{−s}` (mathlib's
  `LSeries`), which converges for `Re s > 3/2` (Hasse).
* `BSDAt W E`: `L` extends to an entire function (true, by modularity: Wiles, Breuil–Conrad–
  Diamond–Taylor) whose order of vanishing at `1` equals `rank_ℤ E(ℚ)`. The order is mathlib's
  `analyticOrderAt`, the rank `Module.rank ℤ` of mathlib's group of rational points (finite by
  Mordell; not assumed).
* `BirchSwinnertonDyer`: for every elliptic curve over `ℚ` there is a global minimal model at
  which `BSDAt` holds.
  Written with `∃` so that a mistake in `IsMinimalModel` would make the statement false rather
  than vacuous.

Not formalised: the refined conjecture (the leading coefficient `c` in terms of the period,
regulator, Tamagawa numbers, torsion and the order of Ш).

Sanity: for the curve 11a1 (`y² + y = x³ − x² − 10x − 20`, conductor 11), the first coefficients
are those of `η(q)²η(q¹¹)² = q − 2q² − q³ + 2q⁴ + q⁵ + 2q⁶ − 2q⁷ − 2q⁹ − 2q¹⁰ + q¹¹ + …`
(`ap11_*`, by `decide`), the bad prime 11 included.
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve

/-- `W` is an integral model of `E`: some change of variables over `ℚ` takes `E` to `W`. -/
def IsModelOf (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ C : VariableChange ℚ, C • E = W.baseChange ℚ

/-- A global minimal model: minimal discriminant valuation at every prime. -/
def IsMinimalModel (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) : Prop :=
  IsModelOf W E ∧ ∀ W' : WeierstrassCurve ℤ, IsModelOf W' E →
    ∀ p : ℕ, p.Prime → padicValInt p W.Δ ≤ padicValInt p W'.Δ

/-- The Weierstrass equation of `W` reduced mod `p`, at an affine point. -/
def EqnModP (W : WeierstrassCurve ℤ) (p : ℕ) (xy : ZMod p × ZMod p) : Prop :=
  xy.2 ^ 2 + (W.a₁ : ZMod p) * xy.1 * xy.2 + (W.a₃ : ZMod p) * xy.2 =
    xy.1 ^ 3 + (W.a₂ : ZMod p) * xy.1 ^ 2 + (W.a₄ : ZMod p) * xy.1 + (W.a₆ : ZMod p)

instance (W : WeierstrassCurve ℤ) (p : ℕ) : DecidablePred (EqnModP W p) := fun _ => by
  unfold EqnModP; infer_instance

/-- `#Ẽ(𝔽_p)`: affine solutions mod `p` plus the point at infinity. -/
def pointCount (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter (EqnModP W p)).card + 1

/-- `a_p = p + 1 − #Ẽ(𝔽_p)`. -/
def ap (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) + 1 - (pointCount W p : ℤ)

/-- `1` at primes of good reduction (`p ∤ Δ`), `0` at bad ones. -/
def goodIndicator (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  if (p : ℤ) ∣ W.Δ then 0 else 1

/-- Coefficients of the local factor: `apk 0 = 1`, `apk 1 = a_p`,
`apk (k+2) = a_p · apk (k+1) − 1_{good} · p · apk k`. -/
def apk (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => if h : p = 0 then 0 else haveI : NeZero p := ⟨h⟩; ap W p
  | k + 2 => apk W p 1 * apk W p (k + 1) - goodIndicator W p * p * apk W p k

/-- `aₙ = Π_{pᵏ ‖ n} a_{pᵏ}`. -/
noncomputable def an (W : WeierstrassCurve ℤ) (n : ℕ) : ℤ :=
  n.factorization.prod fun p k => apk W p k

/-- `L(E, s) = Σ aₙ n^{−s}`. -/
noncomputable def L (W : WeierstrassCurve ℤ) (s : ℂ) : ℂ :=
  LSeries (fun n => (an W n : ℂ)) s

/-- BSD at a given model: `L` has an entire continuation, vanishing at `s = 1` to order exactly
`rank E(ℚ)`. -/
def BSDAt (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) ∧
    ∃ r : ℕ, Module.rank ℤ E.toAffine.Point = r ∧ analyticOrderAt F 1 = r

/-- **The Birch and Swinnerton-Dyer conjecture** (rank part, the Clay statement). -/
def BirchSwinnertonDyer : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E ∧ BSDAt W E

/-! ## Sanity: the curve 11a1 -/

/-- `y² + y = x³ − x² − 10x − 20`. -/
def W11 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

theorem ap11_2 : ap W11 2 = -2 := by decide
theorem ap11_3 : ap W11 3 = -1 := by decide
theorem ap11_5 : ap W11 5 = 1 := by decide
theorem ap11_7 : ap W11 7 = -2 := by decide
/-- The bad prime: split multiplicative reduction, `a₁₁ = 1`. -/
theorem ap11_11 : ap W11 11 = 1 := by decide
theorem disc11 : W11.Δ = -161051 := by decide
theorem disc11_eq : (-161051 : ℤ) = -(11 ^ 5) := by norm_num

end TDLean.Millennium.BSD

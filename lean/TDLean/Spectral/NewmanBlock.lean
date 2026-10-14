/-
  TDLean.Spectral.NewmanBlock

  ORACLE: spectral-theory/NewmanBlock.v

  WHAT IS PROVED. All four Rocq results, over mathlib:
  * `div_const_deriv`: `HasDerivAt (fun u ↦ c / u) (-c / (t t)) t` for `t ≠ 0`;
  * `cont_id`: the identity is continuous at every point;
  * `block_cont`: `t ↦ (λa - t)/(t t)` is continuous at every `x > 0`;
  * `block_int`: `∫ t in a..λa, (λa - t)/(t t) = λ - 1 - log λ` for `a > 0`, `λ ≥ 1`.
  `block_int_coq` is the Rocq statement literally: for every Rocq integrability witness
  `pr`, `RiemannInt pr = λ - 1 - log λ` (bridge `RiemannInt.RiemannInt_eq`).

  MATHLIB IDENTIFICATION. `derivable_pt_lim` = `HasDerivAt`, `continuity_pt` =
  `ContinuousAt`, `RiemannInt` = `intervalIntegral`, `ln` = `Real.log` on `(0, ∞)`
  (DICTIONARY). `block_int` is the repository's `NewmanTauber.block_integral` (which already
  proved the value for every `λ > 0`), restated with `t * t`.

  FINDINGS. All true. The hypothesis `1 ≤ λ` of `block_int` is stronger than needed: the
  value holds for every `λ > 0` (`block_int_pos`; for `λ < 1` the interval is reversed and
  both sides change sign consistently). Lean: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.NewmanTauber
import TDLean.Spectral.RiemannInt

namespace TDLean.Spectral.NewmanBlock

open Real

/-- ORACLE: spectral-theory/NewmanBlock.v : div_const_deriv. -/
theorem div_const_deriv (c t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun u => c / u) (-c / (t * t)) t := by
  have h := (hasDerivAt_inv ht).const_mul c
  convert h using 1
  field_simp

/-- ORACLE: spectral-theory/NewmanBlock.v : cont_id. -/
theorem cont_id (x : ℝ) : ContinuousAt (fun u : ℝ => u) x := continuousAt_id

/-- ORACLE: spectral-theory/NewmanBlock.v : block_cont. -/
theorem block_cont (a lam x : ℝ) (hx : 0 < x) :
    ContinuousAt (fun t => (lam * a - t) / (t * t)) x :=
  ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos hx hx).ne'

/-- The block value for every `λ > 0`. -/
theorem block_int_pos (a lam : ℝ) (ha : 0 < a) (hlam : 0 < lam) :
    ∫ t in a..(lam * a), (lam * a - t) / (t * t) = lam - 1 - log lam := by
  simpa [pow_two] using TDLean.Spectral.NewmanTauber.block_integral a lam ha hlam

/-- ORACLE: spectral-theory/NewmanBlock.v : block_int. The Tauberian block:
`∫_a^{λa} (λa - t)/t² dt = λ - 1 - log λ` (`1 ≤ λ`; true for all `λ > 0`, `block_int_pos`). -/
theorem block_int (a lam : ℝ) (ha : 0 < a) (hlam : 1 ≤ lam) :
    ∫ t in a..(lam * a), (lam * a - t) / (t * t) = lam - 1 - log lam :=
  block_int_pos a lam ha (by linarith)

/-- `block_int` with the Rocq Riemann integral and integrability witness, literally. -/
theorem block_int_coq (a lam : ℝ) (ha : 0 < a) (hlam : 1 ≤ lam)
    (pr : TDLean.Spectral.RiemannInt.Riemann_integrable
      (fun t => (lam * a - t) / (t * t)) a (lam * a)) :
    TDLean.Spectral.RiemannInt.RiemannInt pr = lam - 1 - log lam := by
  rw [TDLean.Spectral.RiemannInt.RiemannInt_eq]; exact block_int a lam ha hlam

end TDLean.Spectral.NewmanBlock

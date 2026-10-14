/-
  TDLean.Spectral.HeatFlowQ

  ORACLE: spectral-theory/HeatFlowQ.v

  What is proved. The rational version of `HeatFlow`: on `f : P3 → ℚ`, the Walsh transform
  `WHq` is additive, homogeneous, and turns translation by `a` into the character sign
  `χ(a, ·)`; hence it diagonalises the lazy bit-flip step (`step_diagonal`), `k` steps give
  `mu y ^ k` (`iterate_spectrum`), `mu 0 = 1`, `0 ≤ mu y ≤ 2/3` for `y ≠ 0`, and the DC
  coefficient is conserved. All 10 Rocq results are ported (Rocq's setoid `==` on `Q` is
  `=` on mathlib's `ℚ`).

  mathlib identifications.
  * Rocq's `Qpow q k` is `q ^ k` (`Qpow_eq`); `Qpow_one_base` is `one_pow`.
  * Casting to `ℝ` recovers `HeatFlow` exactly:
    `((WHq f y : ℚ) : ℝ) = HeatFlow.WHr (↑ ∘ f) y`
    (`cast_WHq`), `(mu y : ℝ) = HeatFlow.mu y` (`cast_mu`), and likewise for `step`,
    `iterate` (`cast_iterate`). The rational file is the real one restricted to `ℚ`.

  Findings.
  * The file omits the geometric decay bound `|WHq (iterate k f) y| ≤ (2/3)^k |WHq f y|`
    (`y ≠ 0`), saying it "needs a Qabs/Qpow monotonicity layer". It is true and proved here
    (`ac_decay`); with it `heatflowQ` extends to the full `HeatFlow.heat_equilibrium`
    content over `ℚ` (`heatflowQ_full`).
  * All Rocq statements are correct as stated.

  Axioms: `[propext, Classical.choice, Quot.sound]` (via mathlib's `ℚ` order and `ring`).
-/
import TDLean.Spectral.HeatFlow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic

namespace TDLean.Spectral.HeatFlowQ

open TDLean.Spectral.WalshHadamard

/-- ORACLE: spectral-theory/HeatFlowQ.v : RSigQ. -/
abbrev RSigQ := P3 → ℚ

/-- ORACLE: spectral-theory/HeatFlowQ.v : chrq. -/
def chrq (a y : P3) : ℚ := if dot a y then -1 else 1

/-- ORACLE: spectral-theory/HeatFlowQ.v : WHq. -/
def WHq (f : RSigQ) : RSigQ := fun y => (allP.map fun x => chrq x y * f x).sum

/-- ORACLE: spectral-theory/HeatFlowQ.v : e0. -/
def e0 : P3 := ⟨true, false, false⟩
/-- ORACLE: spectral-theory/HeatFlowQ.v : e1. -/
def e1 : P3 := ⟨false, true, false⟩
/-- ORACLE: spectral-theory/HeatFlowQ.v : e2. -/
def e2 : P3 := ⟨false, false, true⟩

/-- ORACLE: spectral-theory/HeatFlowQ.v : step. -/
def step (f : RSigQ) : RSigQ :=
  fun x => 1 / 2 * f x + 1 / 6 * (f (xor3 x e0) + f (xor3 x e1) + f (xor3 x e2))

/-- ORACLE: spectral-theory/HeatFlowQ.v : mu. -/
def mu (y : P3) : ℚ := 1 / 2 + 1 / 6 * (chrq e0 y + chrq e1 y + chrq e2 y)

/-- ORACLE: spectral-theory/HeatFlowQ.v : iterate. -/
def iterate : ℕ → RSigQ → RSigQ
  | 0, f => f
  | k + 1, f => step (iterate k f)

/-- ORACLE: spectral-theory/HeatFlowQ.v : Qpow. -/
def Qpow (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => q * Qpow q k

theorem Qpow_eq (q : ℚ) (k : ℕ) : Qpow q k = q ^ k := by
  induction k with
  | zero => simp [Qpow]
  | succ k ih => rw [Qpow, ih, pow_succ, mul_comm]

/-! ## Linearity and the shift rule -/

/-- ORACLE: spectral-theory/HeatFlowQ.v : WHq_scale. -/
theorem WHq_scale (a : ℚ) (f : RSigQ) (y : P3) :
    WHq (fun x => a * f x) y = a * WHq f y := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;> simp [WHq, chrq, dot, allP] <;> ring

/-- ORACLE: spectral-theory/HeatFlowQ.v : WHq_add. -/
theorem WHq_add (f g : RSigQ) (y : P3) :
    WHq (fun x => f x + g x) y = WHq f y + WHq g y := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;> simp [WHq, chrq, dot, allP] <;> ring

/-- ORACLE: spectral-theory/HeatFlowQ.v : WHq_shift. -/
theorem WHq_shift (a : P3) (f : RSigQ) (y : P3) :
    WHq (fun x => f (xor3 x a)) y = chrq a y * WHq f y := by
  rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [WHq, chrq, dot, xor3, allP] <;> ring

/-! ## Diagonalisation -/

/-- ORACLE: spectral-theory/HeatFlowQ.v : step_diagonal. -/
theorem step_diagonal (f : RSigQ) (y : P3) : WHq (step f) y = mu y * WHq f y := by
  unfold step mu
  rw [WHq_add (fun x => 1 / 2 * f x)
      (fun x => 1 / 6 * (f (xor3 x e0) + f (xor3 x e1) + f (xor3 x e2))),
    WHq_scale (1 / 2) f,
    WHq_scale (1 / 6) (fun x => f (xor3 x e0) + f (xor3 x e1) + f (xor3 x e2)),
    WHq_add (fun x => f (xor3 x e0) + f (xor3 x e1)) (fun x => f (xor3 x e2)),
    WHq_add (fun x => f (xor3 x e0)) (fun x => f (xor3 x e1)),
    WHq_shift e0 f, WHq_shift e1 f, WHq_shift e2 f]
  ring

/-- ORACLE: spectral-theory/HeatFlowQ.v : iterate_spectrum. -/
theorem iterate_spectrum (k : ℕ) (f : RSigQ) (y : P3) :
    WHq (iterate k f) y = Qpow (mu y) k * WHq f y := by
  induction k with
  | zero => simp [iterate, Qpow]
  | succ k ih => rw [iterate, step_diagonal, ih, Qpow]; ring

/-! ## The spectrum -/

/-- ORACLE: spectral-theory/HeatFlowQ.v : mu_zero. -/
theorem mu_zero : mu zero3 = 1 := by
  simp [mu, chrq, dot, e0, e1, e2, zero3]; norm_num

/-- ORACLE: spectral-theory/HeatFlowQ.v : mu_bound. -/
theorem mu_bound (y : P3) (hy : y ≠ zero3) : 0 ≤ mu y ∧ mu y ≤ 2 / 3 := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    first
    | exact absurd rfl hy
    | (simp [mu, chrq, dot, e0, e1, e2]; norm_num)

/-- ORACLE: spectral-theory/HeatFlowQ.v : Qpow_one_base. -/
theorem Qpow_one_base (a : ℚ) (k : ℕ) (ha : a = 1) : Qpow a k = 1 := by
  rw [Qpow_eq, ha, one_pow]

/-- ORACLE: spectral-theory/HeatFlowQ.v : dc_preserved. -/
theorem dc_preserved (k : ℕ) (f : RSigQ) : WHq (iterate k f) zero3 = WHq f zero3 := by
  rw [iterate_spectrum, Qpow_one_base _ k mu_zero, one_mul]

/-- ORACLE: spectral-theory/HeatFlowQ.v : heatflowQ. -/
theorem heatflowQ :
    (∀ f y, WHq (step f) y = mu y * WHq f y) ∧
    (∀ k f y, WHq (iterate k f) y = Qpow (mu y) k * WHq f y) ∧
    mu zero3 = 1 ∧
    (∀ y, y ≠ zero3 → 0 ≤ mu y ∧ mu y ≤ 2 / 3) ∧
    (∀ k f, WHq (iterate k f) zero3 = WHq f zero3) :=
  ⟨step_diagonal, iterate_spectrum, mu_zero, mu_bound, dc_preserved⟩

/-! ## The omitted decay bound -/

/-- The geometric decay the Rocq file omits: every non-DC mode is damped by `(2/3)^k`. -/
theorem ac_decay (k : ℕ) (f : RSigQ) (y : P3) (hy : y ≠ zero3) :
    |WHq (iterate k f) y| ≤ (2 / 3) ^ k * |WHq f y| := by
  obtain ⟨h0, h1⟩ := mu_bound y hy
  rw [iterate_spectrum, Qpow_eq, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 k) (abs_nonneg _)

/-- `heatflowQ` together with the decay bound. -/
theorem heatflowQ_full :
    (∀ f y, WHq (step f) y = mu y * WHq f y) ∧
    (∀ k f, WHq (iterate k f) zero3 = WHq f zero3) ∧
    (∀ k f y, y ≠ zero3 → |WHq (iterate k f) y| ≤ (2 / 3) ^ k * |WHq f y|) :=
  ⟨step_diagonal, dc_preserved, ac_decay⟩

/-! ## The real version is the rational one, cast -/

theorem cast_chrq (a y : P3) : ((chrq a y : ℚ) : ℝ) = HeatFlow.chr a y := by
  unfold chrq HeatFlow.chr; split <;> simp

theorem cast_WHq (f : RSigQ) (y : P3) :
    ((WHq f y : ℚ) : ℝ) = HeatFlow.WHr (fun x => (f x : ℝ)) y := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [WHq, HeatFlow.WHr, chrq, HeatFlow.chr, dot, allP]

theorem cast_mu (y : P3) : ((mu y : ℚ) : ℝ) = HeatFlow.mu y := by
  simp only [mu, HeatFlow.mu, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, cast_chrq]
  simp [e0, e1, HeatFlow.e0, HeatFlow.e1, e2, HeatFlow.e2]

theorem cast_step (f : RSigQ) (x : P3) :
    ((step f x : ℚ) : ℝ) = HeatFlow.step (fun x => (f x : ℝ)) x := by
  simp [step, HeatFlow.step, e0, e1, e2, HeatFlow.e0, HeatFlow.e1, HeatFlow.e2]

theorem cast_iterate (k : ℕ) (f : RSigQ) (x : P3) :
    ((iterate k f x : ℚ) : ℝ) = HeatFlow.iterate k (fun x => (f x : ℝ)) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterate, HeatFlow.iterate, cast_step]
    congr 1; funext z; exact ih z

end TDLean.Spectral.HeatFlowQ

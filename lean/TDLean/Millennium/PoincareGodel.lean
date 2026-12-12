/-
  TDLean.Millennium.PoincareGodel -- `poincare_godel_space.v`: two inconsistencies, and the true
  version of its "template" lemma.

  ORACLE: millennium-problems/poincare_godel_space.v (perelman_theorem,
          topology_cannot_prove_poincare, GodelianStructure, is_solvable, has_monotone_entropy,
          fixed_point_is_minimum, has_unique_fixed_point, template_from_poincare)

  The file axiomatizes 3-manifolds, `S³`, simple connectivity, homeomorphism, metrics, Ricci flow
  and Perelman's `W` as uninterpreted `Parameter`s (so `poincare_statement` is not the Poincaré
  conjecture; the faithful one is `TDLean.Millennium.Poincare3`), then:

  * **asserts Poincaré and its unprovability together**: `Axiom perelman_theorem :
    poincare_statement` (`:62`) and `Axiom topology_cannot_prove_poincare : ¬ (∃ _ :
    poincare_statement, True)` (`:386`). Together they prove `False`
    (`perelman_and_unprovability_inconsistent`): "cannot be proved with topological tools" is a
    meta-statement, and stated inside the theory it is just `¬ poincare_statement`.
  * **Admits a false lemma** `template_from_poincare` (`:339`): monotone entropy, minimum at the
    fixed point, and convergence of each orbit do not give the *uniform* convergence
    `is_solvable` asks for. Counterexample (`template_from_poincare_false`): objects `ℝ`,
    entropy `x²`, fixed point `0`, flow `x e^{−t}`; for `ε = 1` and any time `t` the object
    `2eᵗ` still has entropy `4`. True for finitely many objects (`template_finite`).

  The six "problem coordinates" are axioms fixing constants, and the headline theorems
  (`poincare_validates_GHS`, `poincare_solved`, …) are `position = 0` by definition.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace TDLean.Millennium.PoincareGodel

open Real

/-- ORACLE: poincare_godel_space.v : perelman_theorem, topology_cannot_prove_poincare -- the two
  axioms are jointly inconsistent, whatever `poincare_statement` is. -/
theorem perelman_and_unprovability_inconsistent (P : Prop) : ¬ (P ∧ ¬ ∃ _ : P, True) :=
  fun ⟨hp, hn⟩ => hn ⟨hp, trivial⟩

/-- ORACLE: poincare_godel_space.v : GodelianStructure, verbatim over ℝ. -/
structure GodelianStructure where
  ObjectSpace : Type
  entropy : ObjectSpace → ℝ
  fixedPoint : ObjectSpace
  flow : ObjectSpace → ℝ → ObjectSpace
  gapStatement : Prop
  position : ℝ
  position_valid : 0 ≤ position ∧ position ≤ 1

variable (g : GodelianStructure)

/-- ORACLE: poincare_godel_space.v : is_solvable. -/
def IsSolvable : Prop :=
  ∃ T : ℝ, T > 0 ∧ ∀ ε : ℝ, ε > 0 → ∃ t : ℝ, t ≥ T ∧
    ∀ x : g.ObjectSpace, g.entropy (g.flow x t) ≤ g.entropy g.fixedPoint + ε

/-- ORACLE: poincare_godel_space.v : has_monotone_entropy. -/
def HasMonotoneEntropy : Prop :=
  ∀ (x : g.ObjectSpace) (t₁ t₂ : ℝ), t₁ ≤ t₂ → g.entropy (g.flow x t₂) ≤ g.entropy (g.flow x t₁)

/-- ORACLE: poincare_godel_space.v : fixed_point_is_minimum. -/
def FixedPointIsMinimum : Prop := ∀ x : g.ObjectSpace, g.entropy g.fixedPoint ≤ g.entropy x

/-- ORACLE: poincare_godel_space.v : has_unique_fixed_point -- per-object convergence. -/
def HasUniqueFixedPoint : Prop :=
  ∀ x : g.ObjectSpace, HasMonotoneEntropy g → FixedPointIsMinimum g →
    ∀ ε : ℝ, ε > 0 → ∃ T : ℝ, ∀ t : ℝ, t ≥ T →
      g.entropy (g.flow x t) ≤ g.entropy g.fixedPoint + ε

/-- The counterexample: entropy `x²` on ℝ, flow `x e^{−t}`. -/
@[reducible] noncomputable def expDecay : GodelianStructure where
  ObjectSpace := ℝ
  entropy x := x ^ 2
  fixedPoint := 0
  flow x t := x * exp (-t)
  gapStatement := True
  position := 0
  position_valid := ⟨le_rfl, zero_le_one⟩

theorem expDecay_monotone : HasMonotoneEntropy expDecay := by
  intro (x : ℝ) t₁ t₂ h
  show (x * exp (-t₂)) ^ 2 ≤ (x * exp (-t₁)) ^ 2
  rw [mul_pow, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
  have h1 : exp (-t₂) ≤ exp (-t₁) := exp_le_exp.2 (by linarith)
  exact pow_le_pow_left₀ (exp_pos _).le h1 2

theorem expDecay_min : FixedPointIsMinimum expDecay := fun (x : ℝ) => by
  show (0 : ℝ) ^ 2 ≤ x ^ 2; rw [zero_pow two_ne_zero]; exact sq_nonneg x

theorem expDecay_converges : HasUniqueFixedPoint expDecay := by
  intro (x : ℝ) _ _ ε hε
  -- (x e^{−t})² = x² e^{−2t} → 0
  have ht : Filter.Tendsto (fun t => (x * exp (-t)) ^ 2) Filter.atTop (nhds 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.const_mul x).pow 2
    simpa using this
  obtain ⟨T, hT⟩ :=
    Filter.eventually_atTop.1 (ht.eventually (ge_mem_nhds (show (0 : ℝ) < ε from hε)))
  refine ⟨T, fun t htT => ?_⟩
  show (x * exp (-t)) ^ 2 ≤ (0 : ℝ) ^ 2 + ε
  rw [zero_pow two_ne_zero, zero_add]; exact hT t htT

theorem expDecay_not_solvable : ¬ IsSolvable expDecay := by
  rintro ⟨T, -, h⟩
  obtain ⟨t, -, ht⟩ := h 1 one_pos
  have := ht (show expDecay.ObjectSpace from (2 * exp t : ℝ))
  change (2 * exp t * exp (-t)) ^ 2 ≤ (0 : ℝ) ^ 2 + 1 at this
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero] at this
  norm_num at this

/-- ORACLE: poincare_godel_space.v : template_from_poincare -- Admitted there, and **false**:
  per-orbit convergence does not give uniform convergence. The Rocq file's context is therefore
  inconsistent a second time. -/
theorem template_from_poincare_false :
    ¬ ∀ g : GodelianStructure, HasMonotoneEntropy g → FixedPointIsMinimum g →
      HasUniqueFixedPoint g → IsSolvable g :=
  fun h => expDecay_not_solvable (h _ expDecay_monotone expDecay_min expDecay_converges)

/-- The true version: with finitely many objects, per-object convergence is uniform. -/
theorem template_finite [Fintype g.ObjectSpace] (hm : HasMonotoneEntropy g)
    (hmin : FixedPointIsMinimum g) (hu : HasUniqueFixedPoint g) : IsSolvable g := by
  classical
  refine ⟨1, one_pos, fun ε hε => ?_⟩
  choose T hT using fun x => hu x hm hmin ε hε
  refine ⟨1 + ∑ x, |T x|, ?_, fun x => hT x _ ?_⟩
  · have : 0 ≤ ∑ x, |T x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h1 : |T x| ≤ ∑ y, |T y| :=
      Finset.single_le_sum (f := fun y => |T y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have h2 := le_abs_self (T x)
    linarith

end TDLean.Millennium.PoincareGodel

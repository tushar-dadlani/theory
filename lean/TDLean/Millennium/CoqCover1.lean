/-
  TDLean.Millennium.CoqCover1 -- unnamed results of `millennium-problems/` built on the
  `FormalSystem` tower (phase 2 of the Coq migration).

  Files: `BirchSD.v`, `EulerZeta.v`, `HodgeConjecture.v`, `Poincare.v`,
  `RiemannContradictions.v`. All five use the `FormalSystem` / `tower_step` / `tower_limit` of
  `packages/Stratum/TowerConstruction.v` (`EulerZeta.v` and `RiemannContradictions.v` re-declare
  it verbatim), already in Lean as `Millennium.TowerCollapse`. Every result here is a statement
  about that tower, which is constant after one step (`TowerCollapse.tower_domain`,
  `step_kernel_empty`), and whose limit has empty kernel **by definition**.

  **None of these results is about BSD, the Riemann zeta function, Hodge theory or 3-manifolds.**
  `BirchSD.v`'s "rank" and "L-function non-vanishing" are one definition under two names;
  `EulerZeta.v` contains no `ζ`, no prime enters any proof, and its "RH" is the definitional empty
  kernel plus `s = 1 - s → s = 1/2`; `HodgeConjecture.v`'s "Hodge conjecture" is the unfolding of
  `tower_limit`'s domain (an `∃ n`); `Poincare.v`'s "Poincaré conjecture" is `kernel ⊆ domain`;
  `RiemannContradictions.v`'s unique "contradiction" is the point `0`, where `0 < x ≤ 1` and
  `0 ≤ x ≤ 1` differ. The faithful statements are `TDLean.Millennium.{RH, BSD, Hodge, Poincare}`;
  nothing here touches them.

  Tier L1 or below (`propext`, `Classical.choice`, `Quot.sound`), as the rest of `Millennium`.
-/
import TDLean.Millennium.TowerCollapse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TDLean.Millennium.CoqCover1

open TDLean.Millennium.TowerCollapse

/-! ### `BirchSD.v` -/

/-- `BirchSD.v : rank_zero` (also its `L_nonvanishing`, which is defined as `rank_zero`). -/
def RankZero (F : FormalSystem) : Prop := ∀ p, ¬ F.kernel p

/-- `BirchSD.v : rank_positive` (also its `L_vanishes`, defined as `rank_positive`). -/
def RankPositive (F : FormalSystem) : Prop := ∃ p, F.kernel p

/-- **Not BSD.** In `BirchSD.v`, `L_nonvanishing := rank_zero` and `L_vanishes := rank_positive`,
  so `BSD_RANK_ZERO`, `BSD_RANK_POSITIVE` and `BSD_IDENTITY` are `A ↔ A`; `BSD_AT_FIXED_POINT`
  returns its hypothesis twice; `BSD_FROM_TOWER` is the definitional empty kernel of
  `tower_limit`. `kernel_shrinks` is `kernel(n+1) ⊆ kernel(n)` (true, and in fact
  `kernel(n+1) = ∅`: `TowerCollapse.tower_kernel_empty`). `BSD_COMPLETE` is the conjunction.
  ORACLE: millennium-problems/BirchSD.v : BSD_RANK_ZERO BSD_RANK_POSITIVE BSD_IDENTITY BSD_AT_FIXED_POINT BSD_FROM_TOWER kernel_shrinks BSD_COMPLETE -/
theorem birchSD_facts :
    (∀ F, RankZero F ↔ RankZero F) ∧ (∀ F, RankPositive F ↔ RankPositive F) ∧
    (∀ F₀, RankZero (towerLimit F₀) → RankZero (towerLimit F₀) ∧ RankZero (towerLimit F₀)) ∧
    (∀ F₀, RankZero (towerLimit F₀) ∧ RankZero (towerLimit F₀)) ∧
    (∀ F₀ n p, (tower F₀ (n + 1)).kernel p → (tower F₀ n).kernel p) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ h => ⟨h, h⟩,
    fun _ => ⟨fun _ h => h, fun _ h => h⟩, fun _ _ _ h => h.1⟩

/-! ### `EulerZeta.v` -/

/-- `EulerZeta.v : zeta_euler_F0` (also `euler_F0`): domain everything, kernel `p > 0`. -/
def zetaEulerF0 : FormalSystem where
  domain _ := True
  kernel p := p > 0
  kernel_in_domain _ _ := trivial

/-- **No ζ occurs.** `euler_k_in_d_0` is `A → B ∨ A`; `euler_limit_kernel_empty` is the
  definitional empty kernel of `tower_limit`; `euler_everything_in_domain` holds because the
  starting domain is already everything; `zeta_has_no_zeros` ignores its (excluded-middle)
  hypothesis and is again the definitional empty kernel. `RIEMANN_HYPOTHESIS_EULER` is the
  conjunction of these with `s = 1 - s → s = 1/2` over ℚ (here over any field of characteristic
  `≠ 2`, stated over ℚ). None of the file's prime axioms is used (the file says so itself).
  ORACLE: millennium-problems/EulerZeta.v : euler_k_in_d_0 euler_limit_kernel_empty euler_everything_in_domain RIEMANN_HYPOTHESIS_EULER zeta_has_no_zeros reflection_fixed_point -/
theorem eulerZeta_facts :
    (∀ p : ℕ, p > 0 → p = 0 ∨ p > 0) ∧
    (∀ p, ¬ (towerLimit zetaEulerF0).kernel p) ∧
    (∀ p, (towerLimit zetaEulerF0).domain p) ∧
    (∀ s : ℚ, s = 1 - s → s = 1 / 2) ∧
    (∀ F₀ p, ((towerLimit F₀).domain p ∨ ¬ (towerLimit F₀).domain p) →
      ¬ (towerLimit F₀).kernel p) := by
  refine ⟨fun _ h => Or.inr h, fun _ h => h, fun _ => ⟨0, trivial⟩, fun s h => ?_,
    fun _ _ _ h => h⟩
  linarith

/-! ### `HodgeConjecture.v` -/

/-- `HodgeConjecture.v : cohomology_class` (empty: `TowerCollapse.cohomology_class_empty`). -/
def CohomologyClass (F₀ : FormalSystem) (n p : ℕ) : Prop :=
  (tower F₀ (n + 1)).domain p ∧ ¬ (tower F₀ n).domain p

/-- `HodgeConjecture.v : is_algebraic`. -/
def IsAlgebraic (F₀ : FormalSystem) (p : ℕ) : Prop := ∃ n, (tower F₀ n).domain p

/-- **Not the Hodge conjecture.** `towerLimit`'s domain is *defined* as `∃ n, (tower F₀ n).domain
  p`, which is `is_algebraic`: `HODGE_CONJECTURE`, `algebraic_in_limit` and `HODGE_EQUIVALENCE`
  are that definition read both ways (the file says "There is nothing to prove"). The
  "cohomology classes" of `cohomology_has_witness` do not exist
  (`TowerCollapse.cohomology_class_empty`); its statement is still true.
  ORACLE: millennium-problems/HodgeConjecture.v : cohomology_has_witness HODGE_CONJECTURE algebraic_in_limit HODGE_EQUIVALENCE -/
theorem hodgeConjecture_facts :
    (∀ F₀ n p, CohomologyClass F₀ n p → IsAlgebraic F₀ p) ∧
    (∀ F₀ p, (towerLimit F₀).domain p ↔ IsAlgebraic F₀ p) :=
  ⟨fun _ n _ h => ⟨n + 1, h.1⟩, fun _ _ => Iff.rfl⟩

/-! ### `Poincare.v` -/

/-- `Poincare.v : simply_connected` (holds of every system: `TowerCollapse.simply_connected_all`). -/
def SimplyConnected (F : FormalSystem) : Prop := ∀ p, F.kernel p → (towerStep F).domain p

/-- `Poincare.v : is_sphere`: empty kernel. -/
def IsSphere (F : FormalSystem) : Prop := ∀ p, ¬ F.kernel p

/-- **Not the Poincaré conjecture.** Every `FormalSystem` is "simply connected"; "`tower_step F` is
  a sphere" holds for every `F` (`step_kernel_empty`, i.e. `kernel ⊆ domain`), so
  `POINCARE_CONJECTURE`'s hypotheses (including `closed_manifold := True`) are unused, and here are
  dropped. `POINCARE_LIMIT` / `CONVERGENCE_TO_SPHERE` are the definitional empty kernel of
  `tower_limit`; `RICCI_FLOW_IS_TOWER` and `SURGERY_IS_DIAGONAL` (the same statement) are
  `kernel(n) ⊆ domain(n+1)`, the `∨`-introduction in `tower_step`; `PERELMAN` is the conjunction.
  No manifold, metric or Ricci flow occurs.
  ORACLE: millennium-problems/Poincare.v : simply_connected_kernel_ascends tower_step_resolves_kernel POINCARE_CONJECTURE POINCARE_LIMIT RICCI_FLOW_IS_TOWER SURGERY_IS_DIAGONAL CONVERGENCE_TO_SPHERE PERELMAN -/
theorem poincare_facts :
    (∀ F p, SimplyConnected F → F.kernel p → (towerStep F).domain p) ∧
    (∀ F, IsSphere (towerStep F)) ∧
    (∀ F, SimplyConnected F) ∧
    (∀ F₀, IsSphere (towerLimit F₀)) ∧
    (∀ F₀ n p, (tower F₀ n).kernel p → (tower F₀ (n + 1)).domain p) :=
  ⟨fun _ p h hk => h p hk, fun F p => step_kernel_empty F p, fun F p h => simply_connected_all F p h,
    fun _ _ h => h, fun _ _ _ h => Or.inr h⟩

/-! ### `RiemannContradictions.v` -/

/-- `number-systems/GeometryInterval.v : affine_interval`, `(0, 1]`. -/
def AffineInterval (x : ℝ) : Prop := 0 < x ∧ x ≤ 1

/-- `number-systems/GeometryInterval.v : projective_interval`, `[0, 1]`. -/
def ProjectiveInterval (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

/-- `RiemannContradictions.v : is_contradiction`: the two intervals disagree at `x`. -/
def IsContradiction (x : ℝ) : Prop := ¬ (AffineInterval x ↔ ProjectiveInterval x)

theorem isContradiction_iff (x : ℝ) : IsContradiction x ↔ x = 0 := by
  unfold IsContradiction AffineInterval ProjectiveInterval
  constructor
  · intro h
    by_contra hx
    apply h
    constructor
    · exact fun ⟨a, b⟩ => ⟨le_of_lt a, b⟩
    · exact fun ⟨a, b⟩ => ⟨lt_of_le_of_ne a (Ne.symm hx), b⟩
  · rintro rfl h
    have := (h.2 ⟨le_refl 0, zero_le_one⟩).1
    exact lt_irrefl 0 this

/-- **Not about the Riemann hypothesis or Riemannian manifolds.** The "unique contradiction" is the
  point `0`, the only point where `0 < x ≤ 1` and `0 ≤ x ≤ 1` differ (`isContradiction_iff`);
  `manifold_holds` is the same fact as an inequality of propositions. The "category" half is the
  `FormalSystem` tower again (re-declared verbatim, with `Nat.iter` for `tower`):
  `step_absorbs_contradiction` is `∨`-introduction, `contradictions_contained` is the record field
  `kernel_in_domain`, `every_contradiction_resolves` takes `n = 1`, `limit_contradiction_free` and
  `category_resolves` are the definitional empty kernel of the limit. No morphisms or category
  structure are defined. `RIEMANNIAN_MANIFOLD_IS_CATEGORY_OF_CONTRADICTIONS` is the conjunction.
  ORACLE: millennium-problems/RiemannContradictions.v : vanishing_point_is_contradiction interior_no_contradiction unique_contradiction step_absorbs_contradiction contradictions_contained every_contradiction_resolves limit_contradiction_free manifold_holds category_resolves RIEMANNIAN_MANIFOLD_IS_CATEGORY_OF_CONTRADICTIONS -/
theorem riemannContradictions_facts :
    IsContradiction 0 ∧ (∀ x, x ≠ 0 → ¬ IsContradiction x) ∧ (∃! x, IsContradiction x) ∧
    AffineInterval 0 ≠ ProjectiveInterval 0 ∧
    (∀ F p, F.kernel p → (towerStep F).domain p) ∧
    (∀ (F : FormalSystem) p, F.kernel p → F.domain p) ∧
    (∀ F₀ p, F₀.kernel p → (towerLimit F₀).domain p) ∧
    (∀ F₀ p, ¬ (towerLimit F₀).kernel p) := by
  refine ⟨(isContradiction_iff 0).2 rfl, fun x hx h => hx ((isContradiction_iff x).1 h),
    ⟨0, (isContradiction_iff 0).2 rfl, fun y hy => (isContradiction_iff y).1 hy⟩, ?_,
    fun _ _ h => Or.inr h, fun F p h => F.kernel_in_domain p h,
    fun F₀ p h => ⟨1, Or.inr h⟩, fun _ _ h => h⟩
  intro h
  have h0 : ProjectiveInterval 0 := ⟨le_refl 0, zero_le_one⟩
  rw [← h] at h0
  exact lt_irrefl 0 h0.1

end TDLean.Millennium.CoqCover1

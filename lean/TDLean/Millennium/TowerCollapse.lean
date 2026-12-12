/-
  TDLean.Millennium.TowerCollapse -- the "tower" behind half of the millennium and geometry files
  is constant after one step.

  ORACLE: millennium-problems/BirchSD.v (rank_positive, BSD_COMPLETE),
          millennium-problems/HodgeConjecture.v (cohomology_class, HODGE_CONJECTURE),
          millennium-problems/Poincare.v (POINCARE_CONJECTURE, simply_connected),
          millennium-problems/EulerZeta.v (RIEMANN_HYPOTHESIS_EULER),
          geometry-metric/ManifoldCompleteness.v (EPISTEMIC_COMPLETENESS),
          geometry-metric/hilbert_space_filling.v (ML_IS_HILBERT_COMPLETION)

  `packages/Stratum/TowerConstruction.v` defines a `FormalSystem` as two predicates on ℕ with
  `kernel ⊆ domain` (a record field), `tower_step F = (domain ∪ kernel, kernel \ domain)` and
  `tower_limit` with kernel `fun _ => False` by definition. Because `kernel ⊆ domain`:

  * `kernel \ domain = ∅`: every step after the first has **empty kernel** (`step_kernel_empty`);
  * `domain ∪ kernel = domain`: the **domain never changes** (`tower_domain`), so the limit's domain
    is the starting domain (`limit_domain`).

  Every millennium "resolution" built on the tower is therefore about a constant sequence:
  `BirchSD.v`'s positive rank is impossible past level 0 (`rank_positive_false`), so "rank
  decreases toward 0" is vacuous; `HodgeConjecture.v`'s cohomology classes ("in the domain at level
  `n+1` but not at `n`") do not exist (`cohomology_class_empty`), so `HODGE_CONJECTURE` is about the
  empty set; `Poincare.v`'s `simply_connected` holds of every system (`simply_connected_all`); and
  `ManifoldCompleteness.v:284` ("every finite level has a non-empty kernel") is false for every level
  `n ≥ 1`. The limit's empty kernel, which several files call RH, Hilbert completeness or Gödel
  completeness, is a definition. None of this is about BSD, Hodge, Poincaré or RH.
-/
import Mathlib.Data.Nat.Basic

namespace TDLean.Millennium.TowerCollapse

/-- ORACLE: packages/Stratum/TowerConstruction.v : FormalSystem. -/
structure FormalSystem where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  kernel_in_domain : ∀ p, kernel p → domain p

/-- ORACLE: packages/Stratum/TowerConstruction.v : tower_step. -/
def towerStep (F : FormalSystem) : FormalSystem where
  domain p := F.domain p ∨ F.kernel p
  kernel p := F.kernel p ∧ ¬ F.domain p
  kernel_in_domain _ h := Or.inr h.1

/-- ORACLE: packages/Stratum/TowerConstruction.v : tower. -/
def tower (F₀ : FormalSystem) : ℕ → FormalSystem
  | 0 => F₀
  | n + 1 => towerStep (tower F₀ n)

/-- ORACLE: packages/Stratum/TowerConstruction.v : tower_limit. -/
def towerLimit (F₀ : FormalSystem) : FormalSystem where
  domain p := ∃ n, (tower F₀ n).domain p
  kernel _ := False
  kernel_in_domain _ h := h.elim

/-- One step empties the kernel. -/
theorem step_kernel_empty (F : FormalSystem) (p : ℕ) : ¬ (towerStep F).kernel p :=
  fun h => h.2 (F.kernel_in_domain p h.1)

/-- The domain never changes. -/
theorem tower_domain (F₀ : FormalSystem) (n p : ℕ) : (tower F₀ n).domain p ↔ F₀.domain p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (tower F₀ n).domain p ∨ (tower F₀ n).kernel p ↔ _
    exact ⟨fun h => h.elim ih.1 (fun hk => ih.1 ((tower F₀ n).kernel_in_domain p hk)),
      fun h => Or.inl (ih.2 h)⟩

/-- ORACLE: ManifoldCompleteness.v : EPISTEMIC_COMPLETENESS -- its comment (`:284`) that every
  finite level has a non-empty kernel is **false**: the kernel is empty at every level `n ≥ 1`. -/
theorem tower_kernel_empty (F₀ : FormalSystem) (n p : ℕ) : ¬ (tower F₀ (n + 1)).kernel p :=
  step_kernel_empty _ p

/-- The limit's domain is the starting domain. -/
theorem limit_domain (F₀ : FormalSystem) (p : ℕ) : (towerLimit F₀).domain p ↔ F₀.domain p :=
  ⟨fun ⟨n, h⟩ => (tower_domain F₀ n p).1 h, fun h => ⟨0, h⟩⟩

/-- ORACLE: BirchSD.v : rank_positive -- "positive rank" (nonempty kernel) is impossible at every
  level past `0`, so `BSD_COMPLETE`'s "rank decreases toward 0" is vacuous. -/
theorem rank_positive_false (F₀ : FormalSystem) (n : ℕ) : ¬ ∃ p, (tower F₀ (n + 1)).kernel p :=
  fun ⟨p, h⟩ => tower_kernel_empty F₀ n p h

/-- ORACLE: HodgeConjecture.v : cohomology_class -- "in the domain at level `n + 1` but not at
  level `n`" never happens: there are no "cohomology classes", and `HODGE_CONJECTURE` quantifies
  over the empty set. -/
theorem cohomology_class_empty (F₀ : FormalSystem) (n p : ℕ) :
    ¬ ((tower F₀ (n + 1)).domain p ∧ ¬ (tower F₀ n).domain p) := fun ⟨h1, h2⟩ =>
  h2 ((tower_domain F₀ n p).2 ((tower_domain F₀ (n + 1) p).1 h1))

/-- ORACLE: Poincare.v : simply_connected -- holds of every system, so the hypothesis of
  `POINCARE_CONJECTURE` is vacuous (and its conclusion is `kernel ⊆ domain`). -/
theorem simply_connected_all (F : FormalSystem) (p : ℕ) (h : F.kernel p) :
    (towerStep F).domain p := Or.inr h

end TDLean.Millennium.TowerCollapse

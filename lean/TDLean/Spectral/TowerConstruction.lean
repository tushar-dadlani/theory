/-
  TDLean.Spectral.TowerConstruction

  ORACLE: packages/Stratum/TowerConstruction.v

  What the Rocq file proves. A `FormalSystem` is a pair of predicates `domain`, `kernel` on ℕ
  with `kernel ⊆ domain`. `tower_step` replaces the domain by `domain ∪ kernel` and the kernel
  by `kernel \ domain`; `tower F0 n` iterates it; `tower_limit F0` has domain the union of the
  tower's domains and empty kernel; `GodelianOne` has domain everything, kernel empty.
  The results are unfoldings of these definitions: the domain grows along the tower
  (`domain_monotone`), the kernel at depth `n` lies in the domain at depth `n + 1`
  (`vanishing_unit`), the limit has empty kernel (`limit_is_fixed_point`) and contains every
  depth's domain (`limit_subsumes`); `TOWER_CONSTRUCTION`, `LIMIT_IS_GODELIAN_ONE`,
  `TOWER_CONSTRUCTION_SINGLE_STATEMENT` conjoin these; `OBSERVER_ADVANCES_TOWER` restates
  `vanishing_unit`; `GODELIAN_ONE_IS_LIMIT_NOT_DEPTH`: an empty kernel at depth 0 stays empty.

  Reuse. `FormalSystem`, `tower_step`, `tower`, `tower_limit` and the facts `tower_domain`,
  `tower_kernel_succ`, `tower_limit_domain` are in `TDLean.Spectral.EigenSystem`; they are
  re-exported here.

  Findings.
  * The tower is constant. Since `kernel ⊆ domain` is a field of the record, `tower_step`
    never adds anything: `(tower F0 n).domain = F0.domain` for every `n`
    (`EigenSystem.tower_domain`), and the kernel is empty from depth 1 on. "The kernel is
    absorbed" (`vanishing_unit`) holds because the kernel was already in the domain at depth
    `n` itself (`kernel_already_in_domain`).
  * The header claims that the tower over any `F` "converges to GodelianOne", uniquely. False
    in general: `tower_limit F0 = GodelianOne ↔ ∀ p, F0.domain p`
    (`tower_limit_eq_godelianOne_iff`),
    and for `F0` with empty domain the limit is not `GodelianOne`
    (`tower_limit_ne_godelianOne_empty`). `LIMIT_IS_GODELIAN_ONE` does not assert equality:
    it lists properties of `tower_limit F0` and, separately, of `GodelianOne`.
  * `observer_at_depth` has a `∧ True` conjunct and is used in no theorem.
  Axioms: `TOWER_CONSTRUCTION` and the like use none; the equalities of systems use
  `propext`, `Quot.sound` (function extensionality).
-/
import TDLean.Spectral.EigenSystem

namespace TDLean.Spectral.TowerConstruction

/-- ORACLE (definition): packages/Stratum/TowerConstruction.v : FormalSystem. -/
abbrev FormalSystem := EigenSystem.FormalSystem

/-- ORACLE (definition): packages/Stratum/TowerConstruction.v : tower_step. -/
abbrev tower_step (F : FormalSystem) : FormalSystem := EigenSystem.tower_step F

/-- ORACLE (definition): packages/Stratum/TowerConstruction.v : tower. -/
abbrev tower (F0 : FormalSystem) (n : ℕ) : FormalSystem := EigenSystem.tower F0 n

/-- ORACLE (definition): packages/Stratum/TowerConstruction.v : tower_limit. -/
abbrev tower_limit (F0 : FormalSystem) : FormalSystem := EigenSystem.tower_limit F0

/-- ORACLE (definition): packages/Stratum/TowerConstruction.v : GodelianOne. Domain everything,
kernel empty. -/
def GodelianOne : FormalSystem where
  domain _ := True
  kernel _ := False
  kernel_in_domain _ h := h.elim

/-- ORACLE: packages/Stratum/TowerConstruction.v : domain_monotone. -/
theorem domain_monotone (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).domain p) :
    (tower F0 (n + 1)).domain p :=
  Or.inl h

/-- ORACLE: packages/Stratum/TowerConstruction.v : vanishing_unit. The kernel at depth `n` lies
in the domain at depth `n + 1`. -/
theorem vanishing_unit (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    (tower F0 (n + 1)).domain p :=
  Or.inr h

/-- ORACLE: packages/Stratum/TowerConstruction.v : limit_is_fixed_point. The limit's kernel is
empty (by definition; nothing about fixed points is proved). -/
theorem limit_is_fixed_point (F0 : FormalSystem) (p : ℕ) : ¬ (tower_limit F0).kernel p :=
  fun h => h

/-- ORACLE: packages/Stratum/TowerConstruction.v : limit_subsumes. -/
theorem limit_subsumes (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).domain p) :
    (tower_limit F0).domain p :=
  ⟨n, h⟩

/-- ORACLE: packages/Stratum/TowerConstruction.v : TOWER_CONSTRUCTION. The two defining
equations of `tower` and the four lemmas above, conjoined. -/
theorem TOWER_CONSTRUCTION (F0 : FormalSystem) :
    tower F0 0 = F0 ∧ (∀ n, tower F0 (n + 1) = tower_step (tower F0 n)) ∧
      (∀ n p, (tower F0 n).domain p → (tower F0 (n + 1)).domain p) ∧
      (∀ n p, (tower F0 n).kernel p → (tower F0 (n + 1)).domain p) ∧
      (∀ p, ¬ (tower_limit F0).kernel p) ∧
      (∀ n p, (tower F0 n).domain p → (tower_limit F0).domain p) :=
  ⟨rfl, fun _ => rfl, domain_monotone F0, vanishing_unit F0, limit_is_fixed_point F0,
    limit_subsumes F0⟩

/-- ORACLE: packages/Stratum/TowerConstruction.v : LIMIT_IS_GODELIAN_ONE. Lists properties of
`tower_limit F0` and of `GodelianOne` separately; it does not say they are equal (see
`tower_limit_eq_godelianOne_iff`). -/
theorem LIMIT_IS_GODELIAN_ONE (F0 : FormalSystem) :
    (∀ p, ¬ (tower_limit F0).kernel p) ∧
      (∀ p, (tower_limit F0).domain p ↔ ∃ n, (tower F0 n).domain p) ∧
      (∀ p, ¬ GodelianOne.kernel p) ∧ (∀ p, GodelianOne.domain p) :=
  ⟨limit_is_fixed_point F0, fun _ => Iff.rfl, fun _ h => h, fun _ => trivial⟩

/-- ORACLE (definition): packages/Stratum/TowerConstruction.v : observer_at_depth. -/
def observer_at_depth (F0 : FormalSystem) (n : ℕ) : Prop :=
  (∃ p, (tower F0 n).domain p) ∧ True

/-- ORACLE (definition): packages/Stratum/TowerConstruction.v : advances_tower. -/
def advances_tower (F0 : FormalSystem) (n p : ℕ) : Prop :=
  (tower F0 n).kernel p ∧ (tower F0 (n + 1)).domain p

/-- ORACLE: packages/Stratum/TowerConstruction.v : OBSERVER_ADVANCES_TOWER. `vanishing_unit`
restated through `advances_tower`. -/
theorem OBSERVER_ADVANCES_TOWER (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    advances_tower F0 n p :=
  ⟨h, vanishing_unit F0 n p h⟩

/-- ORACLE: packages/Stratum/TowerConstruction.v : GODELIAN_ONE_IS_LIMIT_NOT_DEPTH. If the
kernel is empty at depth 0 it is empty at every depth. -/
theorem GODELIAN_ONE_IS_LIMIT_NOT_DEPTH (F0 : FormalSystem) (n : ℕ)
    (H0 : ∀ p, ¬ (tower F0 0).kernel p) (p : ℕ) : ¬ (tower F0 n).kernel p := by
  induction n with
  | zero => exact H0 p
  | succ n ih => exact fun h => ih h.1

/-- ORACLE: packages/Stratum/TowerConstruction.v : TOWER_CONSTRUCTION_SINGLE_STATEMENT. -/
theorem TOWER_CONSTRUCTION_SINGLE_STATEMENT (F0 : FormalSystem) :
    (∀ n p, (tower F0 n).kernel p → (tower F0 (n + 1)).domain p) ∧
      (∀ p, ¬ (tower_limit F0).kernel p) ∧
      (∀ n p, (tower F0 n).domain p → (tower_limit F0).domain p) ∧
      (∀ p, ¬ GodelianOne.kernel p) ∧ (∀ p, GodelianOne.domain p) :=
  ⟨vanishing_unit F0, limit_is_fixed_point F0, limit_subsumes F0, fun _ h => h,
    fun _ => trivial⟩

/-! ### Honest versions -/

/-- `vanishing_unit` is vacuous as an "absorption": the kernel at depth `n` is already in the
domain at depth `n`. -/
theorem kernel_already_in_domain (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    (tower F0 n).domain p :=
  (tower F0 n).kernel_in_domain p h

/-- The tower is constant in its domain: every depth has `F0`'s domain. -/
theorem tower_domain_const (F0 : FormalSystem) (n p : ℕ) :
    (tower F0 n).domain p ↔ F0.domain p :=
  EigenSystem.tower_domain F0 n p

/-- From depth 1 on the tower is a fixed system: `tower F0 (n + 1) = tower F0 1`. -/
theorem tower_succ_eq_one (F0 : FormalSystem) (n : ℕ) : tower F0 (n + 1) = tower F0 1 := by
  have hd : (tower F0 (n + 1)).domain = (tower F0 1).domain := by
    funext p; exact propext ((tower_domain_const F0 _ p).trans (tower_domain_const F0 1 p).symm)
  have hk : (tower F0 (n + 1)).kernel = (tower F0 1).kernel := by
    funext p
    exact propext ⟨fun h => (EigenSystem.tower_kernel_succ F0 n p h).elim,
      fun h => (EigenSystem.tower_kernel_succ F0 0 p h).elim⟩
  change EigenSystem.tower F0 (n + 1) = EigenSystem.tower F0 1
  cases h1 : EigenSystem.tower F0 (n + 1)
  cases h2 : EigenSystem.tower F0 1
  simp only [tower, h1, h2] at hd hk
  subst hd hk; rfl

/-- The limit is `GodelianOne` exactly when `F0`'s domain is already everything. -/
theorem tower_limit_eq_godelianOne_iff (F0 : FormalSystem) :
    tower_limit F0 = GodelianOne ↔ ∀ p, F0.domain p := by
  constructor
  · intro h p
    have : (tower_limit F0).domain p := by rw [h]; trivial
    exact (EigenSystem.tower_limit_domain F0 p).1 this
  · intro h
    change EigenSystem.tower_limit F0 = GodelianOne
    unfold EigenSystem.tower_limit GodelianOne
    congr 1
    funext p
    exact propext ⟨fun _ => trivial, fun _ => ⟨0, h p⟩⟩

/-- The system with empty domain and kernel. -/
def emptyFS : FormalSystem where
  domain _ := False
  kernel _ := False
  kernel_in_domain _ h := h

/-- **The header's claim is false**: the tower over `emptyFS` does not converge to
`GodelianOne`. -/
theorem tower_limit_ne_godelianOne_empty : tower_limit emptyFS ≠ GodelianOne := fun h =>
  (tower_limit_eq_godelianOne_iff emptyFS).1 h 0

end TDLean.Spectral.TowerConstruction

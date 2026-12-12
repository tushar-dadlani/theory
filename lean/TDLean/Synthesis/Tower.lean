/-
  TDLean.Synthesis.Tower -- the "tower" that the capstone files run on, and what it really does.

  `06-synthesis/Capstone.v`, `GHS.v`, `Final.v`, `01-symbol-point/{FixedPoint,VanishingUnit}.v`,
  `02-symbol-line/HalfBakedKernel.v`, `00-foundations/closed_info_system.v` (and about a dozen
  other files) share one construction: a system is a pair `(domain, kernel)` with
  `kernel ⊆ domain`, and one step sends it to `(domain ∪ kernel, kernel \ domain)`. The repo
  reads the iteration as a convergent "tower" whose limit "closes the kernel".

  **Headline: the tower never moves.** Because `kernel ⊆ domain` is a field, one step leaves the
  domain unchanged and empties the kernel (`step_domain`, `step_kernel`), and every later step is
  the identity (`tower_domain`, `tower_kernel_succ`). The limit's domain is the initial domain
  (`limit_domain`). Every "tower converges / kernel vanishes / one step closes the gap" result
  in those files is this fact, and `Capstone.v:77 PERELMAN` is the statement
  `is_sphere (tower_step F) ↔ closed_manifold F` (`perelman_iff`), with no topology in it.

  The only non-literal field of `Capstone.v:141 CAPSTONE` ("categorical fixed point ≅ Riemannian
  fixed point") is `iso_geo_unique`: `0` is the unique point of `[0,1] \ (0,1]`
  (`Icc_diff_Ioc_zero`, `vanishing_point_unique`). `VanishingFixedIso.v:154` is the same fact as
  `insert p (0,1] = [0,1] ↔ p = 0` (`insert_Ioc_eq_Icc_iff`).

  Also here: the least element of a nonempty `ℕ`-predicate is unique and exists
  (`GHS.v:17`, `CoreTheory.v:65`, `GapsClosing.v:56 observer_exists_unique`, strengthened: the
  Rocq hypothesis assumes the minimum), and two false Admitted lemmas over this kind of system:
  `MutualStabilization.v:129 cannot_self_observe_kernel` and `Unified.v:103 solved_iff_identity`.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

namespace TDLean.Synthesis.Tower

/-- ORACLE: 06-synthesis/Capstone.v : FormalSystem -- verbatim, over any carrier
  (`Capstone.v`/`GHS.v` use `ℕ`, `Final.v`/`closed_info_system.v` use lists of symbols). -/
structure KSystem (α : Type*) where
  domain : α → Prop
  kernel : α → Prop
  kernel_in_domain : ∀ p, kernel p → domain p

namespace KSystem

variable {α : Type*}

/-- ORACLE: 06-synthesis/Capstone.v : tower_step, verbatim (= `Final.v : IS_step`). -/
def step (F : KSystem α) : KSystem α where
  domain p := F.domain p ∨ F.kernel p
  kernel p := F.kernel p ∧ ¬ F.domain p
  kernel_in_domain _ h := Or.inr h.1

/-- ORACLE: 06-synthesis/Capstone.v : tower, verbatim. -/
def tower (F0 : KSystem α) : ℕ → KSystem α
  | 0 => F0
  | n + 1 => (tower F0 n).step

/-- ORACLE: 06-synthesis/Capstone.v : tower_limit, verbatim (its kernel is `False` by
  definition, which is what `limit_kernel_empty` "proves"). -/
def limit (F0 : KSystem α) : KSystem α where
  domain p := ∃ n, (F0.tower n).domain p
  kernel _ := False
  kernel_in_domain _ h := h.elim

/-- One step does not change the domain. ORACLE: 06-synthesis/GHS.v : domain_monotone;
  01-symbol-point/FixedPoint.v : fixed_point_domain_stable (strengthened: no fixed-point
  hypothesis needed) -/
theorem step_domain (F : KSystem α) (p : α) : F.step.domain p ↔ F.domain p :=
  ⟨fun h => h.elim id (F.kernel_in_domain p), Or.inl⟩

/-- One step empties the kernel. ORACLE: 01-symbol-point/FixedPoint.v : fixed_point_stable
  (strengthened: holds for every system); 02-symbol-line/HalfBakedKernel.v :
  half_step_until_kernel_empty -/
theorem step_kernel (F : KSystem α) (p : α) : ¬ F.step.kernel p :=
  fun h => h.2 (F.kernel_in_domain p h.1)

/-- Every stage of the tower has the initial domain. ORACLE: 01-symbol-point/VanishingUnit.v :
  vanishing_unit, kernel_reaches_limit (a kernel point is already in the domain at stage `n`) -/
theorem tower_domain (F0 : KSystem α) (n : ℕ) (p : α) :
    (F0.tower n).domain p ↔ F0.domain p := by
  induction n with
  | zero => rfl
  | succ n ih => exact (step_domain _ p).trans ih

/-- From stage 1 on the kernel is empty. -/
theorem tower_kernel_succ (F0 : KSystem α) (n : ℕ) (p : α) : ¬ (F0.tower (n + 1)).kernel p :=
  step_kernel _ p

/-- The tower is constant from stage 1: stage `n + 1` equals stage `1`. -/
theorem tower_succ_eq (F0 : KSystem α) (n : ℕ) : F0.tower (n + 1) = F0.tower 1 := by
  have hd : (F0.tower (n + 1)).domain = (F0.tower 1).domain :=
    funext fun p => propext ((tower_domain F0 _ p).trans (tower_domain F0 1 p).symm)
  have hk : (F0.tower (n + 1)).kernel = (F0.tower 1).kernel :=
    funext fun p => propext ⟨fun h => (tower_kernel_succ F0 n p h).elim,
      fun h => (tower_kernel_succ F0 0 p h).elim⟩
  cases h1 : F0.tower (n + 1)
  cases h2 : F0.tower 1
  rw [h1, h2] at hd hk
  subst hd hk
  rfl

/-- The limit has the initial domain: the "closure" adds nothing.
  ORACLE: 06-synthesis/GHS.v : limit_subsumes -/
theorem limit_domain (F0 : KSystem α) (p : α) : F0.limit.domain p ↔ F0.domain p :=
  ⟨fun ⟨n, h⟩ => (tower_domain F0 n p).1 h, fun h => ⟨0, h⟩⟩

/-- ORACLE: 06-synthesis/Capstone.v : closed_manifold, verbatim. -/
def ClosedManifold (F : KSystem α) : Prop := ∀ p, F.domain p
/-- ORACLE: 06-synthesis/Capstone.v : is_sphere, verbatim. -/
def IsSphere (F : KSystem α) : Prop := (∀ p, F.domain p) ∧ ∀ p, ¬ F.kernel p

/-- ORACLE: 06-synthesis/Capstone.v : PERELMAN -- strengthened to an equivalence. It is the
  stationarity of the tower: no manifold, no Ricci flow. -/
theorem perelman_iff (F : KSystem α) : F.step.IsSphere ↔ F.ClosedManifold :=
  ⟨fun h p => (step_domain F p).1 (h.1 p),
   fun h => ⟨fun p => (step_domain F p).2 (h p), step_kernel F⟩⟩

end KSystem

/-! ## The vanishing point: `[0,1] \ (0,1] = {0}` -/

/-- ORACLE: 06-synthesis/Capstone.v : geo_fixed; 01-symbol-point/VanishingPoint.v :
  vanishing_separates, constructive_witness -/
theorem Icc_diff_Ioc_zero : Set.Icc (0 : ℝ) 1 \ Set.Ioc 0 1 = {0} := by
  ext x
  simp only [Set.mem_diff, Set.mem_Icc, Set.mem_Ioc, Set.mem_singleton_iff, not_and, not_le]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    by_contra hx
    exact absurd h1 (not_le.2 (h (lt_of_le_of_ne h0 (Ne.symm hx))))
  · rintro rfl; exact ⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0)⟩

/-- ORACLE: 06-synthesis/Capstone.v : CAPSTONE, iso_geo_unique -- the only non-literal field
  of the capstone record (its third hypothesis is unused and dropped). -/
theorem vanishing_point_unique (x : ℝ) (h1 : 0 ≤ x ∧ x ≤ 1) (h2 : ¬ (0 < x ∧ x ≤ 1)) :
    x = 0 := by
  have : x ∈ Set.Icc (0 : ℝ) 1 \ Set.Ioc 0 1 := ⟨h1, h2⟩
  rwa [Icc_diff_Ioc_zero] at this

/-- ORACLE: 01-symbol-point/VanishingFixedIso.v : both_unique_completion -- `0` is the unique
  point completing `(0,1]` to `[0,1]`. -/
theorem insert_Ioc_eq_Icc_iff (p : ℝ) : insert p (Set.Ioc (0 : ℝ) 1) = Set.Icc 0 1 ↔ p = 0 := by
  constructor
  · intro h
    have h0 : (0 : ℝ) ∈ insert p (Set.Ioc (0 : ℝ) 1) := h ▸ ⟨le_rfl, zero_le_one⟩
    rcases h0 with h0 | h0
    · exact h0.symm
    · exact absurd h0.1 (lt_irrefl 0)
  · rintro rfl
    ext x
    simp only [Set.mem_insert_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro (rfl | ⟨h0, h1⟩)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨h0.le, h1⟩
    · rintro ⟨h0, h1⟩
      rcases eq_or_lt_of_le h0 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, h1⟩

/-! ## The observer: the least element -/

/-- ORACLE: 06-synthesis/GHS.v : observer_exists_unique; 06-synthesis/CoreTheory.v :
  observer_exists_unique; 06-synthesis/GapsClosing.v : unique_factorization -- strengthened: the
  Rocq hypothesis `well_located` assumes a minimum exists; here only `∃ n, S n` is needed (and the
  complement element is unused). -/
theorem observer_exists_unique (S : ℕ → Prop) (h : ∃ n, S n) :
    ∃! obs, S obs ∧ ∀ m, S m → obs ≤ m := by
  classical
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩, ?_⟩
  rintro o ⟨ho, hmin⟩
  exact le_antisymm (hmin _ (Nat.find_spec h)) (Nat.find_min' h ho)

/-! ## Two false Admitted lemmas -/

/-- ORACLE: 06-synthesis/MutualStabilization.v : cannot_self_observe_kernel -- false: the system
  with the same domain and empty kernel is always available (the file's own
  `joint_convergence` builds it), so no kernel point is "unremovable". The Admitted lemma makes
  the file prove `False`. -/
theorem cannot_self_observe_kernel_false :
    ¬ ∀ A : KSystem ℕ, (∃ p, A.kernel p) → ∃ p, A.kernel p ∧
      ¬ ∃ A' : KSystem ℕ, (∀ q, A.domain q → A'.domain q) ∧ ¬ A'.kernel p ∧
        ∀ q, A'.kernel q → A.kernel q := by
  intro h
  obtain ⟨p, _, hp⟩ := h ⟨fun _ => True, fun q => q = 0, fun _ _ => trivial⟩ ⟨0, rfl⟩
  exact hp ⟨⟨fun _ => True, fun _ => False, fun _ h => h.elim⟩, fun _ h => h, id,
    fun _ h => h.elim⟩

/-- ORACLE: 06-synthesis/Unified.v : HomGG, verbatim over an arbitrary "metric" `d`
  (`hom_continuous` is vacuous as written: `δ = 0` witnesses it). -/
structure HomGG {G : Type*} (d : G → G → ℝ) where
  map : G → G
  continuous : ∀ x (ε : ℝ), ε > 0 → ∃ δ : ℝ, δ > 0 → ∀ y, d x y < δ → d (map x) (map y) < ε
  entropy : ℝ
  entropy_pos : entropy ≥ 0

/-- ORACLE: 06-synthesis/Unified.v : solved_iff_identity -- "entropy zero ↔ the identity map" is
  false: `entropy` is a free field, so the identity map with entropy `1` refutes it. The Admitted
  lemma makes `Unified.v` prove `False`; `Millennium_Problems_Unified` and
  `Millennium_Self_Proves` are "proved" only through it. -/
theorem solved_iff_identity_false {G : Type*} (d : G → G → ℝ) :
    ¬ ∀ f : HomGG d, f.entropy = 0 ↔ ∀ x, f.map x = x := by
  intro h
  have := (h ⟨id, fun _ _ _ => ⟨0, fun h => absurd h (lt_irrefl 0)⟩, 1, zero_le_one⟩).2
    fun _ => rfl
  exact one_ne_zero this

end TDLean.Synthesis.Tower

/-
  TDLean.Symbols.CoqCover1 -- the unnamed results of `01-symbol-point/` about formal systems
  (phase 2 of the Coq migration: every Coq result gets a checked or recorded outcome).

  * `FixedPoint.v`, `VanishingUnit.v`: the `FormalSystem` / `tower_step` / `tower_limit` of
    `packages/Stratum/TowerConstruction.v`, already in Lean as
    `TDLean.Spectral.TowerConstruction` (via `Spectral.EigenSystem`). Their results are
    restated here from that port. The tower is stationary (`EigenSystem.tower_domain`), so
    `fixed_point_step_domain_subset` / `fixed_point_domain_stable` hold without the
    fixed-point hypothesis (stated so). `lefschetz_number` is the literal `1`; there is no
    Lefschetz theory in the file. `observer_decides_halting` is excluded middle.
  * `vanishing_point.v`: a `FormalSystem` carrying its own Gödel sentence (true, unprovable).
    Ported verbatim. `at_fixed_point F` (truth = provability) is unsatisfiable for every such
    `F` (`at_fixed_point_false`), so every theorem with it as hypothesis is vacuous, and both
    sides of `unity_of_one_infinity_zero` / `vanishing_point_characterization` are false.
  * `set1sym.v`: the parts of `set1_master` (already ported as `Point.Sym1.set1_master`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as the rest of `Symbols`.
-/
import TDLean.Spectral.TowerConstruction
import TDLean.Symbols.Point

namespace TDLean.Symbols.CoqCover1

open TDLean.Spectral.EigenSystem (FormalSystem tower_step tower tower_limit tower_domain
  tower_kernel_succ tower_limit_domain)

/-! ### `FixedPoint.v` -/

/-- `FixedPoint.v : is_fixed_point` (also `VanishingUnit.v : is_fixed_point`). -/
def IsFixedPoint (F : FormalSystem) : Prop := ∀ p, ¬ F.kernel p

/-- The fixed-point facts of `FixedPoint.v`, from `Spectral.TowerConstruction`.
  The two domain statements need no fixed-point hypothesis (the tower is stationary).
  `lefschetz_guarantees_fixed_point` ignores its hypothesis `1 ≠ 0`; `computation_converges`
  and `halting_is_topology` are `limit_is_fixed_point'` again.
  ORACLE: 01-symbol-point/FixedPoint.v : godelian_one_is_fixed_point limit_is_fixed_point' fixed_point_step_domain_subset fixed_point_domain_stable lefschetz_guarantees_fixed_point computation_converges halting_is_topology -/
theorem fixedPoint_facts :
    IsFixedPoint TDLean.Spectral.TowerConstruction.GodelianOne ∧
    (∀ F0, IsFixedPoint (tower_limit F0)) ∧
    (∀ (F : FormalSystem) p, (tower_step F).domain p → F.domain p) ∧
    (∀ (F : FormalSystem) p, F.domain p ↔ (tower_step F).domain p) ∧
    (∃ F0, IsFixedPoint (tower_limit F0)) := by
  have step : ∀ (F : FormalSystem) p, (tower_step F).domain p ↔ F.domain p :=
    fun F p => tower_domain F 1 p
  refine ⟨fun _ h => h, fun F0 p => TDLean.Spectral.TowerConstruction.limit_is_fixed_point F0 p,
    fun F p => (step F p).1, fun F p => (step F p).symm, ?_⟩
  exact ⟨TDLean.Spectral.TowerConstruction.GodelianOne,
    fun p => TDLean.Spectral.TowerConstruction.limit_is_fixed_point _ p⟩

/-! ### `VanishingUnit.v` (same `FormalSystem`; its `limit_system` is `tower_limit`) -/

/-- `VanishingUnit.v : TotalSystem`. -/
def TotalSystem : FormalSystem where
  domain _ := True
  kernel _ := False
  kernel_in_domain _ h := h.elim

/-- `VanishingUnit.v : GodelianOne := limit_system TotalSystem`. -/
def GodelianOneVU : FormalSystem := tower_limit TotalSystem

/-- `VanishingUnit.v : observer_stable`. -/
def ObserverStable (F : FormalSystem) : Prop := IsFixedPoint F ∧ ∀ p, F.domain p

/-- `VanishingUnit.v : halts` on `Computation := nat -> FormalSystem`. -/
def Halts (C : ℕ → FormalSystem) : Prop := ∃ n, IsFixedPoint (C n)

/-- The tower facts of `VanishingUnit.v`. `kernel_absorbed` is weakened from
  `tower_kernel_succ` (the kernel at depth `n + 1` is empty outright).
  ORACLE: 01-symbol-point/VanishingUnit.v : tower_domain_grows tower_domain_monotone limit_is_complete kernel_absorbed kernel_reaches_limit tower_converges_to_one -/
theorem vanishingUnit_tower :
    (∀ F0 n p, (tower F0 n).domain p → (tower F0 (n + 1)).domain p) ∧
    (∀ F0 n m p, n ≤ m → (tower F0 n).domain p → (tower F0 m).domain p) ∧
    (∀ F0 p, (tower_limit F0).domain p ↔ ∃ n, (tower F0 n).domain p) ∧
    (∀ F0 n p, (tower F0 n).domain p → ¬ (tower F0 (n + 1)).kernel p) ∧
    (∀ F0 n p, (tower F0 n).kernel p → (tower_limit F0).domain p) ∧
    (∀ F0, IsFixedPoint (tower_limit F0) ∧
      (∀ p, (tower_limit F0).domain p ↔ ∃ n, (tower F0 n).domain p) ∧
      (∀ p, ¬ (tower_limit F0).kernel p)) := by
  refine ⟨fun F0 n p h => (tower_domain F0 (n + 1) p).2 ((tower_domain F0 n p).1 h),
    fun F0 n m p _ h => (tower_domain F0 m p).2 ((tower_domain F0 n p).1 h),
    fun _ _ => Iff.rfl, fun F0 n p _ => tower_kernel_succ F0 n p,
    fun F0 n p h => ⟨n, (tower F0 n).kernel_in_domain p h⟩,
    fun _ => ⟨fun _ h => h, fun _ => Iff.rfl, fun _ h => h⟩⟩

/-- The `GodelianOne` / observer facts of `VanishingUnit.v`. `observer_decides_halting` is
  excluded middle (it decides nothing); `observer_unstable_iff_kernel_nonempty` is
  classical de Morgan.
  ORACLE: 01-symbol-point/VanishingUnit.v : godelian_one_fixed godelian_one_total godelian_one_no_kernel fixed_total_is_godelian_one godelian_one_observer_stable observer_unstable_iff_kernel_nonempty observer_decides_halting ONENESS -/
theorem vanishingUnit_one :
    IsFixedPoint GodelianOneVU ∧ (∀ p, GodelianOneVU.domain p) ∧
    (∀ p, ¬ GodelianOneVU.kernel p) ∧
    (∀ F, IsFixedPoint F → (∀ p, F.domain p) → ∀ p, F.domain p ↔ GodelianOneVU.domain p) ∧
    ObserverStable GodelianOneVU ∧
    (∀ F : FormalSystem, (∃ p, F.kernel p) ↔ ¬ IsFixedPoint F) ∧
    (∀ C, Halts C ∨ ¬ Halts C) ∧
    -- ONENESS
    (ObserverStable GodelianOneVU ∧
      (∀ F0 n p, (tower F0 n).kernel p → (tower F0 (n + 1)).domain p) ∧
      (∀ F0, IsFixedPoint (tower_limit F0)) ∧ (∀ p, ¬ GodelianOneVU.kernel p) ∧
      (∀ C, Halts C ∨ ¬ Halts C) ∧
      (∀ F, IsFixedPoint F → (∀ p, F.domain p) → ∀ p, F.domain p ↔ GodelianOneVU.domain p)) := by
  have total : ∀ p, GodelianOneVU.domain p := fun _ => ⟨0, trivial⟩
  have fixed : IsFixedPoint GodelianOneVU := fun _ h => h
  have ftg : ∀ F : FormalSystem, IsFixedPoint F → (∀ p, F.domain p) →
      ∀ p, F.domain p ↔ GodelianOneVU.domain p :=
    fun _ _ hd p => ⟨fun _ => total p, fun _ => hd p⟩
  have unst : ∀ F : FormalSystem, (∃ p, F.kernel p) ↔ ¬ IsFixedPoint F := fun F =>
    ⟨fun ⟨p, hp⟩ h => h p hp, fun h => Classical.byContradiction fun hn =>
      h fun p hp => hn ⟨p, hp⟩⟩
  exact ⟨fixed, total, fixed, ftg, ⟨fixed, total⟩, unst, fun C => Classical.em _,
    ⟨fixed, total⟩, fun F0 n p h => Or.inr h, fun _ _ h => h, fixed, fun C => Classical.em _, ftg⟩

/-! ### `vanishing_point.v` (a system with its own true, unprovable Gödel sentence) -/

/-- `vanishing_point.v : FormalSystem`, verbatim. -/
structure GSystem where
  sentence : Type
  provable : sentence → Prop
  true_in : sentence → Prop
  sound : ∀ s, provable s → true_in s
  godel_sent : sentence
  godel_true : true_in godel_sent
  godel_unprov : ¬ provable godel_sent

namespace GSystem

/-- `vanishing_point.v : kernel`. -/
def kernel (F : GSystem) (s : F.sentence) : Prop := F.true_in s ∧ ¬ F.provable s

/-- `vanishing_point.v : Observer`, verbatim. -/
structure Observer (F : GSystem) where
  sees : F.sentence → Prop
  obs_complete : ∀ s, sees s ↔ F.true_in s
  obs_outside : ∃ s, sees s ∧ ¬ F.provable s

/-- `vanishing_point.v : at_fixed_point` (= `vanishing_point`). -/
def AtFixedPoint (F : GSystem) : Prop := ∀ s, F.true_in s ↔ F.provable s

/-- The observer of `observer_exists`: it sees the true sentences. -/
def trueObserver (F : GSystem) : Observer F :=
  ⟨F.true_in, fun _ => Iff.rfl, ⟨F.godel_sent, F.godel_true, F.godel_unprov⟩⟩

/-- **The fixed point of `vanishing_point.v` is unsatisfiable**: every `F` has a true,
  unprovable sentence by construction. So all results assuming `at_fixed_point F` are
  vacuous, and the "characterisations" below have both sides false. -/
theorem at_fixed_point_false (F : GSystem) : ¬ AtFixedPoint F :=
  fun h => F.godel_unprov ((h _).1 F.godel_true)

/-- The results of `vanishing_point.v`, verbatim. `observer_exists` (a Σ-type
  `{O : Observer F | True}`) is `Nonempty (Observer F)` here, witnessed by `trueObserver`.
  `observer_is_halting_criterion`, `fixed_point_empty_kernel`, `fixed_point_proves_godel`
  and the third clause of `master_vanishing` are vacuous (`at_fixed_point_false`);
  `unity_of_one_infinity_zero` and `vanishing_point_characterization` are `False ↔ False`.
  ORACLE: 01-symbol-point/vanishing_point.v : kernel_nonempty observer_exists system_cannot_self_certify observer_is_halting_criterion fixed_point_empty_kernel fixed_point_proves_godel observer_uniqueness observer_sees_all unity_of_one_infinity_zero trinity vanishing_point_characterization master_vanishing -/
theorem vanishing_point_facts (F : GSystem) :
    F.kernel F.godel_sent ∧
    Nonempty (Observer F) ∧
    ((∀ s, F.true_in s → F.provable s) → False) ∧
    (∀ O : Observer F, AtFixedPoint F ↔ ∀ s, O.sees s ↔ F.provable s) ∧
    (AtFixedPoint F → ∀ s, ¬ F.kernel s) ∧
    (AtFixedPoint F → F.provable F.godel_sent) ∧
    (∀ O1 O2 : Observer F, ∀ s, O1.sees s ↔ O2.sees s) ∧
    (∀ (O : Observer F) s, F.true_in s → O.sees s) ∧
    (AtFixedPoint F ↔ (∃ O : Observer F, ∀ s, O.sees s ↔ F.provable s) ∧
      (∀ s, ¬ F.kernel s) ∧ (∀ s, F.true_in s → F.provable s)) ∧
    ((∃ s, F.kernel s) ∧ (¬ ∃ _ : ∀ s, F.true_in s → F.provable s, True) ∧
      (∀ O : Observer F, ∃ s, O.sees s ∧ ¬ F.provable s)) ∧
    (AtFixedPoint F ↔ ∀ (O : Observer F) s,
      (O.sees s ↔ F.provable s) ∧ (F.provable s ↔ F.true_in s)) ∧
    ((∀ O : Observer F, ∃ s, O.sees s ∧ ¬ F.provable s) ∧
      (¬ ∃ _ : ∀ s, F.true_in s → F.provable s, True) ∧
      (AtFixedPoint F → ∀ (O : Observer F) s,
        (O.sees s ↔ F.provable s) ∧ (F.provable s ↔ F.true_in s)) ∧
      (∃ s, F.kernel s)) := by
  have hf := at_fixed_point_false F
  have kn : F.kernel F.godel_sent := ⟨F.godel_true, F.godel_unprov⟩
  have nc : (∀ s, F.true_in s → F.provable s) → False := fun c => F.godel_unprov (c _ F.godel_true)
  have outside : ∀ O : Observer F, ∃ s, O.sees s ∧ ¬ F.provable s := fun O => O.obs_outside
  refine ⟨kn, ⟨trueObserver F⟩, nc, fun O => ⟨fun h => (hf h).elim, fun h => ?_⟩,
    fun h => (hf h).elim, fun h => (hf h).elim,
    fun O1 O2 s => (O1.obs_complete s).trans (O2.obs_complete s).symm,
    fun O s h => (O.obs_complete s).2 h,
    ⟨fun h => (hf h).elim, fun h => (nc h.2.2).elim⟩,
    ⟨⟨_, kn⟩, fun ⟨c, _⟩ => nc c, outside⟩,
    ⟨fun h => (hf h).elim, fun h => (hf fun s => ((h (trueObserver F) s).2).symm).elim⟩,
    ⟨outside, fun ⟨c, _⟩ => nc c, fun h => (hf h).elim, ⟨_, kn⟩⟩⟩
  obtain ⟨s, hs, hn⟩ := O.obs_outside
  exact (hn ((h s).1 hs)).elim

end GSystem

/-! ### `set1sym.v` -/

open TDLean.Symbols.Point.Sym1 in
/-- The six parts of `set1_master` (`Point.Sym1.set1_master`), one per Coq theorem.
  ORACLE: 01-symbol-point/set1sym.v : set1_symbol_exists set1_symbol_unique set1_idempotent set1_everything_fixed set1_is_point set1_cardinality -/
theorem set1_parts :
    (∃ s : Point.Sym1, s = .S) ∧ (∀ s : Point.Sym1, s = .S) ∧ compose1 .S .S = .S ∧
    (∀ a b : Point.Sym1, compose1 a b = .S) ∧ IsPoint Point.Sym1 ∧
    ((∃ _ : Point.Sym1, True) ∧ ∀ s1 s2 : Point.Sym1, s1 = s2) := by
  obtain ⟨h1, h2, h3, h4⟩ := set1_master
  exact ⟨h1, h2, h3 _ _, h3, h4, h4.pt_exists, h4.pt_unique⟩

end TDLean.Symbols.CoqCover1

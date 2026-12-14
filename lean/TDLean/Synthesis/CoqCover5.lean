/-
  TDLean.Synthesis.CoqCover5 -- unnamed Coq results of `06-synthesis/` (phase 2, fork F5):
  `GHS.v`, `HardProblems.v`, `tautology.v`, `LotusEquivalence.v`, `Final.v`.

  Tier L1 or below. Dispositions: `docs/migration/dispositions/06-synthesis.tsv`.
-/
import TDLean.Synthesis.Cores
import TDLean.Synthesis.Tower
import TDLean.Synthesis.CoqCover4

namespace TDLean.Synthesis.CoqCover5

/-! ## `GHS.v` (substrate part) -/

namespace GHS

/-- ORACLE: 06-synthesis/GHS.v : well_located, verbatim (two clauses; the `GapsClosing.v`
  version adds `∃ n, S n`, which the third clause already implies). -/
def WellLocated (S : ℕ → Prop) : Prop :=
  (∃ n, ¬ S n) ∧ ∃ n, S n ∧ ∀ m, S m → n ≤ m

/-- `tower_substrate n = {x | x < n + 1}`: well located; its boundary `n + 1` is outside it and
  inside the next stage; stages are monotone; a set that is everything or nothing is not well
  located. ORACLE: 06-synthesis/GHS.v : tower_substrate_well_located boundary_in_cause boundary_promoted effect_monotone all_effect_no_triple all_cause_no_triple -/
theorem substrate_facts (n x : ℕ) :
    WellLocated (· < n + 1) ∧ ¬ (n + 1 < n + 1) ∧ (n + 1 < n + 1 + 1) ∧
    (x < n + 1 → x < n + 1 + 1) ∧
    (∀ S : ℕ → Prop, (∀ k, S k) → ¬ WellLocated S) ∧
    (∀ S : ℕ → Prop, (∀ k, ¬ S k) → ¬ WellLocated S) :=
  ⟨⟨⟨n + 1, by omega⟩, ⟨0, by omega, fun m _ => Nat.zero_le m⟩⟩, by omega, by omega,
    fun h => by omega, fun _ hall ⟨⟨k, hk⟩, _⟩ => hk (hall k),
    fun _ hnone ⟨_, ⟨k, hk, _⟩⟩ => hnone k hk⟩

end GHS

/-! ## `HardProblems.v` -/

namespace HardProblems

open TDLean.Synthesis.Cores (fGap fGap_pos fGap_strictAnti affine_involutive affine_fixed_iff)

/-- A `HardProblem` is only a level `n` (its proof field is `tower_substrate_well_located n`);
  the eight "problems" are the levels `0, …, 7`. Everything is arithmetic on `x < n + 1`.
  ORACLE: 06-synthesis/HardProblems.v : hp_cause_nonempty hp_boundary hp_tower_climbs hp_never_complete problems_nest all_problems_well_located -/
theorem hp_facts (n : ℕ) :
    (∃ k, ¬ k < n + 1) ∧ (¬ n + 1 < n + 1 ∧ n + 1 < n + 1 + 1) ∧
    (∀ x, x < n + 1 → x < n + 1 + 1) ∧
    (∀ m, n < m → ∀ x, x < n + 1 → x < m + 1) ∧ GHS.WellLocated (· < n + 1) :=
  ⟨⟨n + 1, by omega⟩, ⟨by omega, by omega⟩, fun _ h => by omega, fun _ h _ hx => by omega,
    (GHS.substrate_facts n 0).1⟩

/-- ORACLE: 06-synthesis/HardProblems.v : hp_observer_unique -/
theorem hp_observer_unique (n : ℕ) :
    ∃! obs, obs < n + 1 ∧ ∀ m, m < n + 1 → obs ≤ m :=
  ⟨0, ⟨Nat.succ_pos n, fun m _ => Nat.zero_le m⟩,
    fun _ hy => Nat.eq_zero_of_le_zero (hy.2 0 (Nat.succ_pos n))⟩

/-- `dual s = 1 - s`: an involution with unique fixed point `1/2` that swaps the halves
  (`Cores.affine_involutive`, `affine_fixed_iff` at `c = 1`).
  ORACLE: 06-synthesis/HardProblems.v : dual_involution dual_unique_fixed_point dual_swaps -/
theorem dual_facts (s : ℝ) :
    1 - (1 - s) = s ∧ (1 - s = s → s = 1 / 2) ∧ (s < 1 / 2 → 1 - s > 1 / 2) :=
  ⟨affine_involutive 1 s, fun h => (affine_fixed_iff 1 s).1 h, fun h => by linarith⟩

/-- `F_gap n = /(INR n + 1)` is `Cores.fGap`; `hp_coordinate p = F_gap (hp_level p)`.
  ORACLE: 06-synthesis/HardProblems.v : F_gap_decreasing coordinates_decrease -/
theorem fGap_decreasing (n m : ℕ) (h : n < m) : fGap m < fGap n := fGap_strictAnti h

/-- ORACLE: 06-synthesis/HardProblems.v : hard_problems_are_one_theory -/
theorem hard_problems_are_one_theory (n : ℕ) :
    (∃! obs, obs < n + 1 ∧ ∀ m, m < n + 1 → obs ≤ m) ∧ (∃ k, ¬ k < n + 1) ∧
    (¬ n + 1 < n + 1 ∧ n + 1 < n + 1 + 1) ∧ fGap n > 0 :=
  ⟨hp_observer_unique n, (hp_facts n).1, (hp_facts n).2.1, fGap_pos n⟩

end HardProblems

/-! ## `tautology.v` -/

namespace Tautology

open TDLean.Synthesis.Cores (Term)

/-- ORACLE: 06-synthesis/tautology.v : size -/
def size : Term → ℕ
  | .atom => 1
  | .compose l r => 1 + size l + size r

/-- ORACLE: 06-synthesis/tautology.v : L3_existence -/
theorem size_pos (t : Term) : size t > 0 := by
  cases t <;> simp only [size] <;> omega

/-- ORACLE: 06-synthesis/tautology.v : preserves_composition -/
def Preserves (f : Term → Term) : Prop := ∀ a b, f (.compose a b) = .compose (f a) (f b)

/-- ORACLE: 06-synthesis/tautology.v : L7_id_preserves L7_composition_preserves -/
theorem preserves_id_comp :
    Preserves id ∧ ∀ f g, Preserves f → Preserves g → Preserves (f ∘ g) :=
  ⟨fun _ _ => rfl, fun f g hf hg a b => by
    show f (g (Term.compose a b)) = Term.compose (f (g a)) (f (g b)); rw [hg, hf]⟩

/-- ORACLE: 06-synthesis/tautology.v : symbols_at -/
def symbolsAt : Fin 5 → ℕ := fun l => l.val + 1

/-- The five "levels" `L1, L3, L5, L7, L9` carry `1, …, 5` symbols; `shadow_of l = symbols_at l - 1`.
  ORACLE: 06-synthesis/tautology.v : bijection_odd_even total_symbols center_is_bridge -/
theorem symbols_table :
    (∀ l, symbolsAt l = (symbolsAt l - 1) + 1) ∧ symbolsAt 4 = 5 ∧ symbolsAt 2 = 3 :=
  ⟨fun l => by simp only [symbolsAt]; omega, rfl, rfl⟩

end Tautology

/-! ## `LotusEquivalence.v` -/

namespace Lotus

/-- ORACLE: 06-synthesis/LotusEquivalence.v : Zone -/
inductive Zone | Cause | Observer | Effect
  deriving DecidableEq

/-- ORACLE: 06-synthesis/LotusEquivalence.v : zone_lt (as a Boolean table). -/
def zoneLt : Zone → Zone → Bool
  | .Cause, .Observer => true
  | .Cause, .Effect => true
  | .Observer, .Effect => true
  | _, _ => false

/-- ORACLE: 06-synthesis/LotusEquivalence.v : CICSort -/
inductive Sort' | Prop' | Type'
  deriving DecidableEq

/-- ORACLE: 06-synthesis/LotusEquivalence.v : F_CIC -/
def fCIC : Zone → Option Sort'
  | .Cause => some .Prop'
  | .Effect => some .Type'
  | .Observer => none

/-- ORACLE: 06-synthesis/LotusEquivalence.v : G_Lotus sort_to_zone -/
def gLotus : Sort' → Zone
  | .Prop' => .Cause
  | .Type' => .Effect

/-- ORACLE: 06-synthesis/LotusEquivalence.v : large_elimination_allowed -/
def largeElim : Sort' → Sort' → Bool
  | .Prop', .Type' => false
  | _, _ => true

/-- The whole "Lotus ≅ CIC" content: two three- and two-element tables and a partial inverse.
  No functor, no CIC. ORACLE: 06-synthesis/LotusEquivalence.v : observer_is_middle sort_covers_cause_effect large_elim_matches_cause_prohibition G_F_identity_on_zones F_G_identity_on_sorts observer_has_no_sort what_coq_cannot_express -/
theorem lotus_table :
    (zoneLt .Cause .Observer ∧ zoneLt .Observer .Effect ∧ ¬ zoneLt .Observer .Cause ∧
      ¬ zoneLt .Effect .Observer) ∧
    ((∃ s, gLotus s = .Cause) ∧ ∃ s, gLotus s = .Effect) ∧
    (largeElim .Prop' .Type' = false ∧ largeElim .Prop' .Prop' ∧ largeElim .Type' .Type') ∧
    (gLotus .Prop' = .Cause ∧ gLotus .Type' = .Effect) ∧ (∀ s, fCIC (gLotus s) = some s) ∧
    fCIC .Observer = none ∧ (∃ s, fCIC .Cause = some s) ∧ (∃ s, fCIC .Effect = some s) ∧
    ∀ z, fCIC z = none ↔ z = .Observer := by
  refine ⟨by decide, ⟨⟨.Prop', rfl⟩, ⟨.Type', rfl⟩⟩, by decide, ⟨rfl, rfl⟩, fun s => ?_, rfl,
    ⟨_, rfl⟩, ⟨_, rfl⟩, fun z => ?_⟩
  · cases s <;> rfl
  · cases z <;> simp [fCIC]

/-- Universe levels `U n` ordered by `n`. ORACLE: 06-synthesis/LotusEquivalence.v : universe_hierarchy_infinite no_universe_contains_itself -/
theorem universe_lt (n : ℕ) : n < n + 1 ∧ ¬ n < n := ⟨Nat.lt_succ_self n, Nat.lt_irrefl n⟩

/-- The conjunction theorem; its excluded-middle clauses (`P ∨ ¬P`, and `P → Prov P ∨ (P ∧ ¬Prov P)`
  for an arbitrary `GodelSystem`) are classical logic, kept here for completeness.
  ORACLE: 06-synthesis/LotusEquivalence.v : lotus_CIC_structural_equivalence -/
theorem lotus_CIC_structural_equivalence :
    (fCIC .Cause = some .Prop' ∧ fCIC .Effect = some .Type') ∧ fCIC .Observer = none ∧
    (∀ s, fCIC (gLotus s) = some s) ∧ (zoneLt .Cause .Observer ∧ zoneLt .Observer .Effect) ∧
    largeElim .Prop' .Type' = false ∧ (∀ P : Prop, P ∨ ¬ P) ∧ (∀ n : ℕ, n < n + 1) ∧
    (∀ n : ℕ, ¬ n < n) ∧ ∀ (Prov : Prop → Prop) (P : Prop), P → Prov P ∨ (P ∧ ¬ Prov P) :=
  ⟨⟨rfl, rfl⟩, rfl, lotus_table.2.2.2.2.1, ⟨rfl, rfl⟩, rfl, Classical.em,
    Nat.lt_succ_self, Nat.lt_irrefl, fun Prov P hP => (Classical.em (Prov P)).imp id
      fun h => ⟨hP, h⟩⟩

end Lotus

/-! ## `Final.v` -/

namespace Final

open TDLean.Synthesis.Tower (KSystem)

/-- A `Final.v` symbol: rank and phase (`true` = `I_phase`). The five "prime symbols" are the
  `I`-phase symbols of rank `0, …, 4`. ORACLE: 06-synthesis/Final.v : Symbol -/
abbrev Sym := ℕ × Bool

/-- ORACLE: 06-synthesis/Final.v : prime_symbols -/
def primeSymbols : List Sym := [(0, true), (1, true), (2, true), (3, true), (4, true)]

/-- The thirteen "types" of `aimo3_domain` (lists of prime symbols, by rank).
  ORACLE: 06-synthesis/Final.v : aimo3_domain -/
def aimo3Types : List (List Sym) :=
  [[(0, true)], [(1, true)], [(2, true)], [(3, true)], [(4, true)],
   [(0, true), (1, true)], [(0, true), (2, true)], [(1, true), (3, true)],
   [(2, true), (4, true)],
   [(0, true), (1, true), (3, true)], [(1, true), (2, true), (4, true)],
   [(0, true), (1, true), (2, true)], [(0, true), (1, true), (3, true), (4, true)]]

/-- ORACLE: 06-synthesis/Final.v : AIMO3 aimo3_kernel aimo3_kern_in -/
def aimo3 : KSystem (List Sym) where
  domain e := e ∈ aimo3Types
  kernel e := e = [(2, true), (4, true)]
  kernel_in_domain e h := by subst h; decide

/-- `Final.v : three_things_suffice` with its hypothesis dropped: a kernel element is in the
  stage-1 domain of every system (it is already in the stage-0 domain, `KSystem.tower_domain`).
  ORACLE: 06-synthesis/Final.v : three_things_suffice -/
theorem three_things_suffice {α : Type*} (F0 : KSystem α) (e : α) (h : F0.kernel e) :
    (F0.tower 1).domain e :=
  (KSystem.tower_domain F0 1 e).2 (F0.kernel_in_domain e h)

/-- ORACLE: 06-synthesis/Final.v : five_prime_symbols types_are_compositions atom_gamma_is_type_g type_g_in_domain aimo3_gap_is_reachable one_step_closes_aimo3 type_ge_enters_domain aimo3_limit_is_closed AIMO3_CLOSED_INFORMATION_SYSTEM -/
theorem aimo3_facts :
    primeSymbols.length = 5 ∧
    ([(0, true)] ++ [(1, true)] = [(0, true), (1, true)] ∧
      [(0, true)] ++ [(2, true)] = [(0, true), (2, true)] ∧
      [(1, true)] ++ [(3, true)] = [(1, true), (3, true)] ∧
      ([(2, true)] ++ [(4, true)] : List Sym) = [(2, true), (4, true)]) ∧
    aimo3.domain [(2, true)] ∧ (∃ s, aimo3.domain [s]) ∧
    (aimo3.tower 1).domain [(2, true), (4, true)] ∧ ∀ e, ¬ aimo3.limit.kernel e :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, (by show ([(2, true)] : List Sym) ∈ aimo3Types; decide),
    ⟨(2, true), by show ([(2, true)] : List Sym) ∈ aimo3Types; decide⟩,
    three_things_suffice aimo3 _ rfl, fun _ h => h⟩

end Final

/-! ## `Complete.v` (≡ `CompleteMathProof.v`)

Same strata and depths as `MathAsEffect.v`; `tower n = 1/(n+1)` is `Cores.fGap`. -/

namespace Complete

open TDLean.Synthesis.Cores (fGap fGap_pos)
open TDLean.Synthesis.CoqCover4.MathAsEffect

/-- ORACLE: 06-synthesis/Complete.v : tower_pos tower_bound min_positive_depth C_to_O no_strata_in_cause O_to_Godel
  ORACLE: 06-synthesis/CompleteMathProof.v : tower_pos tower_bound min_positive_depth C_to_O no_strata_in_cause O_to_Godel -/
theorem complete_basic :
    (∀ n, fGap n > 0) ∧ (∀ n, 3 ≤ n → fGap n < 1 / 3) ∧
    (∀ s, 0 < depth s → depth .GaugeCirc ≤ depth s) ∧ (∀ s, ¬ IsCause (depth s)) ∧
    ∀ n, 3 ≤ n → IsCause (fGap n) ∧ ∀ s, fGap n ≠ depth s :=
  ⟨fGap_pos, fun n hn => (incompleteness_is_signature_of_triple n hn).1.2,
    strata_table.2.2.2.2.1, strata_table.1, incompleteness_is_signature_of_triple⟩

/-- ORACLE: 06-synthesis/Complete.v : observer_unique_minimum E_to_O O_to_E O_to_C
  ORACLE: 06-synthesis/CompleteMathProof.v : observer_unique_minimum E_to_O O_to_E O_to_C -/
theorem complete_observer :
    (∃! s : Stratum, 0 < depth s ∧ ∀ t, 0 < depth t → depth s ≤ depth t) ∧
    (fGap 1 = depth .CliffordT ∧ fGap 2 = depth .GaugeCirc ∧
      depth .CliffordT ≥ depth .GaugeCirc ∧ depth .GaugeCirc ≥ depth .GaugeCirc) ∧
    ∀ r, IsCause r ↔ 0 < r ∧ r < depth .GaugeCirc :=
  ⟨observer_unique_by_cause,
    ⟨observer_generates_effect.1, observer_generates_effect.2.1, observer_generates_effect.2.2.1,
      le_rfl⟩, fun _ => Iff.rfl⟩

/-- ORACLE: 06-synthesis/Complete.v : triple_completeness
  ORACLE: 06-synthesis/CompleteMathProof.v : triple_completeness -/
theorem triple_completeness :
    (∀ s, ¬ IsCause (depth s)) ∧
    (∃! s : Stratum, 0 < depth s ∧ ∀ t, 0 < depth t → depth s ≤ depth t) ∧
    (fGap 1 = depth .CliffordT ∧ fGap 2 = depth .GaugeCirc) ∧ (∀ n, fGap n > 0) ∧
    (¬ ∃ n, fGap n = 0) ∧ (∀ n, 3 ≤ n → IsCause (fGap n)) ∧
    (∃! s : Stratum, s = .GaugeCirc) ∧ ∀ r, IsCause r ↔ 0 < r ∧ r < depth .GaugeCirc :=
  ⟨strata_table.1, observer_unique_by_cause,
    ⟨observer_generates_effect.1, observer_generates_effect.2.1⟩, fGap_pos,
    fun ⟨n, hn⟩ => (fGap_pos n).ne' hn, fun n hn => (incompleteness_is_signature_of_triple n hn).1,
    ⟨.GaugeCirc, rfl, fun _ h => h⟩, fun _ => Iff.rfl⟩

end Complete

/-! ## `SharingGHS.v` -/

namespace SharingGHS

/-- ORACLE: 06-synthesis/SharingGHS.v : SharingStage -/
inductive Stage | Proofs | HonestyNotes | SelfTriple | Interpretive
  deriving DecidableEq

/-- ORACLE: 06-synthesis/SharingGHS.v : stage_depth -/
def stageDepth : Stage → ℕ
  | .Proofs => 0 | .HonestyNotes => 1 | .SelfTriple => 2 | .Interpretive => 3

/-- `true` = `RealVoice`, `false` = `Text`. ORACLE: 06-synthesis/SharingGHS.v : right_medium -/
def rightMediumIsVoice : Stage → Bool
  | .Proofs => false
  | _ => true

/-- The stage tables, and two trivial `ℕ` facts (`∃ b, n < b + 1`, no largest `n`).
  ORACLE: 06-synthesis/SharingGHS.v : proofs_are_foundation order_is_strict proofs_use_text meaning_uses_dialogue sharing_effect_bounded sharing_cause_unbounded SHARING_GHS -/
theorem sharing_table :
    (∀ s, s ≠ .Proofs → stageDepth .Proofs < stageDepth s) ∧
    (stageDepth .Proofs < stageDepth .HonestyNotes ∧
      stageDepth .HonestyNotes < stageDepth .SelfTriple ∧
      stageDepth .SelfTriple < stageDepth .Interpretive) ∧
    rightMediumIsVoice .Proofs = false ∧ (∀ s, s ≠ .Proofs → rightMediumIsVoice s = true) ∧
    (∀ n : ℕ, ∃ b, n < b + 1) ∧ ∀ n : ℕ, ∃ m, m > n := by
  refine ⟨fun s h => ?_, by decide, rfl, fun s h => ?_, fun n => ⟨n, by omega⟩,
    fun n => ⟨n + 1, by omega⟩⟩ <;> cases s <;> first | exact absurd rfl h | decide

end SharingGHS

end TDLean.Synthesis.CoqCover5

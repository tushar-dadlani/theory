/-
  TDLean.Synthesis.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of the Synthesis results whose *statement* is classical:
  `CoqCover2.level7_table`, `CoqCover5.Lotus.lotus_CIC_structural_equivalence`,
  `CoqCover6.SearchVerify.search_narrows`, `Tower.observer_exists_unique`.

  * `level7_table` counts `Sym7` with a derived `Fintype`; the counterpart uses an explicit
    duplicate-free list (`level7_table_list`, explicit-data).
  * `lotus_CIC_structural_equivalence` has excluded middle as a conjunct, so it is equivalent
    to it (`lotus_implies_em`); the counterpart weakens the two excluded-middle clauses to their
    double negations (`lotus_CIC_structural_equivalence_nn`).
  * `search_narrows` holds for a decidable kernel; for all systems it implies excluded middle.
  * `observer_exists_unique` (least element of an inhabited predicate on `ℕ`) holds for
    decidable predicates (`Nat.find` is choice-free) and its universal form implies excluded
    middle.
-/
import TDLean.Synthesis.CoqCover2
import TDLean.Synthesis.CoqCover5
import TDLean.Synthesis.CoqCover6
import TDLean.Synthesis.Tower
import TDLean.Core.ConstructiveRewordEnum

set_option linter.unusedDecidableInType false

namespace TDLean.Synthesis.ConstructiveReword

/-! ## `level7_table` -/

section Level7

open TDLean.Synthesis.CoqCover2

/-- Counterpart of `level7_table` (explicit-data). -/
theorem level7_table_list :
    (∃ l : List Sym7, l.Nodup ∧ (∀ s, s ∈ l) ∧ l.length = 7) ∧
    (sym7Compose .Iin .Iin = .Iin ∧ sym7Compose .Fi .Fi = .Fi ∧ sym7Compose .Nin .Nin = .Iin) ∧
    (sym7Compose .Iout .Iout = .Iout ∧ sym7Compose .Fout .Fout = .Fout ∧
      sym7Compose .Nout .Nout = .Iout) ∧
    (sym7Compose .Map .Iin = .Iout ∧ sym7Compose .Map .Nin = .Nout ∧
      sym7Compose .Map .Fi = .Fout) ∧
    (sym7Compose .Map .Iout = .Iin ∧ sym7Compose .Map .Nout = .Nin ∧
      sym7Compose .Map .Fout = .Fi) ∧
    sym7Compose .Map .Map ≠ .Map ∧
    sym7Compose (sym7Compose .Map .Map) (sym7Compose .Map .Map) = sym7Compose .Map .Map :=
  ⟨⟨Sym7.enumList, by decide, fun s => by cases s <;> decide, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, rfl⟩

/-- The counterpart implies the original's count (with choice, through `Fintype.card`). -/
theorem level7_card_of_list : Fintype.card Sym7 = 7 :=
  TDLean.Core.ConstructiveRewordEnum.card_of_list level7_table_list.1

end Level7

/-! ## `lotus_CIC_structural_equivalence` -/

section Lotus

open TDLean.Synthesis.CoqCover5.Lotus

/-- Counterpart of `lotus_CIC_structural_equivalence` (double-neg on the two excluded-middle
  clauses). -/
theorem lotus_CIC_structural_equivalence_nn :
    (fCIC .Cause = some .Prop' ∧ fCIC .Effect = some .Type') ∧ fCIC .Observer = none ∧
    (∀ s, fCIC (gLotus s) = some s) ∧ (zoneLt .Cause .Observer ∧ zoneLt .Observer .Effect) ∧
    largeElim .Prop' .Type' = false ∧ (∀ P : Prop, ¬ ¬ (P ∨ ¬ P)) ∧ (∀ n : ℕ, n < n + 1) ∧
    (∀ n : ℕ, ¬ n < n) ∧
    ∀ (Prov : Prop → Prop) (P : Prop), P → ¬ ¬ (Prov P ∨ (P ∧ ¬ Prov P)) :=
  ⟨⟨rfl, rfl⟩, rfl, fun s => by cases s <;> rfl, ⟨rfl, rfl⟩, rfl,
    fun _ h => h (Or.inr fun hp => h (Or.inl hp)), Nat.lt_succ_self, Nat.lt_irrefl,
    fun _ _ hP h => h (Or.inr ⟨hP, fun hp => h (Or.inl hp)⟩)⟩

/-- **The original is excluded middle**: it has `∀ P, P ∨ ¬ P` as a conjunct. -/
theorem lotus_implies_em
    (H : (fCIC .Cause = some .Prop' ∧ fCIC .Effect = some .Type') ∧ fCIC .Observer = none ∧
      (∀ s, fCIC (gLotus s) = some s) ∧ (zoneLt .Cause .Observer ∧ zoneLt .Observer .Effect) ∧
      largeElim .Prop' .Type' = false ∧ (∀ P : Prop, P ∨ ¬ P) ∧ (∀ n : ℕ, n < n + 1) ∧
      (∀ n : ℕ, ¬ n < n) ∧ ∀ (Prov : Prop → Prop) (P : Prop), P → Prov P ∨ (P ∧ ¬ Prov P)) :
    ∀ P : Prop, P ∨ ¬ P :=
  H.2.2.2.2.2.1

end Lotus

/-! ## `search_narrows` -/

section Search

open TDLean.Synthesis.CoqCover6.SearchVerify

/-- Counterpart of `search_narrows` (dec-hyp: the kernel is decidable). -/
theorem search_narrows_dec (F : FS) [DecidablePred F.kernel]
    (h : ∃ p, F.domain p ∧ p ≠ F.obs) :
    ((∀ p, p = F.obs → F.domain p) ∧ ∃ p, F.domain p ∧ ¬ p = F.obs) ∧
    (∀ p, F.domain p → F.kernel p ∨ p = F.obs ∨ (F.domain p ∧ ¬ F.kernel p)) ∧
    (∃ S : (ℕ → Prop) → ℕ → Prop, (∀ pred p, S pred p → pred p ∧ F.domain p) ∧
      ∀ pred p, pred p → F.domain p → ∃ q, S pred q ∧ pred q ∧ F.domain q) ∧
    ∃ loc, loc = F.obs :=
  ⟨⟨fun _ hp => hp ▸ F.obs_in_domain, h⟩,
    fun p hp => if hk : F.kernel p then Or.inl hk else Or.inr (Or.inr ⟨hp, hk⟩),
    ⟨fun pred p => pred p ∧ F.domain p, fun _ _ h => h, fun _ p h1 h2 => ⟨p, ⟨h1, h2⟩, h1, h2⟩⟩,
    ⟨_, rfl⟩⟩

/-- **The hypothesis is necessary**: the second clause of `search_narrows` for all systems
  gives excluded middle (domain everything, `obs := 0`, kernel `{p | p = 1 ∧ R}`). -/
theorem search_narrows_implies_em
    (H : ∀ F : FS, (∃ p, F.domain p ∧ p ≠ F.obs) →
      ∀ p, F.domain p → F.kernel p ∨ p = F.obs ∨ (F.domain p ∧ ¬ F.kernel p))
    (R : Prop) : R ∨ ¬ R := by
  let F : FS := ⟨fun _ => True, fun p => p = 1 ∧ R, fun _ _ => trivial, 0, trivial,
    fun p _ => Nat.zero_le p⟩
  rcases H F ⟨1, trivial, fun e => Nat.noConfusion e⟩ 1 trivial with h | h | h
  · exact Or.inl h.2
  · exact absurd h (fun e => Nat.noConfusion e)
  · exact Or.inr fun hR => h.2 ⟨rfl, hR⟩

end Search

/-! ## `observer_exists_unique` -/

/-- Counterpart of `observer_exists_unique` (dec-hyp). -/
theorem observer_exists_unique_dec (S : ℕ → Prop) [DecidablePred S] (h : ∃ n, S n) :
    ∃! obs, S obs ∧ ∀ m, S m → obs ≤ m :=
  ⟨Nat.find h, ⟨Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩,
    fun _ ⟨ho, hmin⟩ => Nat.le_antisymm (hmin _ (Nat.find_spec h)) (Nat.find_min' h ho)⟩

/-- **The hypothesis is necessary**: `observer_exists_unique` for all predicates gives excluded
  middle (`S n := n = 0 ∧ R ∨ n = 1`). -/
theorem observer_exists_unique_implies_em
    (H : ∀ S : ℕ → Prop, (∃ n, S n) → ∃! obs, S obs ∧ ∀ m, S m → obs ≤ m) (R : Prop) :
    R ∨ ¬ R := by
  obtain ⟨obs, ⟨hS, hmin⟩, -⟩ := H (fun n => (n = 0 ∧ R) ∨ n = 1) ⟨1, Or.inr rfl⟩
  have hle : obs ≤ 1 := hmin 1 (Or.inr rfl)
  match obs, hS, hmin, hle with
  | 0, hS, _, _ => exact hS.elim (fun h => Or.inl h.2) fun e => absurd e (by decide)
  | 1, _, hmin, _ => exact Or.inr fun hR => absurd (hmin 0 (Or.inl ⟨rfl, hR⟩)) (by decide)
  | n + 2, _, _, hle =>
    exact absurd (Nat.le_of_succ_le_succ hle) (Nat.not_succ_le_zero n)

end TDLean.Synthesis.ConstructiveReword

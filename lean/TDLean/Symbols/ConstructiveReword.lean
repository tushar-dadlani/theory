/-
  TDLean.Symbols.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of the Symbols results whose *statement* is classical:
  `CoqCover1.vanishingUnit_one`, `TheoryTower.still_incomplete_false`,
  `TheoryTower.embedding_respects_depth_false`, `TheoryTower.substrate_capacity_empty`,
  `CoqCover60.sym9_tables`, `HigherCounts.axis_equiv`.

  * `vanishingUnit_one` contains `Halts C ∨ ¬ Halts C` (which for all `C` implies LPO,
    `halts_em_implies_lpo`) and `(∃ p, kernel p) ↔ ¬ IsFixedPoint F` (which implies double-
    negation elimination, `kernel_iff_implies_dne`). The counterpart puts `¬¬` on both.
  * The three `TheoryTower` refutations are refutations of a `∀` over `GodelSystem`, a type
    that is inhabited only if every proposition is decided (`Packages.ConstructiveReword.
    stratumDecide`). Each is **equivalent to `¬¬ Nonempty GodelSystem`**: the counterparts
    take that as hypothesis (`…_nn`), and `…_implies_nn` shows it is necessary. In particular
    each original implies `¬¬ (∀ P, P ∨ ¬ P)` (`still_incomplete_false_implies_nn_em`).
  * `sym9_tables` and `axis_equiv` count over derived `Fintype`s; the counterparts use explicit
    duplicate-free lists (explicit-data), and `…_of_list(s)` recover the originals' counting
    clauses (with choice).
-/
import TDLean.Symbols.CoqCover1
import TDLean.Symbols.CoqCover60
import TDLean.Symbols.HigherCounts
import TDLean.Symbols.TheoryTower
import TDLean.Packages.ConstructiveReword
import TDLean.Core.ConstructiveRewordEnum

namespace TDLean.Symbols.ConstructiveReword

/-! ## `vanishingUnit_one` -/

section Vanishing

open TDLean.Symbols.CoqCover1
open TDLean.Spectral.EigenSystem (FormalSystem tower tower_limit)

/-- Counterpart of `vanishingUnit_one` (double-neg): the de Morgan clause becomes
  `¬¬ (∃ p, F.kernel p) ↔ ¬ IsFixedPoint F` and the excluded-middle clause
  `¬¬ (Halts C ∨ ¬ Halts C)`. -/
theorem vanishingUnit_one_nn :
    IsFixedPoint GodelianOneVU ∧ (∀ p, GodelianOneVU.domain p) ∧
    (∀ p, ¬ GodelianOneVU.kernel p) ∧
    (∀ F, IsFixedPoint F → (∀ p, F.domain p) → ∀ p, F.domain p ↔ GodelianOneVU.domain p) ∧
    ObserverStable GodelianOneVU ∧
    (∀ F : FormalSystem, ¬ ¬ (∃ p, F.kernel p) ↔ ¬ IsFixedPoint F) ∧
    (∀ C, ¬ ¬ (Halts C ∨ ¬ Halts C)) ∧
    (ObserverStable GodelianOneVU ∧
      (∀ F0 n p, (tower F0 n).kernel p → (tower F0 (n + 1)).domain p) ∧
      (∀ F0, IsFixedPoint (tower_limit F0)) ∧ (∀ p, ¬ GodelianOneVU.kernel p) ∧
      (∀ C, ¬ ¬ (Halts C ∨ ¬ Halts C)) ∧
      (∀ F, IsFixedPoint F → (∀ p, F.domain p) → ∀ p, F.domain p ↔ GodelianOneVU.domain p)) := by
  have total : ∀ p, GodelianOneVU.domain p := fun _ => ⟨0, trivial⟩
  have fixed : IsFixedPoint GodelianOneVU := fun _ h => h
  have ftg : ∀ F : FormalSystem, IsFixedPoint F → (∀ p, F.domain p) →
      ∀ p, F.domain p ↔ GodelianOneVU.domain p :=
    fun _ _ hd p => ⟨fun _ => total p, fun _ => hd p⟩
  have unst : ∀ F : FormalSystem, ¬ ¬ (∃ p, F.kernel p) ↔ ¬ IsFixedPoint F := fun F =>
    ⟨fun hnn h => hnn fun ⟨p, hp⟩ => h p hp, fun h hne => h fun p hp => hne ⟨p, hp⟩⟩
  have em : ∀ C, ¬ ¬ (Halts C ∨ ¬ Halts C) := fun _ h => h (Or.inr fun hc => h (Or.inl hc))
  exact ⟨fixed, total, fixed, ftg, ⟨fixed, total⟩, unst, em,
    ⟨fixed, total⟩, fun F0 n p h => Or.inr h, fun _ _ h => h, fixed, em, ftg⟩

/-- The limited principle of omniscience. -/
def LPO : Prop := ∀ f : ℕ → Bool, (∃ n, f n = true) ∨ ∀ n, f n = false

/-- **The original clause is not constructive**: `Halts C ∨ ¬ Halts C` for all `C` is LPO
  (`C n` has kernel `{p | f n = false}`, a fixed point iff `f n = true`). -/
theorem halts_em_implies_lpo (H : ∀ C, Halts C ∨ ¬ Halts C) : LPO := by
  intro f
  let C : ℕ → FormalSystem := fun n =>
    ⟨fun _ => True, fun _ => f n = false, fun _ _ => trivial⟩
  rcases H C with ⟨n, hn⟩ | hn
  · refine Or.inl ⟨n, ?_⟩
    cases hf : f n with
    | true => rfl
    | false => exact absurd hf (hn 0)
  · refine Or.inr fun n => ?_
    cases hf : f n with
    | false => rfl
    | true => exact absurd ⟨n, fun _ h => Bool.noConfusion (hf.symm.trans h)⟩ hn

/-- **The original clause is not constructive**: the de Morgan clause for all systems is
  double-negation elimination (kernel `{p | p = 0 ∧ R}`). -/
theorem kernel_iff_implies_dne (H : ∀ F : FormalSystem, (∃ p, F.kernel p) ↔ ¬ IsFixedPoint F)
    (R : Prop) (hnn : ¬ ¬ R) : R :=
  let ⟨_, h⟩ := (H ⟨fun _ => True, fun p => p = 0 ∧ R, fun _ _ => trivial⟩).2
    fun hfix => hnn fun hR => hfix 0 ⟨rfl, hR⟩
  h.2

end Vanishing

/-! ## `TheoryTower`: three refutations, each equivalent to `¬¬ Nonempty GodelSystem` -/

section Tower

open TDLean.Packages.Stratum TDLean.Symbols.TheoryTower

/-- The system with the encoding of `G` that proves nothing (choice-free `nothingProved`). -/
def nothingProvedOf (G : GodelSystem) : GodelSystem where
  provable _ := False
  encode := G.encode
  truth := G.truth
  soundness _ h := h.elim
  encode_truth := G.encode_truth

/-- Counterpart of `still_incomplete_false` (principle-hyp: `¬¬ Nonempty GodelSystem`). -/
theorem still_incomplete_false_nn (hG : ¬ ¬ Nonempty GodelSystem) :
    ¬ ∀ G : GodelSystem, (∃ P, CauseProof G P) → ∃ Q, CauseProof (godelExtension G) Q :=
  fun h => hG fun ⟨G₀⟩ =>
    let ⟨Q, hQ⟩ := h (nothingProvedOf G₀) ⟨True, trivial, fun h => h⟩
    extension_complete _ Q hQ

/-- **The hypothesis is necessary**: `still_incomplete_false` implies
  `¬¬ Nonempty GodelSystem`. -/
theorem still_incomplete_false_implies_nn
    (H : ¬ ∀ G : GodelSystem, (∃ P, CauseProof G P) → ∃ Q, CauseProof (godelExtension G) Q) :
    ¬ ¬ Nonempty GodelSystem :=
  fun hn => H fun G => absurd ⟨G⟩ hn

/-- Hence `still_incomplete_false` implies `¬¬` excluded middle (a `GodelSystem` decides every
  proposition, `Packages.ConstructiveReword.stratum_em`). -/
theorem still_incomplete_false_implies_nn_em
    (H : ¬ ∀ G : GodelSystem, (∃ P, CauseProof G P) → ∃ Q, CauseProof (godelExtension G) Q) :
    ¬ ¬ ∀ P : Prop, P ∨ ¬ P :=
  fun hn => still_incomplete_false_implies_nn H fun ⟨G⟩ =>
    hn (TDLean.Packages.ConstructiveReword.stratum_em G)

/-- Counterpart of `embedding_respects_depth_false` (principle-hyp:
  `¬¬ Nonempty GodelSystem`). -/
theorem embedding_respects_depth_false_nn (hG : ¬ ¬ Nonempty GodelSystem) :
    ¬ ∀ T₁ T₂ : FormalTheory, SoundEmbedding T₁ T₂ →
      T₁.depth = T₂.depth ∨ depthLt T₂.depth T₁.depth := fun h => hG fun ⟨G⟩ =>
  (h ⟨G, .zero⟩ ⟨G, .one⟩ (fun _ h => h)).elim (fun e => Depth.noConfusion e) id

/-- **The hypothesis is necessary** for `embedding_respects_depth_false`. -/
theorem embedding_respects_depth_false_implies_nn
    (H : ¬ ∀ T₁ T₂ : FormalTheory, SoundEmbedding T₁ T₂ →
      T₁.depth = T₂.depth ∨ depthLt T₂.depth T₁.depth) :
    ¬ ¬ Nonempty GodelSystem :=
  fun hn => H fun T₁ _ _ => absurd ⟨T₁.system⟩ hn

/-- Counterpart of `substrate_capacity_empty` (principle-hyp: `¬¬ Nonempty GodelSystem`). -/
theorem substrate_capacity_empty_nn (hG : ¬ ¬ Nonempty GodelSystem) (d : Depth)
    (hd : d ≠ .zero) : ¬ HasIncompleteness d := fun h => hG fun ⟨G⟩ => by
  have hd' : depthLt .third d ∨ d = .third := by
    cases d with
    | zero => exact absurd rfl hd
    | third => exact Or.inr rfl
    | half => exact Or.inl trivial
    | one => exact Or.inl trivial
  obtain ⟨P, hP⟩ := h hd' (godelExtension G)
  exact extension_complete _ P hP

/-- **The hypothesis is necessary** for `substrate_capacity_empty` (at any depth). -/
theorem substrate_capacity_empty_implies_nn (d : Depth) (H : ¬ HasIncompleteness d) :
    ¬ ¬ Nonempty GodelSystem :=
  fun hn => H fun _ G => absurd ⟨G⟩ hn

end Tower

/-! ## `sym9_tables` -/

section Sym9

attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

open TDLean.Symbols.CoqCover60
open TDLean.Packages.GHS (Sym3 gForward Sym7 compose7)

private instance : TDLean.Core.ListDecide.Enum TDLean.Symbols.CoqCover60.L1 :=
  ⟨L1.enumList, fun x => List.mem_of_getElem? (L1.enumList_getElem?_ctorIdx_eq x)⟩
private instance : TDLean.Core.ListDecide.Enum TDLean.Symbols.CoqCover60.L5 :=
  ⟨L5.enumList, fun x => List.mem_of_getElem? (L5.enumList_getElem?_ctorIdx_eq x)⟩
private instance : TDLean.Core.ListDecide.Enum TDLean.Packages.GHS.Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩
private instance : TDLean.Core.ListDecide.Enum TDLean.Packages.GHS.Sym7 :=
  ⟨Sym7.enumList, fun x => List.mem_of_getElem? (Sym7.enumList_getElem?_ctorIdx_eq x)⟩

/-- Counterpart of `sym9_tables` (explicit-data): the energy sum over an explicit
  duplicate-free list of all seven symbols. -/
theorem sym9_tables_list :
    (∀ s : L1, s = .existsSym) ∧ composeL1 .existsSym .existsSym = .existsSym ∧
    (gForward .I .I = .I ∧ gForward .N .N = .I ∧ gForward .F .F = .F) ∧
    (∀ a b c, gForward (gForward a b) c = gForward a (gForward b c)) ∧
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧
    gForward (gForward .N .N) .I = gForward .N (gForward .N .I) ∧
    metric (metric .X .H) .O ≠ metric .X (metric .H .O) ∧
    (∀ s, metric .M s = .M) ∧
    applyMap .Map .Map = .Iin ∧ Sym7.Map ≠ .Iin ∧
    (applyMap .Map .Iin = .Iout ∧ applyMap .Map .Nin = .Nout ∧ applyMap .Map .Fin = .Fout ∧
      applyMap .Map .Iout = .Iin ∧ applyMap .Map .Nout = .Nin ∧ applyMap .Map .Fout = .Fin) ∧
    (∃ l : List Sym7, l.Nodup ∧ (∀ s, s ∈ l) ∧ (l.map energyL7).sum = 9) ∧
    energyL7 .Iin + energyL7 .Nin + energyL7 .Fin =
      energyL7 .Iout + energyL7 .Nout + energyL7 .Fout ∧
    energyL7 .Map = 1 :=
  ⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
    by decide, by decide, ⟨Sym7.enumList, by decide, fun s => by cases s <;> decide, rfl⟩,
    rfl, rfl⟩

/-- The counterpart implies the original's sum clause (with choice, through `Finset`). -/
theorem sym9_energy_sum_of_list : ∑ s, energyL7 s = 9 :=
  TDLean.Core.ConstructiveRewordEnum.sum_of_list energyL7
    sym9_tables_list.2.2.2.2.2.2.2.2.2.2.2.1

end Sym9

/-! ## `axis_equiv` -/

section Axis

open TDLean.Symbols.HigherCounts

/-- Counterpart of `axis_equiv` (explicit-data): the count `5 = 3 + 2` with explicit
  duplicate-free enumerations of the three types. -/
theorem axis_equiv_lists : Function.Bijective proj ∧
    ∃ (l0 : List Sym0) (l90 : List Sym90) (l45 : List Sym45),
      l0.Nodup ∧ (∀ s, s ∈ l0) ∧ l90.Nodup ∧ (∀ s, s ∈ l90) ∧ l45.Nodup ∧ (∀ s, s ∈ l45) ∧
      l0.length = l90.length + l45.length := by
  refine ⟨⟨fun a b h => ?_, fun s => ?_⟩, Sym0.enumList, Sym90.enumList, Sym45.enumList,
    by decide, fun s => by cases s <;> decide, by decide, fun s => by cases s <;> decide,
    by decide, fun s => by cases s <;> decide, rfl⟩
  · rcases a with a | a <;> rcases b with b | b <;> cases a <;> cases b <;>
      first | rfl | exact absurd h (by decide)
  · cases s
    exacts [⟨.inl .F, rfl⟩, ⟨.inl .I, rfl⟩, ⟨.inr .fwd, rfl⟩, ⟨.inl .N, rfl⟩, ⟨.inr .inv, rfl⟩]

/-- The counterpart implies the original's count (with choice, through `Fintype.card`). -/
theorem axis_card_of_lists :
    Fintype.card Sym0 = Fintype.card Sym90 + Fintype.card Sym45 := by
  obtain ⟨-, l0, l90, l45, n0, c0, n90, c90, n45, c45, e⟩ := axis_equiv_lists
  rw [TDLean.Core.ConstructiveRewordEnum.card_of_list ⟨l0, n0, c0, rfl⟩,
    TDLean.Core.ConstructiveRewordEnum.card_of_list ⟨l90, n90, c90, rfl⟩,
    TDLean.Core.ConstructiveRewordEnum.card_of_list ⟨l45, n45, c45, rfl⟩, e]

end Axis

end TDLean.Symbols.ConstructiveReword

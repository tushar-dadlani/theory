/-
  TDLean.Symbols.TheoryTower -- `05-higher-symbols/TheoryTower.v`: the "Gödel extension"
  of a Gödel system is complete, so the file's one Admitted step is false.

  ORACLE: 05-higher-symbols/TheoryTower.v

  WHAT THE ROCQ FILE PROVES. Over the `GodelSystem` record of `packages/Stratum/StratumTypes.v`
  (`Packages.Stratum.GodelSystem`, same fields): a four-point `Depth` chain, sound
  embeddings (reflexive, transitive: confirmed), and `GodelExtension G`, which adds every
  true-but-unprovable sentence of `G` as provable. It proves the extension extends `G` and
  proves `G`'s Gödel sentences (confirmed), and **Admits** `godel_extension_still_incomplete`:
  if `G` has a Gödel sentence, so does `GodelExtension G`.

  FALSE. `GodelExtension G` proves every true sentence (`extension_complete`, no axioms):
  if `Q` holds and `G` does not prove it, the added disjunct does. So the extension never
  has a Gödel sentence, and the Admitted lemma fails at the system that proves nothing,
  `provable := False` (`still_incomplete_false`). With the file's own import of
  `ClassicalDescription` (which builds that system), the Admitted lemma proves `False`; the
  file's banner says "0 Admitted" (contradicting its own line 24).

  Also: `functor_faithful`'s hypotheses include `depth_lt D_one D_half`, which is `False`,
  so it is vacuous (`functor_faithful_vacuous`); "Theorem 3: Full" (`embedding_respects_depth`)
  is only a `Definition`, and as a universal claim it is false (`embedding_respects_depth_false`);
  `SubstrateCapacity d` is uninhabited for every `d ≠ D_zero`, as its `has_incompleteness`
  field demands a Gödel sentence of every system (`substrate_capacity_empty`).
-/
import TDLean.Packages.Stratum

namespace TDLean.Symbols.TheoryTower

open TDLean.Packages.Stratum

/-- ORACLE: 05-higher-symbols/TheoryTower.v : GodelExtension -/
def godelExtension (G : GodelSystem) : GodelSystem where
  provable n := G.provable n ∨ (G.truth n ∧ ¬ G.provable n)
  encode := G.encode
  truth := G.truth
  soundness n h := h.elim (G.soundness n) (fun h => h.1)
  encode_truth := G.encode_truth

/-- ORACLE: 05-higher-symbols/TheoryTower.v : godel_extension_extends,
  godel_extension_strictly_stronger -/
theorem extension_extends (G : GodelSystem) (P : Prop) :
    (EffectProof G P → EffectProof (godelExtension G) P) ∧
    (CauseProof G P → EffectProof (godelExtension G) P) :=
  ⟨Or.inl, fun ⟨hP, hn⟩ => Or.inr ⟨(G.encode_truth P).2 hP, hn⟩⟩

/-- **The extension has no Gödel sentence at all** (axiom-free).
  ORACLE: 05-higher-symbols/TheoryTower.v : godel_extension_still_incomplete -/
theorem extension_complete (G : GodelSystem) (Q : Prop) : ¬ CauseProof (godelExtension G) Q :=
  fun ⟨hQ, hn⟩ =>
    have hnp : ¬ G.provable (G.encode Q) := fun hp => hn (Or.inl hp)
    hn (Or.inr ⟨(G.encode_truth Q).2 hQ, hnp⟩)

open Classical in
/-- The system that proves nothing. -/
noncomputable def nothingProved : GodelSystem where
  provable _ := False
  encode P := if P then 1 else 0
  truth n := n = 1
  soundness _ h := h.elim
  encode_truth P := by by_cases h : P <;> simp [h]

/-- **`godel_extension_still_incomplete` (Admitted) is false**: `nothingProved` has the Gödel
  sentence `True`, its extension has none.
  ORACLE: 05-higher-symbols/TheoryTower.v : godel_extension_still_incomplete -/
theorem still_incomplete_false :
    ¬ ∀ G : GodelSystem, (∃ P, CauseProof G P) → ∃ Q, CauseProof (godelExtension G) Q :=
  fun h =>
    let ⟨Q, hQ⟩ := h nothingProved ⟨True, trivial, fun h => h⟩
    extension_complete nothingProved Q hQ

/-- ORACLE: 05-higher-symbols/TheoryTower.v : Depth -/
inductive Depth | zero | third | half | one
  deriving DecidableEq

/-- ORACLE: 05-higher-symbols/TheoryTower.v : depth_lt -/
def depthLt : Depth → Depth → Prop
  | .zero, .third | .zero, .half | .zero, .one | .third, .half | .third, .one | .half, .one =>
    True
  | _, _ => False

/-- ORACLE: 05-higher-symbols/TheoryTower.v : depth_lt_irrefl, depth_lt_trans,
  depth_total_order -/
theorem depthLt_strict_total :
    (∀ d, ¬ depthLt d d) ∧ (∀ a b c, depthLt a b → depthLt b c → depthLt a c) ∧
    (∀ a b, a = b ∨ depthLt a b ∨ depthLt b a) := by
  refine ⟨fun d => by cases d <;> simp [depthLt], fun a b c => ?_, fun a b => ?_⟩
  · cases a <;> cases b <;> cases c <;> simp [depthLt]
  · cases a <;> cases b <;> simp [depthLt]

/-- `functor_faithful` assumes `depth_lt D_one D_half`, which is `False`: vacuous.
  ORACLE: 05-higher-symbols/TheoryTower.v : functor_faithful -/
theorem functor_faithful_vacuous : ¬ depthLt .one .half := id

/-- ORACLE: 05-higher-symbols/TheoryTower.v : FormalTheory -/
structure FormalTheory where
  system : GodelSystem
  depth : Depth

/-- ORACLE: 05-higher-symbols/TheoryTower.v : SoundEmbedding -/
def SoundEmbedding (T₁ T₂ : FormalTheory) : Prop :=
  ∀ P, EffectProof T₁.system P → EffectProof T₂.system P

/-- **"Theorem 3: Full"** (`embedding_respects_depth`, stated only as a `Definition`) is false
  as a universal claim: one system placed at depths `0` and `1` embeds both ways, but the
  depths are neither equal nor ordered the required way.
  ORACLE: 05-higher-symbols/TheoryTower.v : embedding_respects_depth -/
theorem embedding_respects_depth_false :
    ¬ ∀ T₁ T₂ : FormalTheory, SoundEmbedding T₁ T₂ →
      T₁.depth = T₂.depth ∨ depthLt T₂.depth T₁.depth := by
  intro h
  rcases h ⟨nothingProved, .zero⟩ ⟨nothingProved, .one⟩ (fun _ h => h) with h | h
  · cases h
  · exact h

/-- ORACLE: 05-higher-symbols/TheoryTower.v : SubstrateCapacity (field has_incompleteness) -/
def HasIncompleteness (d : Depth) : Prop :=
  depthLt .third d ∨ d = .third → ∀ G : GodelSystem, ∃ P, CauseProof G P

/-- `SubstrateCapacity d`'s field `has_incompleteness` fails at every depth past `0`: the
  extension of any system is complete. (The record is unused in the file.)
  ORACLE: 05-higher-symbols/TheoryTower.v : SubstrateCapacity -/
theorem substrate_capacity_empty (d : Depth) (hd : d ≠ .zero) : ¬ HasIncompleteness d := by
  intro h
  have hd' : depthLt .third d ∨ d = .third := by
    cases d <;> simp_all [depthLt]
  obtain ⟨P, hP⟩ := h hd' (godelExtension nothingProved)
  exact extension_complete _ P hP

end TDLean.Symbols.TheoryTower

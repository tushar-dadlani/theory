/-
  TDLean.Complexity.CoqCover2 -- the unnamed results of `PvsNP_Sieve.v` and `ThreeSAT_complete.v`
  (phase 2 of the Coq migration).

  The two files share a "Merkle DAG" development. Every result is definitional: `build_dag1` and
  `build_dag2` put the same leaves in their `input` / `residual` fields, so their root hashes agree
  by `rfl`; `apply_iso_to_morph iso f := f`, so "all 16 isomorphisms fix the dagger" is `f = f`;
  `iso_preserves_pred iso φ` is `P ↔ P`. The satisfiability hypotheses (`sat σ φ = true`) are never
  used, and nothing connects the DAG to solving 3-SAT. The "16 isomorphisms" are not shown to be
  distinct or to form a group.

  `ThreeSAT_complete.v` differs in `build_tree` (balanced split instead of pairwise combine; it
  never enters a statement below) and in its axiom `compose_morph`, which is inconsistent
  (`Complexity.ThreeSAT.compose_morph_inconsistent`); its `compose_id_right` is about that axiom.
  Its other results are the same statements as `PvsNP_Sieve.v`'s and are covered here.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import TDLean.Complexity.ThreeSAT

namespace TDLean.Complexity.CoqCover2

open TDLean.Complexity.ThreeSAT (Hash MerkleNode rootHash combine DAGMorphism xorBits)

/-- `PvsNP_Sieve.v : resize`. -/
def resize : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, [] => false :: resize n []
  | n + 1, b :: t => b :: resize n t

/-- `PvsNP_Sieve.v : Literal`, `Clause`, `Formula`, `Assignment`. -/
structure SLit where
  var : ℕ
  polarity : Bool

abbrev SClause := SLit × SLit × SLit
abbrev SFormula := List SClause
abbrev SAssignment := ℕ → Bool

def sEvalLit (σ : SAssignment) (l : SLit) : Bool := if l.polarity then σ l.var else !σ l.var

def sEvalClause (σ : SAssignment) : SClause → Bool
  | (l1, l2, l3) => sEvalLit σ l1 || sEvalLit σ l2 || sEvalLit σ l3

/-- `PvsNP_Sieve.v : sat`. -/
def sat (σ : SAssignment) (φ : SFormula) : Bool := φ.all (sEvalClause σ)

def makeLeaf (v : List Bool) : MerkleNode := .leaf (.leafHash v)

/-- `PvsNP_Sieve.v : pairwise_combine`, `build_tree_aux`, `build_tree`. -/
def pairwiseCombine : List MerkleNode → List MerkleNode
  | [] => []
  | [n] => [n]
  | l :: r :: rest => combine l r :: pairwiseCombine rest

def buildTreeAux : ℕ → List MerkleNode → MerkleNode
  | 0, [] => .leaf (.leafHash [])
  | 0, n :: _ => n
  | _ + 1, [] => .leaf (.leafHash [])
  | _ + 1, [n] => n
  | f + 1, nodes => buildTreeAux f (pairwiseCombine nodes)

def buildTree (nodes : List MerkleNode) : MerkleNode := buildTreeAux nodes.length nodes

def encodeLit (l : SLit) : List Bool := [l.polarity] ++ resize 8 [l.var % 2 == 0]

def encodeClause : SClause → List Bool
  | (l1, l2, l3) => encodeLit l1 ++ encodeLit l2 ++ encodeLit l3

def encodeFormula (φ : SFormula) : List Bool := φ.flatMap encodeClause

def encodeAssignment (n : ℕ) (σ : SAssignment) : List Bool := (List.range n).map σ

structure DAG1 where
  input : MerkleNode
  output : MerkleNode
  residual : MerkleNode
  root : MerkleNode

structure DAG2 where
  input : MerkleNode
  residual : MerkleNode
  root : MerkleNode

def buildDag1 (n : ℕ) (φ : SFormula) (σ : SAssignment) : DAG1 :=
  let inp := encodeFormula φ
  let res := xorBits inp (encodeAssignment n σ)
  ⟨makeLeaf inp, makeLeaf (encodeAssignment n σ), makeLeaf res,
    buildTree [makeLeaf inp, makeLeaf (encodeAssignment n σ), makeLeaf res]⟩

def buildDag2 (n : ℕ) (φ : SFormula) (σ : SAssignment) : DAG2 :=
  let inp := encodeFormula φ
  let res := xorBits inp (encodeAssignment n σ)
  ⟨makeLeaf inp, makeLeaf res, buildTree [makeLeaf inp, makeLeaf res]⟩

/-- `PvsNP_Sieve.v : BinOp` and the five generating "isomorphisms". -/
abbrev BinOp := Bool → Bool → Bool

def isoId : BinOp → BinOp := fun f => f
def isoNegL : BinOp → BinOp := fun f a b => f (!a) b
def isoNegR : BinOp → BinOp := fun f a b => f a (!b)
def isoNegOut : BinOp → BinOp := fun f a b => !(f a b)
def isoSwap : BinOp → BinOp := fun f a b => f b a

/-- `PvsNP_Sieve.v : all_16_isos`. -/
def all16Isos : List (BinOp → BinOp) :=
  [isoId, isoNegL, isoNegR, isoNegOut, isoSwap,
   fun f => isoNegL (isoNegR f), fun f => isoNegL (isoNegOut f), fun f => isoNegL (isoSwap f),
   fun f => isoNegR (isoNegOut f), fun f => isoNegR (isoSwap f), fun f => isoNegOut (isoSwap f),
   fun f => isoNegL (isoNegR (isoNegOut f)), fun f => isoNegL (isoNegR (isoSwap f)),
   fun f => isoNegL (isoNegOut (isoSwap f)), fun f => isoNegR (isoNegOut (isoSwap f)),
   fun f => isoNegL (isoNegR (isoNegOut (isoSwap f)))]

/-- `PvsNP_Sieve.v : dagger`. -/
def dagger {A B : MerkleNode} : DAGMorphism A B → DAGMorphism B A
  | .idMorph m => .idMorph m
  | .combMorph l r => .dagMorph l r
  | .dagMorph l r => .combMorph l r

/-- `PvsNP_Sieve.v : apply_iso_to_morph` -- ignores the isomorphism. -/
def applyIsoToMorph (_ : BinOp → BinOp) {A B : MerkleNode} (f : DAGMorphism A B) :
    DAGMorphism A B := f

/-- `PvsNP_Sieve.v : compose_id_morph_r` -- the identity function. -/
def composeIdMorphR {A B : MerkleNode} (f : DAGMorphism A B) : DAGMorphism A B := f

abbrev AssignmentPred := SAssignment → Prop

def satisfiesPred (φ : SFormula) : AssignmentPred := fun σ => sat σ φ = true

def dag1Pred (n : ℕ) (φ : SFormula) : AssignmentPred := fun σ =>
  sat σ φ = true ∧ rootHash (buildDag1 n φ σ).input = .leafHash (encodeFormula φ)

def dag2Pred (n : ℕ) (φ : SFormula) : AssignmentPred := fun σ =>
  sat σ φ = true ∧ rootHash (buildDag2 n φ σ).input = .leafHash (encodeFormula φ)

/-- `PvsNP_Sieve.v : iso_preserves_pred` -- `P ↔ P`, the isomorphism does not occur. -/
def IsoPreservesPred (_ : BinOp → BinOp) (φ : SFormula) : Prop :=
  ∀ σ, satisfiesPred φ σ ↔ satisfiesPred φ σ

/-- ORACLE: complexity-sat/PvsNP_Sieve.v : resize_length -/
theorem resize_length : ∀ n v, (resize n v).length = n
  | 0, _ => rfl
  | n + 1, [] => by simp [resize, resize_length n]
  | n + 1, _ :: _ => by simp [resize, resize_length n]

/-- ORACLE: complexity-sat/PvsNP_Sieve.v : dagger_involutive -/
theorem dagger_involutive {A B : MerkleNode} (f : DAGMorphism A B) : dagger (dagger f) = f := by
  cases f <;> rfl

/-- ORACLE: complexity-sat/PvsNP_Sieve.v : xor_bits_length -/
theorem xor_bits_length : ∀ a b : List Bool, a.length = b.length → (xorBits a b).length = a.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [xorBits, List.length_cons] at h ⊢
    rw [xor_bits_length xs ys (Nat.succ.inj h)]

/-- The small bookkeeping lemmas.
  ORACLE: complexity-sat/PvsNP_Sieve.v : sixteen_isos negb_negb_id iso_negL_invol iso_negR_invol iso_negOut_invol iso_swap_invol dagger_id compose_id_right -/
theorem sieve_small :
    all16Isos.length = 16 ∧ (∀ b : Bool, (!!b) = b) ∧
    (∀ f a b, isoNegL (isoNegL f) a b = f a b) ∧ (∀ f a b, isoNegR (isoNegR f) a b = f a b) ∧
    (∀ f a b, isoNegOut (isoNegOut f) a b = f a b) ∧ (∀ f a b, isoSwap (isoSwap f) a b = f a b) ∧
    (∀ A : MerkleNode, dagger (DAGMorphism.idMorph A) = .idMorph A) ∧
    (∀ (A B : MerkleNode) (f : DAGMorphism A B), composeIdMorphR f = f) :=
  ⟨rfl, Bool.not_not, fun _ _ _ => by simp [isoNegL], fun _ _ _ => by simp [isoNegR],
    fun _ _ _ => by simp [isoNegOut], fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- ORACLE: complexity-sat/PvsNP_Sieve.v : assignment_pred_extensionality -/
theorem assignment_pred_extensionality (P Q : AssignmentPred) (h : ∀ σ, P σ ↔ Q σ) : P = Q :=
  funext fun σ => propext (h σ)

/-- The DAG facts, all by `rfl` (the `sat` hypotheses are unused).
  ORACLE: complexity-sat/PvsNP_Sieve.v : dag2_dagger_recovers_dag1 all_16_isos_fix_dagger dag_predicates_agree dag_predicates_equal all_isos_preserve_sat merkle_dag_sat_soundness merkle_dag_residual_consistency predicate_extraction_soundness full_merkle_dag_proof -/
theorem sieve_dag_facts :
    (∀ n φ σ, sat σ φ = true →
      dagger (DAGMorphism.combMorph (buildDag2 n φ σ).input (buildDag2 n φ σ).residual) =
        .dagMorph (buildDag2 n φ σ).input (buildDag2 n φ σ).residual) ∧
    (∀ (A B : MerkleNode) (f : DAGMorphism A B) iso, iso ∈ all16Isos → applyIsoToMorph iso f = f) ∧
    (∀ n φ σ, dag1Pred n φ σ ↔ dag2Pred n φ σ) ∧
    (∀ n φ, dag1Pred n φ = dag2Pred n φ) ∧
    (∀ iso φ, iso ∈ all16Isos → IsoPreservesPred iso φ) ∧
    (∀ n φ σ, sat σ φ = true →
      rootHash (buildDag1 n φ σ).input = rootHash (buildDag2 n φ σ).input) ∧
    (∀ n φ σ, sat σ φ = true →
      rootHash (buildDag1 n φ σ).residual = rootHash (buildDag2 n φ σ).residual) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => Iff.rfl,
    fun _ _ => assignment_pred_extensionality _ _ fun _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- `full_merkle_dag_proof` of `PvsNP_Sieve.v` (and `predicate_extraction_soundness`), assembled.
  ORACLE: complexity-sat/PvsNP_Sieve.v : full_merkle_dag_proof predicate_extraction_soundness -/
theorem full_merkle_dag_proof (n : ℕ) (φ : SFormula) (σ : SAssignment) (_ : sat σ φ = true) :
    dag1Pred n φ = dag2Pred n φ ∧
    rootHash (buildDag1 n φ σ).input = rootHash (buildDag2 n φ σ).input ∧
    rootHash (buildDag1 n φ σ).residual = rootHash (buildDag2 n φ σ).residual ∧
    (∀ (A B : MerkleNode) (f : DAGMorphism A B), dagger (dagger f) = f) ∧
    (∀ iso, iso ∈ all16Isos → IsoPreservesPred iso φ) ∧
    (∀ iso, iso ∈ all16Isos → ∀ (A B : MerkleNode) (f : DAGMorphism A B),
      applyIsoToMorph iso f = f) :=
  ⟨sieve_dag_facts.2.2.2.1 n φ, rfl, rfl, fun _ _ f => dagger_involutive f,
    fun _ _ => fun _ => Iff.rfl, fun _ _ _ _ _ => rfl⟩

/-- `ThreeSAT_complete.v`'s copies of the same statements (its `full_merkle_dag_proof` drops the
  two predicate conjuncts; its `build_tree` differs, but no statement mentions a root).
  ORACLE: complexity-sat/ThreeSAT_complete.v : resize_length sixteen_isos dagger_involutive negb_negb_id iso_negL_invol iso_negR_invol iso_negOut_invol iso_swap_invol dag2_dagger_recovers_dag1 all_16_isos_fix_dagger merkle_dag_sat_soundness merkle_dag_residual_consistency dagger_id full_merkle_dag_proof -/
theorem threeSAT_complete_cover :
    (∀ n v, (resize n v).length = n) ∧ all16Isos.length = 16 ∧
    (∀ {A B : MerkleNode} (f : DAGMorphism A B), dagger (dagger f) = f) ∧
    (∀ n φ σ, sat σ φ = true →
      rootHash (buildDag1 n φ σ).input = rootHash (buildDag2 n φ σ).input ∧
      rootHash (buildDag1 n φ σ).residual = rootHash (buildDag2 n φ σ).residual ∧
      (∀ (A B : MerkleNode) (f : DAGMorphism A B), dagger (dagger f) = f) ∧
      (∀ iso, iso ∈ all16Isos → ∀ (A B : MerkleNode) (f : DAGMorphism A B),
        applyIsoToMorph iso f = f)) :=
  ⟨resize_length, rfl, dagger_involutive, fun _ _ _ _ =>
    ⟨rfl, rfl, fun _ _ f => dagger_involutive f, fun _ _ _ _ _ => rfl⟩⟩

end TDLean.Complexity.CoqCover2

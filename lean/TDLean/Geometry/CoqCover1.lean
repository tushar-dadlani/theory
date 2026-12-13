/-
  TDLean.Geometry.CoqCover1 -- the unnamed results of `geometry-metric/SDF.v`
  (phase 2 of the Coq migration: every Coq result gets a checked or recorded outcome).

  `SDF.v` ("Semantic Document Format") is not geometry: it models a document format with
  node-type tags, an abstract content hash, provenance chains, diffs, an HTML fallback table,
  wire-format predicates and an "ownership score". Everything is ported here verbatim. The
  file's `Parameter`s (`hash_fn`, `encode`, `decode`) become arguments and its `Axiom`s
  hypotheses (they have a model: any injective coding of `ℕ × List ℕ × List ℕ`; note that a
  real truncated SHA-256 is *not* injective, so `hash_content_sensitive` /
  `hash_children_sensitive` do not "model real SHA-256 properties" as the file claims).
  The Admitted `different_content_different_hash` follows from `hash_content_sensitive`.
  Item 2 of `SDF_INVARIANTS` ("hash determinism") is `x = x`.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/

import Mathlib.Tactic.Common
import Mathlib.Logic.Equiv.List

namespace TDLean.Geometry.CoqCover1

/-! ### Part 1: node model -/

/-- `SDF.v : NodeType`. -/
inductive NodeType
  | paragraph | chapter | blockquote | figure | list | footnote | heading | table | math
  | codeBlock | document | text | em | strong | unknown
  deriving DecidableEq, Repr

/-- `SDF.v : node_type_byte`. -/
def nodeTypeByte : NodeType → ℕ
  | .paragraph => 1 | .chapter => 2 | .blockquote => 3 | .figure => 4 | .list => 5
  | .footnote => 6 | .heading => 7 | .table => 8 | .math => 11 | .codeBlock => 12
  | .document => 15 | .text => 16 | .em => 17 | .strong => 18 | .unknown => 255

/-- `SDF.v : is_block`. -/
def isBlock : NodeType → Bool
  | .text | .em | .strong | .unknown => false
  | _ => true

/-- `SDF.v : is_inline`. -/
def isInline (t : NodeType) : Bool := !isBlock t

/-- ORACLE: geometry-metric/SDF.v : block_inline_partition -/
theorem block_inline_partition (t : NodeType) : isBlock t = true ↔ isInline t = false := by
  cases t <;> decide

/-- ORACLE: geometry-metric/SDF.v : document_is_block doc_root_block -/
theorem document_is_block : isBlock .document = true := rfl

/-- ORACLE: geometry-metric/SDF.v : unknown_not_block -/
theorem unknown_not_block : isBlock .unknown = false := rfl

/-- `SDF.v : html_fallback`. -/
def htmlFallback : NodeType → String
  | .paragraph => "p" | .chapter => "section" | .blockquote => "blockquote"
  | .figure => "figure" | .list => "ul" | .footnote => "aside" | .heading => "h2"
  | .table => "table" | .math => "math" | .codeBlock => "pre" | .document => "main"
  | .text => "span" | .em => "em" | .strong => "strong" | .unknown => "span"

/-- ORACLE: geometry-metric/SDF.v : fallback_nonempty -/
theorem fallback_nonempty (t : NodeType) : htmlFallback t ≠ "" := by
  cases t <;> simp [htmlFallback]

/-! ### Part 2: content addressing (`hash_fn` is a `Parameter`: an argument here) -/

/-- `SDF.v : SdfNode`. -/
structure SdfNode where
  type : NodeType
  content : List ℕ
  children : List ℕ
  hash : ℕ

/-- `SDF.v : wf_node`. -/
def wfNode (hashFn : ℕ → List ℕ → List ℕ → ℕ) (n : SdfNode) : Prop :=
  n.hash = hashFn (nodeTypeByte n.type) n.content n.children

/-- `SDF.v : SdfDocument`. -/
structure SdfDocument (hashFn : ℕ → List ℕ → List ℕ → ℕ) where
  root : SdfNode
  allNodes : List SdfNode
  wf : wfNode hashFn root

/-- ORACLE: geometry-metric/SDF.v : identical_nodes_same_hash -/
theorem identical_nodes_same_hash (hashFn : ℕ → List ℕ → List ℕ → ℕ) (n1 n2 : SdfNode)
    (h1 : wfNode hashFn n1) (h2 : wfNode hashFn n2) (ht : n1.type = n2.type)
    (hc : n1.content = n2.content) (hch : n1.children = n2.children) : n1.hash = n2.hash := by
  rw [h1, h2, ht, hc, hch]

/-- Admitted in Rocq. As stated (children may differ) it does not follow from the file's
  axioms (`different_content_different_hash_independent`); with equal children it follows from
  `hash_content_sensitive`.
  ORACLE: geometry-metric/SDF.v : different_content_different_hash -/
theorem different_content_different_hash (hashFn : ℕ → List ℕ → List ℕ → ℕ)
    (hcs : ∀ t c1 c2 ch, c1 ≠ c2 → hashFn t c1 ch ≠ hashFn t c2 ch) (n1 n2 : SdfNode)
    (h1 : wfNode hashFn n1) (h2 : wfNode hashFn n2) (ht : n1.type = n2.type)
    (hch : n1.children = n2.children) (hc : n1.content ≠ n2.content) : n1.hash ≠ n2.hash := by
  rw [h1, h2, ht, hch]
  exact hcs _ _ _ _ hc

/-- A model of the hash axioms (`hash_content_sensitive`, `hash_children_sensitive`) in which
  two well-formed nodes with different contents (and swapped children) collide. -/
def sumHash (_t : ℕ) (c ch : List ℕ) : ℕ := Encodable.encode c + Encodable.encode ch

theorem different_content_different_hash_independent :
    (∀ t c1 c2 ch, c1 ≠ c2 → sumHash t c1 ch ≠ sumHash t c2 ch) ∧
    (∀ t c ch1 ch2, ch1 ≠ ch2 → sumHash t c ch1 ≠ sumHash t c ch2) ∧
    ∃ n1 n2 : SdfNode, wfNode sumHash n1 ∧ wfNode sumHash n2 ∧ n1.type = n2.type ∧
      n1.content ≠ n2.content ∧ n1.hash = n2.hash := by
  refine ⟨fun t c1 c2 ch h e => h (Encodable.encode_injective (by unfold sumHash at e; omega)),
    fun t c ch1 ch2 h e => h (Encodable.encode_injective (by unfold sumHash at e; omega)),
    ⟨.paragraph, [0], [1], sumHash 1 [0] [1]⟩, ⟨.paragraph, [1], [0], sumHash 1 [1] [0]⟩,
    rfl, rfl, rfl, by simp, by show sumHash 1 [0] [1] = sumHash 1 [1] [0]; unfold sumHash; omega⟩

/-- ORACLE: geometry-metric/SDF.v : child_change_changes_parent -/
theorem child_change_changes_parent (hashFn : ℕ → List ℕ → List ℕ → ℕ)
    (hchs : ∀ t c ch1 ch2, ch1 ≠ ch2 → hashFn t c ch1 ≠ hashFn t c ch2) (n1 n2 : SdfNode)
    (h1 : wfNode hashFn n1) (h2 : wfNode hashFn n2) (ht : n1.type = n2.type)
    (hc : n1.content = n2.content) (hch : n1.children ≠ n2.children) : n1.hash ≠ n2.hash := by
  rw [h1, h2, ht, hc]
  exact hchs _ _ _ _ hch

/-- ORACLE: geometry-metric/SDF.v : doc_hash_is_root_hash -/
theorem doc_hash_is_root_hash (hashFn : ℕ → List ℕ → List ℕ → ℕ) (d : SdfDocument hashFn) :
    d.root.hash = hashFn (nodeTypeByte d.root.type) d.root.content d.root.children := d.wf

/-! ### Part 3: provenance chain -/

/-- `SDF.v : ProvStep`. -/
structure ProvStep where
  tool : String
  format : String
  fidelity : ℕ

/-- `SDF.v : chain_extends`. -/
def chainExtends (c1 c2 : List ProvStep) : Prop := ∃ s, c2 = c1 ++ s

/-- ORACLE: geometry-metric/SDF.v : chain_extends_refl -/
theorem chain_extends_refl (c : List ProvStep) : chainExtends c c := ⟨[], by simp⟩

/-- ORACLE: geometry-metric/SDF.v : chain_extends_trans -/
theorem chain_extends_trans (c1 c2 c3 : List ProvStep) (h12 : chainExtends c1 c2)
    (h23 : chainExtends c2 c3) : chainExtends c1 c3 := by
  obtain ⟨s1, rfl⟩ := h12
  obtain ⟨s2, rfl⟩ := h23
  exact ⟨s1 ++ s2, by simp⟩

/-- ORACLE: geometry-metric/SDF.v : step_persists -/
theorem step_persists (c1 c2 : List ProvStep) (s : ProvStep) (h : chainExtends c1 c2)
    (hs : s ∈ c1) : s ∈ c2 := by
  obtain ⟨t, rfl⟩ := h
  exact List.mem_append_left _ hs

/-- ORACLE: geometry-metric/SDF.v : append_step_longer -/
theorem append_step_longer (c : List ProvStep) (s : ProvStep) :
    (c ++ [s]).length = c.length + 1 := by simp

/-- `SDF.v : fidelity_nonincreasing`. -/
def fidelityNonincreasing : List ProvStep → Prop
  | [] => True
  | [_] => True
  | s1 :: s2 :: rest => s2.fidelity ≤ s1.fidelity ∧ fidelityNonincreasing (s2 :: rest)

/-- ORACLE: geometry-metric/SDF.v : empty_chain_nonincreasing -/
theorem empty_chain_nonincreasing : fidelityNonincreasing [] := trivial

/-- ORACLE: geometry-metric/SDF.v : singleton_nonincreasing -/
theorem singleton_nonincreasing (s : ProvStep) : fidelityNonincreasing [s] := trivial

/-- `SDF.v : min_fidelity`. -/
def minFidelity (c : List ProvStep) : ℕ := c.foldl (fun acc s => min acc s.fidelity) 100

/-- ORACLE: geometry-metric/SDF.v : append_nonincreases_fidelity -/
theorem append_nonincreases_fidelity (c : List ProvStep) (s : ProvStep) :
    minFidelity (c ++ [s]) ≤ minFidelity c := by
  unfold minFidelity
  rw [List.foldl_append]
  exact Nat.min_le_left _ _

/-! ### Part 4: diff and merge -/

/-- `SDF.v : DiffState`. -/
inductive DiffState
  | clean | added | modified (prev : ℕ) | removed

/-- `SDF.v : DiffNode`. -/
structure DiffNode where
  hash : ℕ
  state : DiffState

/-- `SDF.v : SdfDiff`. -/
structure SdfDiff where
  parent : ℕ
  ops : List DiffNode

/-- `SDF.v : is_clean_doc`. -/
def isCleanDoc (d : SdfDiff) : Prop := d.ops = []

/-- ORACLE: geometry-metric/SDF.v : empty_diff_clean -/
theorem empty_diff_clean (p : ℕ) : isCleanDoc ⟨p, []⟩ := rfl

/-- `SDF.v : in_diff`. -/
def inDiff (h : ℕ) (d : SdfDiff) : Prop := ∃ dn, dn ∈ d.ops ∧ dn.hash = h

/-- ORACLE: geometry-metric/SDF.v : clean_no_nodes -/
theorem clean_no_nodes (d : SdfDiff) (h : ℕ) (hc : isCleanDoc d) : ¬ inDiff h d := by
  rintro ⟨dn, hin, -⟩
  rw [isCleanDoc] at hc
  rw [hc] at hin
  cases hin

/-- `SDF.v : merge_complete` (documents are lists of hashes, `DocSet`). -/
def mergeComplete (_ancestor a b result : List ℕ) : Prop := ∀ h, h ∈ a ∨ h ∈ b → h ∈ result

/-- ORACLE: geometry-metric/SDF.v : union_merge_complete -/
theorem union_merge_complete (anc a b : List ℕ) : mergeComplete anc a b (a ++ b) :=
  fun _ hh => List.mem_append.2 hh

/-- ORACLE: geometry-metric/SDF.v : merge_idempotent -/
theorem merge_idempotent (a : List ℕ) (h : ℕ) (ha : h ∈ a) : h ∈ a ++ a :=
  List.mem_append_left _ ha

/-- ORACLE: geometry-metric/SDF.v : ancestor_preserved -/
theorem ancestor_preserved (anc a b : List ℕ) (hsub : ∀ h, h ∈ anc → h ∈ a) (h : ℕ)
    (hh : h ∈ anc) : h ∈ a ++ b := List.mem_append_left _ (hsub h hh)

/-- ORACLE: geometry-metric/SDF.v : modified_records_prev -/
theorem modified_records_prev (p n : ℕ) : (DiffNode.mk n (.modified p)).state = .modified p :=
  rfl

/-! ### Part 5: backward compatibility -/

/-- ORACLE: geometry-metric/SDF.v : fallback_total -/
theorem fallback_total (t : NodeType) : ∃ s, htmlFallback t = s := ⟨_, rfl⟩

/-- ORACLE: geometry-metric/SDF.v : unknown_fallback_span -/
theorem unknown_fallback_span : htmlFallback .unknown = "span" := rfl

/-- ORACLE: geometry-metric/SDF.v : document_fallback_main -/
theorem document_fallback_main : htmlFallback .document = "main" := rfl

/-- `SDF.v : html_compatible`. -/
def htmlCompatible (nodes : List NodeType) : Prop := ∀ t, t ∈ nodes → htmlFallback t ≠ ""

/-- ORACLE: geometry-metric/SDF.v : all_nodes_html_compatible -/
theorem all_nodes_html_compatible (nodes : List NodeType) : htmlCompatible nodes :=
  fun t _ => fallback_nonempty t

/-- `SDF.v : NodeType_eqb` (true only on `(Unknown, Unknown)`). -/
def nodeTypeEqb : NodeType → NodeType → Bool
  | .unknown, .unknown => true
  | _, _ => false

/-- `SDF.v : known_nodes`. -/
def knownNodes (nodes : List NodeType) : List NodeType :=
  nodes.filter (fun t => !nodeTypeEqb t .unknown)

/-- ORACLE: geometry-metric/SDF.v : known_sublist -/
theorem known_sublist (nodes : List NodeType) (t : NodeType) (h : t ∈ knownNodes nodes) :
    t ∈ nodes := (List.mem_filter.1 h).1

/-- ORACLE: geometry-metric/SDF.v : no_unknown_after_filter -/
theorem no_unknown_after_filter (nodes : List NodeType) : NodeType.unknown ∉ knownNodes nodes := by
  intro h
  have := (List.mem_filter.1 h).2
  exact absurd this (by decide)

/-! ### Part 6: wire format (`encode`, `decode` are `Parameter`s: arguments) -/

/-- `SDF.v : SDF_MAGIC`, `SDF_EOF`, `valid_magic`, `valid_eof`, `wf_wire`. -/
def sdfMagic : List ℕ := [83, 68, 70]
def sdfEof : List ℕ := [0, 69, 78, 68]
def validMagic (buf : List ℕ) : Prop := buf.length ≥ 3 ∧ buf.take 3 = sdfMagic
def validEof (buf : List ℕ) : Prop := buf.length ≥ 4 ∧ buf.drop (buf.length - 4) = sdfEof
def wfWire (buf : List ℕ) : Prop := validMagic buf ∧ validEof buf

/-- ORACLE: geometry-metric/SDF.v : min_wire_length -/
theorem min_wire_length (buf : List ℕ) (h : wfWire buf) : buf.length ≥ 4 := h.2.1

/-- From the file's axiom `encode_decode_roundtrip`.
  ORACLE: geometry-metric/SDF.v : roundtrip_is_identity -/
theorem roundtrip_is_identity (hashFn : ℕ → List ℕ → List ℕ → ℕ) (encode : SdfNode → List ℕ)
    (decode : List ℕ → Option SdfNode)
    (hrt : ∀ n, wfNode hashFn n → decode (encode n) = some n) (n : SdfNode)
    (hw : wfNode hashFn n) : ∃ m, decode (encode n) = some m ∧ m.hash = n.hash :=
  ⟨n, hrt n hw, rfl⟩

/-- From the file's axiom `encode_nonempty`.
  ORACLE: geometry-metric/SDF.v : encode_min_length -/
theorem encode_min_length (encode : SdfNode → List ℕ) (hne : ∀ n, encode n ≠ []) (n : SdfNode) :
    (encode n).length ≥ 1 := by
  cases h : encode n with
  | nil => exact absurd h (hne n)
  | cons _ _ => simp

/-! ### Part 7: ownership and fidelity -/

/-- ORACLE: geometry-metric/SDF.v : fidelity_upper_bound -/
theorem fidelity_upper_bound (f : ℕ) (h : f ≤ 100) : f ≤ 100 := h

/-- ORACLE: geometry-metric/SDF.v : fidelity_lower_bound -/
theorem fidelity_lower_bound (f : ℕ) (_h : f ≤ 100) : 0 ≤ f := Nat.zero_le f

theorem foldl_min_le (l : List ProvStep) (a : ℕ) :
    l.foldl (fun acc s => min acc s.fidelity) a ≤ a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl a
  | cons s rest ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

/-- ORACLE: geometry-metric/SDF.v : min_fidelity_bounded -/
theorem min_fidelity_bounded (c : List ProvStep) : minFidelity c ≤ 100 := foldl_min_le c 100

/-- `SDF.v : ownership_score`. -/
def ownershipScore (f : ℕ) (signed : Bool) : ℕ := f / 2 + (if signed then 50 else 0)

/-- ORACLE: geometry-metric/SDF.v : ownership_bounded -/
theorem ownership_bounded (f : ℕ) (signed : Bool) (h : f ≤ 100) : ownershipScore f signed ≤ 100 := by
  cases signed <;> simp only [ownershipScore, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- ORACLE: geometry-metric/SDF.v : signed_higher_ownership -/
theorem signed_higher_ownership (f : ℕ) : ownershipScore f true ≥ ownershipScore f false := by
  simp only [ownershipScore, Bool.false_eq_true, ↓reduceIte]; omega

/-- `SDF.v : effective_ownership`. -/
def effectiveOwnership (f : ℕ) (signed : Bool) (trackers : ℕ) : ℕ :=
  ownershipScore f signed - min (ownershipScore f signed) (trackers * 5)

/-- ORACLE: geometry-metric/SDF.v : no_trackers_unchanged -/
theorem no_trackers_unchanged (f : ℕ) (signed : Bool) :
    effectiveOwnership f signed 0 = ownershipScore f signed := by
  simp only [effectiveOwnership]; omega

/-- ORACLE: geometry-metric/SDF.v : more_trackers_lower_ownership -/
theorem more_trackers_lower_ownership (f : ℕ) (signed : Bool) (n : ℕ) :
    effectiveOwnership f signed (n + 1) ≤ effectiveOwnership f signed n := by
  simp only [effectiveOwnership]; omega

/-- ORACLE: geometry-metric/SDF.v : conversion_monotone_fidelity -/
theorem conversion_monotone_fidelity (c : List ProvStep) (s : ProvStep) (_h : s.fidelity ≤ 100) :
    minFidelity (c ++ [s]) ≤ min (minFidelity c) s.fidelity := by
  unfold minFidelity
  rw [List.foldl_append]
  exact Nat.le_refl _

/-! ### Part 8: master theorem and corollaries -/

/-- The seven "invariants"; item 2 is `x = x`.
  ORACLE: geometry-metric/SDF.v : SDF_INVARIANTS -/
theorem SDF_INVARIANTS (hashFn : ℕ → List ℕ → List ℕ → ℕ) (encode : SdfNode → List ℕ)
    (decode : List ℕ → Option SdfNode)
    (hrt : ∀ n, wfNode hashFn n → decode (encode n) = some n) :
    (∀ t, isBlock t = true ↔ isInline t = false) ∧
    (∀ t c ch, hashFn t c ch = hashFn t c ch) ∧
    (∀ c1 c2 c3, chainExtends c1 c2 → chainExtends c2 c3 → chainExtends c1 c3) ∧
    (∀ anc a b, mergeComplete anc a b (a ++ b)) ∧
    (∀ nodes, htmlCompatible nodes) ∧
    (∀ n, wfNode hashFn n → ∃ m, decode (encode n) = some m ∧ m.hash = n.hash) ∧
    (∀ f signed, f ≤ 100 → ownershipScore f signed ≤ 100) :=
  ⟨block_inline_partition, fun _ _ _ => rfl, chain_extends_trans, union_merge_complete,
    all_nodes_html_compatible, roundtrip_is_identity hashFn encode decode hrt, ownership_bounded⟩

/-- ORACLE: geometry-metric/SDF.v : signing_improves_score -/
theorem signing_improves_score (f : ℕ) : ownershipScore f true > ownershipScore f false := by
  simp only [ownershipScore, Bool.false_eq_true, ↓reduceIte]; omega

/-- ORACLE: geometry-metric/SDF.v : chain_nonneg_length -/
theorem chain_nonneg_length (c : List ProvStep) : c.length ≥ 0 := Nat.zero_le _

/-- ORACLE: geometry-metric/SDF.v : append_strict_grow -/
theorem append_strict_grow (c : List ProvStep) (s : ProvStep) :
    (c ++ [s]).length > c.length := by simp

/-- ORACLE: geometry-metric/SDF.v : step_permanent -/
theorem step_permanent (c : List ProvStep) (s : ProvStep) : s ∈ c ++ [s] := by simp

/-- ORACLE: geometry-metric/SDF.v : unknown_always_renderable -/
theorem unknown_always_renderable : htmlFallback .unknown ≠ "" := fallback_nonempty _

/-- ORACLE: geometry-metric/SDF.v : zero_fidelity_score -/
theorem zero_fidelity_score (signed : Bool) :
    ownershipScore 0 signed = if signed then 50 else 0 := by cases signed <;> rfl

/-- ORACLE: geometry-metric/SDF.v : max_fidelity_contribution -/
theorem max_fidelity_contribution (signed : Bool) :
    ownershipScore 100 signed = if signed then 100 else 50 := by cases signed <;> rfl

end TDLean.Geometry.CoqCover1

/-
  TDLean.Biology.CoqCover1 -- unnamed `biology/` results (phase 2 of the Coq migration):
  `bio_dirac_proofs.v`, `bio_nucleotide_spectral.v`, `bio_dirac_tower.v`,
  `bio_bioproto_category.v`, `ProteinPrime.v`, `HelixHigherOrder.v`, `NANDDoubleHelix.v`,
  `HelixArithClosed.v`, `double_helix.v`, `dsm5.v`.

  Restatements in the objects of the existing Biology modules (COVERED), finite tables
  checked by `decide` (TABLE), and small ports (PORTED). Records:
  `docs/migration/dispositions/biology.tsv`.

  Tier: L1 at most (`propext`, `Classical.choice`, `Quot.sound`). No `sorry`, `axiom`,
  `opaque`, `unsafe`, `native_decide`.
-/
import TDLean.Biology.Dirac
import TDLean.Biology.GeneticCode
import TDLean.Biology.BioCategory
import TDLean.Biology.Protein
import TDLean.Biology.HelixArith
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Biology.CoqCover1

/-! ## `bio_dirac_proofs.v` -/

namespace DiracProofs

open TDLean.Biology.GeneticCode

/-- `complement` (A↔T, C↔G) is `GeneticCode.complement`; injective because it is an involution,
  fixed-point free.
  ORACLE: biology/bio_dirac_proofs.v : complement_injective complement_neq_self -/
theorem complement_inj_ne (m n : Nucleotide) :
    (complement m = complement n → m = n) ∧ complement n ≠ n :=
  ⟨fun h => by rw [← (complement_facts m).1, h, (complement_facts n).1], (complement_facts n).2.1⟩

/-- Coq `nucleotide_index` (A, T, C, G ↦ 0, 1, 2, 3). -/
def nucleotideIndex : Nucleotide → ℕ
  | .A => 0 | .T => 1 | .C => 2 | .G => 3

/-- ORACLE: biology/bio_dirac_proofs.v : nucleotide_index_injective -/
theorem nucleotide_index_injective : ∀ m n : Nucleotide, nucleotideIndex m = nucleotideIndex n → m = n := by
  decide

/-- `Dirac.interactionSign` is `interaction_sign`.
  ORACLE: biology/bio_dirac_proofs.v : activates_sign_pos represses_sign_neg -/
theorem interaction_signs :
    Dirac.interactionSign .activates = 1 ∧ Dirac.interactionSign .represses = -1 := ⟨rfl, rfl⟩

/-- Coq `SparseEntry`. -/
structure SparseEntry where
  row : ℕ
  col : ℕ
  value : Dirac.QRat

/-- Coq `operator_wf`. -/
def OperatorWf (n : ℕ) (es : List SparseEntry) : Prop := ∀ e ∈ es, e.row < n ∧ e.col < n

/-- ORACLE: biology/bio_dirac_proofs.v : perturbation_preserves_wf -/
theorem perturbation_preserves_wf {n : ℕ} {base delta : List SparseEntry}
    (hb : OperatorWf n base) (hd : OperatorWf n delta) : OperatorWf n (base ++ delta) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact hb e h
  · exact hd e h

/-- ORACLE: biology/bio_dirac_proofs.v : empty_operator_wf -/
theorem empty_operator_wf (n : ℕ) : OperatorWf n [] := fun _ h => absurd h List.not_mem_nil

/-- ORACLE: biology/bio_dirac_proofs.v : wf_monotone_dim -/
theorem wf_monotone_dim {n : ℕ} {es : List SparseEntry} (h : OperatorWf n es) :
    OperatorWf (n + 1) es := fun e he => ⟨Nat.lt_succ_of_lt (h e he).1, Nat.lt_succ_of_lt (h e he).2⟩

/-- ORACLE: biology/bio_dirac_proofs.v : diagonal_entry_wf -/
theorem diagonal_entry_wf {n i : ℕ} (v : Dirac.QRat) (hi : i < n) : OperatorWf n [⟨i, i, v⟩] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  exact ⟨hi, hi⟩

/-- Coq `SpectralTripleWF` (with `Dirac.commutator`, `Dirac.ratEq`). -/
structure SpectralTripleWF (n : ℕ) (is : List Dirac.GeneInteraction) (es : List SparseEntry) : Prop where
  dim : 0 < n
  op : OperatorWf n es
  comm : ∀ a b, Dirac.ratEq (Dirac.commutator is a b) (Dirac.neg (Dirac.commutator is b a))
  self : ∀ a, Dirac.ratEq (Dirac.commutator is a a) Dirac.zero

/-- From `Dirac.commutator_facts`.
  ORACLE: biology/bio_dirac_proofs.v : spectral_triple_constructible -/
theorem spectral_triple_constructible {n : ℕ} (is : List Dirac.GeneInteraction)
    {es : List SparseEntry} (hn : 0 < n) (hwf : OperatorWf n es) : SpectralTripleWF n is es :=
  ⟨hn, hwf, fun a b => (Dirac.commutator_facts is a b).1, fun a => (Dirac.commutator_facts is a a).2.1⟩

/-- ORACLE: biology/bio_dirac_proofs.v : perturbation_preserves_triple_wf -/
theorem perturbation_preserves_triple_wf {n : ℕ} {is : List Dirac.GeneInteraction}
    {base delta : List SparseEntry} (h : SpectralTripleWF n is base) (hd : OperatorWf n delta) :
    SpectralTripleWF n is (base ++ delta) :=
  ⟨h.dim, perturbation_preserves_wf h.op hd, h.comm, h.self⟩

/-- Coq `EigenstateLabel`. -/
inductive EigenstateLabel
  | primitive | prokaryote | simpleEukaryote | multicellular | vertebrate | mammal | human
  | cancerState (grade : ℕ)

/-- Coq `eigenstate_order`. -/
def eigenstateOrder : EigenstateLabel → ℕ
  | .primitive => 0 | .prokaryote => 1 | .simpleEukaryote => 2 | .multicellular => 3
  | .vertebrate => 4 | .mammal => 5 | .human => 6 | .cancerState _ => 7

/-- Coq `is_more_primitive`. -/
def IsMorePrimitive (a b : EigenstateLabel) : Prop := eigenstateOrder a < eigenstateOrder b

instance : DecidableRel IsMorePrimitive := fun a b => Nat.decLt _ _

/-- A strict order (pulled back from `<` on ℕ).
  ORACLE: biology/bio_dirac_proofs.v : primitive_order_irrefl primitive_order_trans primitive_order_asymmetric -/
theorem primitive_order_strict :
    (∀ e, ¬ IsMorePrimitive e e) ∧
    (∀ a b c, IsMorePrimitive a b → IsMorePrimitive b c → IsMorePrimitive a c) ∧
    (∀ a b, IsMorePrimitive a b → ¬ IsMorePrimitive b a) := by
  unfold IsMorePrimitive
  exact ⟨fun e => Nat.lt_irrefl _, fun _ _ _ h₁ h₂ => Nat.lt_trans h₁ h₂,
    fun _ _ h₁ h₂ => Nat.lt_asymm h₁ h₂⟩

/-- Coq `canonical_path`. -/
def canonicalPath : List EigenstateLabel :=
  [.primitive, .prokaryote, .simpleEukaryote, .multicellular, .vertebrate, .mammal, .human]

/-- Coq `path_ordered`. -/
def PathOrdered : List EigenstateLabel → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => IsMorePrimitive x y ∧ PathOrdered (y :: rest)

/-- The literal order facts about the evolutionary labels.
  ORACLE: biology/bio_dirac_proofs.v : primitive_lt_human human_lt_cancer canonical_path_ordered canonical_path_is_ordered primitive_is_first human_is_last every_species_on_path -/
theorem evolutionary_table :
    IsMorePrimitive .primitive .human ∧ (∀ g, IsMorePrimitive .human (.cancerState g)) ∧
    (IsMorePrimitive .primitive .prokaryote ∧ IsMorePrimitive .prokaryote .simpleEukaryote ∧
      IsMorePrimitive .simpleEukaryote .multicellular ∧
      IsMorePrimitive .multicellular .vertebrate ∧ IsMorePrimitive .vertebrate .mammal ∧
      IsMorePrimitive .mammal .human) ∧
    PathOrdered canonicalPath ∧
    (∃ rest, canonicalPath = .primitive :: rest) ∧ (∃ pre, canonicalPath = pre ++ [.human]) ∧
    (EigenstateLabel.primitive ∈ canonicalPath ∧ EigenstateLabel.prokaryote ∈ canonicalPath ∧
      EigenstateLabel.simpleEukaryote ∈ canonicalPath ∧
      EigenstateLabel.multicellular ∈ canonicalPath ∧ EigenstateLabel.vertebrate ∈ canonicalPath ∧
      EigenstateLabel.mammal ∈ canonicalPath ∧ EigenstateLabel.human ∈ canonicalPath) := by
  refine ⟨by decide, fun g => (show 6 < 7 by decide),
    by unfold IsMorePrimitive; decide, ?_, ⟨_, rfl⟩,
    ⟨[.primitive, .prokaryote, .simpleEukaryote, .multicellular, .vertebrate, .mammal], rfl⟩, ?_⟩
  · simp only [canonicalPath, PathOrdered, IsMorePrimitive, eigenstateOrder]; decide
  · simp [canonicalPath]

/-- Coq `discs_disjoint_pair` (with `Dirac.rowRadius`). -/
def DiscsDisjointPair (D : ℕ → ℕ → Dirac.QRat) (n i j : ℕ) : Prop :=
  i ≠ j → Dirac.ratLt (Dirac.add (Dirac.rowRadius D n i) (Dirac.rowRadius D n j))
    (Dirac.qabs (Dirac.sub (D i i) (D j j)))

theorem ratLe_zero_sub {x y : Dirac.QRat} (h : Dirac.ratLt x y) :
    Dirac.ratLe Dirac.zero (Dirac.sub y x) := by
  simp only [Dirac.ratLt, Dirac.ratLe, Dirac.zero, Dirac.sub, Dirac.add, Dirac.neg, Dirac.QRat.d,
    PNat.mul_coe, Nat.cast_mul, PNat.one_coe, Nat.cast_one, Int.neg_mul, Int.zero_mul,
    Int.mul_one] at h ⊢
  omega

/-- Disjoint Gershgorin discs have non-negative separation (`Dirac.discSep`).
  ORACLE: biology/bio_dirac_proofs.v : gershgorin_gap_lower_bound -/
theorem gershgorin_gap_lower_bound (D : ℕ → ℕ → Dirac.QRat) {n i j : ℕ} (_hi : i < n) (_hj : j < n)
    (hij : i ≠ j) (h : DiscsDisjointPair D n i j) : Dirac.ratLe Dirac.zero (Dirac.discSep D n i j) :=
  ratLe_zero_sub (h hij)

/-- ORACLE: biology/bio_dirac_proofs.v : zero_gap_implies_connes_collapse -/
theorem zero_gap_implies_connes_collapse (D : ℕ → ℕ → Dirac.QRat) (n i j : ℕ)
    (h : Dirac.discSep D n i j = Dirac.zero) : ¬ Dirac.ratLt Dirac.zero (Dirac.discSep D n i j) := by
  rw [h]; exact Int.lt_irrefl _

end DiracProofs

/-! ## `bio_nucleotide_spectral.v` -/

namespace NucleotideSpectral

open TDLean.Biology.GeneticCode

/-- Coq `NucSignClass`. -/
inductive NucSign | ordered | transition
  deriving DecidableEq

/-- Coq `nuc_sign`: ordered iff the spectral weight is positive. -/
def nucSign (n : Nucleotide) : NucSign := if 0 < spectralWeight n then .ordered else .transition

/-- ORACLE: biology/bio_nucleotide_spectral.v : PurineIsOrdered_G PurineIsOrdered_A PyrimidineIsTransition_T PyrimidineIsTransition_C SignEqualsRingClass CBE_flips_bond_on_C ABE_flips_bond_on_A CBE_increases_weight ABE_increases_weight Editors_same_delta -/
theorem nucleotide_table :
    nucSign .G = .ordered ∧ nucSign .A = .ordered ∧ nucSign .T = .transition ∧
    nucSign .C = .transition ∧
    (∀ n, (ringClass n = .purine ↔ nucSign n = .ordered) ∧
      (ringClass n = .pyrimidine ↔ nucSign n = .transition)) ∧
    bondStrength (cbeEdit .C) = .weak ∧ bondStrength (abeEdit .A) = .strong ∧
    spectralWeight (cbeEdit .C) > spectralWeight .C ∧
    spectralWeight (abeEdit .A) > spectralWeight .A ∧
    spectralWeight (cbeEdit .C) - spectralWeight .C =
      spectralWeight (abeEdit .A) - spectralWeight .A := by
  decide

end NucleotideSpectral

/-! ## `bio_dirac_tower.v`, `bio_bioproto_category.v` -/

namespace DiracTower

open TDLean.Biology.BioCategory

/-- Coq `signclass_eqb`. -/
def signclassEqb : SignClass → SignClass → Bool
  | .ordered, .ordered => true
  | .transition, .transition => true
  | _, _ => false

/-- ORACLE: biology/bio_dirac_tower.v : signclass_eqb_refl signclass_eqb_true signclass_eqb_false -/
theorem signclass_eqb_spec :
    (∀ s, signclassEqb s s = true) ∧ (∀ a b, signclassEqb a b = true → a = b) ∧
      (∀ a b, signclassEqb a b = false → a ≠ b) := by
  refine ⟨fun s => by cases s <;> rfl, fun a b h => ?_, fun a b h => ?_⟩
  · cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · cases a <;> cases b <;> first | exact absurd h (by decide) | exact fun e => by cases e

/-- ORACLE: biology/bio_dirac_tower.v : DoubleFlipRestoration -/
theorem double_flip_restoration (z : ℤ) : -(-z) = z := Int.neg_neg z

/-- `SignClass` has decidable equality (derived in `BioCategory`).
  ORACLE: biology/bio_bioproto_category.v : signclass_eq_dec -/
theorem signclass_eq_dec (a b : SignClass) : a = b ∨ a ≠ b := Decidable.em (a = b)

end DiracTower

/-! ## `ProteinPrime.v` -/

namespace ProteinPrime

open TDLean.Biology.Protein

/-- Coq `aa_classify` (side-chain heavy-atom count ↦ symbol). -/
def aaClassify (n : ℕ) : Sym3 := if n % 3 = 0 then .F else if n % 2 = 0 then .I else .N

/-- ORACLE: biology/ProteinPrime.v : gly_is_F leu_is_I ala_is_N -/
theorem aa_table : aaClassify 0 = .F ∧ aaClassify 4 = .I ∧ aaClassify 1 = .N := by decide

/-- The numerology of the file (`2^k - 1`, `4^3`, `64 / 20`), checked; no biology in it.
  ORACLE: biology/ProteinPrime.v : secondary_structure_count level3_prime_count level5_prime_count level7_prime_count genetic_code_size amino_acids_in_L5 codon_degeneracy -/
theorem numerology :
    2 ^ 5 - 1 = 31 ∧ 2 ^ 3 - 1 = 7 ∧ 2 ^ 7 - 1 = 127 ∧ 4 ^ 3 = 64 ∧ 20 ≤ 31 ∧ 64 / 20 = 3 := by
  decide

/-- From `Protein.left_right_fold`, `Protein.reduce_facts`.
  ORACLE: biology/ProteinPrime.v : PROTEIN_PRIME_THEOREM -/
theorem protein_prime_theorem :
    (∀ s : List Sym3, s.foldl op .I = s.foldr op .I) ∧
    (∀ s : List Sym3, ∃ steps, steps = s.length ∧ reduce s = s.foldl op .I) ∧
    (∀ s : List Sym3, reduce (s ++ [.N, .N]) = reduce s) ∧
    (2 ^ 3 - 1 = 7 ∧ 2 ^ 5 - 1 = 31 ∧ 2 ^ 7 - 1 = 127) ∧ 4 ^ 3 = 64 ∧ 20 ≤ 31 ∧ 64 / 20 = 3 :=
  ⟨left_right_fold, fun s => ⟨_, rfl, rfl⟩, fun s => (reduce_facts s .I).1, by decide, rfl,
    by decide, rfl⟩

end ProteinPrime

/-! ## `HelixHigherOrder.v` -/

namespace HelixHigherOrder

/-- ORACLE: biology/HelixHigherOrder.v : fold_left_ext -/
theorem fold_left_ext {α β : Type*} (f g : α → β → α) (l : List β) (a₀ : α)
    (h : ∀ acc x, f acc x = g acc x) : l.foldl f a₀ = l.foldl g a₀ := by
  have : f = g := funext fun a => funext fun x => h a x
  rw [this]

/-- The residue strand of the "k-strand" record is a `map` over the moduli.
  ORACLE: biology/HelixHigherOrder.v : k_strands_for_k_moduli -/
theorem k_strands_for_k_moduli (moduli : List ℕ) (n : ℕ) :
    (moduli.map (fun m => n % m)).length = moduli.length := List.length_map _

/-- ORACLE: biology/HelixHigherOrder.v : helix_period_matches_dft6 -/
theorem helix_period_matches_dft6 (k : ℕ) : (k + 6) % 6 = k % 6 := Nat.add_mod_right k 6

/-- Coq `Root6`, `pos_to_root6`. -/
inductive Root6 | r0 | r1 | r2 | r3 | r4 | r5
  deriving DecidableEq

def posToRoot6 (k : ℕ) : Root6 :=
  match k % 6 with
  | 0 => .r0 | 1 => .r1 | 2 => .r2 | 3 => .r3 | 4 => .r4 | _ => .r5

/-- ORACLE: biology/HelixHigherOrder.v : dft6_is_helix_permutation -/
theorem dft6_is_helix_permutation :
    (List.range 6).map posToRoot6 = [.r0, .r1, .r2, .r3, .r4, .r5] := by decide

end HelixHigherOrder

/-! ## `NANDDoubleHelix.v`, `HelixArithClosed.v` -/

namespace NANDHelix

open TDLean.Biology.Helix TDLean.Biology.HelixArith

/-- ORACLE: biology/NANDDoubleHelix.v : not_involutive -/
theorem not_involutive (a : Bool) : (!(!a)) = a := Bool.not_not a

/-- The two strands of `make_helix` (`Helix.makeHelix`).
  ORACLE: biology/NANDDoubleHelix.v : helix_f_is_bit helix_n_is_not helix_n_twice_is_f -/
theorem helix_strands (a : Bool) (k : ℕ) :
    (makeHelix a k).f = a ∧ (makeHelix a k).n = !a ∧ (!(makeHelix a k).n) = (makeHelix a k).f := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- From `Helix.strand_parity`, `Helix.nand_universal` (`strand_symbol p` is `p` odd).
  ORACLE: biology/NANDDoubleHelix.v : double_helix_master -/
theorem double_helix_master (a : Bool) (k : ℕ) :
    (2 * k) % 2 = 0 ∧ (2 * k + 1) % 2 = 1 ∧ (makeHelix a k).f = a ∧ (makeHelix a k).n = !a ∧
      2 * k + 1 = 2 * k + 1 ∧ (makeHelix a k).n = !a ∧ nand a a = !a ∧ (!(!a)) = a :=
  ⟨(strand_parity k).1, (strand_parity k).2, rfl, rfl, rfl, rfl, (nand_universal a a).1,
    Bool.not_not a⟩

/-- A helix NAND-ed with its strand-swapped copy is `true` (`!a || a`).
  ORACLE: biology/HelixArithClosed.v : helix_nand_self_n_strand -/
theorem helix_nand_self_n_strand (a : Bool) (k : ℕ) :
    helixNand (makeHelix a k) ⟨(makeHelix a k).n, (makeHelix a k).f, k⟩ = true := by
  cases a <;> rfl

/-- ORACLE: biology/HelixArithClosed.v : gap1_closed -/
theorem gap1_closed (a : ℕ) : a - a = 0 := Nat.sub_self a

/-- ORACLE: biology/HelixArithClosed.v : bits_xor_self_zero -/
theorem bits_xor_self_zero (bits : List Bool) :
    (bits.zip bits).map (fun p => xor p.1 p.2) = bits.map (fun _ => false) := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp only [List.zip_cons_cons, List.map_cons, Bool.xor_self, ih]

/-- From `HelixArith.complement_gates`, `complement_sum`, `remLoop_lt` (the Coq `fix loop` is
  `remLoop`, `div_invariant p b` is `p < b`).
  ORACLE: biology/HelixArithClosed.v : master_nand_construction -/
theorem master_nand_construction :
    (∀ a k, helixXor (makeHelix a k) (makeHelix a k) = false) ∧
    (∀ bits : List Bool, (bitsToNat bits + bitsToNat (bits.map (!·)) + 1) % 2 ^ bits.length = 0) ∧
    (∀ b : ℕ, 0 < b → 0 < b) ∧
    (∀ p b : ℕ, ∀ d : Bool, 0 < b → p < b →
      (if b ≤ shiftedVal p d then shiftedVal p d - b else shiftedVal p d) < b) ∧
    (∀ (bits : List Bool) (b : ℕ), 0 < b → remLoop b bits 0 < b) ∧
    (∀ a k, (makeHelix a k).n = !a) :=
  ⟨fun a k => (complement_gates a k).1,
    fun bits => by rw [(complement_sum bits).1]; exact Nat.mod_self _,
    fun _ h => h, fun p b d _ hp => remLoop_lt b [d] p hp, fun bits b hb => remLoop_lt b bits 0 hb,
    fun _ _ => rfl⟩

end NANDHelix

/-! ## `double_helix.v` -/

namespace DoubleHelix

open TDLean.Biology.Helix

/-- Coq `swap2`. -/
def swap2 : Sym2 → Sym2
  | .zero => .one
  | .one => .zero

/-- ORACLE: biology/double_helix.v : swap2_order2 -/
theorem swap2_order2 (s : Sym2) : swap2 (swap2 s) = s := by cases s <;> rfl

/-- `helix_op` is componentwise `(the_law2, the_law3)`, both commutative (true; it does not use
  the file's false admits).
  ORACLE: biology/double_helix.v : helix_op_comm -/
theorem helix_op_comm (h₁ h₂ : Helix6) : helixOp h₁ h₂ = helixOp h₂ h₁ := by
  obtain ⟨a, b⟩ := h₁; obtain ⟨c, d⟩ := h₂
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- ORACLE: biology/double_helix.v : operand_strand_period3 -/
theorem operand_strand_period3 (od : Sym3) : law3 (law3 (law3 od od) od) .A = .A := by
  cases od <;> rfl

end DoubleHelix

/-! ## `dsm5.v` -/

namespace DSM5

/-- Coq `FunctioningLevel`, `Zone`, `lpfs_to_zone`. -/
inductive FunctioningLevel | lpfs0 | lpfs1 | lpfs2 | lpfs3 | lpfs4
inductive Zone | effect | cause | boundary
  deriving DecidableEq

def lpfsToZone : FunctioningLevel → Zone
  | .lpfs0 | .lpfs1 => .effect
  | .lpfs2 => .boundary
  | .lpfs3 | .lpfs4 => .cause

/-- The rows of the (definitional) LPFS-to-zone table; no clinical content.
  ORACLE: biology/dsm5.v : zone_effect_lpfs01 zone_boundary_lpfs2 zone_cause_lpfs34 -/
theorem zone_table :
    (lpfsToZone .lpfs0 = .effect ∧ lpfsToZone .lpfs1 = .effect) ∧ lpfsToZone .lpfs2 = .boundary ∧
      (lpfsToZone .lpfs3 = .cause ∧ lpfsToZone .lpfs4 = .cause) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

end DSM5

end TDLean.Biology.CoqCover1

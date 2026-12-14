/-
  TDLean.Biology.GeneticCode -- the four nucleotides, the standard genetic code as an explicit
  64-entry table, and the Kyte–Doolittle sign of each amino acid.

  ORACLE: biology/bio_genetic_code_functor.v, biology/bio_nucleotide_spectral.v

  WHAT THE ROCQ FILES PROVE.
  * `bio_nucleotide_spectral.v`: a "spectral weight" `G = 3000, A = 2000, T = −2000,
    C = −3000`, i.e. (ring sign) × (hydrogen bonds) × 1000, chosen by hand. The 4 nucleotides
    are "generated as eigenvalues", but no operator appears: the content is that
    (ring class, bond strength) determines the base (`InjectiveGeneration`), that the
    Watson–Crick complement swaps the ring and keeps the bond count, and that the base editors
    C→T and A→G keep the ring class. All case checks.
  * `bio_genetic_code_functor.v`: `codon_sign n1 n2 n3` is written by hand as a nested match
    on the middle base; the genetic code itself never appears, so nothing in Rocq connects
    `codon_sign` to translation. The theorems (`MiddleT_Ordered`, `Wobble_preserves_sign`, …)
    are facts about that hand-written function. "Functor" names a function on 64 codons;
    no category, identity or composition is involved.

  HERE. The standard code is an explicit table (`translate`, 64 codons → 20 amino acids +
  Stop), the KD hydropathy values are an explicit table (`kd`, ×1000), and
  `codonSign_eq_kd` proves by evaluation that Rocq's hand-written `codon_sign` IS
  `sign ∘ kd ∘ translate` on all 64 codons (absent in Rocq). The counts in the Rocq comments
  are checked on the table (`middle_rule_count : 58`, `wobble_safe_count : 60`). One claim
  goes beyond the table and is false: the summary's "wobble mutations are synonymous / the
  wobble position is functorially invisible" (`wobble_synonymous_false`: TTT Phe, TTA Leu;
  and `wobble_sign_false`: TGT Cys vs TGA Stop changes the sign class).
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.DeriveFintype
import Mathlib.Logic.Equiv.Defs
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Biology.GeneticCode

/-! ## Nucleotides (`bio_nucleotide_spectral.v`) -/

/-- ORACLE: biology/bio_nucleotide_spectral.v : Nucleotide -/
inductive Nucleotide
  | G | A | T | C
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Nucleotide :=
  ⟨Nucleotide.enumList, fun x => List.mem_of_getElem? (Nucleotide.enumList_getElem?_ctorIdx_eq x)⟩

open Nucleotide

/-- ORACLE: biology/bio_nucleotide_spectral.v : RingClass -/
inductive RingClass
  | purine | pyrimidine
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: biology/bio_nucleotide_spectral.v : BondStrength -/
inductive BondStrength
  | strong | weak
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: biology/bio_nucleotide_spectral.v : ring_class -/
def ringClass : Nucleotide → RingClass
  | G | A => .purine
  | T | C => .pyrimidine

/-- ORACLE: biology/bio_nucleotide_spectral.v : bond_strength -/
def bondStrength : Nucleotide → BondStrength
  | G | C => .strong
  | A | T => .weak

/-- Hydrogen bonds with the complement.
  ORACLE: biology/bio_nucleotide_spectral.v -- auxiliary to this port -/
def hBonds : Nucleotide → ℤ
  | G | C => 3
  | A | T => 2

/-- ORACLE: biology/bio_nucleotide_spectral.v : spectral_weight -/
def spectralWeight : Nucleotide → ℤ
  | G => 3000 | A => 2000 | T => -2000 | C => -3000

/-- The two binary observables determine the base: an equivalence
  `Nucleotide ≃ RingClass × BondStrength`.
  ORACLE: biology/bio_nucleotide_spectral.v : NucleotideGeneration, InjectiveGeneration -/
def generation : Nucleotide ≃ RingClass × BondStrength where
  toFun n := (ringClass n, bondStrength n)
  invFun
    | (.purine, .strong) => G
    | (.purine, .weak) => A
    | (.pyrimidine, .weak) => T
    | (.pyrimidine, .strong) => C
  left_inv n := by cases n <;> rfl
  right_inv p := by obtain ⟨r, b⟩ := p; cases r <;> cases b <;> rfl

/-- The "spectral weight" is (ring sign) × (hydrogen bonds) × 1000: a chosen encoding, not
  an eigenvalue. ORACLE: biology/bio_nucleotide_spectral.v : spectral_weight,
  SpectralWeightDistinct, SpectralWeightPositive_Purine, SpectralWeightNegative_Pyrimidine -/
theorem spectralWeight_eq (n : Nucleotide) :
    spectralWeight n = (if ringClass n = .purine then 1 else -1) * hBonds n * 1000 ∧
      (0 < spectralWeight n ↔ ringClass n = .purine) := by
  cases n <;> decide

/-- ORACLE: biology/bio_nucleotide_spectral.v : SpectralWeightDistinct -/
theorem spectralWeight_injective : Function.Injective spectralWeight := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [spectralWeight] at h)

/-- ORACLE: biology/bio_nucleotide_spectral.v : complement -/
def complement : Nucleotide → Nucleotide
  | A => T | T => A | G => C | C => G

/-- Complement is a fixed-point-free involution that swaps the ring class, keeps the bond
  strength and negates the weight.
  ORACLE: biology/bio_nucleotide_spectral.v : complement_involution, complement_negates_weight,
  complement_swaps_ring, complement_preserves_bonds, complement_swaps_sign -/
theorem complement_facts (n : Nucleotide) :
    complement (complement n) = n ∧ complement n ≠ n ∧
      ringClass (complement n) ≠ ringClass n ∧ bondStrength (complement n) = bondStrength n ∧
      spectralWeight (complement n) = -spectralWeight n := by
  cases n <;> decide

/-- ORACLE: biology/bio_nucleotide_spectral.v : cbe_edit -/
def cbeEdit : Nucleotide → Nucleotide
  | C => T | x => x

/-- ORACLE: biology/bio_nucleotide_spectral.v : abe_edit -/
def abeEdit : Nucleotide → Nucleotide
  | A => G | x => x

/-- Both editors keep the ring class, flip the bond strength on their target, and raise the
  weight by exactly 1000 there.
  ORACLE: biology/bio_nucleotide_spectral.v : CBE_preserves_ring_class, ABE_preserves_ring_class,
  CBE_preserves_sign, ABE_preserves_sign, CBE_delta, ABE_delta, BaseEdit_nondecreasing,
  CBE_identity_non_C, ABE_identity_non_A -/
theorem base_editors (n : Nucleotide) :
    ringClass (cbeEdit n) = ringClass n ∧ ringClass (abeEdit n) = ringClass n ∧
      spectralWeight n ≤ spectralWeight (cbeEdit n) ∧
      spectralWeight n ≤ spectralWeight (abeEdit n) ∧
      spectralWeight (cbeEdit C) - spectralWeight C = 1000 ∧
      spectralWeight (abeEdit A) - spectralWeight A = 1000 := by
  cases n <;> decide

/-! ## The standard genetic code -/

/-- The 20 amino acids and Stop.
  ORACLE: biology/bio_nucleotide_spectral.v -- auxiliary to this port -/
inductive AminoAcid
  | Ala | Arg | Asn | Asp | Cys | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro | Ser | Thr | Trp | Tyr | Val | Stop
  deriving DecidableEq, Repr, Fintype

open AminoAcid

/-- Third-position pyrimidine (T or C).
  ORACLE: biology/bio_nucleotide_spectral.v -- auxiliary to this port -/
def py3 : Nucleotide → Bool
  | T | C => true
  | _ => false

/-- The standard genetic code, codon `n1 n2 n3` (DNA sense strand). Absent in Rocq, whose
  `codon_sign` names the amino acids only in comments.
  ORACLE: biology/bio_genetic_code_functor.v : codon_sign -/
def translate : Nucleotide → Nucleotide → Nucleotide → AminoAcid
  -- second base T
  | T, T, n => if py3 n then Phe else Leu
  | C, T, _ => Leu
  | A, T, G => Met
  | A, T, _ => Ile
  | G, T, _ => Val
  -- second base C
  | T, C, _ => Ser
  | C, C, _ => Pro
  | A, C, _ => Thr
  | G, C, _ => Ala
  -- second base A
  | T, A, n => if py3 n then Tyr else Stop
  | C, A, n => if py3 n then His else Gln
  | A, A, n => if py3 n then Asn else Lys
  | G, A, n => if py3 n then Asp else Glu
  -- second base G
  | T, G, G => Trp
  | T, G, A => Stop
  | T, G, _ => Cys
  | C, G, _ => Arg
  | A, G, n => if py3 n then Ser else Arg
  | G, G, _ => Gly

/-- Kyte–Doolittle hydropathy × 1000 (Stop := 0).
  ORACLE: biology/bio_genetic_code_functor.v -- auxiliary to this port -/
def kd : AminoAcid → ℤ
  | Ile => 4500 | Val => 4200 | Leu => 3800 | Phe => 2800 | Cys => 2500
  | Met => 1900 | Ala => 1800 | Gly => -400 | Thr => -700 | Ser => -800
  | Trp => -900 | Tyr => -1300 | Pro => -1600 | His => -3200 | Glu => -3500
  | Gln => -3500 | Asp => -3500 | Asn => -3500 | Lys => -3900 | Arg => -4500
  | Stop => 0

/-- Every codon of the table lies in the range `[−4500, 4500]` that
  `bio_spectral_axioms.v`'s `PhysicochemicalObservable` asserts.
  ORACLE: biology/bio_spectral_axioms.v : PhysicochemicalObservable -/
theorem kd_range (a : AminoAcid) : -4500 ≤ kd a ∧ kd a ≤ 4500 := by cases a <;> decide

/-- ORACLE: biology/bio_genetic_code_functor.v : AminoSign -/
inductive AminoSign
  | ordered | transition
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: biology/bio_genetic_code_functor.v : codon_sign -/
def codonSign (n1 n2 n3 : Nucleotide) : AminoSign :=
  match n2 with
  | T => .ordered
  | A => .transition
  | C => match n1 with
    | G => .ordered
    | _ => .transition
  | G => match n1 with
    | T => match n3 with
      | T | C => .ordered
      | _ => .transition
    | _ => .transition

/-- The sign class of an amino acid: ordered iff KD > 0 (Stop: transition).
  ORACLE: biology/bio_genetic_code_functor.v -- auxiliary to this port -/
def aminoSign (a : AminoAcid) : AminoSign := if 0 < kd a then .ordered else .transition

/-- Rocq's hand-written `codon_sign` is exactly `sign ∘ KD ∘ translate` on all 64 codons.
  The connection is absent in Rocq. ORACLE: biology/bio_genetic_code_functor.v : codon_sign -/
theorem codonSign_eq_kd (n1 n2 n3 : Nucleotide) :
    codonSign n1 n2 n3 = aminoSign (translate n1 n2 n3) := by
  cases n1 <;> cases n2 <;> cases n3 <;> decide

/-- The ordered amino acids are exactly I, V, L, F, C, M, A (as the Rocq comment says).
  ORACLE: biology/bio_genetic_code_functor.v : AminoSign -/
theorem ordered_iff (a : AminoAcid) :
    aminoSign a = .ordered ↔ a ∈ [Ile, Val, Leu, Phe, Cys, Met, Ala] := by
  cases a <;> decide

/-- The table has 20 amino acids and 3 stop codons; every amino acid is coded.
  ORACLE: biology/bio_genetic_code_functor.v -- auxiliary to this port -/
theorem translate_surjective : Function.Surjective (fun c : Nucleotide × Nucleotide × Nucleotide =>
    translate c.1 c.2.1 c.2.2) := by
  intro a
  cases a
  exacts [⟨(G, C, G), rfl⟩, ⟨(C, G, G), rfl⟩, ⟨(A, A, T), rfl⟩, ⟨(G, A, T), rfl⟩,
    ⟨(T, G, T), rfl⟩, ⟨(C, A, A), rfl⟩, ⟨(G, A, A), rfl⟩, ⟨(G, G, G), rfl⟩, ⟨(C, A, T), rfl⟩,
    ⟨(A, T, T), rfl⟩, ⟨(C, T, T), rfl⟩, ⟨(A, A, A), rfl⟩, ⟨(A, T, G), rfl⟩, ⟨(T, T, T), rfl⟩,
    ⟨(C, C, C), rfl⟩, ⟨(T, C, T), rfl⟩, ⟨(A, C, A), rfl⟩, ⟨(T, G, G), rfl⟩, ⟨(T, A, T), rfl⟩,
    ⟨(G, T, G), rfl⟩, ⟨(T, A, A), rfl⟩]

/-- ORACLE: biology/bio_genetic_code_functor.v -- auxiliary to this port -/
theorem stop_codons :
    (Finset.univ.filter (fun c : Nucleotide × Nucleotide × Nucleotide =>
      translate c.1 c.2.1 c.2.2 = Stop)).card = 3 := by decide

/-! ## The Rocq theorems, on the table -/

/-- ORACLE: biology/bio_genetic_code_functor.v : MiddleT_Ordered, MiddleA_Transition,
  WeakBond_determines_sign, FunctorFromRingClass, FunctorInvertsSign, CBE_middle_forces_Ordered,
  Position1_sameRing_preserves_sign -/
theorem middle_weak (n1 n3 : Nucleotide) :
    codonSign n1 T n3 = .ordered ∧ codonSign n1 A n3 = .transition := by
  cases n1 <;> cases n3 <;> decide

/-- The exceptions to "middle C or G ⇒ transition" are exactly Ala (GCN) and Cys (TGT, TGC).
  ORACLE: biology/bio_genetic_code_functor.v : MiddleC_G_Ordered, MiddleC_nonG_Transition,
  MiddleG_Cys_Ordered, MiddleG_nonT_Transition, MiddleG_TGA_TGG_Transition, CBE_middle_flips_most,
  ABE_middle_preserves_Transition, ABE_middle_TyrToCys_flip -/
theorem middle_strong_exceptions (n1 n2 n3 : Nucleotide) (h : n2 = C ∨ n2 = G) :
    codonSign n1 n2 n3 = .ordered ↔
      translate n1 n2 n3 = Ala ∨ translate n1 n2 n3 = Cys := by
  rcases h with rfl | rfl <;> cases n1 <;> cases n3 <;> decide

/-- The majority class of the middle base: ordered for T, transition otherwise.
  ORACLE: biology/bio_genetic_code_functor.v -- auxiliary to this port -/
def middleRule : Nucleotide → AminoSign
  | T => .ordered
  | _ => .transition

/-- "58/64 codons follow the middle-position rule": checked on the table.
  ORACLE: biology/bio_genetic_code_functor.v : MiddleT_Ordered -/
theorem middle_rule_count :
    (Finset.univ.filter (fun c : Nucleotide × Nucleotide × Nucleotide =>
      codonSign c.1 c.2.1 c.2.2 = middleRule c.2.1)).card = 58 := by decide

/-- ORACLE: biology/bio_genetic_code_functor.v : PurinePair12_Transition, AllPurine_Transition,
  PurinePair23_nonT_Transition -/
theorem purine_pair (n1 n2 n3 : Nucleotide) (h1 : ringClass n1 = .purine)
    (h2 : ringClass n2 = .purine) : codonSign n1 n2 n3 = .transition := by
  cases n1 <;> cases n2 <;> cases n3 <;> simp_all [ringClass] <;> decide

/-- ORACLE: biology/bio_genetic_code_functor.v : Wobble_preserves_sign, Wobble_exception_TG -/
theorem wobble_preserves_sign (n1 n2 n3 n3' : Nucleotide) (h : n1 ≠ T ∨ n2 ≠ G) :
    codonSign n1 n2 n3 = codonSign n1 n2 n3' := by
  cases n1 <;> cases n2 <;> cases n3 <;> cases n3' <;> simp_all <;> decide

/-- Codons whose sign class no third-position change alters: 60 of 64.
  ORACLE: biology/bio_genetic_code_functor.v : Wobble_preserves_sign -/
theorem wobble_safe_count :
    (Finset.univ.filter (fun c : Nucleotide × Nucleotide × Nucleotide =>
      ∀ n : Nucleotide, codonSign c.1 c.2.1 n = codonSign c.1 c.2.1 c.2.2)).card = 60 := by
  decide

/-- The summary's "Position 3 NEVER changes the amino acid sign class" is false (its own
  `Wobble_exception_TG`): TGT is Cys (ordered), TGA is Stop.
  ORACLE: biology/bio_genetic_code_functor.v : Wobble_exception_TG -/
theorem wobble_sign_false :
    ¬ ∀ n1 n2 n3 n3' : Nucleotide, codonSign n1 n2 n3 = codonSign n1 n2 n3' :=
  fun h => absurd (h T G T A) (by decide)

/-- "Wobble mutations are synonymous" (the file's biological reading) is false on the
  standard code: TTT is Phe, TTA is Leu.
  ORACLE: biology/bio_genetic_code_functor.v : Wobble_preserves_sign -/
theorem wobble_synonymous_false :
    ¬ ∀ n1 n2 n3 n3' : Nucleotide, translate n1 n2 n3 = translate n1 n2 n3' :=
  fun h => absurd (h T T T A) (by decide)

end TDLean.Biology.GeneticCode

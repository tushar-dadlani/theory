/-
  TDLean.Experiments.PLDDT -- `experiments/plddt_spectral/coq/{AminoAcid,Spectral}.v`: the
  Kyte-Doolittle table as data, and the Gershgorin "order/disorder" model with its two
  structural defects (it is a hydropathy threshold; coupling enters with the wrong sign).

  ORACLE: experiments/plddt_spectral/coq/AminoAcid.v, experiments/plddt_spectral/coq/Spectral.v

  WHAT THE ROCQ FILES DO. Like `cascade/`, this is an honest development: zero axioms, zero
  admits, a mechanical audit, and negative results stated as theorems. It replaces
  `biology/bio_spectral_axioms.v`'s contentless `Axiom PhysicochemicalObservable` by a table.

  FINDINGS.
  * All results **confirmed**.
  * **Strengthened**: `hydro_at_bounded` holds for every index, in range or not (the default
    `0` is in range) (`hydroAt_bounded`); Ile and Arg are the *unique* extremes (Rocq proves
    only that they are extremes) (`kd_extremes_unique`).
  * `threshold_shift_is_bounded`'s conclusion `h i - h j > 0 ∧ h i - h j > -280` has a
    redundant second conjunct, and the hypothesis `100 ≤ 2|c| ≤ 280` is not used
    (confirmed-but-trivial; ported with the hypothesis dropped).
  * The link to eigenvalues -- that positive `stability` at every residue certifies a
    positive spectrum -- is in `TDLean.Experiments.Gershgorin` (`stability_pos_spectrum`),
    which Rocq states only for the real `radius` of a different file.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

namespace TDLean.Experiments.PLDDT

/-! ## `AminoAcid.v` -/

/-- `AminoAcid.v:29 AminoAcid`. -/
inductive AminoAcid
  | Ala | Arg | Asn | Asp | Cys | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro | Ser | Thr | Trp | Tyr | Val
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum AminoAcid :=
  ⟨AminoAcid.enumList, fun x => List.mem_of_getElem? (AminoAcid.enumList_getElem?_ctorIdx_eq x)⟩

open AminoAcid

/-- `AminoAcid.v:50 kd_milli`: Kyte-Doolittle hydropathy × 1000. -/
def kd : AminoAcid → ℤ
  | Ile => 4500 | Val => 4200 | Leu => 3800 | Phe => 2800
  | Cys => 2500 | Met => 1900 | Ala => 1800 | Gly => -400
  | Thr => -700 | Ser => -800 | Trp => -900 | Tyr => -1300
  | Pro => -1600 | His => -3200 | Glu => -3500 | Gln => -3500
  | Asp => -3500 | Asn => -3500 | Lys => -3900 | Arg => -4500

/-- **There are 20 amino acids and the scale lies in `[-4500, 4500]`, with extremes `Ile` and
  `Arg`** (confirmed).
  ORACLE: experiments/plddt_spectral/coq/AminoAcid.v : all_aa_complete, all_aa_length,
  kd_bounded, kd_extremes, kd_max_is_Ile, kd_min_is_Arg -/
theorem kd_facts :
    Fintype.card AminoAcid = 20 ∧ (∀ a, -4500 ≤ kd a ∧ kd a ≤ 4500) ∧
    kd Ile = 4500 ∧ kd Arg = -4500 ∧ (∀ a, kd a ≤ kd Ile) ∧ (∀ a, kd Arg ≤ kd a) := by
  decide

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- **Ile is the unique maximum and Arg the unique minimum** (strengthened: Rocq's comment
  says "unique", its theorems say only "maximum"/"minimum").
  ORACLE: experiments/plddt_spectral/coq/AminoAcid.v : kd_max_is_Ile, kd_min_is_Arg -/
theorem kd_extremes_unique : (∀ a, kd a = 4500 → a = Ile) ∧ (∀ a, kd a = -4500 → a = Arg) := by
  decide

private theorem kd_bound : ∀ a, -4500 ≤ kd a ∧ kd a ≤ 4500 := by
  decide

end

/-- `AminoAcid.v:94 hydro_at`. -/
def hydroAt (s : List AminoAcid) (i : ℕ) : ℤ := (s.map kd).getD i 0

/-- **`hydro_at` is bounded at every index** (strengthened: no `i < length s` needed, since the
  default `0` is in range). Discharges `bio_spectral_axioms.v`'s axiom, as Rocq does.
  ORACLE: experiments/plddt_spectral/coq/AminoAcid.v : hydro_at_bounded, hydro_profile_length,
  PhysicochemicalObservable_holds, PhysicochemicalObservable_witnessed -/
theorem hydroAt_bounded (s : List AminoAcid) (i : ℕ) :
    -4500 ≤ hydroAt s i ∧ hydroAt s i ≤ 4500 := by
  unfold hydroAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? with
  | none => exact ⟨by decide, by decide⟩
  | some a => exact kd_bound a

/-! ## `Spectral.v` -/

/-- `Spectral.v:105 Matrix` (ℕ-indexed, leading `n × n` block used). -/
abbrev Mat := ℕ → ℕ → ℤ

/-- `Spectral.v:108 gersh_radius`: off-diagonal absolute row sum. -/
def radius (D : Mat) (n i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, if i = j then 0 else |D i j|

/-- `Spectral.v:112 stability`: left edge of the Gershgorin disc. -/
def stability (D : Mat) (n i : ℕ) : ℤ := D i i - radius D n i

/-- `Spectral.v:115 is_ordered`. -/
def IsOrdered (D : Mat) (n i : ℕ) : Prop := stability D n i > 0

/-- `Spectral.v:117 SignClass`. -/
inductive SignClass | Ordered | Transition
  deriving DecidableEq

/-- `Spectral.v:129 Spec`: the sign vector. -/
def spec (D : Mat) (n : ℕ) : List SignClass :=
  (List.range n).map fun i => if stability D n i > 0 then .Ordered else .Transition

/-- **`Spec` has length `n`; radii are nonnegative** (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : Spec_length, radius_nonneg,
  sign_at_Ordered_iff -/
theorem spec_length_radius_nonneg (D : Mat) (n i : ℕ) :
    (spec D n).length = n ∧ 0 ≤ radius D n i := by
  refine ⟨by simp [spec], Finset.sum_nonneg fun j _ => ?_⟩
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- `Spectral.v:155 tridiag`, i.e. `bio_dirac_proofs.v`'s `protein_D`. -/
def tridiag (h : ℕ → ℤ) (c : ℤ) : Mat := fun i j =>
  if i = j then h i else if i + 1 = j ∨ i = j + 1 then c else 0

/-- `Spectral.v:162 interior`. -/
def Interior (n i : ℕ) : Prop := 0 < i ∧ i + 1 < n

/-- **The radius of an interior row of the tridiagonal operator is `2|c|`** (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : tridiag_radius_interior,
  tridiag_adj_succ, tridiag_adj_pred, tridiag_far -/
theorem tridiag_radius_interior (h : ℕ → ℤ) (c : ℤ) {n i : ℕ} (hi : Interior n i) :
    radius (tridiag h c) n i = 2 * |c| := by
  obtain ⟨hlo, hhi⟩ := hi
  unfold radius
  have e1 : tridiag h c i (i - 1) = c := by
    simp only [tridiag, if_neg (show i ≠ i - 1 by omega),
      if_pos (show i + 1 = i - 1 ∨ i = i - 1 + 1 by omega)]
  have e2 : tridiag h c i (i + 1) = c := by
    simp [tridiag]
  rw [Finset.sum_eq_add (i - 1) (i + 1) (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), e1, e2, two_mul]
  · intro j _ ⟨h1, h2⟩
    simp only [tridiag]
    split_ifs <;> first | rfl | omega
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm

/-- **On interior residues `stability = h i − 2|c|`** (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : tridiag_stability_interior -/
theorem tridiag_stability_interior (h : ℕ → ℤ) (c : ℤ) {n i : ℕ} (hi : Interior n i) :
    stability (tridiag h c) n i = h i - 2 * |c| := by
  rw [stability, tridiag_radius_interior h c hi]
  simp [tridiag]

/-- **P3: the model is a hydropathy plot.** On interior residues the stability order is the
  order of `h`, and "ordered" is the threshold `h i > 2|c|` (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : rank_invariance, rank_invariance_strict,
  tridiag_is_hydropathy_threshold -/
theorem rank_invariance (h : ℕ → ℤ) (c : ℤ) {n i j : ℕ} (hi : Interior n i) (hj : Interior n j) :
    (stability (tridiag h c) n i ≤ stability (tridiag h c) n j ↔ h i ≤ h j) ∧
    (stability (tridiag h c) n i < stability (tridiag h c) n j ↔ h i < h j) ∧
    (IsOrdered (tridiag h c) n i ↔ h i > 2 * |c|) := by
  simp only [IsOrdered, tridiag_stability_interior h c hi, tridiag_stability_interior h c hj]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro <;> linarith

/-- **An ordered and a disordered interior residue differ in hydropathy** (confirmed-but-
  trivial; Rocq's hypothesis `100 ≤ 2|c| ≤ 280` is unused and its second conjunct redundant).
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : threshold_shift_is_bounded -/
theorem threshold_shift (h : ℕ → ℤ) (c : ℤ) {n i j : ℕ} (hi : Interior n i) (hj : Interior n j)
    (hoi : IsOrdered (tridiag h c) n i) (hoj : ¬ IsOrdered (tridiag h c) n j) : h i - h j > 0 := by
  rw [(rank_invariance h c hi hj).2.2] at hoi
  rw [(rank_invariance h c hj hi).2.2] at hoj
  linarith

/-- **The sign problem: stability is antitone in the off-diagonal magnitudes** (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : stability_antitone_in_coupling -/
theorem stability_antitone (D D' : Mat) (n i : ℕ) (hd : D' i i = D i i)
    (hoff : ∀ j < n, j ≠ i → |D i j| ≤ |D' i j|) : stability D' n i ≤ stability D n i := by
  have : radius D n i ≤ radius D' n i := Finset.sum_le_sum fun j hj => by
    split_ifs with h
    · exact le_rfl
    · exact hoff j (Finset.mem_range.mp hj) (Ne.symm h)
  simp only [stability, hd]
  linarith

/-- `Spectral.v:300 contact_op`. -/
def contactOp (h : ℕ → ℤ) (c : ℤ) (adj : ℕ → ℕ → Bool) : Mat := fun i j =>
  if i = j then h i else if adj i j then c else 0

/-- **Adding contacts lowers stability** (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : more_contacts_lowers_stability -/
theorem more_contacts_lowers_stability (h : ℕ → ℤ) (c : ℤ) (adj adj' : ℕ → ℕ → Bool) (n i : ℕ)
    (hmono : ∀ j < n, j ≠ i → adj i j = true → adj' i j = true) :
    stability (contactOp h c adj') n i ≤ stability (contactOp h c adj) n i := by
  apply stability_antitone
  · simp [contactOp]
  · intro j hj hne
    simp only [contactOp, if_neg (Ne.symm hne)]
    cases ha : adj i j
    · cases adj' i j <;> simp
    · simp [hmono j hj hne ha]

/-- `Spectral.v:353 PredictsOrder`: the empirical claim, as a definition. -/
def PredictsOrder (D : Mat) (n : ℕ) (plddt : ℕ → ℤ) (τ : ℤ) : Prop :=
  ∀ i < n, IsOrdered D n i → plddt i ≥ τ

/-- **`PredictsOrder` is not vacuous** (confirmed), and the demo values check (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : PredictsOrder_is_not_vacuous,
  demo_radius, demo_stability, demo_spec -/
theorem predictsOrder_not_vacuous :
    ∃ D n plddt τ, ¬ PredictsOrder D n plddt τ := by
  refine ⟨tridiag (fun _ => 1000) 0, 3, fun _ => 0, 1, fun hp => ?_⟩
  have hi : Interior 3 1 := ⟨by decide, by decide⟩
  have hord : IsOrdered (tridiag (fun _ => 1000) 0) 3 1 := by
    rw [(rank_invariance _ _ hi hi).2.2]; decide
  have := hp 1 (by decide) hord
  simp at this

/-- The three-residue demo `Ile, Arg, Ile` with coupling `100`. -/
def demoH : ℕ → ℤ
  | 0 => kd .Ile
  | 1 => kd .Arg
  | _ => kd .Ile

/-- ORACLE: experiments/plddt_spectral/coq/Spectral.v : demo_radius, demo_stability, demo_spec -/
theorem demo :
    radius (tridiag demoH 100) 3 1 = 200 ∧ stability (tridiag demoH 100) 3 1 = -4700 ∧
    spec (tridiag demoH 100) 3 = [.Ordered, .Transition, .Ordered] := by
  refine ⟨by decide, by decide, by decide⟩

end TDLean.Experiments.PLDDT

/-
  TDLean.Packages.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of the Packages results whose *statement* is classical:
  `Stratum.stratum_basics`, `Stratum.complete_system`, `DIM.signature_axioms_degenerate`,
  `CoqCover2.find_common`, `CoqCover2.qc_conflict_implies_equivocation`, `GHS.fibre_cards`.

  The originals stay as they are. Findings:
  * A Stratum `GodelSystem` decides every proposition (`stratumDecide`: `P` holds iff
    `encode P = encode True`, using `propext`). So `stratum_basics` is provable *as stated*
    without choice (`stratum_basics_constructive`): the record itself supplies the excluded
    middle that the original proof took from `Classical`.
  * `complete_system` is about the classical `completeSystem`; its counterpart builds the
    same system from any decision procedure (`completeSystemDec`), or from any `GodelSystem`
    (`completeSystemOf`). Conversely every `GodelSystem` gives such a procedure.
  * `signature_axioms_degenerate` holds with `[DecidableEq Priv]`, and in the form `¬¬ (sk' = sk)`
    outright. The universal statement implies double-negation elimination
    (`signature_axioms_degenerate_implies_dne`).
  * `find_common` holds with `[DecidableEq K]` and implies excluded middle at `K := Prop`.
  * `qc_conflict_implies_equivocation` holds with `[DecidableEq S.PublicKey]`, and with `¬¬ ∃`
    outright.
  * `fibre_cards` counts over a derived `Fintype`; the counterpart gives the fibres as explicit
    duplicate-free lists (`fibre_lists`), and `fibre_cards_of_lists` recovers the original.
-/
import TDLean.Packages.Stratum
import TDLean.Packages.DIM
import TDLean.Packages.CoqCover2
import TDLean.Packages.GHS
import TDLean.Core.ConstructiveRewordEnum

set_option linter.unusedDecidableInType false

namespace TDLean.Packages.ConstructiveReword

/-! ## `Stratum` -/

section Stratum

open TDLean.Packages.Stratum

/-- **A Stratum `GodelSystem` decides every proposition** (`propext` only). -/
def stratumDecide (G : GodelSystem) (P : Prop) : Decidable P :=
  if h : G.encode P = G.encode True then
    isTrue ((G.encode_truth P).1 (by rw [h]; exact (G.encode_truth True).2 trivial))
  else isFalse fun hP => h (by rw [eq_true hP])

/-- Excluded middle from a `GodelSystem`. -/
theorem stratum_em (G : GodelSystem) (P : Prop) : P ∨ ¬ P :=
  match stratumDecide G P with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

/-- Counterpart of `stratum_basics`: **the same statement**, choice-free, the case split
  taken from the record (`stratumDecide`). -/
theorem stratum_basics_constructive (G : GodelSystem) (P Q : Prop) :
    (EffectProof G P → ¬ CauseProof G P) ∧ (EffectProof G P → P) ∧
    (CauseProof G P → P ∧ ¬ EffectProof G P) ∧ (P → EffectProof G P ∨ CauseProof G P) ∧
    (¬ P → ¬ EffectProof G P ∧ ¬ CauseProof G P) ∧
    (CauseProof G P → (P → Q) → ¬ EffectProof G Q → CauseProof G Q) := by
  have eff : EffectProof G P → P := fun h => (G.encode_truth P).1 (G.soundness _ h)
  refine ⟨fun he hc => hc.2 he, eff, fun h => h, fun hp => ?_, fun hn => ⟨fun he => hn (eff he),
    fun hc => hn hc.1⟩, fun hc hpq hq => ⟨hpq hc.1, hq⟩⟩
  rcases stratum_em G (G.provable (G.encode P)) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hp, h⟩

/-- The complete system built from a decision procedure for every proposition
  (`completeSystem` is this at `Classical.propDecidable`). -/
def completeSystemDec (d : ∀ P : Prop, Decidable P) : GodelSystem where
  provable n := n = 1
  encode P := @ite _ P (d P) 1 0
  truth n := n = 1
  soundness _ h := h
  encode_truth P := by
    cases d P with
    | isTrue h => exact iff_of_true rfl h
    | isFalse h => exact iff_of_false (fun e => Nat.noConfusion e) h

/-- Counterpart of `complete_system` (principle-hyp: a decision procedure for every `Prop`). -/
theorem complete_system_dec (d : ∀ P : Prop, Decidable P) :
    Consistent (completeSystemDec d) ∧ ¬ HasGodelSentence (completeSystemDec d) := by
  refine ⟨⟨False, fun h => ?_⟩, fun ⟨P, hP, hn⟩ => hn ?_⟩
  · exact ((completeSystemDec d).encode_truth False).1 h
  · exact ((completeSystemDec d).encode_truth P).2 hP

/-- The complete system on top of any `GodelSystem`: `provable := truth`. -/
def completeSystemOf (G : GodelSystem) : GodelSystem where
  provable := G.truth
  encode := G.encode
  truth := G.truth
  soundness _ h := h
  encode_truth := G.encode_truth

/-- `complete_system` for the completion of any `GodelSystem` (no choice). -/
theorem complete_system_of (G : GodelSystem) :
    Consistent (completeSystemOf G) ∧ ¬ HasGodelSentence (completeSystemOf G) :=
  ⟨⟨False, fun h => (G.encode_truth False).1 h⟩, fun ⟨P, hP, hn⟩ => hn ((G.encode_truth P).2 hP)⟩

/-- The classical `completeSystem` is `completeSystemDec` at the classical decision procedure
  (uses choice, by definition). -/
theorem completeSystem_eq_dec : completeSystem = completeSystemDec Classical.propDecidable :=
  rfl

end Stratum

/-! ## `DIM.signature_axioms_degenerate` -/

section DIM

/-- Counterpart of `signature_axioms_degenerate` (dec-hyp: `[DecidableEq Priv]`). -/
theorem signature_axioms_degenerate_dec {Pub Priv Hash Sig : Type} [DecidableEq Priv]
    (KeyPair : Pub → Priv → Prop)
    (sign : Priv → Hash → Sig) (verify : Pub → Hash → Sig → Bool) (m : Hash)
    (sign_correct : ∀ pk sk m, KeyPair pk sk → verify pk m (sign sk m) = true)
    (sign_unforgeable : ∀ pk sk m s, ¬ KeyPair pk sk → verify pk m s = false)
    (keypair_unique : ∀ pk sk₁ sk₂, KeyPair pk sk₁ → KeyPair pk sk₂ → sk₁ = sk₂)
    {pk : Pub} {sk : Priv} (h : KeyPair pk sk) : ∀ sk', sk' = sk := by
  intro sk'
  refine if e : sk' = sk then e else absurd ?_ (Bool.false_ne_true)
  have hn : ¬ KeyPair pk sk' := fun h' => e (keypair_unique _ _ _ h' h)
  rw [← sign_unforgeable pk sk' m (sign sk m) hn, sign_correct pk sk m h]

/-- Counterpart of `signature_axioms_degenerate` (double-neg), no hypothesis. -/
theorem signature_axioms_degenerate_nn {Pub Priv Hash Sig : Type}
    (KeyPair : Pub → Priv → Prop)
    (sign : Priv → Hash → Sig) (verify : Pub → Hash → Sig → Bool) (m : Hash)
    (sign_correct : ∀ pk sk m, KeyPair pk sk → verify pk m (sign sk m) = true)
    (sign_unforgeable : ∀ pk sk m s, ¬ KeyPair pk sk → verify pk m s = false)
    (keypair_unique : ∀ pk sk₁ sk₂, KeyPair pk sk₁ → KeyPair pk sk₂ → sk₁ = sk₂)
    {pk : Pub} {sk : Priv} (h : KeyPair pk sk) : ∀ sk', ¬ ¬ sk' = sk := by
  intro sk' e
  have hn : ¬ KeyPair pk sk' := fun h' => e (keypair_unique _ _ _ h' h)
  have h1 := sign_unforgeable pk sk' m (sign sk m) hn
  rw [sign_correct pk sk m h] at h1
  exact Bool.noConfusion h1

/-- **The decidability is necessary**: the universal statement of
  `signature_axioms_degenerate` (over all types) implies double-negation elimination. The
  model: private keys `{P : Prop // ¬¬ P}`, `KeyPair _ sk := sk.1`, `verify ≡ true`. -/
theorem signature_axioms_degenerate_implies_dne
    (H : ∀ {Pub Priv Hash Sig : Type} (KeyPair : Pub → Priv → Prop)
      (sign : Priv → Hash → Sig) (verify : Pub → Hash → Sig → Bool) (_m : Hash),
      (∀ pk sk m, KeyPair pk sk → verify pk m (sign sk m) = true) →
      (∀ pk sk m s, ¬ KeyPair pk sk → verify pk m s = false) →
      (∀ pk sk₁ sk₂, KeyPair pk sk₁ → KeyPair pk sk₂ → sk₁ = sk₂) →
      ∀ {pk : Pub} {sk : Priv}, KeyPair pk sk → ∀ sk', sk' = sk)
    (P : Prop) (hnn : ¬ ¬ P) : P := by
  have key := @H Unit {Q : Prop // ¬ ¬ Q} Unit Unit (fun _ sk => sk.1) (fun _ _ => ())
    (fun _ _ _ => true) () (fun _ _ _ _ => rfl)
    (fun _ sk _ _ hn => absurd hn sk.2)
    (fun _ sk₁ sk₂ h₁ h₂ => Subtype.ext (propext (iff_of_true h₁ h₂)))
    () ⟨True, fun h => h trivial⟩ trivial ⟨P, hnn⟩
  have : P = True := congrArg Subtype.val key
  exact this ▸ trivial

end DIM

/-! ## `CoqCover2.find_common`, `qc_conflict_implies_equivocation` -/

section Consensus

open TDLean.Packages.CoqCover2

/-- Counterpart of `find_common` (dec-hyp: `[DecidableEq K]`). -/
theorem find_common_dec {K : Type} [DecidableEq K] :
    ∀ l1 l2 : List K, (∃ k, k ∈ l1 ∧ k ∈ l2) ∨ (∀ k, ¬ (k ∈ l1 ∧ k ∈ l2))
  | [], _ => Or.inr fun _ h => List.not_mem_nil h.1
  | a :: l1, l2 =>
    if ha : a ∈ l2 then Or.inl ⟨a, List.mem_cons.2 (Or.inl rfl), ha⟩ else
      match find_common_dec l1 l2 with
      | Or.inl ⟨k, h1, h2⟩ => Or.inl ⟨k, List.mem_cons.2 (Or.inr h1), h2⟩
      | Or.inr h => Or.inr fun k ⟨h1, h2⟩ =>
          (List.mem_cons.1 h1).elim (fun e => ha (e ▸ h2)) (fun h1 => h k ⟨h1, h2⟩)

/-- **The hypothesis is necessary**: `find_common` at `K := Prop`, `l1 := [True]`,
  `l2 := [P]` decides `P`. -/
theorem find_common_implies_em
    (H : ∀ l1 l2 : List Prop, (∃ k, k ∈ l1 ∧ k ∈ l2) ∨ (∀ k, ¬ (k ∈ l1 ∧ k ∈ l2)))
    (P : Prop) : P ∨ ¬ P := by
  rcases H [True] [P] with ⟨k, h1, h2⟩ | h
  · have e1 : k = True := List.mem_singleton.1 h1
    have e2 : k = P := List.mem_singleton.1 h2
    exact Or.inl (e2 ▸ e1 ▸ trivial)
  · exact Or.inr fun hP => h True ⟨List.mem_singleton.2 rfl,
      List.mem_singleton.2 (eq_true hP).symm⟩

variable {S : Sig}

/-- Counterpart of `qc_conflict_implies_equivocation` (dec-hyp: `[DecidableEq S.PublicKey]`). -/
theorem qc_conflict_implies_equivocation_dec [DecidableEq S.PublicKey] (vs : List S.PublicKey)
    (qc1 qc2 : QuorumCert S)
    (hwf : vs.Nodup) (hv1 : qcValid qc1 vs) (hv2 : qcValid qc2 vs) (hin : qc1.input = qc2.input)
    (hh : qc1.hash ≠ qc2.hash) :
    ∃ k r1 r2, k ∈ qc1.voters ∧ k ∈ qc2.voters ∧ Equivocates k r1 r2 := by
  obtain ⟨vv1, sub1, nd1, in1, hs1, t1⟩ := hv1
  obtain ⟨vv2, sub2, nd2, in2, hs2, t2⟩ := hv2
  rcases find_common_dec qc1.voters qc2.voters with ⟨k, hk1, hk2⟩ | hdisj
  · obtain ⟨v1, hv1, ho1⟩ := (honest_voter k).2 qc1 hk1
    obtain ⟨v2, hv2, ho2⟩ := (honest_voter k).2 qc2 hk2
    refine ⟨k, v1.receipt, v2.receipt, hk1, hk2, (vv1 v1 hv1).1, (vv2 v2 hv2).1,
      (vv1 v1 hv1).2.trans ho1, (vv2 v2 hv2).2.trans ho2, ?_, ?_⟩
    · rw [in1 v1 hv1, in2 v2 hv2, hin]
    · rw [hs1 v1 hv1, hs2 v2 hv2]; exact hh
  · exfalso
    have := disjoint_sublists_length _ _ vs nd1 nd2 hwf sub1 sub2 hdisj
    unfold QuorumThreshold at t1 t2
    omega

/-- Counterpart of `qc_conflict_implies_equivocation` (double-neg), no hypothesis: the counting
  argument refutes the absence of a common equivocating voter. -/
theorem qc_conflict_implies_equivocation_nn (vs : List S.PublicKey) (qc1 qc2 : QuorumCert S)
    (hwf : vs.Nodup) (hv1 : qcValid qc1 vs) (hv2 : qcValid qc2 vs) (hin : qc1.input = qc2.input)
    (hh : qc1.hash ≠ qc2.hash) :
    ¬ ¬ ∃ k r1 r2, k ∈ qc1.voters ∧ k ∈ qc2.voters ∧ Equivocates k r1 r2 := by
  intro hne
  obtain ⟨vv1, sub1, nd1, in1, hs1, t1⟩ := hv1
  obtain ⟨vv2, sub2, nd2, in2, hs2, t2⟩ := hv2
  have hdisj : ∀ k, ¬ (k ∈ qc1.voters ∧ k ∈ qc2.voters) := by
    rintro k ⟨hk1, hk2⟩
    obtain ⟨v1, hv1, ho1⟩ := (honest_voter k).2 qc1 hk1
    obtain ⟨v2, hv2, ho2⟩ := (honest_voter k).2 qc2 hk2
    refine hne ⟨k, v1.receipt, v2.receipt, hk1, hk2, (vv1 v1 hv1).1, (vv2 v2 hv2).1,
      (vv1 v1 hv1).2.trans ho1, (vv2 v2 hv2).2.trans ho2, ?_, ?_⟩
    · rw [in1 v1 hv1, in2 v2 hv2, hin]
    · rw [hs1 v1 hv1, hs2 v2 hv2]; exact hh
  have := disjoint_sublists_length _ _ vs nd1 nd2 hwf sub1 sub2 hdisj
  unfold QuorumThreshold at t1 t2
  omega

end Consensus

/-! ## `GHS.fibre_cards` -/

section GHS

open TDLean.Packages.GHS
open TDLean.Core.ConstructiveRewordEnum (filter_card_of_list)

/-- Counterpart of `fibre_cards` (explicit-data): each fibre of `diag` as a duplicate-free list
  of the stated length. -/
theorem fibre_lists :
    (∃ l : List Sym7, l.Nodup ∧ (∀ s, s ∈ l ↔ diag s = .Iin) ∧ l.length = 3) ∧
    (∃ l : List Sym7, l.Nodup ∧ (∀ s, s ∈ l ↔ diag s = .Iout) ∧ l.length = 2) ∧
    (∃ l : List Sym7, l.Nodup ∧ (∀ s, s ∈ l ↔ diag s = .Fin) ∧ l.length = 1) ∧
    (∃ l : List Sym7, l.Nodup ∧ (∀ s, s ∈ l ↔ diag s = .Fout) ∧ l.length = 1) :=
  ⟨⟨[.Iin, .Nin, .Map], by decide, fun s => by cases s <;> decide, rfl⟩,
    ⟨[.Iout, .Nout], by decide, fun s => by cases s <;> decide, rfl⟩,
    ⟨[.Fin], by decide, fun s => by cases s <;> decide, rfl⟩,
    ⟨[.Fout], by decide, fun s => by cases s <;> decide, rfl⟩⟩

/-- The counterpart implies the original (uses choice, through mathlib's `Finset`). -/
theorem fibre_cards_of_lists :
    (Finset.univ.filter (fun s => diag s = .Iin)).card = 3 ∧
    (Finset.univ.filter (fun s => diag s = .Iout)).card = 2 ∧
    (Finset.univ.filter (fun s => diag s = .Fin)).card = 1 ∧
    (Finset.univ.filter (fun s => diag s = .Fout)).card = 1 :=
  ⟨filter_card_of_list _ fibre_lists.1, filter_card_of_list _ fibre_lists.2.1,
    filter_card_of_list _ fibre_lists.2.2.1, filter_card_of_list _ fibre_lists.2.2.2⟩

end GHS

end TDLean.Packages.ConstructiveReword

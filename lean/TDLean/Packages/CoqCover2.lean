/-
  TDLean.Packages.CoqCover2 -- the unnamed results of `packages/DIM/` about delegation chains,
  receipts, hashing and consensus (phase 2 of the Coq migration).

  THE MODEL. `dim_types.v` / `dim_crypto.v` / `dim_capability.v` declare `Data`, the key and
  signature types, `KeyPair`, `H`, `Sign`, `Verify`, `hash_del`, `hash_receipt` as
  `Parameter`s. Here they are the fields of a structure `Sig`, and every Rocq `Axiom` used by a
  theorem is an explicit hypothesis of that theorem (never a Lean `axiom`). The records
  (`Delegation`, `Receipt`, `Vote`, `QuorumCert`, `AnonToken`, ...) and the recursive chain
  predicates are transcribed verbatim.

  FINDINGS.
  * The Admitted lemmas `receipt_data_binding`, `equivocation_evidence_sound`
    (`dim_consensus.v`), `operation_sign_valid`, `minimal_binding_sufficiency`
    (`dim_cas_compute.v`, in `CoqCover3`), and the theorems resting on them
    (`equivocation_detectable`, `op_log_authenticity`), are **not derivable**: in the model
    `sigModel` (one key, `Verify ≡ true`, `Sign ≡ true` on `Bool` signatures, `H = id`,
    `hash_receipt` injective) every crypto axiom of `dim_crypto.v` and
    `hash_receipt_injective` hold, while each of these statements fails
    (`sig_lemmas_underivable`). Same for `quorum_cert_is_threshold` (`VerifyThreshold` is an
    uninterpreted `Parameter`; take it `≡ false`).
  * `snark_hides_signers` and the second half of `snark_stronger_anonymity` restate the
    inconsistent `Axiom snark_signer_anonymity` and are false at the policy `(0, [])`
    (`snark_hides_signers_false`, from `DIM.snark_signer_anonymity_false`).
  * The structure lemmas (caps never grow, depth bounds, receipt chains compose, quorum
    overlap with a real counting argument, anonymous-token time bounds) are ported in the
    Rocq form.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `PackagesWave1`.
-/
import TDLean.Packages.DIM
import Mathlib.Data.List.Nodup
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List

namespace TDLean.Packages.CoqCover2

/-! ## The model (`dim_types.v`, `dim_crypto.v`, `dim_capability.v`) -/

/-- `dim_capability.v : Capability := State * Hash` (both `nat`). -/
abbrev Capability := ℕ × ℕ

/-- `dim_capability.v : cap_subset`. -/
def CapSubset (A B : List Capability) : Prop := ∀ c, c ∈ A → c ∈ B

/-- `dim_capability.v : Delegation`. -/
structure Delegation (PK Sg : Type) where
  grantor : PK
  grantee : PK
  caps : List Capability
  maxDepth : ℕ
  sig : Sg

/-- The `Parameter`s of `dim_types.v`, `dim_crypto.v`, `dim_capability.v`. -/
structure Sig where
  Data : Type
  PublicKey : Type
  PrivateKey : Type
  Signature : Type
  KeyPair : PublicKey → PrivateKey → Prop
  H : Data → ℕ
  Sign : PrivateKey → ℕ → Signature
  Verify : PublicKey → ℕ → Signature → Bool
  hash_del : PublicKey → PublicKey → List Capability → ℕ → ℕ
  hash_receipt : ℕ → ℕ → ℕ → List (Delegation PublicKey Signature) → ℕ

/-- The four axioms of `dim_crypto.v` (`sign_deterministic` is `x = x` and is dropped). -/
structure CryptoAxioms (S : Sig) : Prop where
  collision_resistant : ∀ x y, S.H x = S.H y → x = y
  sign_correct : ∀ pk sk m, S.KeyPair pk sk → S.Verify pk m (S.Sign sk m) = true
  sign_unforgeable : ∀ pk sk m s, ¬ S.KeyPair pk sk → S.Verify pk m s = false
  keypair_unique : ∀ pk sk₁ sk₂, S.KeyPair pk sk₁ → S.KeyPair pk sk₂ → sk₁ = sk₂

section model
variable (S : Sig)

abbrev Deleg := Delegation S.PublicKey S.Signature

/-- `dim_capability.v : del_sig_valid`. -/
def delSigValid (d : Deleg S) : Prop :=
  S.Verify d.grantor (S.hash_del d.grantor d.grantee d.caps d.maxDepth) d.sig = true

/-- `dim_capability.v : chain_linked`. -/
def chainLinked : List (Deleg S) → Prop
  | [] => True
  | [_] => True
  | d1 :: d2 :: rest => d1.grantee = d2.grantor ∧ chainLinked (d2 :: rest)

/-- `dim_capability.v : chain_sigs_valid`. -/
def chainSigsValid : List (Deleg S) → Prop
  | [] => True
  | d :: rest => delSigValid S d ∧ chainSigsValid rest

/-- `dim_capability.v : chain_caps_shrink`. -/
def chainCapsShrink : List (Deleg S) → Prop
  | [] => True
  | [_] => True
  | d1 :: d2 :: rest => CapSubset d2.caps d1.caps ∧ chainCapsShrink (d2 :: rest)

/-- `dim_capability.v : chain_depth_decreasing`. -/
def chainDepthDecreasing : List (Deleg S) → Prop
  | [] => True
  | [_] => True
  | d1 :: d2 :: rest => d2.maxDepth < d1.maxDepth ∧ chainDepthDecreasing (d2 :: rest)

/-- `dim_capability.v : chain_valid`. -/
def chainValid (ch : List (Deleg S)) : Prop :=
  chainLinked S ch ∧ chainSigsValid S ch ∧ chainCapsShrink S ch ∧ chainDepthDecreasing S ch

/-- `dim_capability.v : Receipt`. -/
structure Receipt where
  input : ℕ
  output : ℕ
  function : ℕ
  operator : S.PublicKey
  chain : List (Deleg S)
  time : ℕ
  sig : S.Signature

/-- The signed hash of a receipt. -/
def Receipt.hash {S : Sig} (r : Receipt S) : ℕ := S.hash_receipt r.input r.output r.function r.chain

/-- `dim_capability.v : receipt_valid`. -/
def receiptValid (r : Receipt S) : Prop :=
  S.Verify r.operator r.hash r.sig = true ∧ chainSigsValid S r.chain ∧
    chainLinked S r.chain ∧ chainCapsShrink S r.chain

end model

/-! ## `dim_capability.v`, `dim_crypto.v` -/

/-- ORACLE: packages/DIM/dim_capability.v : cap_subset_refl cap_subset_trans -/
theorem capSubset_refl_trans :
    (∀ A, CapSubset A A) ∧ (∀ A B C, CapSubset A B → CapSubset B C → CapSubset A C) :=
  ⟨fun _ _ h => h, fun _ _ _ hab hbc c h => hbc c (hab c h)⟩

/-- ORACLE: packages/DIM/dim_crypto.v : H_injective -/
theorem H_injective (S : Sig) (cr : ∀ x y, S.H x = S.H y → x = y) (x y : S.Data) :
    S.H x = S.H y ↔ x = y :=
  ⟨cr x y, fun h => h ▸ rfl⟩

/-! ## `dim_complexity.v` -/

section complexity
variable {S : Sig}

/-- `dim_complexity.v : verify_receipt_cost` (`cost_verify = 1`). -/
def verifyReceiptCost (r : Receipt S) : ℕ := 1 + r.chain.length * 1

/-- `dim_complexity.v : provenance_walk_cost`. -/
def provenanceWalkCost (k d : ℕ) : ℕ := k * (1 + d * 1)

/-- ORACLE: packages/DIM/dim_complexity.v : verify_cost_linear provenance_walk_linear -/
theorem cost_linear :
    (∀ r : Receipt S, verifyReceiptCost r = 1 + r.chain.length) ∧
    (∀ k d, provenanceWalkCost k d = k * (1 + d)) :=
  ⟨fun r => by simp [verifyReceiptCost], fun k d => by simp [provenanceWalkCost]⟩

/-- ORACLE: packages/DIM/dim_complexity.v : depth_decrease_head chain_caps_shrink_tail -/
theorem chain_heads (d1 d2 : Deleg S) (rest : List (Deleg S)) :
    (chainDepthDecreasing S (d1 :: d2 :: rest) → d2.maxDepth < d1.maxDepth) ∧
    (∀ (d : Deleg S) (l : List (Deleg S)), chainCapsShrink S (d :: l) → chainCapsShrink S l) := by
  refine ⟨fun h => h.1, fun d l h => ?_⟩
  cases l with
  | nil => trivial
  | cons e l => exact h.2

/-- `caps_never_grow` in the Rocq form (named, but needed below). -/
theorem capsNeverGrow : ∀ (ch : List (Deleg S)), chainCapsShrink S ch →
    ∀ d_first d_last : Deleg S, d_first = ch.headD d_first → d_last = ch.getLastD d_last →
      ch ≠ [] → CapSubset d_last.caps d_first.caps
  | [], _, _, _, _, _, h => absurd rfl h
  | [d], _, df, dl, h1, h2, _ => by
    have e1 : df = d := h1
    have e2 : dl = d := h2
    subst e1; subst e2; exact fun _ h => h
  | d :: e :: rest, hs, df, dl, h1, h2, _ => by
    have e1 : df = d := h1
    have e2 : dl = (e :: rest).getLastD dl := h2
    subst e1
    have ih := capsNeverGrow (e :: rest) hs.2 e dl rfl e2 (List.cons_ne_nil _ _)
    exact fun c hc => hs.1 c (ih c hc)

/-- ORACLE: packages/DIM/dim_complexity.v : chain_valid_implies_cap_containment -/
theorem chainValid_cap_containment (ch : List (Deleg S)) (h : chainValid S ch)
    (d_first d_last : Deleg S) (h1 : d_first = ch.headD d_first)
    (h2 : d_last = ch.getLastD d_last) (hne : ch ≠ []) :
    CapSubset d_last.caps d_first.caps :=
  capsNeverGrow ch h.2.2.1 d_first d_last h1 h2 hne

end complexity

/-! ## `dim_theorems.v` -/

/-- `dim_theorems.v : ReceiptChain`. -/
inductive ReceiptChain (S : Sig) : ℕ → ℕ → Prop
  | base (x y : ℕ) (r : Receipt S) : r.input = x → r.output = y → receiptValid S r →
      ReceiptChain S x y
  | step (x y z : ℕ) (r : Receipt S) : receiptValid S r → r.input = x → r.output = y →
      ReceiptChain S y z → ReceiptChain S x z

/-- `dim_theorems.v : verify_receipt_cost_bound`. -/
inductive CostBound (S : Sig) : ℕ → ℕ → ℕ → Prop
  | base (x y : ℕ) (r : Receipt S) : CostBound S x y (verifyReceiptCost r)
  | step (x y z : ℕ) (r : Receipt S) (n : ℕ) : CostBound S y z n →
      CostBound S x z (verifyReceiptCost r + n)

section theorems
variable {S : Sig}

/-- Receipt unforgeability is `sign_unforgeable` at the receipt hash (the validity
  hypothesis is unused).
  ORACLE: packages/DIM/dim_theorems.v : receipt_unforgeable -/
theorem receipt_unforgeable
    (sign_unforgeable : ∀ pk sk m s, ¬ S.KeyPair pk sk → S.Verify pk m s = false)
    (r : Receipt S) (pk : S.PublicKey) (sk : S.PrivateKey) (s : S.Signature)
    (_ : receiptValid S r) (h : ¬ S.KeyPair pk sk) : S.Verify pk r.hash s = false :=
  sign_unforgeable pk sk _ s h

/-- Delegation safety, the end-to-end form, and no privilege escalation.
  ORACLE: packages/DIM/dim_theorems.v : delegation_safety full_delegation_safety no_privilege_escalation -/
theorem delegation_safety (ch : List (Deleg S)) :
    (chainCapsShrink S ch → ∀ d_first d_last : Deleg S, d_first = ch.headD d_first →
      d_last = ch.getLastD d_last → ch ≠ [] → CapSubset d_last.caps d_first.caps) ∧
    (chainValid S ch → ∀ d_first d_last : Deleg S, d_first = ch.headD d_first →
      d_last = ch.getLastD d_last → ch ≠ [] → CapSubset d_last.caps d_first.caps) ∧
    (∀ (d_root d_term : Deleg S) c, chainValid S ch → ch ≠ [] → d_root = ch.headD d_root →
      d_term = ch.getLastD d_term → c ∈ d_term.caps → c ∈ d_root.caps) :=
  ⟨capsNeverGrow ch, chainValid_cap_containment ch,
    fun dr dt c hv hne h1 h2 hc => chainValid_cap_containment ch hv dr dt h1 h2 hne c hc⟩

/-- ORACLE: packages/DIM/dim_theorems.v : chain_compose -/
theorem chain_compose {x y z : ℕ} (hxy : ReceiptChain S x y) (hyz : ReceiptChain S y z) :
    ReceiptChain S x z := by
  induction hxy with
  | base x y r hi ho hv => exact .step x y z r hv hi ho hyz
  | step x y w r hv hi ho _ ih => exact .step x y z r hv hi ho (ih hyz)

/-- `core_invariant` from `Axiom cas_soundness` (a hypothesis).
  ORACLE: packages/DIM/dim_theorems.v : core_invariant -/
theorem core_invariant (InCAS : ℕ → Prop) (init : ℕ)
    (cas_soundness : ∀ y, InCAS y → ReceiptChain S init y) (y : ℕ) (h : InCAS y) :
    ∃ x, ReceiptChain S x y :=
  ⟨init, cas_soundness y h⟩

/-- ORACLE: packages/DIM/dim_theorems.v : verification_terminates verification_cost_linear -/
theorem verification_terminates :
    (∀ x y, ReceiptChain S x y → ∃ n, CostBound S x y n) ∧
    (∀ x y n, CostBound S x y n → 1 ≤ n) := by
  refine ⟨fun x y h => ?_, fun x y n h => ?_⟩
  · induction h with
    | base x y r _ _ _ => exact ⟨_, .base x y r⟩
    | step x y z r _ _ _ _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .step x y z r n hn⟩
  · cases h with
    | base => simp only [verifyReceiptCost]; omega
    | step => simp only [verifyReceiptCost]; omega

end theorems

/-! ## `dim_hash_safety.v` -/

/-- The list form of injectivity (true for every function; no axiom used).
  ORACLE: packages/DIM/dim_hash_safety.v : birthday_bound_list -/
theorem birthday_bound_list {D A : Type} (H : D → A) (dflt : D) (xs : List D)
    (h : ∀ i j, i < xs.length → j < xs.length → i ≠ j →
      H (xs.getD i dflt) ≠ H (xs.getD j dflt)) :
    ∀ i j, i < xs.length → j < xs.length → i ≠ j → xs.getD i dflt ≠ xs.getD j dflt :=
  fun i j hi hj hij he => h i j hi hj hij (congrArg H he)

/-- The receipt signature check is the first conjunct of `receipt_valid`; a Verify-equal
  implementation agrees with `Verify`.
  ORACLE: packages/DIM/dim_hash_safety.v : length_ext_structurally_safe sign_covers_hash impl_divergence_eliminated -/
theorem hash_safety (S : Sig) (r : Receipt S) :
    (receiptValid S r → S.Verify r.operator r.hash r.sig = true) ∧
    (receiptValid S r → ∃ m, m = r.hash ∧ S.Verify r.operator m r.sig = true) ∧
    (∀ V : S.PublicKey → ℕ → S.Signature → Bool, V = S.Verify → ∀ k m s, V k m s = S.Verify k m s) :=
  ⟨fun h => h.1, fun h => ⟨_, rfl, h.1⟩, fun _ hV _ _ _ => hV ▸ rfl⟩

/-! ## `dim_consensus.v` -/

/-- `dim_consensus.v : Vote`. -/
structure Vote (S : Sig) where
  operator : S.PublicKey
  receipt : Receipt S

/-- `dim_consensus.v : QuorumCert`. -/
structure QuorumCert (S : Sig) where
  votes : List (Vote S)
  input : ℕ
  hash : ℕ

section consensus
variable {S : Sig}

/-- `dim_consensus.v : vote_valid`. -/
def voteValid (v : Vote S) : Prop := receiptValid S v.receipt ∧ v.receipt.operator = v.operator

/-- `dim_consensus.v : qc_voters`. -/
def QuorumCert.voters (qc : QuorumCert S) : List S.PublicKey := qc.votes.map Vote.operator

/-- `dim_consensus.v : quorum_threshold`. -/
def QuorumThreshold (q vs : List S.PublicKey) : Prop := 2 * vs.length < 3 * q.length

/-- `dim_consensus.v : qc_valid`. -/
def qcValid (qc : QuorumCert S) (vs : List S.PublicKey) : Prop :=
  (∀ v ∈ qc.votes, voteValid v) ∧ (∀ k ∈ qc.voters, k ∈ vs) ∧ qc.voters.Nodup ∧
  (∀ v ∈ qc.votes, v.receipt.input = qc.input) ∧
  (∀ v ∈ qc.votes, v.receipt.hash = qc.hash) ∧ QuorumThreshold qc.voters vs

/-- `dim_consensus.v : equivocates`. -/
def Equivocates (k : S.PublicKey) (r1 r2 : Receipt S) : Prop :=
  receiptValid S r1 ∧ receiptValid S r2 ∧ r1.operator = k ∧ r2.operator = k ∧
  r1.input = r2.input ∧ r1.hash ≠ r2.hash

/-- `dim_consensus.v : honest`. -/
def Honest (k : S.PublicKey) : Prop :=
  ∀ r1 r2 : Receipt S, receiptValid S r1 → receiptValid S r2 → r1.operator = k →
    r2.operator = k → r1.input = r2.input → r1.hash = r2.hash

/-- ORACLE: packages/DIM/dim_consensus.v : disjoint_sublists_length -/
theorem disjoint_sublists_length {K : Type} (l1 l2 parent : List K) (h1 : l1.Nodup)
    (h2 : l2.Nodup) (_ : parent.Nodup) (hs1 : ∀ k ∈ l1, k ∈ parent) (hs2 : ∀ k ∈ l2, k ∈ parent)
    (hd : ∀ k, ¬ (k ∈ l1 ∧ k ∈ l2)) : l1.length + l2.length ≤ parent.length := by
  have hnd : (l1 ++ l2).Nodup :=
    List.nodup_append.2 ⟨h1, h2, fun a ha b hb hab => hd a ⟨ha, hab ▸ hb⟩⟩
  have hsub : l1 ++ l2 ⊆ parent := fun k hk => by
    rcases List.mem_append.1 hk with h | h
    · exact hs1 k h
    · exact hs2 k h
  simpa using (List.subperm_of_subset hnd hsub).length_le

/-- ORACLE: packages/DIM/dim_consensus.v : find_common -/
theorem find_common {K : Type} (l1 l2 : List K) :
    (∃ k, k ∈ l1 ∧ k ∈ l2) ∨ (∀ k, ¬ (k ∈ l1 ∧ k ∈ l2)) := by
  by_cases h : ∃ k, k ∈ l1 ∧ k ∈ l2
  · exact Or.inl h
  · exact Or.inr fun k hk => h ⟨k, hk⟩

/-- ORACLE: packages/DIM/dim_consensus.v : honest_no_equivocation voter_has_vote -/
theorem honest_voter (k : S.PublicKey) :
    (Honest k → ∀ r1 r2, ¬ Equivocates k r1 r2) ∧
    (∀ qc : QuorumCert S, k ∈ qc.voters → ∃ v ∈ qc.votes, v.operator = k) := by
  refine ⟨fun hk r1 r2 ⟨h1, h2, o1, o2, hi, hh⟩ => hh (hk r1 r2 h1 h2 o1 o2 hi), fun qc hk => ?_⟩
  obtain ⟨v, hv, he⟩ := List.mem_map.1 hk
  exact ⟨v, hv, he⟩

/-- Conflicting valid QCs for one input force an equivocating validator in the overlap
  (proved from the counting argument, without crypto axioms).
  ORACLE: packages/DIM/dim_consensus.v : qc_conflict_implies_equivocation -/
theorem qc_conflict_implies_equivocation (vs : List S.PublicKey) (qc1 qc2 : QuorumCert S)
    (hwf : vs.Nodup) (hv1 : qcValid qc1 vs) (hv2 : qcValid qc2 vs) (hin : qc1.input = qc2.input)
    (hh : qc1.hash ≠ qc2.hash) :
    ∃ k r1 r2, k ∈ qc1.voters ∧ k ∈ qc2.voters ∧ Equivocates k r1 r2 := by
  obtain ⟨vv1, sub1, nd1, in1, hs1, t1⟩ := hv1
  obtain ⟨vv2, sub2, nd2, in2, hs2, t2⟩ := hv2
  rcases find_common qc1.voters qc2.voters with ⟨k, hk1, hk2⟩ | hdisj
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

/-- ORACLE: packages/DIM/dim_consensus.v : quorum_threshold_bound -/
theorem quorum_threshold_bound (q n : ℕ) (hle : q ≤ n) (h : 2 * n < 3 * q) :
    2 * n / 3 + 1 ≤ q ∧ 2 * n / 3 + 1 ≤ n := by
  constructor <;> omega

end consensus

/-! ## `dim_cas_abstract.v` -/

/-- The parametric CAS lemmas for any injective `addr`, the identity instance, and the
  failure of "preimage hardness" for the identity (the same argument refutes
  `hash_preimage_hard` itself, `DIM.preimage_hard_inconsistent`).
  ORACLE: packages/DIM/dim_cas_abstract.v : addr_injective addr_contrapositive addr_birthday_bound addr_uniqueness identity_ca_not_preimage_hard -/
theorem cas_abstract {D A : Type} (addr : D → A) (inj : ∀ x y, addr x = addr y → x = y)
    (dflt : D) :
    (∀ x y : D, x = y → x = y) ∧
    (∀ x y, x ≠ y → addr x ≠ addr y) ∧
    (∀ xs : List D, (∀ i j, i < xs.length → j < xs.length → i ≠ j →
        addr (xs.getD i dflt) ≠ addr (xs.getD j dflt)) →
      ∀ i j, i < xs.length → j < xs.length → i ≠ j → xs.getD i dflt ≠ xs.getD j dflt) ∧
    (∀ x y, addr x = addr y ↔ x = y) ∧
    ¬ (∀ _h : D, ¬ ∃ f : D → D, ∀ x, f x = x) :=
  ⟨fun _ _ h => h, fun x y hne he => hne (inj x y he), fun xs => birthday_bound_list addr dflt xs,
    fun x y => ⟨inj x y, fun h => h ▸ rfl⟩, fun h => h dflt ⟨id, fun _ => rfl⟩⟩

/-! ## `dim_anon_counter.v` -/

section anon
variable (S : Sig)

/-- `dim_anon_counter.v : AnonToken`. -/
structure AnonToken where
  notAfter : ℕ
  commitment : ℕ
  counterId : ℕ
  sig : S.Signature

/-- `dim_anon_counter.v : CounterOp`. -/
structure CounterOp where
  token : AnonToken S
  counterId : ℕ
  time : ℕ

variable {S}

/-- `dim_anon_counter.v : counter_op_valid`. -/
def counterOpValid (hash_token : ℕ → ℕ → ℕ → ℕ) (dlg : S.PublicKey) (op : CounterOp S) :
    Prop :=
  S.Verify dlg (hash_token op.token.notAfter op.token.commitment op.token.counterId)
    op.token.sig = true ∧ op.time ≤ op.token.notAfter ∧ op.counterId = op.token.counterId

/-- `dim_anon_counter.v : counter_op_validb`. -/
def counterOpValidb (hash_token : ℕ → ℕ → ℕ → ℕ) (dlg : S.PublicKey) (op : CounterOp S) :
    Bool :=
  S.Verify dlg (hash_token op.token.notAfter op.token.commitment op.token.counterId)
    op.token.sig && Nat.ble op.time op.token.notAfter && Nat.beq op.counterId op.token.counterId

/-- `dim_anon_counter.v : anon_chain_time_shrink`, `anon_chain_valid`. -/
def anonChainValid (dflt : AnonToken S) (ch : List (AnonToken S)) : Prop :=
  ch ≠ [] ∧ ∀ i j, i < ch.length → j < ch.length → i < j →
    (ch.getD j dflt).notAfter ≤ (ch.getD i dflt).notAfter

/-- ORACLE: packages/DIM/dim_anon_counter.v : counter_op_validb_spec tok_time_enforcement tok_expired_invalid tally_sound -/
theorem counter_op_facts (ht : ℕ → ℕ → ℕ → ℕ) (dlg : S.PublicKey) :
    (∀ op, counterOpValidb ht dlg op = true ↔ counterOpValid ht dlg op) ∧
    (∀ op, counterOpValid ht dlg op → op.time ≤ op.token.notAfter) ∧
    (∀ op, op.token.notAfter < op.time → ¬ counterOpValid ht dlg op) ∧
    (∀ (cid : ℕ) (ops : List (CounterOp S)),
      (∀ op ∈ ops, counterOpValid ht dlg op ∧ op.counterId = cid) →
      ∀ op ∈ ops, op.time ≤ op.token.notAfter) := by
  refine ⟨fun op => ?_, fun op h => h.2.1, fun op h hv => absurd hv.2.1 (by omega),
    fun cid ops h op hop => (h op hop).1.2.1⟩
  simp [counterOpValidb, counterOpValid, Nat.ble_eq, Nat.beq_eq, and_assoc]

/-- ORACLE: packages/DIM/dim_anon_counter.v : tok_commitment_unique -/
theorem tok_commitment_unique (t1 t2 : AnonToken S) (h1 : t1.notAfter = t2.notAfter)
    (h2 : t1.commitment = t2.commitment) (h3 : t1.counterId = t2.counterId)
    (h4 : t1.sig = t2.sig) : t1 = t2 := by
  cases t1; cases t2; simp_all

/-- ORACLE: packages/DIM/dim_anon_counter.v : anon_chain_time_monotone anon_chain_bound -/
theorem anon_chain (dflt : AnonToken S) (ch : List (AnonToken S)) (hv : anonChainValid dflt ch) :
    (∀ i j, i < ch.length → j < ch.length → i < j →
      (ch.getD j dflt).notAfter ≤ (ch.getD i dflt).notAfter) ∧
    (∀ tok ∈ ch, tok.notAfter ≤ (ch.headD dflt).notAfter) := by
  refine ⟨hv.2, fun tok htok => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htok
  have h0 : ch.headD dflt = ch.getD 0 dflt := by
    cases ch with
    | nil => exact absurd rfl hv.1
    | cons a l => rfl
  have hk' : ch[k] = ch.getD k dflt := by simp [List.getD_eq_getElem?_getD, hk]
  rw [h0, hk']
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact le_rfl
  · exact hv.2 0 k (by omega) hk hpos

end anon

/-! ## `dim_snark_threshold.v` -/

section snark
variable {S : Sig} {Stmt Proof : Type}

/-- `dim_snark_threshold.v : SNARKThresholdDelegation`. -/
structure SNARKDel (S : Sig) (Proof : Type) where
  grantor : S.PublicKey
  policy : ℕ × List S.PublicKey
  caps : List Capability
  maxDepth : ℕ
  proof : Proof

/-- `dim_snark_threshold.v : snark_tdel_valid`. -/
def snarkTdelValid (stmt : ℕ × List S.PublicKey → ℕ → Stmt) (verify : Stmt → Proof → Bool)
    (hash_snark_tdel : S.PublicKey → ℕ × List S.PublicKey → List Capability → ℕ → ℕ)
    (sd : SNARKDel S Proof) : Prop :=
  verify (stmt sd.policy (hash_snark_tdel sd.grantor sd.policy sd.caps sd.maxDepth)) sd.proof =
    true

/-- `dim_snark_threshold.v : snark_tchain_depth_decreasing`. -/
def snarkDepthDecreasing : List (SNARKDel S Proof) → Prop
  | [] => True
  | [_] => True
  | d1 :: d2 :: rest => d2.maxDepth < d1.maxDepth ∧ snarkDepthDecreasing (d2 :: rest)

/-- `snark_threshold_sound` is `snark_soundness` (a hypothesis) at the content hash;
  `snark_tdel_implies_threshold_sat` is the same statement.
  ORACLE: packages/DIM/dim_snark_threshold.v : snark_threshold_sound snark_tdel_implies_threshold_sat -/
theorem snark_threshold_sound (stmt : ℕ × List S.PublicKey → ℕ → Stmt)
    (verify : Stmt → Proof → Bool)
    (hst : S.PublicKey → ℕ × List S.PublicKey → List Capability → ℕ → ℕ)
    (soundness : ∀ policy m π, verify (stmt policy m) π = true →
      ∃ vk : List S.PublicKey, policy.1 ≤ vk.length ∧ vk.Nodup ∧ ∀ k ∈ vk, k ∈ policy.2)
    (sd : SNARKDel S Proof) (h : snarkTdelValid stmt verify hst sd) :
    ∃ vk : List S.PublicKey, sd.policy.1 ≤ vk.length ∧ vk.Nodup ∧ ∀ k ∈ vk, k ∈ sd.policy.2 :=
  soundness _ _ _ h

/-- ORACLE: packages/DIM/dim_snark_threshold.v : snark_depth_decrease_head snark_tchain_depth_monotone -/
theorem snark_depth (dflt : SNARKDel S Proof) :
    (∀ (d1 d2 : SNARKDel S Proof) rest, snarkDepthDecreasing (d1 :: d2 :: rest) →
      d2.maxDepth < d1.maxDepth) ∧
    (∀ ch : List (SNARKDel S Proof), ch ≠ [] → snarkDepthDecreasing ch →
      ch.length ≤ (ch.headD dflt).maxDepth + 1) := by
  refine ⟨fun _ _ _ h => h.1, fun ch _ h => ?_⟩
  induction ch with
  | nil => simp
  | cons d rest ih =>
    cases rest with
    | nil => simp
    | cons e rest =>
      have := ih (List.cons_ne_nil _ _) h.2
      simp only [List.headD, List.length_cons] at this ⊢
      have := h.1
      omega

/-- **`snark_hides_signers` and the second half of `snark_stronger_anonymity` are false**:
  they restate `Axiom snark_signer_anonymity`, which fails at the policy `(0, [])` for every
  verifier (the empty list is a valid extractor).
  ORACLE: packages/DIM/dim_snark_threshold.v : snark_hides_signers snark_stronger_anonymity -/
theorem snark_hides_signers_false (stmt : ℕ × List S.PublicKey → ℕ → Stmt)
    (verify : Stmt → Proof → Bool) (m : ℕ) :
    ¬ ∀ policy : ℕ × List S.PublicKey, ¬ ∃ f : Proof → List S.PublicKey, ∀ π,
        verify (stmt policy m) π = true →
          (∀ k ∈ f π, k ∈ policy.2) ∧ policy.1 ≤ (f π).length ∧ (f π).Nodup :=
  TDLean.Packages.DIM.snark_signer_anonymity_false stmt verify m

end snark

/-! ## Underivable signature lemmas: the model `sigModel` -/

instance : Countable (Delegation Unit Bool) := by
  have : Function.Injective
      (fun d : Delegation Unit Bool => (d.caps, d.maxDepth, d.sig)) := by
    intro a b h
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3; rfl
  exact this.countable

/-- An injective code of receipt contents (exists since they form a countable type). -/
noncomputable def rcode : ℕ × ℕ × ℕ × List (Delegation Unit Bool) → ℕ :=
  Classical.choose (Countable.exists_injective_nat (ℕ × ℕ × ℕ × List (Delegation Unit Bool)))

theorem rcode_inj : Function.Injective rcode :=
  Classical.choose_spec (Countable.exists_injective_nat _)

/-- One key, `KeyPair ≡ True`, `Bool` signatures, `Sign ≡ true`, `Verify ≡ true`, `H = id`,
  `hash_receipt` injective. -/
noncomputable def sigModel : Sig where
  Data := ℕ
  PublicKey := Unit
  PrivateKey := Unit
  Signature := Bool
  KeyPair _ _ := True
  H := id
  Sign _ _ := true
  Verify _ _ _ := true
  hash_del _ _ _ _ := 0
  hash_receipt i o f ch := rcode (i, o, f, ch)

/-- A valid receipt of `sigModel` with empty chain. -/
noncomputable def mkR (i o : ℕ) (s : Bool) : Receipt sigModel :=
  ⟨i, o, 0, (), [], 0, s⟩

theorem mkR_valid (i o : ℕ) (s : Bool) : receiptValid sigModel (mkR i o s) :=
  ⟨rfl, trivial, trivial, trivial⟩

theorem mkR_hash_ne {o₁ o₂ : ℕ} (h : o₁ ≠ o₂) (i : ℕ) (s t : Bool) :
    (mkR i o₁ s).hash ≠ (mkR i o₂ t).hash := fun he => by
  have := rcode_inj he
  simp only [Prod.mk.injEq] at this
  exact h this.2.1

/-- **The Admitted signature lemmas are not derivable.** `sigModel` satisfies all four
  crypto axioms of `dim_crypto.v` and `hash_receipt_injective` (`dim_consensus.v`), and in it:
  `receipt_data_binding` fails (two receipts with one key and one signature on different
  hashes), hence also `equivocation_detectable`; `equivocation_evidence_sound`,
  `operation_sign_valid`, `minimal_binding_sufficiency` and `op_log_authenticity` fail
  (a signature `false` verifies but is no `Sign` output); `quorum_cert_is_threshold` fails
  for `VerifyThreshold ≡ false` and the one-vote QC over `[()]`.
  ORACLE: packages/DIM/dim_consensus.v : receipt_data_binding equivocation_detectable equivocation_evidence_sound quorum_cert_is_threshold -/
theorem sig_lemmas_underivable :
    CryptoAxioms sigModel ∧
    (∀ i₁ o₁ f₁ ch₁ i₂ o₂ f₂ ch₂, sigModel.hash_receipt i₁ o₁ f₁ ch₁ =
      sigModel.hash_receipt i₂ o₂ f₂ ch₂ → i₁ = i₂ ∧ o₁ = o₂ ∧ f₁ = f₂ ∧ ch₁ = ch₂) ∧
    ¬ (∀ r1 r2 : Receipt sigModel, receiptValid _ r1 → receiptValid _ r2 →
        r1.operator = r2.operator → r1.sig = r2.sig → r1.hash = r2.hash) ∧
    ¬ (∀ k (r1 r2 : Receipt sigModel), Equivocates k r1 r2 → r1.sig ≠ r2.sig) ∧
    ¬ (∀ k (r1 r2 : Receipt sigModel), Equivocates k r1 r2 → ∃ sk, sigModel.KeyPair k sk ∧
        r1.sig = sigModel.Sign sk r1.hash ∧ r2.sig = sigModel.Sign sk r2.hash ∧
        r1.hash ≠ r2.hash) ∧
    ¬ (∀ (pk : sigModel.PublicKey) (m : ℕ) (s : sigModel.Signature),
        sigModel.Verify pk m s = true → ∃ sk, sigModel.KeyPair pk sk ∧ sigModel.Sign sk m = s) ∧
    ¬ (∀ (VerifyThreshold : ℕ × List sigModel.PublicKey → ℕ → Unit → Bool),
        (VerifyThreshold = fun _ _ _ => false) →
        ∀ (vs : List sigModel.PublicKey) (qc : QuorumCert sigModel), qcValid qc vs →
          ∃ sigs, VerifyThreshold (2 * vs.length / 3 + 1, vs) qc.hash sigs = true) := by
  have eq01 : Equivocates (S := sigModel) () (mkR 0 0 false) (mkR 0 1 false) :=
    ⟨mkR_valid _ _ _, mkR_valid _ _ _, rfl, rfl, rfl, mkR_hash_ne (by decide) _ _ _⟩
  refine ⟨⟨fun _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => absurd trivial h,
      fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ _ _ _ _ h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := rcode_inj h
    simp only [Prod.mk.injEq] at this
    exact this
  · exact eq01.2.2.2.2.2 (h _ _ (mkR_valid 0 0 false) (mkR_valid 0 1 false) rfl rfl)
  · exact h () _ _ eq01 rfl
  · obtain ⟨_, _, h1, _⟩ := h () _ _ eq01
    exact Bool.false_ne_true h1
  · obtain ⟨_, _, h1⟩ := h () 0 false rfl
    exact Bool.noConfusion (h1 : true = false)
  · let qc : QuorumCert sigModel := ⟨[⟨(), mkR 0 0 false⟩], 0, (mkR 0 0 false).hash⟩
    have hv : qcValid qc [()] := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [qc, List.mem_singleton] at hv; subst hv
        exact ⟨mkR_valid _ _ _, rfl⟩
      · intro k _; cases k; simp
      · simp [qc, QuorumCert.voters]
      · intro v hv; simp only [qc, List.mem_singleton] at hv; subst hv; rfl
      · intro v hv; simp only [qc, List.mem_singleton] at hv; subst hv; rfl
      · simp [QuorumThreshold, qc, QuorumCert.voters]
    obtain ⟨_, hs⟩ := h _ rfl [()] qc hv
    exact Bool.false_ne_true hs

end TDLean.Packages.CoqCover2

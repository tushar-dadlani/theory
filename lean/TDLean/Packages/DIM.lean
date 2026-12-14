/-
  TDLean.Packages.DIM -- the DIM package (`packages/DIM/`): a protocol model over opaque
  cryptography, whose axiom sets are in two places inconsistent and in one degenerate;
  the one genuine theorem is BFT quorum intersection.

  ORACLE: packages/DIM/dim_crypto.v, packages/DIM/dim_hash_safety.v,
          packages/DIM/dim_snark_threshold.v, packages/DIM/dim_consensus.v,
          packages/DIM/dim_complexity.v, packages/DIM/dim_theorems.v,
          packages/DIM/dim_cas_compute.v, packages/DIM/dim_anon_counter.v,
          packages/DIM/dim_reproducibility.v, packages/DIM/dim_arith.v,
          packages/DIM/dim_training.v

  WHAT THE ROCQ FILES DO. `Data`, keys, signatures, `Sign`, `Verify`, `H` are `Parameter`s;
  security is `Axiom`s; almost every theorem projects a conjunct or applies an axiom. Here
  the axioms are never asserted: each is a hypothesis of the theorem that uses it.

  FINDINGS.
  * `dim_snark_threshold.v:68 Axiom snark_signer_anonymity` is **inconsistent** on its own:
    at the policy `(0, [])` the function `fun _ => []` meets its body
    (`snark_signer_anonymity_false`). Moreover `snark_soundness` + `snark_completeness`
    imply that no key pair exists (`snark_no_keypair`), making `sign_correct` vacuous.
  * `dim_hash_safety.v:58 Axiom hash_preimage_hard` (and its copy `:98`) contradicts
    `dim_crypto.v:41 collision_resistant` (injectivity) once `Data` is inhabited (it is:
    `Parameter default_data`), since an injection has a left inverse
    (`preimage_hard_inconsistent`). `dim_consensus.v` imports it.
  * `dim_crypto.v`: `sign_unforgeable` reads "a signature fails unless EVERY private key
    matches"; with `sign_correct` and `keypair_unique` this forces at most one private key
    as soon as one key pair exists (`signature_axioms_degenerate`). `sign_deterministic` is
    `x = x`.
  * `dim_consensus.v:168 quorum_overlap` (T15) is confirmed and strengthened: two
    `> 2/3` quorums share more than a third of the validators, hence an honest one whenever
    at most a third are faulty (`quorum_intersection`, `quorum_honest_overlap`).
  * `dim_consensus.v:369 Axiom finite_key_choice` is a theorem (`finite_key_choice`);
    `dim_cas_compute.v:105 Axiom cas_has_preimage` follows from `cas_retrieve_correct`
    (`cas_has_preimage`).
  * Delegation chains (`dim_complexity.v` T8/T9, `dim_theorems.v` T3): stated for
    `List.Chain'` (`caps_never_grow`, `chain_length_bounded`).
  * The seven signature-binding `Admitted` lemmas (`dim_consensus.v:196, :228`,
    `dim_cas_compute.v:150, :302`, `dim_reproducibility.v:152`, `dim_arith.v:168`,
    `dim_training.v:259`) are not provable from the axioms; the counter-model is
    `Verify ≡ true` with a one-point key space (`binding_not_derivable`, for the shape they
    share).
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic

namespace TDLean.Packages.DIM

/-! ## Inconsistent and degenerate axiom sets -/

/-- **`snark_signer_anonymity` refutes itself** at policy `(0, [])`, for any types and any
  verifier.
  ORACLE: packages/DIM/dim_snark_threshold.v : snark_signer_anonymity,
  snark_threshold_anonymous -/
theorem snark_signer_anonymity_false {Key Hash Stmt Proof : Type}
    (stmt : ℕ × List Key → Hash → Stmt) (verify : Stmt → Proof → Bool) (m : Hash) :
    ¬ ∀ policy : ℕ × List Key, ¬ ∃ f : Proof → List Key, ∀ π,
        verify (stmt policy m) π = true →
          (∀ k ∈ f π, k ∈ policy.2) ∧ policy.1 ≤ (f π).length ∧ (f π).Nodup :=
  fun h => h (0, []) ⟨fun _ => [], fun _ _ => ⟨by simp, le_rfl, List.nodup_nil⟩⟩

/-- **`snark_soundness` + `snark_completeness` ⊢ no key pair exists**: with keys `[k, k]`,
  threshold `2` and signers `[(k, sk), (k, sk)]` (not required to be distinct),
  completeness yields a proof, and soundness then demands two distinct keys inside `{k}`.
  ORACLE: packages/DIM/dim_snark_threshold.v : snark_soundness, snark_completeness -/
theorem snark_no_keypair {Key Priv Hash Stmt Proof : Type} (KeyPair : Key → Priv → Prop)
    (stmt : ℕ × List Key → Hash → Stmt) (verify : Stmt → Proof → Bool) (m : Hash)
    (soundness : ∀ policy π, verify (stmt policy m) π = true →
      ∃ vk : List Key, policy.1 ≤ vk.length ∧ vk.Nodup ∧ ∀ k ∈ vk, k ∈ policy.2)
    (completeness : ∀ (t : ℕ) (keys : List Key), t ≤ keys.length →
      (∃ signers : List (Key × Priv), t ≤ signers.length ∧
        ∀ k sk, (k, sk) ∈ signers → k ∈ keys ∧ KeyPair k sk) →
      ∃ π, verify (stmt (t, keys) m) π = true) :
    ¬ ∃ k sk, KeyPair k sk := by
  rintro ⟨k, sk, hk⟩
  obtain ⟨π, hπ⟩ := completeness 2 [k, k] (by simp)
    ⟨[(k, sk), (k, sk)], by simp, fun k' sk' h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [hk]⟩
  obtain ⟨vk, hlen, hnd, hin⟩ := soundness _ π hπ
  match vk, hlen, hnd, hin with
  | a :: b :: _, _, hnd, hin =>
    have ha : a = k := by simpa using hin a (by simp)
    have hb : b = k := by simpa using hin b (by simp)
    subst ha hb
    simp at hnd
  | [], hlen, _, _ => simp at hlen
  | [_], hlen, _, _ => simp at hlen

/-- **`hash_preimage_hard` contradicts injectivity**: an injection from an inhabited type
  has a left inverse.
  ORACLE: packages/DIM/dim_hash_safety.v : hash_preimage_hard, hash_quantum_preimage_hard;
  packages/DIM/dim_crypto.v : collision_resistant -/
theorem preimage_hard_inconsistent {Data Hash : Type} [Nonempty Data] (H : Data → Hash)
    (collision_resistant : ∀ x y, H x = H y → x = y) :
    ¬ ∀ _h : Hash, ¬ ∃ f : Hash → Data, ∀ x, f (H x) = x := by
  intro hard
  obtain ⟨f, hf⟩ := Function.Injective.hasLeftInverse (fun x y => collision_resistant x y)
  have : Nonempty Data := inferInstance
  exact hard (H (Classical.choice this)) ⟨f, hf⟩

/-- **The signature axioms are degenerate**: once one key pair `(pk, sk)` exists, every
  private key equals `sk`.
  ORACLE: packages/DIM/dim_crypto.v : sign_correct, sign_unforgeable, keypair_unique -/
theorem signature_axioms_degenerate {Pub Priv Hash Sig : Type} (KeyPair : Pub → Priv → Prop)
    (sign : Priv → Hash → Sig) (verify : Pub → Hash → Sig → Bool) (m : Hash)
    (sign_correct : ∀ pk sk m, KeyPair pk sk → verify pk m (sign sk m) = true)
    (sign_unforgeable : ∀ pk sk m s, ¬ KeyPair pk sk → verify pk m s = false)
    (keypair_unique : ∀ pk sk₁ sk₂, KeyPair pk sk₁ → KeyPair pk sk₂ → sk₁ = sk₂)
    {pk : Pub} {sk : Priv} (h : KeyPair pk sk) : ∀ sk', sk' = sk := by
  intro sk'
  by_cases h' : KeyPair pk sk'
  · exact keypair_unique _ _ _ h' h
  · have := sign_unforgeable pk sk' m (sign sk m) h'
    rw [sign_correct pk sk m h] at this
    exact absurd this (by decide)

/-- The shape shared by the seven signature-binding `Admitted` lemmas ("the same operator
  and the same signature bind the same message") is not derivable from the crypto axioms:
  in the model with one key, `KeyPair ≡ True`, `Verify ≡ true`, a constant signature, all of
  `sign_correct`, `sign_unforgeable` (vacuously), `keypair_unique` hold while binding fails.
  ORACLE: packages/DIM/dim_consensus.v : receipt_data_binding, equivocation_evidence_sound;
  packages/DIM/dim_cas_compute.v : operation_sign_valid, minimal_binding_sufficiency;
  packages/DIM/dim_reproducibility.v : prob_receipt_binding;
  packages/DIM/dim_arith.v : arith_mode_binding;
  packages/DIM/dim_training.v : training_receipt_binding -/
theorem binding_not_derivable :
    let KeyPair : Unit → Unit → Prop := fun _ _ => True
    let sign : Unit → ℕ → Unit := fun _ _ => ()
    let verify : Unit → ℕ → Unit → Bool := fun _ _ _ => true
    (∀ pk sk m, KeyPair pk sk → verify pk m (sign sk m) = true) ∧
    (∀ pk sk m s, ¬ KeyPair pk sk → verify pk m s = false) ∧
    (∀ pk sk₁ sk₂, KeyPair pk sk₁ → KeyPair pk sk₂ → sk₁ = sk₂) ∧
    ¬ (∀ pk m₁ m₂ s, verify pk m₁ s = true → verify pk m₂ s = true → m₁ = m₂) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ h => absurd trivial h, fun _ _ _ _ _ => rfl, ?_⟩
  intro h; exact absurd (h () 0 1 () rfl rfl) (by decide)

/-! ## BFT quorum intersection -/

/-- `|l| = |l.filter p| + |l.filter ¬p|` (auxiliary; mathlib's `Multiset.filter_add_not` uses
  choice). -/
private theorem length_filter_add_not {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, l.length =
      (l.filter fun x => decide (p x)).length + (l.filter fun x => decide ¬ p x).length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_not p l
    rcases (inferInstance : Decidable (p a)) with h | h
    · rw [List.filter_cons_of_neg (p := fun x => decide (p x))
          (fun e => h (of_decide_eq_true e)),
        List.filter_cons_of_pos (p := fun x => decide ¬ p x) (decide_eq_true h), List.length_cons,
        List.length_cons]
      omega
    · rw [List.filter_cons_of_pos (p := fun x => decide (p x)) (decide_eq_true h),
        List.filter_cons_of_neg (p := fun x => decide ¬ p x) (fun e => (of_decide_eq_true e) h),
        List.length_cons, List.length_cons]
      omega

/-- **Quorum intersection, strengthened**: two quorums of more than two thirds of `V`
  share more than a third of `V` (Rocq's T15 gets only "nonempty").
  ORACLE: packages/DIM/dim_consensus.v : quorum_overlap, quorum_threshold, is_quorum -/
theorem quorum_intersection {K : Type} [DecidableEq K] {V s t : Finset K} (hs : s ⊆ V)
    (ht : t ⊆ V) (hs3 : 2 * V.card < 3 * s.card) (ht3 : 2 * V.card < 3 * t.card) :
    V.card < 3 * (s ∩ t).card := by
  -- by filters (`Finset.card_union_add_card_inter` and `∪` itself use choice):
  -- `|s| = |s ∩ t| + |s ∖ t|`, `|V| = |V ∩ t| + |V ∖ t|`, `t ⊆ V ∩ t`, `s ∖ t ⊆ V ∖ t`
  have split : ∀ u : Finset K,
      u.card = (u.filter (· ∈ t)).card + (u.filter (fun x => ¬ x ∈ t)).card := by
    rintro ⟨⟨l⟩, _⟩
    exact length_filter_add_not (· ∈ t) l
  have hst : s ∩ t = s.filter (· ∈ t) := Finset.ext fun x => by
    rw [Finset.mem_inter, Finset.mem_filter]
  have h1 := split s
  have h2 := split V
  have h3 : t.card ≤ (V.filter (· ∈ t)).card := Finset.card_le_card fun x hx =>
    Finset.mem_filter.2 ⟨ht hx, hx⟩
  have h4 : (s.filter (fun x => ¬ x ∈ t)).card ≤ (V.filter (fun x => ¬ x ∈ t)).card :=
    Finset.card_le_card fun x hx =>
      Finset.mem_filter.2 ⟨hs (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  rw [hst]
  clear split hst
  omega

/-- Hence, if at most a third of `V` is faulty, two quorums share an honest validator.
  This is the content of `bft_safety` without the crypto axioms.
  ORACLE: packages/DIM/dim_consensus.v : bft_safety, bft_safety_honest_majority,
  qc_conflict_implies_equivocation -/
theorem quorum_honest_overlap {K : Type} [DecidableEq K] {V s t F : Finset K} (hs : s ⊆ V)
    (ht : t ⊆ V) (hs3 : 2 * V.card < 3 * s.card) (ht3 : 2 * V.card < 3 * t.card)
    (hF : 3 * F.card ≤ V.card) : ((s ∩ t) \ F).Nonempty := by
  have h := quorum_intersection hs ht hs3 ht3
  have := Finset.le_card_sdiff F (s ∩ t)
  rw [Finset.card_pos.symm]; omega

/-! ## Provable axioms -/

/-- `Axiom finite_key_choice` is a theorem (finite choice, by induction on the list).
  ORACLE: packages/DIM/dim_consensus.v : finite_key_choice -/
theorem finite_key_choice {Pub Priv : Type} (KeyPair : Pub → Priv → Prop) :
    ∀ keys : List Pub, (∀ k ∈ keys, ∃ sk, KeyPair k sk) →
      ∃ pairs : List (Pub × Priv), pairs.map Prod.fst = keys ∧
        ∀ k sk, (k, sk) ∈ pairs → KeyPair k sk
  | [], _ => ⟨[], rfl, by simp⟩
  | k :: ks, h => by
    obtain ⟨sk, hsk⟩ := h k (by simp)
    obtain ⟨ps, hps, hall⟩ := finite_key_choice KeyPair ks (fun k' hk' => h k' (by simp [hk']))
    refine ⟨(k, sk) :: ps, by simp [hps], fun k' sk' hm => ?_⟩
    rcases List.mem_cons.1 hm with h' | h'
    · cases h'; exact hsk
    · exact hall _ _ h'

/-- `Axiom cas_has_preimage` follows from `cas_retrieve_correct`.
  ORACLE: packages/DIM/dim_cas_compute.v : cas_has_preimage, cas_retrieve_correct -/
theorem cas_has_preimage {Data Hash : Type} (H : Data → Hash) (InCAS : Hash → Prop)
    (retrieve : ∀ h, InCAS h → Data) (correct : ∀ h pf, H (retrieve h pf) = h) :
    ∀ h, InCAS h → ∃ d, H d = h :=
  fun h pf => ⟨retrieve h pf, correct h pf⟩

/-! ## Delegation chains -/

/-- Capabilities never grow along a chain whose consecutive capability sets shrink.
  ORACLE: packages/DIM/dim_complexity.v : caps_never_grow;
  packages/DIM/dim_theorems.v : delegation_safety, no_privilege_escalation -/
theorem caps_never_grow {α : Type} (caps : List (Set α)) (h : caps.IsChain (fun a b => b ⊆ a)) :
    ∀ x ∈ caps, x ⊆ caps.headD ∅ := by
  induction caps with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact fun _ hy => hy
    · cases l with
      | nil => cases hx
      | cons b l =>
        rw [List.isChain_cons_cons] at h
        exact fun _ hy => h.1 (ih h.2 x hx hy)

/-- A chain of strictly decreasing depths has length at most `head + 1`.
  ORACLE: packages/DIM/dim_complexity.v : chain_length_bounded;
  packages/DIM/dim_snark_threshold.v : snark_tchain_depth_monotone -/
theorem chain_length_bounded : ∀ (d : ℕ) (ds : List ℕ), (d :: ds).IsChain (· > ·) →
    (d :: ds).length ≤ d + 1
  | _, [], _ => by simp
  | d, e :: ds, h => by
    rw [List.isChain_cons_cons] at h
    have := chain_length_bounded e ds h.2
    simp only [List.length_cons] at this ⊢
    omega

end TDLean.Packages.DIM

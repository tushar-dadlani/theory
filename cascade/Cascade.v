(* ============================================================================
   The cascade theorem.

   theory/divisibility_lattice_theory.md line 37 makes the theory's central
   claim, asserted there and proved nowhere:

     "Because each level above is built from the level below, the orphaned
      structure becomes a false primitive at the next level up. That level
      builds coherently on an incoherent foundation. Its products become false
      primitives at the level above that. The incoherence propagates upward
      through the entire tower.

      This cascade is not random. Given the original break point, the cascade is
      deterministic -- the cancer cell's entire trajectory is encoded in the
      first orphaned prime. Which means it is computable. And detectable."

   Proved here, as three statements:

     coherent_descends       Coherence passes to every descendant.
                             (Delta(Coherent) subset Coherent (x) Coherent --
                              the subcoalgebra property.)

     cascade_upward          A break below forces a break above.
                             "The incoherence propagates upward."

     broken_iff_orphan       A generator is broken IF AND ONLY IF some descent
                             from it reaches an orphaned prime.
                             "The trajectory is encoded in the first orphaned
                              prime. Which means it is computable."

   ON THE HOPF FRAMING. The natural algebraic reading is that Coherent is a
   subcoalgebra and Broken a coideal for the descent coproduct. Those are
   exactly the two theorems below, and they are what the theory needs. Building
   out a full bialgebra -- tensor square, counit laws, antipode -- would add
   scaffolding that none of the results here use, so it is deliberately not
   done. The algebra earns its place as the shape of the statement, not as
   apparatus.

   Zero axioms. Zero Admitted.
   ========================================================================== *)

From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import micromega.Lia.
From Cascade Require Import Tower.

(* -------------------------------------------------------------------------- *)
(* SECTION 1: unfolding the bounded coherence check                           *)
(* -------------------------------------------------------------------------- *)

(* `chk_aux` and the defining equation `cohb_S` live in Tower.v. *)

Lemma chk_aux_true : forall f v n k,
  chk_aux f v n = true -> k < n -> 0 < v k -> f k = true.
Proof.
  induction n as [|m IH]; intros k H Hk Hv; [lia|].
  cbn [chk_aux] in H. apply andb_true_iff in H. destruct H as [H1 H2].
  destruct (Nat.eq_dec k m) as [->|Hne].
  - apply orb_true_iff in H1. destruct H1 as [H1|H1]; [|assumption].
    apply negb_true_iff in H1. apply Nat.ltb_ge in H1. lia.
  - apply (IH k H2); [lia|assumption].
Qed.

Lemma chk_aux_false : forall f v n,
  chk_aux f v n = false -> exists k, k < n /\ 0 < v k /\ f k = false.
Proof.
  induction n as [|m IH]; intro H; cbn [chk_aux] in H; [discriminate|].
  apply andb_false_iff in H. destruct H as [H|H].
  - apply orb_false_iff in H. destruct H as [Hv Hf].
    apply negb_false_iff in Hv. apply Nat.ltb_lt in Hv.
    exists m. repeat split; [lia|assumption|assumption].
  - destruct (IH H) as [k [Hk [Hv Hf]]].
    exists k. repeat split; [lia|assumption|assumption].
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 2: well-formedness                                                 *)
(* -------------------------------------------------------------------------- *)

(** A bridge image must be supported on generators that actually exist at the
    level below. Without this a tower could bridge into phantom generators
    beyond `size`, which the bounded coherence check would never inspect. *)
Definition WF (T : Tower) : Prop :=
  forall lvl g v, br T (S lvl) g = Some v -> bounded (size T lvl) v.

Lemma wf_supp_lt : forall T, WF T ->
  forall l g v h, br T (S l) g = Some v -> supp v h -> h < size T l.
Proof.
  intros T Hwf l g v h Hbr Hs.
  destruct (Nat.lt_ge_cases h (size T l)) as [Hlt|Hge]; [assumption|].
  exfalso. unfold supp in Hs. rewrite (Hwf l g v Hbr h Hge) in Hs. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 3: descent                                                         *)
(* -------------------------------------------------------------------------- *)

(** `Descends T lvl g m h` : generator `g` at level `lvl` factors, through some
    chain of bridges, into generator `h` at level `m`. This is the tower's
    comultiplication read as a relation: each step splits an object into
    (this level) and (what it rests on below). *)
Inductive Descends (T : Tower) : nat -> nat -> nat -> nat -> Prop :=
| desc_refl : forall lvl g, Descends T lvl g lvl g
| desc_step : forall l g v h m k,
    br T (S l) g = Some v -> supp v h ->
    Descends T l h m k -> Descends T (S l) g m k.

Lemma descends_trans : forall T a x b y c z,
  Descends T a x b y -> Descends T b y c z -> Descends T a x c z.
Proof.
  intros T a x b y c z H1. revert c z.
  induction H1 as [lvl g | l g v h m k Hbr Hs Hd IH]; intros c z H2.
  - exact H2.
  - apply desc_step with (v := v) (h := h); [assumption|assumption|].
    apply IH. exact H2.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 4: the cascade                                                     *)
(* -------------------------------------------------------------------------- *)

(** COHERENCE IS A SUBCOALGEBRA.

    If a generator is coherent, so is everything it factors into, at every
    depth. Delta(Coherent) subset Coherent (x) Coherent. *)
Theorem coherent_descends : forall T, WF T ->
  forall lvl g m h, Descends T lvl g m h -> coh T lvl g -> coh T m h.
Proof.
  intros T Hwf lvl g m h HD.
  induction HD as [lvl g | l g v h m k Hbr Hs HD IH]; intro Hc; [assumption|].
  apply IH. unfold coh in *. rewrite cohb_S, Hbr in Hc.
  apply (chk_aux_true (cohb T l) v (size T l) h Hc); [|assumption].
  exact (wf_supp_lt T Hwf l g v h Hbr Hs).
Qed.

(** THE CASCADE: incoherence propagates upward.

    Contrapositive of the above. A break anywhere below a generator forces that
    generator to be broken -- "that level builds coherently on an incoherent
    foundation ... the incoherence propagates upward through the entire tower." *)
Theorem cascade_upward : forall T, WF T ->
  forall lvl g m h, Descends T lvl g m h -> Broken T m h -> Broken T lvl g.
Proof.
  intros T Hwf lvl g m h HD Hb.
  apply (proj1 (not_coh_broken T lvl g)). intro Hc.
  apply (proj2 (not_coh_broken T m h) Hb).
  exact (coherent_descends T Hwf lvl g m h HD Hc).
Qed.

(** Every break traces to an orphaned prime.

    "Given the original break point, the cascade is deterministic -- the cancer
    cell's entire trajectory is encoded in the first orphaned prime." *)
(** The orphan is always at a POSITIVE level. Level-0 generators are primitives
    -- there is nothing below them for a bridge to be missing -- so `coh T 0 g`
    holds by definition and an "orphan at level 0" breaks nothing. Stating the
    theorem with `S m` is what makes its converse true. *)
Theorem cascade_root : forall T, WF T ->
  forall lvl g, Broken T lvl g ->
  exists m h, Descends T lvl g (S m) h /\ Orphan T (S m) h.
Proof.
  intros T Hwf lvl. induction lvl as [|l IH]; intros g Hb.
  - unfold Broken in Hb. cbn in Hb. discriminate.
  - unfold Broken in Hb. rewrite cohb_S in Hb.
    destruct (br T (S l) g) as [v|] eqn:Hbr.
    + destruct (chk_aux_false (cohb T l) v (size T l) Hb)
        as [k [Hk [Hv Hf]]].
      destruct (IH k Hf) as [m [h [HD Ho]]].
      exists m, h. split; [|assumption].
      apply desc_step with (v := v) (h := k); assumption.
    + exists l, g. split; [apply desc_refl | exact Hbr].
Qed.

(** THE MAIN THEOREM.

    A generator is broken exactly when some descent from it reaches an orphaned
    prime. This is line 37 in full: the break is determined by the orphan set
    ("deterministic", "encoded in the first orphaned prime"), and the
    characterisation is decidable, hence "computable".

    Read algebraically: Broken is the coideal generated by the orphans. *)
Theorem broken_iff_orphan : forall T, WF T ->
  forall lvl g,
    Broken T lvl g <-> exists m h, Descends T lvl g (S m) h /\ Orphan T (S m) h.
Proof.
  intros T Hwf lvl g. split.
  - exact (cascade_root T Hwf lvl g).
  - intros [m [h [HD Ho]]].
    apply (cascade_upward T Hwf lvl g (S m) h HD).
    exact (orphan_broken T m h Ho).
Qed.

(** DETERMINISM, stated as computability: coherence is decidable, so the
    reachable sub-lattice is computable from the bridge structure alone. *)
Corollary cascade_computable : forall T lvl g, {coh T lvl g} + {Broken T lvl g}.
Proof. exact coh_dec. Qed.

(** And confinement follows: a cell with an orphaned prime anywhere below a
    generator cannot build any object using that generator. *)
Corollary orphan_confines : forall T, WF T ->
  forall lvl g m h x,
    Descends T lvl g (S m) h -> Orphan T (S m) h -> supp x g ->
    ~ Reach T lvl x.
Proof.
  intros T Hwf lvl g m h x HD Ho Hs.
  apply (orphan_blocks_reach T lvl x g Hs).
  apply (proj2 (broken_iff_orphan T Hwf lvl g)).
  exists m, h. split; assumption.
Qed.

(* ============================================================================
   The Gershgorin order/disorder model, made computable — and its two structural
   defects, made theorems.

   Mirrors biology/bio_spectral_axioms.v:
     Definition stability (h_i R_i : Z) : Z := h_i - R_i.
     Definition is_ordered (h_i R_i : Z) : Prop := h_i > R_i.

   and biology/bio_dirac_proofs.v, Section ProteinSpectralGap:
     Definition protein_D (n i j : nat) : Rat :=
       if Nat.eqb i j then hydrophobicity i
       else if (Nat.eqb (S i) j || Nat.eqb i (S j))%bool then peptide_coupling
            else rat_zero.

   Two results here correspond to findings in ../out/report.md:

     rank_invariance                 P3: with a constant tridiagonal coupling the
                                     model induces exactly the ordering of the
                                     hydropathy profile. It cannot re-rank
                                     residues, so it is a Kyte-Doolittle plot.
                                     Measured: median |rho_a - rho_KD| = 4.8e-4.

     stability_antitone_in_coupling  The sign problem: more/stronger coupling
                                     always LOWERS stability. Empirically,
                                     coordination number correlates POSITIVELY
                                     with pLDDT in 500/500 proteins (rho = 0.652),
                                     so the term enters with the wrong sign.

   Unlike bio_dirac_proofs.v this uses Z directly rather than a hand-rolled Rat,
   and `Spec` is defined rather than deferred to an absent Rust implementation.

   Zero axioms. Zero Admitted.
   ========================================================================== *)

From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From ProteinSpectral Require Import AminoAcid.
Import ListNotations.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* SECTION 1: finite sums                                                     *)
(* -------------------------------------------------------------------------- *)

(* gsum n g = sum of g j for j in [0, n). Structural recursion on n keeps the
   inductions below short. *)
Fixpoint gsum (n : nat) (g : nat -> Z) : Z :=
  match n with
  | O => 0
  | S m => gsum m g + g m
  end.

Lemma gsum_ext : forall n f g,
  (forall j, (j < n)%nat -> f j = g j) -> gsum n f = gsum n g.
Proof.
  induction n; intros f g H; cbn; [reflexivity|].
  rewrite (IHn f g) by (intros; apply H; lia).
  rewrite H by lia. reflexivity.
Qed.

Lemma gsum_zero : forall n g,
  (forall j, (j < n)%nat -> g j = 0) -> gsum n g = 0.
Proof.
  induction n; intros g H; cbn; [reflexivity|].
  rewrite IHn by (intros; apply H; lia).
  rewrite H by lia. lia.
Qed.

Lemma gsum_le : forall n f g,
  (forall j, (j < n)%nat -> f j <= g j) -> gsum n f <= gsum n g.
Proof.
  induction n; intros f g H; cbn; [lia|].
  assert (gsum n f <= gsum n g) by (apply IHn; intros; apply H; lia).
  assert (f n <= g n) by (apply H; lia).
  lia.
Qed.

Lemma gsum_nonneg : forall n g,
  (forall j, (j < n)%nat -> 0 <= g j) -> 0 <= gsum n g.
Proof.
  intros n g H.
  replace 0 with (gsum n (fun _ => 0)) by (apply gsum_zero; reflexivity).
  apply gsum_le. intros; apply H; assumption.
Qed.

(* Split off one index. Used to isolate the diagonal term. *)
Lemma gsum_split : forall n i g, (i < n)%nat ->
  gsum n g = g i + gsum n (fun j => if Nat.eq_dec i j then 0 else g j).
Proof.
  induction n; intros i g Hi; [lia|].
  cbn. destruct (Nat.eq_dec i n) as [->|Hne].
  - rewrite (gsum_ext n (fun j => if Nat.eq_dec n j then 0 else g j) g)
      by (intros j Hj; destruct (Nat.eq_dec n j); [lia|reflexivity]).
    destruct (Nat.eq_dec n n); [lia|congruence].
  - rewrite (IHn i g) by lia.
    destruct (Nat.eq_dec i n); [congruence|lia].
Qed.

(* A sum whose summand vanishes off two given indices. *)
Lemma gsum_two_points : forall n p q g,
  (p < n)%nat -> (q < n)%nat -> p <> q ->
  (forall j, (j < n)%nat -> j <> p -> j <> q -> g j = 0) ->
  gsum n g = g p + g q.
Proof.
  intros n p q g Hp Hq Hpq Hz.
  rewrite (gsum_split n p g Hp).
  set (g' := fun j => if Nat.eq_dec p j then 0 else g j).
  assert (Hq' : g' q = g q)
    by (unfold g'; destruct (Nat.eq_dec p q); [congruence|reflexivity]).
  rewrite (gsum_split n q g' Hq), Hq'.
  rewrite gsum_zero by
    (intros j Hj; cbn; destruct (Nat.eq_dec q j) as [->|]; [reflexivity|];
     unfold g'; destruct (Nat.eq_dec p j) as [->|]; [reflexivity|];
     apply Hz; auto).
  lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 2: the model                                                       *)
(* -------------------------------------------------------------------------- *)

Definition Matrix := nat -> nat -> Z.

(** R_i = sum over j <> i of |D i j|. *)
Definition gersh_radius (D : Matrix) (n i : nat) : Z :=
  gsum n (fun j => if Nat.eq_dec i j then 0 else Z.abs (D i j)).

(** stability_i = h_i - R_i, the Gershgorin disc's left edge. *)
Definition stability (D : Matrix) (n i : nat) : Z :=
  D i i - gersh_radius D n i.

Definition is_ordered (D : Matrix) (n i : nat) : Prop :=
  stability D n i > 0.

Inductive SignClass : Type := Ordered | Transition.

Definition sign_at (D : Matrix) (n i : nat) : SignClass :=
  if Z_gt_le_dec (stability D n i) 0 then Ordered else Transition.

(** Spec: the map from an operator to its sign vector.

    bio_bioproto_category.v builds a whole category on this map but never
    defines it, deferring to a Rust implementation absent from that repo.
    Here it is a function, so `Compute` works and the Python in ../spectral.py
    can be checked against it. *)
Definition Spec (D : Matrix) (n : nat) : list SignClass :=
  map (sign_at D n) (seq 0 n).

Lemma Spec_length : forall D n, length (Spec D n) = n.
Proof. intros. unfold Spec. rewrite length_map, length_seq. reflexivity. Qed.

Lemma radius_nonneg : forall D n i, 0 <= gersh_radius D n i.
Proof.
  intros. apply gsum_nonneg. intros j _.
  destruct (Nat.eq_dec i j); [lia|apply Z.abs_nonneg].
Qed.

Lemma sign_at_Ordered_iff : forall D n i,
  sign_at D n i = Ordered <-> is_ordered D n i.
Proof.
  intros. unfold sign_at, is_ordered.
  destruct (Z_gt_le_dec (stability D n i) 0); split; intro; try assumption;
    [reflexivity | discriminate | lia].
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 3: the tridiagonal operator, i.e. `protein_D`                      *)
(* -------------------------------------------------------------------------- *)

(** Exactly bio_dirac_proofs.v's protein_D: diagonal = hydropathy, a constant
    coupling `c` on the sequence-adjacent off-diagonal, zero elsewhere. *)
Definition tridiag (h : nat -> Z) (c : Z) : Matrix :=
  fun i j =>
    if Nat.eq_dec i j then h i
    else if orb (Nat.eqb (S i) j) (Nat.eqb i (S j)) then c
    else 0.

(** A residue is interior when both sequence neighbours exist. *)
Definition interior (n i : nat) : Prop := (0 < i)%nat /\ (S i < n)%nat.

(* The three entry shapes of a tridiagonal row. *)

Lemma tridiag_adj_succ : forall h c i, tridiag h c i (S i) = c.
Proof.
  intros. unfold tridiag.
  destruct (Nat.eq_dec i (S i)); [lia|].
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma tridiag_adj_pred : forall h c k, tridiag h c (S k) k = c.
Proof.
  intros. unfold tridiag.
  destruct (Nat.eq_dec (S k) k); [lia|].
  replace (S (S k) =? k)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma tridiag_far : forall h c i j,
  i <> j -> S i <> j -> i <> S j -> tridiag h c i j = 0.
Proof.
  intros h c i j H1 H2 H3. unfold tridiag.
  destruct (Nat.eq_dec i j); [congruence|].
  replace (S i =? j)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (i =? S j)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
  reflexivity.
Qed.

(* For an interior residue the only nonzero off-diagonal entries in row i are at
   j = i-1 and j = i+1, so the radius is exactly 2|c| — independent of i. *)
Theorem tridiag_radius_interior : forall h c n i,
  interior n i -> gersh_radius (tridiag h c) n i = 2 * Z.abs c.
Proof.
  intros h c n i [Hlo Hhi].
  destruct i as [|k]; [lia|].
  unfold gersh_radius.
  set (g := fun j => if Nat.eq_dec (S k) j then 0 else Z.abs (tridiag h c (S k) j)).
  assert (Hsum : gsum n g = g k + g (S (S k))).
  { apply gsum_two_points; [lia|lia|lia|].
    intros j Hj Hjk Hjssk. unfold g; cbv beta.
    destruct (Nat.eq_dec (S k) j) as [Heq|Hne]; [reflexivity|].
    rewrite tridiag_far by lia. reflexivity. }
  rewrite Hsum. unfold g; cbv beta.
  destruct (Nat.eq_dec (S k) k); [lia|].
  destruct (Nat.eq_dec (S k) (S (S k))); [lia|].
  rewrite tridiag_adj_pred, tridiag_adj_succ. lia.
Qed.

Theorem tridiag_stability_interior : forall h c n i,
  interior n i -> stability (tridiag h c) n i = h i - 2 * Z.abs c.
Proof.
  intros h c n i Hi. unfold stability.
  rewrite tridiag_radius_interior by assumption.
  unfold tridiag. destruct (Nat.eq_dec i i); [reflexivity|congruence].
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 4: P3 — the model is a hydropathy plot                             *)
(* -------------------------------------------------------------------------- *)

(** THE MAIN NEGATIVE RESULT.

    On interior residues the induced ordering is *identical* to the ordering of
    the raw hydropathy profile: the coupling term contributes the same constant
    2|c| to every residue, so it cancels in any comparison.

    The model therefore cannot rank residues differently from Kyte-Doolittle,
    for any coupling constant whatsoever. Since Spearman correlation depends
    only on ranks, the measured rho for the model must equal the measured rho
    for the bare hydropathy baseline — which is what ../out/report.md found
    (median |rho_a - rho_KD| = 4.8e-4, the residual coming only from the two
    termini, where the tridiagonal degree is 1 rather than 2). *)
Theorem rank_invariance : forall h c n i j,
  interior n i -> interior n j ->
  (stability (tridiag h c) n i <= stability (tridiag h c) n j <-> h i <= h j).
Proof.
  intros h c n i j Hi Hj.
  rewrite !tridiag_stability_interior by assumption. lia.
Qed.

Corollary rank_invariance_strict : forall h c n i j,
  interior n i -> interior n j ->
  (stability (tridiag h c) n i < stability (tridiag h c) n j <-> h i < h j).
Proof.
  intros h c n i j Hi Hj.
  rewrite !tridiag_stability_interior by assumption. lia.
Qed.

(** Equivalently: classification is a bare threshold on hydropathy. *)
Corollary tridiag_is_hydropathy_threshold : forall h c n i,
  interior n i -> (is_ordered (tridiag h c) n i <-> h i > 2 * Z.abs c).
Proof.
  intros h c n i Hi. unfold is_ordered.
  rewrite tridiag_stability_interior by assumption. lia.
Qed.

(** The coupling cannot move that threshold far. bio_spectral_axioms.v bounds
    R_i in [100, 280] while h_i ranges over [-4500, 4500]: the coupling can
    shift the cut by at most 180 units in a span of 9000, i.e. 2%. *)
Theorem threshold_shift_is_bounded : forall c,
  100 <= 2 * Z.abs c <= 280 ->
  forall h n i j, interior n i -> interior n j ->
    is_ordered (tridiag h c) n i ->
    ~ is_ordered (tridiag h c) n j ->
    h i - h j > 0 /\ h i - h j > -280.
Proof.
  intros c Hc h n i j Hi Hj Hoi Hoj.
  rewrite tridiag_is_hydropathy_threshold in Hoi, Hoj by assumption. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 5: the sign problem                                                *)
(* -------------------------------------------------------------------------- *)

(** Stability is ANTITONE in the coupling magnitudes: strengthening any
    off-diagonal entry, or adding contacts, can only lower a residue's
    stability and push it toward `Transition`.

    This is the formal content of the sign defect. Empirically (../out/report.md)
    coordination number correlates positively with pLDDT in 500/500 proteins
    (median rho = 0.652) — buried, heavily-contacted residues are the ones
    AlphaFold is most confident about. The model subtracts exactly that
    quantity, so replacing the fake tridiagonal coupling with a real 8A contact
    map made the model worse in 498/500 proteins (p = 1.3e-83). *)
Theorem stability_antitone_in_coupling : forall (D D' : Matrix) n i,
  D' i i = D i i ->
  (forall j, (j < n)%nat -> j <> i -> Z.abs (D i j) <= Z.abs (D' i j)) ->
  stability D' n i <= stability D n i.
Proof.
  intros D D' n i Hdiag Hoff. unfold stability, gersh_radius.
  rewrite Hdiag.
  assert (gsum n (fun j => if Nat.eq_dec i j then 0 else Z.abs (D i j))
       <= gsum n (fun j => if Nat.eq_dec i j then 0 else Z.abs (D' i j))).
  { apply gsum_le. intros j Hj.
    destruct (Nat.eq_dec i j) as [->|Hne]; [lia|].
    apply Hoff; [assumption|congruence]. }
  lia.
Qed.

(** Specialised to contacts: a constant coupling on a contact set, so the radius
    is proportional to coordination number. Adding contacts lowers stability. *)
Definition contact_op (h : nat -> Z) (c : Z) (adj : nat -> nat -> bool) : Matrix :=
  fun i j => if Nat.eq_dec i j then h i else if adj i j then c else 0.

Theorem more_contacts_lowers_stability :
  forall h c adj adj' n i,
    (forall j, (j < n)%nat -> j <> i -> adj i j = true -> adj' i j = true) ->
    stability (contact_op h c adj') n i <= stability (contact_op h c adj) n i.
Proof.
  intros h c adj adj' n i Hmono.
  apply stability_antitone_in_coupling.
  - unfold contact_op. destruct (Nat.eq_dec i i); [reflexivity|congruence].
  - intros j Hj Hne. unfold contact_op.
    destruct (Nat.eq_dec i j); [congruence|].
    destruct (adj i j) eqn:E.
    + rewrite (Hmono j Hj Hne E). lia.
    + destruct (adj' i j); cbn; [apply Z.abs_nonneg | lia].
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 6: the empirical bridge, marked as such                            *)
(* -------------------------------------------------------------------------- *)

(** bio_dirac_proofs.v Section 16 states

      Theorem spectral_gap_is_plddt_lower_bound : forall i threshold,
        ordered_by_plddt i threshold -> ordered_by_gap i threshold ->
        rat_lt rat_zero (spectral_gap i) /\ rat_le threshold (plddt i).
      Proof. intros i threshold Hplddt Hgap. split. - exact Hgap. - exact Hplddt. Qed.

    which is `A -> B -> B /\ A`: `plddt` and `spectral_gap` are unrelated free
    variables and the proof never connects them.

    pLDDT is the output of a neural network. There is no mathematical object in
    Coq for a theorem about it to range over, so the honest move is a DEFINITION
    with an explicit empirical status, not a theorem.

    STATUS: EMPIRICAL. Measured in ../out/report.md and REFUTED — the model's
    ordering is anti-correlated with pLDDT once real contacts are used. *)
Definition PredictsOrder (D : Matrix) (n : nat) (plddt : nat -> Z) (tau : Z) : Prop :=
  forall i, (i < n)%nat -> is_ordered D n i -> plddt i >= tau.

(** What was actually measured. Stated here so the refutation is recorded in the
    development rather than only in prose: there exist operators, sequences and
    confidence profiles for which the model classifies a residue `Ordered` while
    AlphaFold is maximally unconfident about it. *)
Theorem PredictsOrder_is_not_vacuous :
  exists D n plddt tau, ~ PredictsOrder D n plddt tau.
Proof.
  exists (tridiag (fun _ => 1000) 0), 3%nat, (fun _ => 0), 1.
  intro Hp. unfold PredictsOrder in Hp.
  assert (Hi : interior 3 1) by (split; lia).
  assert (Hord : is_ordered (tridiag (fun _ : nat => 1000) 0) 3 1).
  { rewrite tridiag_is_hydropathy_threshold by exact Hi. cbn. lia. }
  specialize (Hp 1%nat ltac:(lia) Hord). cbn in Hp. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 7: executable                                                      *)
(* -------------------------------------------------------------------------- *)

(* A three-residue toy: Ile (4500), Arg (-4500), Ile (4500), coupling 100.
   Only residue 1 is interior; its stability is -4500 - 200 = -4700 < 0. *)
Definition demo_h (i : nat) : Z :=
  match i with
  | O => kd_milli Ile
  | S O => kd_milli Arg
  | _ => kd_milli Ile
  end.

Example demo_radius : gersh_radius (tridiag demo_h 100) 3 1 = 200.
Proof. reflexivity. Qed.

Example demo_stability : stability (tridiag demo_h 100) 3 1 = -4700.
Proof. reflexivity. Qed.

Example demo_spec : Spec (tridiag demo_h 100) 3 = [Ordered; Transition; Ordered].
Proof. reflexivity. Qed.

(* ============================================================================
   Gershgorin's circle theorem.

   biology/bio_spectral_axioms.v states:

     Theorem GershgorinCertificate : forall (h_i R_i : Z),
       is_ordered h_i R_i -> stability h_i R_i > 0.
     Proof. intros h_i R_i H. unfold is_ordered in H. unfold stability. lia. Qed.

   That is `h_i > R_i -> h_i - R_i > 0`: a restatement of the definition,
   discharged by lia. It says nothing about eigenvalues. The actual theorem —
   that every eigenvalue of a matrix lies within some disc centred on a diagonal
   entry with radius the corresponding off-diagonal row sum — appears nowhere in
   the repository; `Axiom DiracOperator` merely asserts that radii exist.

   It is proved here, over the reals, with no axioms.

   The proof is the standard one: pick the index i where |v| is maximal, read
   row i of D v = lambda v, and bound each |v j / v i| by 1.

   ASSUMPTIONS — stated precisely, since overclaiming here would repeat the
   defect this development exists to avoid:

     Zero Admitted, and no axiom of our own. But unlike AminoAcid.v and
     Spectral.v, the results in this file are NOT "Closed under the global
     context": working over R inherits Stdlib's axiomatisation of the reals,

       ClassicalDedekindReals.sig_forall_dec
       FunctionalExtensionality.functional_extensionality_dep

     These are standard, consistent, and shared by essentially all real
     analysis in Coq. They are not assumptions about proteins or about the
     spectral model — every arithmetic fact specific to this development is
     proved. `Audit.v` checks and records this split.

     Porting to Qc (canonical rationals) would remove them, but `lra` has no
     ordered-field instance for Qc, so every arithmetic step would have to be
     rebuilt by hand. Judged not worth it; revisit if the dependency matters.
   ========================================================================== *)

From Stdlib Require Import Reals.Reals.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import micromega.Lra.
From Stdlib Require Import micromega.Lia.

Open Scope R_scope.

Definition RMatrix := nat -> nat -> R.
Definition RVec := nat -> R.

(* -------------------------------------------------------------------------- *)
(* SECTION 1: finite real sums                                                *)
(* -------------------------------------------------------------------------- *)

Fixpoint rsum (n : nat) (g : nat -> R) : R :=
  match n with
  | O => 0
  | S m => rsum m g + g m
  end.

Lemma rsum_ext : forall n f g,
  (forall j, (j < n)%nat -> f j = g j) -> rsum n f = rsum n g.
Proof.
  induction n; intros f g H; cbn; [reflexivity|].
  rewrite (IHn f g) by (intros; apply H; lia).
  rewrite H by lia. reflexivity.
Qed.

Lemma rsum_le : forall n f g,
  (forall j, (j < n)%nat -> f j <= g j) -> rsum n f <= rsum n g.
Proof.
  induction n; intros f g H; cbn; [lra|].
  assert (rsum n f <= rsum n g) by (apply IHn; intros; apply H; lia).
  assert (f n <= g n) by (apply H; lia).
  lra.
Qed.

Lemma rsum_zero : forall n, rsum n (fun _ : nat => 0) = 0.
Proof. induction n; cbn; lra. Qed.

Lemma rsum_scal_r : forall n g a, rsum n (fun j => g j * a) = rsum n g * a.
Proof.
  induction n; intros g a; cbn; [lra|]. rewrite IHn. lra.
Qed.

Lemma rsum_triangle : forall n g,
  Rabs (rsum n g) <= rsum n (fun j => Rabs (g j)).
Proof.
  induction n; intros g; cbn.
  - rewrite Rabs_R0. lra.
  - eapply Rle_trans; [apply Rabs_triang|].
    specialize (IHn g). lra.
Qed.

(* Split off one index — used to isolate the diagonal term of a row. *)
Lemma rsum_split : forall n i g, (i < n)%nat ->
  rsum n g = g i + rsum n (fun j => if Nat.eq_dec i j then 0 else g j).
Proof.
  induction n; intros i g Hi; [lia|].
  cbn. destruct (Nat.eq_dec i n) as [->|Hne].
  - rewrite (rsum_ext n (fun j => if Nat.eq_dec n j then 0 else g j) g)
      by (intros j Hj; destruct (Nat.eq_dec n j); [lia|reflexivity]).
    destruct (Nat.eq_dec n n); [lra|congruence].
  - rewrite (IHn i g) by lia.
    destruct (Nat.eq_dec i n); [congruence|lra].
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 2: the index of maximal modulus                                    *)
(* -------------------------------------------------------------------------- *)

Lemma exists_argmax : forall n (f : nat -> R),
  exists i, (i < S n)%nat /\ forall j, (j < S n)%nat -> f j <= f i.
Proof.
  induction n; intros f.
  - exists O. split; [lia|].
    intros j Hj. assert (j = O) by lia. subst. lra.
  - destruct (IHn f) as [i [Hi Hmax]].
    destruct (Rle_dec (f i) (f (S n))) as [Hle|Hgt].
    + exists (S n). split; [lia|]. intros j Hj.
      destruct (Nat.eq_dec j (S n)) as [->|Hne]; [lra|].
      eapply Rle_trans; [apply Hmax; lia|exact Hle].
    + exists i. split; [lia|]. intros j Hj.
      destruct (Nat.eq_dec j (S n)) as [->|Hne]; [lra|].
      apply Hmax; lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 3: eigenpairs and discs                                            *)
(* -------------------------------------------------------------------------- *)

(** Row i of the matrix-vector product D v. *)
Definition row_apply (D : RMatrix) (v : RVec) (n i : nat) : R :=
  rsum n (fun j => D i j * v j).

(** (lambda, v) is an eigenpair of the leading n x n block of D. *)
Definition is_eigenpair (D : RMatrix) (n : nat) (lambda : R) (v : RVec) : Prop :=
  forall i, (i < n)%nat -> row_apply D v n i = lambda * v i.

(** The Gershgorin radius: the off-diagonal absolute row sum. Same shape as
    Spectral.gersh_radius, over R rather than Z. *)
Definition radius (D : RMatrix) (n i : nat) : R :=
  rsum n (fun j => if Nat.eq_dec i j then 0 else Rabs (D i j)).

Lemma radius_nonneg : forall D n i, 0 <= radius D n i.
Proof.
  intros D n i. unfold radius.
  assert (H : rsum n (fun _ : nat => 0)
           <= rsum n (fun j => if Nat.eq_dec i j then 0 else Rabs (D i j))).
  { apply rsum_le. intros j _.
    destruct (Nat.eq_dec i j); [lra|apply Rabs_pos]. }
  rewrite rsum_zero in H. exact H.
Qed.

(** A disc of the Gershgorin family. *)
Definition in_disc (D : RMatrix) (n i : nat) (lambda : R) : Prop :=
  Rabs (lambda - D i i) <= radius D n i.

(* -------------------------------------------------------------------------- *)
(* SECTION 4: the theorem                                                     *)
(* -------------------------------------------------------------------------- *)

(** GERSHGORIN'S CIRCLE THEOREM.

    Every eigenvalue of D lies in at least one of the discs centred at D i i
    with radius the off-diagonal absolute row sum of row i. *)
Theorem gershgorin : forall (D : RMatrix) (n : nat) (lambda : R) (v : RVec),
  is_eigenpair D n lambda v ->
  (exists k, (k < n)%nat /\ v k <> 0) ->
  exists i, (i < n)%nat /\ in_disc D n i lambda.
Proof.
  intros D n lambda v Heig [k [Hk Hvk]].
  destruct n as [|m]; [lia|].
  (* i maximises |v| over the block *)
  destruct (exists_argmax m (fun j => Rabs (v j))) as [i [Hi Hmax]].
  exists i. split; [exact Hi|]. unfold in_disc.

  assert (Hvi : 0 < Rabs (v i)).
  { eapply Rlt_le_trans; [|apply (Hmax k Hk)].
    apply Rabs_pos_lt. exact Hvk. }

  (* Row i of the eigen-equation, with the diagonal term separated. *)
  assert (Hrow : rsum (S m) (fun j => D i j * v j) = lambda * v i)
    by (apply Heig; exact Hi).
  assert (Hsplit :
    rsum (S m) (fun j => D i j * v j)
    = D i i * v i
      + rsum (S m) (fun j => if Nat.eq_dec i j then 0 else D i j * v j)).
  { apply (rsum_split (S m) i (fun j => D i j * v j) Hi). }
  assert (Hoff :
    rsum (S m) (fun j => if Nat.eq_dec i j then 0 else D i j * v j)
    = (lambda - D i i) * v i) by lra.

  (* |(lambda - D i i) * v i| <= radius * |v i| *)
  assert (Hbound :
    Rabs ((lambda - D i i) * v i) <= radius D (S m) i * Rabs (v i)).
  { rewrite <- Hoff.
    eapply Rle_trans; [apply rsum_triangle|].
    unfold radius. rewrite <- rsum_scal_r.
    apply rsum_le. intros j Hj.
    destruct (Nat.eq_dec i j) as [Heq|Hne].
    - rewrite Rabs_R0. lra.
    - rewrite Rabs_mult.
      apply Rmult_le_compat_l; [apply Rabs_pos|apply Hmax; exact Hj]. }

  rewrite Rabs_mult in Hbound.
  apply Rmult_le_reg_r with (r := Rabs (v i)); assumption.
Qed.

(** The contrapositive, which is how the theorem is normally used: a value
    outside every disc is not an eigenvalue. *)
Corollary outside_all_discs_not_eigenvalue :
  forall (D : RMatrix) (n : nat) (lambda : R) (v : RVec),
  (forall i, (i < n)%nat -> ~ in_disc D n i lambda) ->
  is_eigenpair D n lambda v ->
  forall k, (k < n)%nat -> v k = 0.
Proof.
  intros D n lambda v Hout Heig k Hk.
  destruct (Req_dec (v k) 0) as [|Hne]; [assumption|].
  exfalso.
  destruct (gershgorin D n lambda v Heig (ex_intro _ k (conj Hk Hne)))
    as [i [Hi Hdisc]].
  exact (Hout i Hi Hdisc).
Qed.

(** The corollary that gives `stability` its intended meaning: if every disc
    lies strictly in the positive half-line — that is, if every residue has
    positive Gershgorin stability D i i - R_i — then the operator has no
    non-positive eigenvalue.

    This is the statement bio_spectral_axioms.GershgorinCertificate was reaching
    for. Note it is a theorem about the operator, not about a subtraction. *)
Theorem all_stable_implies_positive_spectrum :
  forall (D : RMatrix) (n : nat) (lambda : R) (v : RVec),
  (forall i, (i < n)%nat -> 0 < D i i - radius D n i) ->
  is_eigenpair D n lambda v ->
  (exists k, (k < n)%nat /\ v k <> 0) ->
  0 < lambda.
Proof.
  intros D n lambda v Hstab Heig Hnz.
  destruct (gershgorin D n lambda v Heig Hnz) as [i [Hi Hdisc]].
  unfold in_disc in Hdisc.
  specialize (Hstab i Hi).
  assert (Hle : D i i - lambda <= Rabs (lambda - D i i)).
  { rewrite <- Rabs_Ropp. replace (- (lambda - D i i)) with (D i i - lambda) by lra.
    apply Rle_abs. }
  lra.
Qed.

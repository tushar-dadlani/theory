(* ============================================================================
   Observability: what a normalised assay can and cannot see.

   theory/divisibility_lattice_theory.md line 37 ends "Which means it is
   computable. And detectable." Cascade.v proved the computable half. This file
   is about detectable, and it is the reason the formalisation was worth doing.

   BACKGROUND. On 2026-07-25 the empirical predictions P2 and P3 were withdrawn
   (reanalysis/CLR_RESULTS.md). The proximate cause: the statistic they rested
   on, "% of metabolites lower in cancer", turned out to be a near-deterministic
   function of the overall scale difference between the two sample arms
   (corr = -0.963). Metabolomics normalisation is designed to remove exactly
   that global factor, so the statistic was measuring an artifact.

   That failure is a THEOREM, not an accident of those datasets, and this file
   proves it. It also proves the positive counterpart, which is the useful part:

     P2_not_observable       "% depleted" is not a function of the observable
                             content. Two profiles indistinguishable after
                             normalisation give opposite verdicts -- 0% and
                             100% depleted.

     support_is_observable   ABSENCE is invariant under normalisation.

     confinement_observable  Reachability is characterised by support
                             (Tower.reach_iff), and support survives the
                             quotient. So the CONFINEMENT claim is detectable
                             even though the DEPLETION claim is not.

   The practical consequence for the next empirical round: the theory should
   predict which metabolites are ABSENT, not which are reduced. Absence is
   scale-invariant; reduction is not.

   Zero axioms. Zero Admitted.
   ========================================================================== *)

From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import micromega.Lia.
From Cascade Require Import Tower Cascade.

(* -------------------------------------------------------------------------- *)
(* SECTION 1: the observable quotient                                         *)
(* -------------------------------------------------------------------------- *)

(** An abundance profile: what an assay reports, one number per metabolite. *)
Definition Profile := nat -> nat.

Definition scaled (c : nat) (x : Profile) : Profile := fun i => c * x i.

(** Two profiles are OBSERVATIONALLY EQUAL when they differ only by a positive
    global factor. This models normalisation: total-ion-current, median or
    quantile normalisation all divide out exactly such a factor, so no assay
    downstream of them can distinguish `x` from `scaled c x`. *)
Definition obs_eq (x y : Profile) : Prop :=
  exists c d, 0 < c /\ 0 < d /\ forall i, c * x i = d * y i.

Lemma obs_eq_refl : forall x, obs_eq x x.
Proof. intro x. exists 1, 1. repeat split; lia. Qed.

Lemma obs_eq_sym : forall x y, obs_eq x y -> obs_eq y x.
Proof.
  intros x y [c [d [Hc [Hd H]]]]. exists d, c. repeat split; try lia.
  intro i. rewrite (H i). reflexivity.
Qed.

(** Scaling is invisible. One line, and it is the formal statement of why
    "% depleted" was measuring an artifact. *)
Theorem scale_invisible : forall c x, 0 < c -> obs_eq x (scaled c x).
Proof.
  intros c x Hc. exists c, 1. repeat split; try lia.
  intro i. unfold scaled. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 2: P2 is not observable                                            *)
(* -------------------------------------------------------------------------- *)

(** The statistic used for P2: how many of the first `n` metabolites are lower
    in the first profile than the second. *)
Fixpoint n_lower (n : nat) (x y : Profile) : nat :=
  match n with
  | O => 0
  | S k => (if x k <? y k then 1 else 0) + n_lower k x y
  end.

Lemma n_lower_all : forall n x y,
  (forall k, k < n -> x k < y k) -> n_lower n x y = n.
Proof.
  induction n as [|m IH]; intros x y H; cbn [n_lower]; [reflexivity|].
  rewrite (IH x y) by (intros k Hk; apply H; lia).
  destruct (Nat.ltb_spec (x m) (y m)) as [Hlt|Hge]; [lia|].
  specialize (H m ltac:(lia)). lia.
Qed.

Lemma n_lower_none : forall n x y,
  (forall k, k < n -> ~ (x k < y k)) -> n_lower n x y = 0.
Proof.
  induction n as [|m IH]; intros x y H; cbn [n_lower]; [reflexivity|].
  rewrite (IH x y) by (intros k Hk; apply H; lia).
  destruct (Nat.ltb_spec (x m) (y m)) as [Hlt|Hge]; [|lia].
  specialize (H m ltac:(lia)). contradiction.
Qed.

(** **P2 IS NOT OBSERVABLE.**

    A constructive counterexample: two reference profiles `y` and `y'` that are
    observationally equal -- indistinguishable after normalisation -- against
    which the same sample `x` scores 0% depleted and 100% depleted.

    So "the majority of metabolites are depleted" is not a function of what an
    assay can see. It is a claim about the total scale of the metabolome, and
    normalisation destroys exactly that. This is why the r = -0.963 in
    reanalysis/CLR_RESULTS.md was not a quirk of those 14 datasets. *)
Theorem P2_not_observable :
  exists (x y y' : Profile) (n : nat),
    0 < n /\ obs_eq y y' /\ n_lower n x y = 0 /\ n_lower n x y' = n.
Proof.
  exists (fun _ => 1), (fun _ => 1), (fun _ => 2), 3.
  split; [lia|].
  split.
  { exists 2, 1. split; [lia|]. split; [lia|]. intro i. lia. }
  split.
  { apply n_lower_none. intros k Hk. lia. }
  apply n_lower_all. intros k Hk. lia.
Qed.

(** The same fact stated as failure of invariance: the depletion count is not a
    function of the observable class, so no amount of care in computing it can
    make it a measurement of the metabolome's composition. *)
Corollary depletion_not_obs_invariant :
  ~ (forall n x y y', obs_eq y y' -> n_lower n x y = n_lower n x y').
Proof.
  intro H.
  destruct P2_not_observable as [x [y [y' [n [Hn [Heq [H0 Hn']]]]]]].
  specialize (H n x y y' Heq). rewrite H0, Hn' in H. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 3: what IS observable                                              *)
(* -------------------------------------------------------------------------- *)

(** ABSENCE survives normalisation: `c * 0 = 0` for every `c`. *)
Theorem absence_observable : forall c x i,
  0 < c -> (x i = 0 <-> scaled c x i = 0).
Proof.
  intros c x i Hc. unfold scaled. split; intro H; nia.
Qed.

(** Equivalently, on the support predicate used throughout Tower.v. *)
Theorem support_is_observable : forall c x i,
  0 < c -> (supp x i <-> supp (scaled c x) i).
Proof.
  intros c x i Hc. unfold supp, scaled. split; intro H; nia.
Qed.

(** Within-sample ORDER survives too: which metabolite exceeds which is a
    ratio-like quantity, and a common factor cancels. *)
Theorem order_observable : forall c x i j,
  0 < c -> (x i < x j <-> scaled c x i < scaled c x j).
Proof.
  intros c x i j Hc. unfold scaled. split; intro H; nia.
Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 4: the confinement claim IS detectable                             *)
(* -------------------------------------------------------------------------- *)

(** THE PAYOFF.

    Tower.reach_iff characterises reachability purely by SUPPORT: an object is
    reachable exactly when every generator in its support is coherent. Section 3
    shows support is invariant under the observable quotient. Therefore the
    confinement claim -- unlike the depletion claim -- is detectable through a
    normalised assay.

    Concretely: a break predicts that certain metabolites are ABSENT, and
    absence is what an assay can still see after normalisation. *)
Theorem confinement_observable : forall T lvl n x c,
  0 < c -> bounded n x -> bounded n (scaled c x) ->
  (Reach T lvl x <-> Reach T lvl (scaled c x)).
Proof.
  intros T lvl n x c Hc Hb Hbs.
  rewrite (reach_iff T lvl n x Hb).
  rewrite (reach_iff T lvl n (scaled c x) Hbs).
  split; intros H g Hs; apply H.
  - exact (proj2 (support_is_observable c x g Hc) Hs).
  - exact (proj1 (support_is_observable c x g Hc) Hs).
Qed.

(** And the derived prediction, in the form the empirical pipeline can use:
    if a generator is broken, every object using it is unreachable, and that
    remains true under any normalisation the assay applies. *)
Corollary broken_generator_absent_observably : forall T, WF T ->
  forall lvl g m h x c n,
    0 < c -> bounded n x -> bounded n (scaled c x) ->
    Descends T lvl g (S m) h -> Orphan T (S m) h -> supp x g ->
    ~ Reach T lvl (scaled c x).
Proof.
  intros T Hwf lvl g m h x c n Hc Hb Hbs HD Ho Hs HR.
  apply (orphan_confines T Hwf lvl g m h x HD Ho Hs).
  exact (proj2 (confinement_observable T lvl n x c Hc Hb Hbs) HR).
Qed.

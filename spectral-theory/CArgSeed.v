(* ================================================================= *)
(*  CArgSeed.v  --  an argument for ONE nonzero complex number.        *)
(*                                                                    *)
(*    argseed : C -> R                                                *)
(*    argseed_spec : c <> C0 ->                                       *)
(*      Re c = Cmod c * cos (argseed c) /\ Im c = Cmod c * sin (argseed c)
*)
(*                                                                    *)
(*  This is the single branch choice that a continuous argument along  *)
(*  a path needs.  CPathLift.path_polar_lift already shows that once   *)
(*  the argument is fixed at the start of the path, every later value  *)
(*  is forced by the log-derivative; what it takes as a hypothesis is  *)
(*  the seed, and this supplies it.                                   *)
(*                                                                    *)
(*  argseed is a TOTAL FUNCTION, not a description: atan is already a  *)
(*  function and the case split is on decidable real comparisons, so   *)
(*  no choice, no completeness, no epsilon.  The four branches are the *)
(*  four standard quadrant cases, and the value lies in (-pi, pi] --   *)
(*  the principal branch, which is what a later bound on S(T) wants.   *)
(*                                                                    *)
(*  Note the spec is insensitive to the +pi / -pi choice on the left   *)
(*  half-plane (both give the same cos and sin).  The sign is kept     *)
(*  anyway so that the value is principal.                            *)
(*                                                                    *)
(*  The whole proof is the identity  |c| = |Re c| * sqrt(1 + t^2)      *)
(*  with t = Im c / Re c, against Ratan's sin_atan / cos_atan.         *)
(* ================================================================= *)

From Stdlib Require Import Reals Ratan Lra Lia.
Require Import ComplexField Cmodulus.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the modulus, split along the real part.                  *)
(* ----------------------------------------------------------------- *)

Lemma sqrt_1t2_pos : forall t : R, 0 < sqrt (1 + Rsqr t).
Proof.
  intro t. apply sqrt_lt_R0. pose proof (Rle_0_sqr t). lra.
Qed.

Lemma Cmod_atan_split : forall c, Re c <> 0 ->
  Cmod c = Rabs (Re c) * sqrt (1 + Rsqr (Im c / Re c)).
Proof.
  intros c Hne. unfold Cmod, Cnorm2.
  rewrite <- sqrt_Rsqr_abs, <- sqrt_mult.
  - f_equal. unfold Rsqr. field. exact Hne.
  - apply Rle_0_sqr.
  - pose proof (Rle_0_sqr (Im c / Re c)). lra.
Qed.

Lemma Cmod_imag : forall c, Re c = 0 -> Cmod c = Rabs (Im c).
Proof.
  intros c H. unfold Cmod, Cnorm2. rewrite H.
  rewrite <- sqrt_Rsqr_abs. f_equal. unfold Rsqr. ring.
Qed.

Lemma Im_ne0_of_Re0 : forall c, c <> C0 -> Re c = 0 -> Im c <> 0.
Proof.
  intros c Hc HR HI. apply Hc. apply Ceq; cbn [Re Im]; assumption.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the seed.                                                *)
(* ----------------------------------------------------------------- *)

Definition argseed (c : C) : R :=
  if Rlt_dec 0 (Re c) then atan (Im c / Re c)
  else if Rlt_dec (Re c) 0
       then (if Rle_dec 0 (Im c)
             then atan (Im c / Re c) + PI
             else atan (Im c / Re c) - PI)
       else (if Rle_dec 0 (Im c) then PI / 2 else - (PI / 2)).

Theorem argseed_spec : forall c, c <> C0 ->
  Re c = Cmod c * cos (argseed c) /\ Im c = Cmod c * sin (argseed c).
Proof.
  intros c Hc. unfold argseed.
  destruct (Rlt_dec 0 (Re c)) as [Hpos | Hnpos].
  - (* right half-plane *)
    assert (Hne : Re c <> 0) by lra.
    pose proof (sqrt_1t2_pos (Im c / Re c)) as Hs.
    rewrite cos_atan, sin_atan, (Cmod_atan_split c Hne),
            (Rabs_pos_eq (Re c) ltac:(lra)).
    split; (field; repeat split; try assumption; try lra).
  - destruct (Rlt_dec (Re c) 0) as [Hneg | Hz].
    + (* left half-plane: the argument is atan +- pi *)
      assert (Hne : Re c <> 0) by lra.
      pose proof (sqrt_1t2_pos (Im c / Re c)) as Hs.
      assert (Hab : Rabs (Re c) = - Re c)
        by (rewrite Rabs_left; [ reflexivity | lra ]).
      destruct (Rle_dec 0 (Im c)) as [_ | _].
      * rewrite neg_cos, neg_sin, cos_atan, sin_atan,
                (Cmod_atan_split c Hne), Hab.
        split; (field; repeat split; try assumption; try lra).
      * rewrite cos_minus, sin_minus, cos_PI, sin_PI,
                cos_atan, sin_atan, (Cmod_atan_split c Hne), Hab.
        split; (field; repeat split; try assumption; try lra).
    + (* the imaginary axis *)
      assert (HR : Re c = 0) by lra.
      pose proof (Im_ne0_of_Re0 c Hc HR) as HI.
      rewrite (Cmod_imag c HR).
      destruct (Rle_dec 0 (Im c)) as [Hge | Hlt].
      * assert (HIp : 0 < Im c) by lra.
        rewrite cos_PI2, sin_PI2, (Rabs_pos_eq (Im c) ltac:(lra)).
        split; lra.
      * assert (HIn : Im c < 0) by lra.
        rewrite cos_neg, sin_neg, cos_PI2, sin_PI2,
                (Rabs_left (Im c) HIn).
        split; lra.
Qed.

Print Assumptions argseed_spec.

(* ----------------------------------------------------------------- *)
(*  Part C -- the polar form, as one equation.                         *)
(* ----------------------------------------------------------------- *)

Corollary argseed_polar : forall c, c <> C0 ->
  c = Cmul (RtoC (Cmod c)) (mkC (cos (argseed c)) (sin (argseed c))).
Proof.
  intros c Hc. destruct (argseed_spec c Hc) as [HR HI].
  apply Ceq; unfold Cmul, RtoC; cbn [Re Im]; lra.
Qed.

Print Assumptions argseed_polar.

(* ----------------------------------------------------------------- *)
(*  Part D -- the eight reference values.                              *)
(*                                                                    *)
(*  argseed is the only part of the construction with a case analysis, *)
(*  so it is the only part where a sign error can hide.  These pin all *)
(*  four axis directions and one point in each open quadrant; atan is  *)
(*  exact at 0 and +-1, so these are proofs, not numerics.             *)
(* ----------------------------------------------------------------- *)

Example argseed_1 : argseed C1 = 0.
Proof.
  unfold argseed, C1; cbn [Re Im].
  destruct (Rlt_dec 0 1) as [_ | H]; [ | lra ].
  replace (0 / 1) with 0 by field. apply atan_0.
Qed.

Example argseed_i : argseed Ci = PI / 2.
Proof.
  unfold argseed, Ci; cbn [Re Im].
  destruct (Rlt_dec 0 0) as [H | _]; [ lra | ].
  destruct (Rlt_dec 0 0) as [H | _]; [ lra | ].
  destruct (Rle_dec 0 1) as [_ | H]; [ reflexivity | lra ].
Qed.

Example argseed_neg1 : argseed (mkC (-1) 0) = PI.
Proof.
  unfold argseed; cbn [Re Im].
  destruct (Rlt_dec 0 (-1)) as [H | _]; [ lra | ].
  destruct (Rlt_dec (-1) 0) as [_ | H]; [ | lra ].
  destruct (Rle_dec 0 0) as [_ | H]; [ | lra ].
  replace (0 / -1) with 0 by lra. rewrite atan_0. ring.
Qed.

Example argseed_negi : argseed (mkC 0 (-1)) = - (PI / 2).
Proof.
  unfold argseed; cbn [Re Im].
  destruct (Rlt_dec 0 0) as [H | _]; [ lra | ].
  destruct (Rlt_dec 0 0) as [H | _]; [ lra | ].
  destruct (Rle_dec 0 (-1)) as [H | _]; [ lra | reflexivity ].
Qed.

Example argseed_q1 : argseed (mkC 1 1) = PI / 4.
Proof.
  unfold argseed; cbn [Re Im].
  destruct (Rlt_dec 0 1) as [_ | H]; [ | lra ].
  replace (1 / 1) with 1 by field. apply atan_1.
Qed.

Example argseed_q4 : argseed (mkC 1 (-1)) = - (PI / 4).
Proof.
  unfold argseed; cbn [Re Im].
  destruct (Rlt_dec 0 1) as [_ | H]; [ | lra ].
  replace (-1 / 1) with (- (1)) by lra.
  rewrite atan_opp, atan_1. reflexivity.
Qed.

Example argseed_q2 : argseed (mkC (-1) 1) = 3 * (PI / 4).
Proof.
  unfold argseed; cbn [Re Im].
  destruct (Rlt_dec 0 (-1)) as [H | _]; [ lra | ].
  destruct (Rlt_dec (-1) 0) as [_ | H]; [ | lra ].
  destruct (Rle_dec 0 1) as [_ | H]; [ | lra ].
  replace (1 / -1) with (- (1)) by lra.
  rewrite atan_opp, atan_1. lra.
Qed.

Example argseed_q3 : argseed (mkC (-1) (-1)) = - (3 * (PI / 4)).
Proof.
  unfold argseed; cbn [Re Im].
  destruct (Rlt_dec 0 (-1)) as [H | _]; [ lra | ].
  destruct (Rlt_dec (-1) 0) as [_ | H]; [ | lra ].
  destruct (Rle_dec 0 (-1)) as [H | _]; [ lra | ].
  replace (-1 / -1) with 1 by lra. rewrite atan_1. lra.
Qed.

(* ================================================================= *)
(*  END CArgSeed.v                                                    *)
(* ================================================================= *)

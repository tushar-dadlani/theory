(* ================================================================= *)
(*  CArgPath.v  --  a continuous argument along a path, CONSTRUCTED.   *)
(*                                                                    *)
(*    path_arg : for a <= u <= b,                                     *)
(*      Re (F (gam u)) = exp (Lgfun u) * cos (phfun u)                *)
(*      /\ Im (F (gam u)) = exp (Lgfun u) * sin (phfun u)             *)
(*                                                                    *)
(*  with Lgfun and phfun DEFINED, not assumed.  docs/rh_routes.md item *)
(*  2 lists "a complex log/argument" as absent; this closes it for     *)
(*  paths, which is the form the argument principle needs.            *)
(*                                                                    *)
(*  Three pieces, none of them a logarithm:                            *)
(*                                                                    *)
(*   * CPathLift.path_polar_lift already proves that a pair of real    *)
(*     functions whose derivatives are the two components of the       *)
(*     log-derivative, matching F at the start, lifts F to polar form. *)
(*     It takes that pair as a hypothesis.                             *)
(*   * The pair is supplied by the real FTC: Stdlib's `primitive` with *)
(*     RiemannInt_P28.  This is why CPathLift had to be localised to   *)
(*     [a,b] first -- outside, `primitive` is affine and its           *)
(*     derivative is the wrong constant.                               *)
(*   * The one branch choice, at u = a, is CArgSeed.argseed.           *)
(*                                                                    *)
(*  So exactly one arbitrary decision is made -- which argument to give *)
(*  F (gam a) -- and the log-derivative forces everything after it.     *)
(*  No Clog, no Carg on a region, no choice.                           *)
(*                                                                    *)
(*  ON THE CONTINUITY HYPOTHESES.  Hq1 / Hq2 ask that the two          *)
(*  components of (F'/F)(gam u) * gam' u be continuous on [a,b].  That *)
(*  is the same style as CPathLift's own derivative hypotheses; a      *)
(*  caller discharges it from continuity of Fd o gam, F o gam and gam',*)
(*  together with Hne, since the only operation that can fail is the   *)
(*  inverse and F (gam u) is nonzero throughout.                       *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis RiemannInt Ratan Lra Lia.
Require Import ComplexField Cmodulus Holomorphic CIntegral2 CSegInt
        CPathIntegral CPathFTC ContinuousCoV CPathLift CArgSeed.
Open Scope R_scope.

Section ArgPath.

Variables (F Fd : C -> C) (gam gam' : R -> C) (a b : R).

Hypothesis Hab : a <= b.
Hypothesis HgR : forall u, a <= u <= b ->
  derivable_pt_lim (fun s => Re (gam s)) u (Re (gam' u)).
Hypothesis HgI : forall u, a <= u <= b ->
  derivable_pt_lim (fun s => Im (gam s)) u (Im (gam' u)).
Hypothesis HF  : forall u, a <= u <= b -> is_Cderiv F (gam u) (Fd (gam u)).
Hypothesis Hne : forall u, a <= u <= b -> F (gam u) <> C0.

(* the log-derivative along the path -- the same terms CPathLift uses *)
Definition Qlog (u : R) : C := Cmul (Cmul (Fd (gam u)) (Cinv (F (gam u)))) (gam' u).
Definition q1 (u : R) : R := Re (Qlog u).
Definition q2 (u : R) : R := Im (Qlog u).

Hypothesis Hq1 : forall u, a <= u <= b -> continuity_pt q1 u.
Hypothesis Hq2 : forall u, a <= u <= b -> continuity_pt q2 u.

(* ----------------------------------------------------------------- *)
(*  Part A -- the primitives vanish at the left endpoint.              *)
(* ----------------------------------------------------------------- *)

Lemma primitive_at_a : forall (f : R -> R)
  (pr : forall x, a <= x -> x <= b -> Riemann_integrable f a x),
  primitive Hab pr a = 0.
Proof.
  intros f pr. unfold primitive.
  destruct (Rle_dec a a) as [Hle | []];
    destruct (Rle_dec a b) as [Hle' | Hnle'];
    [ apply RiemannInt_P9
    | elim Hnle'; exact Hab
    | right; reflexivity
    | right; reflexivity ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the two real functions.                                  *)
(* ----------------------------------------------------------------- *)

Definition Lgfun (u : R) : R :=
  ln (Cmod (F (gam a))) + primitive Hab (FTC_P1 Hab Hq1) u.

Definition phfun (u : R) : R :=
  argseed (F (gam a)) + primitive Hab (FTC_P1 Hab Hq2) u.

Lemma HLd : forall u, a <= u <= b -> derivable_pt_lim Lgfun u (q1 u).
Proof.
  intros u Hu. unfold Lgfun.
  replace (q1 u) with (0 + q1 u) by ring.
  apply derivable_pt_lim_plus.
  - apply derivable_pt_lim_const.
  - apply RiemannInt_P28; exact Hu.
Qed.

Lemma Hpd : forall u, a <= u <= b -> derivable_pt_lim phfun u (q2 u).
Proof.
  intros u Hu. unfold phfun.
  replace (q2 u) with (0 + q2 u) by ring.
  apply derivable_pt_lim_plus.
  - apply derivable_pt_lim_const.
  - apply RiemannInt_P28; exact Hu.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- the seed matches at u = a.                               *)
(* ----------------------------------------------------------------- *)

Lemma Haa : a <= a <= b. Proof. lra. Qed.

Lemma Fa_ne0 : F (gam a) <> C0.
Proof. apply Hne. exact Haa. Qed.

Lemma Cmod_Fa_pos : 0 < Cmod (F (gam a)).
Proof.
  destruct (Rle_lt_or_eq_dec 0 (Cmod (F (gam a))) (Cmod_nonneg _)) as [H | H];
    [ exact H | ].
  exfalso. apply Fa_ne0. apply (proj1 (Cmod0 (F (gam a)))). auto.
Qed.

Lemma Lgfun_a : exp (Lgfun a) = Cmod (F (gam a)).
Proof.
  unfold Lgfun. rewrite primitive_at_a, Rplus_0_r.
  apply exp_ln. exact Cmod_Fa_pos.
Qed.

Lemma phfun_a : phfun a = argseed (F (gam a)).
Proof. unfold phfun. rewrite primitive_at_a. ring. Qed.

Lemma HstartR : Re (F (gam a)) = exp (Lgfun a) * cos (phfun a).
Proof.
  rewrite Lgfun_a, phfun_a. exact (proj1 (argseed_spec _ Fa_ne0)).
Qed.

Lemma HstartI : Im (F (gam a)) = exp (Lgfun a) * sin (phfun a).
Proof.
  rewrite Lgfun_a, phfun_a. exact (proj2 (argseed_spec _ Fa_ne0)).
Qed.

(* ----------------------------------------------------------------- *)
(*  Part D -- the constructed argument.                                *)
(* ----------------------------------------------------------------- *)

Theorem path_arg : forall u, a <= u <= b ->
  Re (F (gam u)) = exp (Lgfun u) * cos (phfun u)
  /\ Im (F (gam u)) = exp (Lgfun u) * sin (phfun u).
Proof.
  (* note: path_polar_lift does not take Hab -- it is unused there *)
  apply (path_polar_lift F Fd gam gam' Lgfun phfun a b
           HgR HgI HF Hne HLd Hpd HstartR HstartI).
Qed.

End ArgPath.

Print Assumptions path_arg.

(* ================================================================= *)
(*  END CArgPath.v                                                    *)
(* ================================================================= *)

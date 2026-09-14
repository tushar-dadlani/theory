(* ================================================================= *)
(*  CTurnLock.v  --  a half-plane LOCKS the argument.                 *)
(*                                                                    *)
(*    Re (F (gam u)) > 0 on [a,b]                                      *)
(*      ==>  phfun u lies in (-pi/2, pi/2) for EVERY u,                *)
(*      ==>  phfun u = argseed (F (gam u)),                            *)
(*      ==>  the turning is argseed (F (gam b)) - argseed (F (gam a)), *)
(*           and is smaller than pi in absolute value.                 *)
(*                                                                    *)
(*  Geometrically: the unit vector F(gam u)/|F(gam u)| never leaves    *)
(*  the right half-plane, so it never crosses the negative real axis,  *)
(*  so the odometer cannot advance a full turn.  It is not merely      *)
(*  bounded -- it is PINNED to the principal branch.                   *)
(*                                                                    *)
(*  The proof needs no integer, and no locally-constant-winding-index  *)
(*  argument.  phfun starts inside (-pi/2, pi/2) because               *)
(*  its seed is an atan; if it ever reached +-pi/2 the intermediate    *)
(*  value theorem would put a point where cos (phfun) = 0, and         *)
(*  Re (F (gam u)) = exp (Lgfun u) * cos (phfun u) forbids that.  One  *)
(*  IVT, no arithmetic of branches.                                    *)
(*                                                                    *)
(*  IVT_interv is the LOCAL intermediate value theorem (continuity on  *)
(*  [x,y] only), which is what makes this work at all -- phfun is only *)
(*  differentiable on [a,b].                                          *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis Ranalysis5 Ratan Lra Lia.
Require Import ComplexField Cmodulus Holomorphic CIntegral2
        CArgSeed CPathLift CArgPath.
Open Scope R_scope.

Section Lock.

Variables (F Fd : C -> C) (gam gam' : R -> C) (a b : R).

Hypothesis Hab : a <= b.
Hypothesis HgR : forall u, a <= u <= b ->
  derivable_pt_lim (fun s => Re (gam s)) u (Re (gam' u)).
Hypothesis HgI : forall u, a <= u <= b ->
  derivable_pt_lim (fun s => Im (gam s)) u (Im (gam' u)).
Hypothesis HF  : forall u, a <= u <= b -> is_Cderiv F (gam u) (Fd (gam u)).
Hypothesis Hne : forall u, a <= u <= b -> F (gam u) <> C0.
Hypothesis Hq1 : forall u, a <= u <= b -> continuity_pt (q1 F Fd gam gam') u.
Hypothesis Hq2 : forall u, a <= u <= b -> continuity_pt (q2 F Fd gam gam') u.

(* THE hypothesis: the path stays in the right half-plane *)
Hypothesis Hpos : forall u, a <= u <= b -> 0 < Re (F (gam u)).

Let ph := phfun F Fd gam gam' a b Hab Hq2.
Let Lg := Lgfun F Fd gam gam' a b Hab Hq1.

(* ----------------------------------------------------------------- *)
(*  Part A -- continuity of the phase, and positivity of its cosine.   *)
(* ----------------------------------------------------------------- *)

Lemma ph_cont : forall u, a <= u <= b -> continuity_pt ph u.
Proof.
  intros u Hu.
  apply derivable_continuous_pt.
  exists (q2 F Fd gam gam' u).
  exact (Hpd F Fd gam gam' a b Hab Hq2 u Hu).
Qed.

Lemma cos_ph_pos : forall u, a <= u <= b -> 0 < cos (ph u).
Proof.
  intros u Hu.
  destruct (path_arg F Fd gam gam' a b Hab HgR HgI HF Hne Hq1 Hq2 u Hu)
    as [HR _].
  pose proof (Hpos u Hu) as Hp.
  pose proof (exp_pos (Lg u)) as He.
  unfold Lg, ph in *; nra.
Qed.

Lemma ph_a_bound : - (PI / 2) < ph a < PI / 2.
Proof.
  unfold ph; rewrite (phfun_a F Fd gam gam' a b Hab Hq2).
  assert (Ha : a <= a <= b) by lra.
  unfold argseed.
  destruct (Rlt_dec 0 (Re (F (gam a)))) as [_ | Hbad];
    [ pose proof (atan_bound (Im (F (gam a)) / Re (F (gam a)))); lra
    | elim Hbad; exact (Hpos a Ha) ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the lock.                                                *)
(*                                                                    *)
(*  If the phase ever reached +-pi/2 its cosine would vanish there;    *)
(*  IVT supplies the crossing point from a single comparison.          *)
(* ----------------------------------------------------------------- *)

(* the phase never reaches PI/2 *)
Lemma ph_lt_PI2 : forall u, a <= u <= b -> ph u < PI / 2.
Proof.
  intros u Hu.
  destruct (Rlt_dec (ph u) (PI / 2)) as [Hlt | Hge]; [ exact Hlt | exfalso ].
  apply Rnot_lt_le in Hge.
  (* a crossing point u2 in [a,u] with ph u2 = PI/2 *)
  assert (Hcross : exists u2, a <= u2 <= u /\ ph u2 = PI / 2).
  { destruct (Rle_lt_or_eq_dec (PI / 2) (ph u) Hge) as [Hgt | Heq].
    - (* strict: genuine IVT *)
      assert (Hau : a < u).
      { destruct (Rle_lt_or_eq_dec a u (proj1 Hu)) as [H | H]; [ exact H | ].
        exfalso; subst u; pose proof ph_a_bound; lra. }
      destruct (IVT_interv (fun s => ph s - PI / 2) a u) as [u2 [Hu2 Hv2]].
      + intros s Hs.
        apply (continuity_pt_minus ph (fun _ => PI / 2)).
        * apply ph_cont; split; [ apply (proj1 Hs) | ].
          apply Rle_trans with u; [ apply (proj2 Hs) | apply (proj2 Hu) ].
        * apply continuity_pt_const; intros x y; reflexivity.
      + exact Hau.
      + pose proof ph_a_bound; lra.
      + lra.
      + exists u2; split; [ exact Hu2 | lra ].
    - exists u; split; [ split; [ apply (proj1 Hu) | apply Rle_refl ] | lra ]. }
  destruct Hcross as [u2 [Hu2 Hv2]].
  assert (Hu2b : a <= u2 <= b)
    by (split; [ apply (proj1 Hu2) |
                 apply Rle_trans with u; [ apply (proj2 Hu2) | apply (proj2 Hu) ] ]).
  pose proof (cos_ph_pos u2 Hu2b) as Hc.
  rewrite Hv2, cos_PI2 in Hc; lra.
Qed.

(* and never reaches -PI/2: the mirror argument, run downwards *)
Lemma ph_gt_mPI2 : forall u, a <= u <= b -> - (PI / 2) < ph u.
Proof.
  intros u Hu.
  destruct (Rlt_dec (- (PI / 2)) (ph u)) as [Hlt | Hle]; [ exact Hlt | exfalso ].
  apply Rnot_lt_le in Hle.
  assert (Hcross : exists u2, a <= u2 <= u /\ ph u2 = - (PI / 2)).
  { destruct (Rle_lt_or_eq_dec (ph u) (- (PI / 2)) Hle) as [Hlt' | Heq].
    - assert (Hau : a < u).
      { destruct (Rle_lt_or_eq_dec a u (proj1 Hu)) as [H | H]; [ exact H | ].
        exfalso; subst u; pose proof ph_a_bound; lra. }
      (* negate so the sign convention matches IVT_interv *)
      destruct (IVT_interv (fun s => - (ph s) - PI / 2) a u) as [u2 [Hu2 Hv2]].
      + intros s Hs.
        apply (continuity_pt_minus (fun s => - (ph s)) (fun _ => PI / 2)).
        * apply (continuity_pt_opp ph).
          apply ph_cont; split; [ apply (proj1 Hs) | ].
          apply Rle_trans with u; [ apply (proj2 Hs) | apply (proj2 Hu) ].
        * apply continuity_pt_const; intros x y; reflexivity.
      + exact Hau.
      + pose proof ph_a_bound; lra.
      + lra.
      + exists u2; split; [ exact Hu2 | lra ].
    - exists u; split; [ split; [ apply (proj1 Hu) | apply Rle_refl ] | lra ]. }
  destruct Hcross as [u2 [Hu2 Hv2]].
  assert (Hu2b : a <= u2 <= b)
    by (split; [ apply (proj1 Hu2) |
                 apply Rle_trans with u; [ apply (proj2 Hu2) | apply (proj2 Hu) ] ]).
  pose proof (cos_ph_pos u2 Hu2b) as Hc.
  rewrite Hv2, cos_neg, cos_PI2 in Hc; lra.
Qed.

Theorem arg_locked : forall u, a <= u <= b -> - (PI / 2) < ph u < PI / 2.
Proof.
  intros u Hu; split; [ apply ph_gt_mPI2 | apply ph_lt_PI2 ]; exact Hu.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- locked means the phase IS the principal argument.        *)
(* ----------------------------------------------------------------- *)

Theorem arg_is_seed : forall u, a <= u <= b -> ph u = argseed (F (gam u)).
Proof.
  intros u Hu.
  destruct (path_arg F Fd gam gam' a b Hab HgR HgI HF Hne Hq1 Hq2 u Hu)
    as [HR HI].
  pose proof (Hpos u Hu) as Hp.
  pose proof (cos_ph_pos u Hu) as Hc.
  pose proof (arg_locked u Hu) as Hlk.
  unfold argseed.
  destruct (Rlt_dec 0 (Re (F (gam u)))) as [_ | Hbad]; [ | elim Hbad; exact Hp ].
  (* Im/Re is exactly tan (ph u), so atan inverts it on the locked range *)
  assert (Htan : Im (F (gam u)) / Re (F (gam u)) = tan (ph u)).
  { unfold Lg, ph in HR, HI |- *; rewrite HR, HI; unfold tan; field.
    split; [ unfold ph in Hc; lra | apply Rgt_not_eq, exp_pos ]. }
  rewrite Htan, atan_tan; [ reflexivity | unfold ph in Hlk |- *; lra ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part D -- the turning.                                             *)
(* ----------------------------------------------------------------- *)

Theorem turn_is_seed_diff :
  ph b - ph a = argseed (F (gam b)) - argseed (F (gam a)).
Proof.
  rewrite (arg_is_seed b (conj Hab (Rle_refl b))),
          (arg_is_seed a (conj (Rle_refl a) Hab)); reflexivity.
Qed.

Corollary turn_lt_PI : Rabs (ph b - ph a) < PI.
Proof.
  pose proof (arg_locked b (conj Hab (Rle_refl b))) as Hb.
  pose proof (arg_locked a (conj (Rle_refl a) Hab)) as Ha.
  apply Rabs_def1; lra.
Qed.

End Lock.

Print Assumptions arg_locked.
Print Assumptions arg_is_seed.
Print Assumptions turn_is_seed_diff.

(* ================================================================= *)
(*  END CTurnLock.v -- a path that stays in a half-plane cannot wind. *)
(* ================================================================= *)

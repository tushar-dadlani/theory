(* ================================================================= *)
(*  CArgPrincipleFilter.v  --  the argument principle counts the      *)
(*                             zeros INSIDE the box, not all of them. *)
(*                                                                    *)
(*  CArgPrincipleRect.arg_principle_rect concludes                     *)
(*                                                                    *)
(*      loop Fd/F  =  length l * 2*pi*i                                *)
(*                                                                    *)
(*  under the hypothesis that EVERY element of l is Inside the box.    *)
(*  That is a severe restriction: a peel list is complete for a DISK   *)
(*  (XiPeelComplete.xi_zeros_caught), so any rectangle strictly inside *)
(*  that disk has elements of l outside it and the theorem does not    *)
(*  apply at all.  It also makes CRectStretch's stretching one-way:    *)
(*  outward is free, inward snags on the first zero to leave the box.  *)
(*                                                                    *)
(*  Replacing Inside by a decidable filter removes both problems:      *)
(*                                                                    *)
(*      loop Fd/F  =  length (filter insideb l) * 2*pi*i               *)
(*                                                                    *)
(*  and the hypothesis weakens from every-zero-is-inside to no-zero-   *)
(*  on-the-four-boundary-LINES -- which is the condition the classical  *)
(*  statement has anyway, only slightly strengthened from the contour   *)
(*  to the lines carrying it.                                          *)
(*                                                                    *)
(*  The missing induction case was the exterior winding number, now    *)
(*  CRectWindingExt.rect_winding_off_box.  With it the induction in    *)
(*  lsum_rect splits on insideb rather than assuming the answer.       *)
(*                                                                    *)
(*  The line condition is genuinely stronger than off-the-contour:     *)
(*  it also excludes a point like (x1+5, y1), which misses the         *)
(*  rectangle but sits on the line y = y1.  That is forced by          *)
(*  RectWindingGen.vseg_winding_at / hseg_winding_at, whose            *)
(*  antiderivatives need each edge's constant coordinate to differ     *)
(*  from w's.  Not weakened here.                                      *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis Lra Lia List.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCalculus
        CIntegral2 CSegInt CPathIntegral CPrimConv CLoopCofactor
        JensenMultiZero CLogDerivList RectWinding RectWindingGen
        CArgPrincipleRect CRectWindingExt CTruncCauchy.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the decidable membership test, and the line condition.   *)
(* ----------------------------------------------------------------- *)

Definition insideb (x0 x1 y0 y1 : R) (w : C) : bool :=
  andb (andb (if Rlt_dec x0 (Re w) then true else false)
             (if Rlt_dec (Re w) x1 then true else false))
       (andb (if Rlt_dec y0 (Im w) then true else false)
             (if Rlt_dec (Im w) y1 then true else false)).

Lemma insideb_true : forall x0 x1 y0 y1 w,
  insideb x0 x1 y0 y1 w = true -> Inside x0 x1 y0 y1 w.
Proof.
  intros x0 x1 y0 y1 w H; unfold insideb in H; unfold Inside.
  destruct (Rlt_dec x0 (Re w)); destruct (Rlt_dec (Re w) x1);
  destruct (Rlt_dec y0 (Im w)); destruct (Rlt_dec (Im w) y1);
    cbn in H; try discriminate; repeat split; assumption.
Qed.

Lemma insideb_false : forall x0 x1 y0 y1 w,
  insideb x0 x1 y0 y1 w = false -> ~ Inside x0 x1 y0 y1 w.
Proof.
  intros x0 x1 y0 y1 w H [[Ha Hb] [Hc Hd]]; unfold insideb in H.
  destruct (Rlt_dec x0 (Re w)); destruct (Rlt_dec (Re w) x1);
  destruct (Rlt_dec y0 (Im w)); destruct (Rlt_dec (Im w) y1);
    cbn in H; try discriminate; lra.
Qed.

(* no zero on any of the four boundary lines *)
Definition OffLines (x0 x1 y0 y1 : R) (w : C) : Prop :=
  x1 - Re w <> 0 /\ x0 - Re w <> 0 /\ y0 - Im w <> 0 /\ y1 - Im w <> 0.

Section Filter.

Variables (x0 x1 y0 y1 : R).
Hypothesis Hbx : x0 < x1.
Hypothesis Hby : y0 < y1.

Let A : C := mkC x1 y0.
Let B : C := mkC x1 y1.
Let D : C := mkC x0 y1.
Let E : C := mkC x0 y0.

(* off the lines is already enough to miss every edge *)
Lemma offlines_edge_ne : forall w, OffLines x0 x1 y0 y1 w -> forall u,
  Cminus (seg A B u) w <> C0 /\ Cminus (seg B D u) w <> C0 /\
  Cminus (seg D E u) w <> C0 /\ Cminus (seg E A u) w <> C0.
Proof.
  intros w [HA [HB [HP HQ]]] u; unfold A, B, D, E.
  repeat split;
    solve [ apply vseg_ne0; assumption | apply hseg_ne0; assumption ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the pole-sum loop, counting only the poles inside.       *)
(* ----------------------------------------------------------------- *)

Lemma lsum_rect_filter : forall (l : list C),
  (forall w, In w l -> OffLines x0 x1 y0 y1 w) ->
  forall (H1 : Ccont (fun u => Cmul (lsum l (seg A B u)) (seg' A B u)))
         (H2 : Ccont (fun u => Cmul (lsum l (seg B D u)) (seg' B D u)))
         (H3 : Ccont (fun u => Cmul (lsum l (seg D E u)) (seg' D E u)))
         (H4 : Ccont (fun u => Cmul (lsum l (seg E A u)) (seg' E A u))),
  Cadd (pathint (seg A B) (seg' A B) (lsum l) H1 0 1)
  (Cadd (pathint (seg B D) (seg' B D) (lsum l) H2 0 1)
  (Cadd (pathint (seg D E) (seg' D E) (lsum l) H3 0 1)
        (pathint (seg E A) (seg' E A) (lsum l) H4 0 1)))
  = Cmul (RtoC (INR (length (filter (insideb x0 x1 y0 y1) l)))) (mkC 0 (2 * PI)).
Proof.
  induction l as [ | w l' IH ]; intros Hoff H1 H2 H3 H4.
  - rewrite !pathint_lsum_nil; simpl; apply Ceq; cbn; ring.
  - assert (Hw : OffLines x0 x1 y0 y1 w) by (apply Hoff; left; reflexivity).
    assert (Htl : forall v, In v l' -> OffLines x0 x1 y0 y1 v)
      by (intros v Hv; apply Hoff; right; exact Hv).
    destruct Hw as [HA [HB [HP HQ]]].
    assert (Ka : Ccont (fun u => Cmul (Cinv (Cminus (seg A B u) w)) (seg' A B u)))
      by (unfold A, B; apply vseg_wit; exact HA).
    assert (Kb : Ccont (fun u => Cmul (Cinv (Cminus (seg B D u) w)) (seg' B D u)))
      by (unfold B, D; apply hseg_wit; exact HQ).
    assert (Kc : Ccont (fun u => Cmul (Cinv (Cminus (seg D E u) w)) (seg' D E u)))
      by (unfold D, E; apply vseg_wit; exact HB).
    assert (Kd : Ccont (fun u => Cmul (Cinv (Cminus (seg E A u) w)) (seg' E A u)))
      by (unfold E, A; apply hseg_wit; exact HP).
    assert (La : Ccont (fun u => Cmul (lsum l' (seg A B u)) (seg' A B u)))
      by (apply lsum_seg_wit; intros v u Hv;
          apply (offlines_edge_ne v (Htl v Hv) u)).
    assert (Lb : Ccont (fun u => Cmul (lsum l' (seg B D u)) (seg' B D u)))
      by (apply lsum_seg_wit; intros v u Hv;
          apply (offlines_edge_ne v (Htl v Hv) u)).
    assert (Lc : Ccont (fun u => Cmul (lsum l' (seg D E u)) (seg' D E u)))
      by (apply lsum_seg_wit; intros v u Hv;
          apply (offlines_edge_ne v (Htl v Hv) u)).
    assert (Ld : Ccont (fun u => Cmul (lsum l' (seg E A u)) (seg' E A u)))
      by (apply lsum_seg_wit; intros v u Hv;
          apply (offlines_edge_ne v (Htl v Hv) u)).
    rewrite (pathint_lsum_cons _ _ w l' 0 1 H1 Ka La ltac:(lra)).
    rewrite (pathint_lsum_cons _ _ w l' 0 1 H2 Kb Lb ltac:(lra)).
    rewrite (pathint_lsum_cons _ _ w l' 0 1 H3 Kc Lc ltac:(lra)).
    rewrite (pathint_lsum_cons _ _ w l' 0 1 H4 Kd Ld ltac:(lra)).
    assert (Htail := IH Htl La Lb Lc Ld).
    (* THE SPLIT: the head pole contributes 2*pi*i or 0, by insideb *)
    assert (Hwind :
      Cadd (pathint (seg A B) (seg' A B) (fun z => Cinv (Cminus z w)) Ka 0 1)
      (Cadd (pathint (seg B D) (seg' B D) (fun z => Cinv (Cminus z w)) Kb 0 1)
      (Cadd (pathint (seg D E) (seg' D E) (fun z => Cinv (Cminus z w)) Kc 0 1)
            (pathint (seg E A) (seg' E A) (fun z => Cinv (Cminus z w)) Kd 0 1)))
      = (if insideb x0 x1 y0 y1 w then mkC 0 (2 * PI) else C0)).
    { destruct (insideb x0 x1 y0 y1 w) eqn:Ew.
      - destruct (insideb_true x0 x1 y0 y1 w Ew) as [[Hw0 Hw1] [Hw2 Hw3]].
        unfold A, B, D, E.
        exact (rect_winding_interior w x0 x1 y0 y1 Hw0 Hw1 Hw2 Hw3 Ka Kb Kc Kd).
      - unfold A, B, D, E.
        exact (rect_winding_off_box w x0 x1 y0 y1 Hbx Hby HA HB HP HQ
                 (insideb_false x0 x1 y0 y1 w Ew) Ka Kb Kc Kd). }
    transitivity (Cadd
      (Cadd (pathint (seg A B) (seg' A B) (fun z => Cinv (Cminus z w)) Ka 0 1)
      (Cadd (pathint (seg B D) (seg' B D) (fun z => Cinv (Cminus z w)) Kb 0 1)
      (Cadd (pathint (seg D E) (seg' D E) (fun z => Cinv (Cminus z w)) Kc 0 1)
            (pathint (seg E A) (seg' E A) (fun z => Cinv (Cminus z w)) Kd 0 1))))
      (Cadd (pathint (seg A B) (seg' A B) (lsum l') La 0 1)
      (Cadd (pathint (seg B D) (seg' B D) (lsum l') Lb 0 1)
      (Cadd (pathint (seg D E) (seg' D E) (lsum l') Lc 0 1)
            (pathint (seg E A) (seg' E A) (lsum l') Ld 0 1))))).
    + ring.
    + rewrite Hwind, Htail; simpl filter.
      destruct (insideb x0 x1 y0 y1 w);
        [ simpl length; rewrite S_INR | ]; apply Ceq; cbn; ring.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- the argument principle, filtered.                        *)
(* ----------------------------------------------------------------- *)

Theorem arg_principle_rect_filter :
  forall (U : C -> Prop) (F G Fd Gd h : C -> C) (l : list C) (Hcont : CcontC h),
  Convex U -> Open U ->
  U A -> U B -> U D -> U E ->
  (forall u, F u = Cmul (prodfac l u) (G u)) ->
  (forall z, U z -> is_Cderiv F z (Fd z)) ->
  (forall z, U z -> is_Cderiv G z (Gd z)) ->
  (forall z, U z -> G z <> C0) ->
  (forall z, U z -> exists d, is_Cderiv h z d) ->
  (forall z, U z -> h z = Cmul (Gd z) (Cinv (G z))) ->
  (forall w, In w l -> OffLines x0 x1 y0 y1 w) ->
  forall
    (M1 : Ccont (fun u => Cmul (Cmul (Fd (seg A B u)) (Cinv (F (seg A B u))))
                               (seg' A B u)))
    (M2 : Ccont (fun u => Cmul (Cmul (Fd (seg B D u)) (Cinv (F (seg B D u))))
                               (seg' B D u)))
    (M3 : Ccont (fun u => Cmul (Cmul (Fd (seg D E u)) (Cinv (F (seg D E u))))
                               (seg' D E u)))
    (M4 : Ccont (fun u => Cmul (Cmul (Fd (seg E A u)) (Cinv (F (seg E A u))))
                               (seg' E A u))),
  Cadd (pathint (seg A B) (seg' A B) (fun z => Cmul (Fd z) (Cinv (F z))) M1 0 1)
  (Cadd (pathint (seg B D) (seg' B D) (fun z => Cmul (Fd z) (Cinv (F z))) M2 0 1)
  (Cadd (pathint (seg D E) (seg' D E) (fun z => Cmul (Fd z) (Cinv (F z))) M3 0 1)
        (pathint (seg E A) (seg' E A) (fun z => Cmul (Fd z) (Cinv (F z))) M4 0 1)))
  = Cmul (RtoC (INR (length (filter (insideb x0 x1 y0 y1) l)))) (mkC 0 (2 * PI)).
Proof.
  intros U F G Fd Gd h l Hcont HU HO HUA HUB HUD HUE Hfac HFd HGd HGne Hhol
         Hhag Hoff M1 M2 M3 M4.
  assert (Oa : forall w u, In w l -> Cminus (seg A B u) w <> C0)
    by (intros w u Hw; exact (proj1 (offlines_edge_ne w (Hoff w Hw) u))).
  assert (Ob : forall w u, In w l -> Cminus (seg B D u) w <> C0)
    by (intros w u Hw; exact (proj1 (proj2 (offlines_edge_ne w (Hoff w Hw) u)))).
  assert (Oc : forall w u, In w l -> Cminus (seg D E u) w <> C0)
    by (intros w u Hw;
        exact (proj1 (proj2 (proj2 (offlines_edge_ne w (Hoff w Hw) u))))).
  assert (Od : forall w u, In w l -> Cminus (seg E A u) w <> C0)
    by (intros w u Hw;
        exact (proj2 (proj2 (proj2 (offlines_edge_ne w (Hoff w Hw) u))))).
  assert (La : Ccont (fun u => Cmul (lsum l (seg A B u)) (seg' A B u)))
    by (apply lsum_seg_wit; exact Oa).
  assert (Lb : Ccont (fun u => Cmul (lsum l (seg B D u)) (seg' B D u)))
    by (apply lsum_seg_wit; exact Ob).
  assert (Lc : Ccont (fun u => Cmul (lsum l (seg D E u)) (seg' D E u)))
    by (apply lsum_seg_wit; exact Oc).
  assert (Ld : Ccont (fun u => Cmul (lsum l (seg E A u)) (seg' E A u)))
    by (apply lsum_seg_wit; exact Od).
  assert (Wa : Ccont (fun u => Cmul (h (seg A B u)) (seg' A B u)))
    by (apply Ccont_mul; [ apply Hcont, Ccont_seg_id | apply Ccont_seg'_id ]).
  assert (Wb : Ccont (fun u => Cmul (h (seg B D u)) (seg' B D u)))
    by (apply Ccont_mul; [ apply Hcont, Ccont_seg_id | apply Ccont_seg'_id ]).
  assert (Wc : Ccont (fun u => Cmul (h (seg D E u)) (seg' D E u)))
    by (apply Ccont_mul; [ apply Hcont, Ccont_seg_id | apply Ccont_seg'_id ]).
  assert (Wd : Ccont (fun u => Cmul (h (seg E A u)) (seg' E A u)))
    by (apply Ccont_mul; [ apply Hcont, Ccont_seg_id | apply Ccont_seg'_id ]).
  rewrite (edge_reduce U F G Fd Gd h l Hcont A B HU HUA HUB Hfac HFd HGd HGne
             Hhag Oa M1 La Wa).
  rewrite (edge_reduce U F G Fd Gd h l Hcont B D HU HUB HUD Hfac HFd HGd HGne
             Hhag Ob M2 Lb Wb).
  rewrite (edge_reduce U F G Fd Gd h l Hcont D E HU HUD HUE Hfac HFd HGd HGne
             Hhag Oc M3 Lc Wc).
  rewrite (edge_reduce U F G Fd Gd h l Hcont E A HU HUE HUA Hfac HFd HGd HGne
             Hhag Od M4 Ld Wd).
  assert (Hls := lsum_rect_filter l Hoff La Lb Lc Ld).
  assert (Hcof := rect_loop_region U HU HO h Hcont Hhol A B D E
                    HUA HUB HUD HUE Wa Wb Wc Wd).
  transitivity (Cadd
    (Cadd (pathint (seg A B) (seg' A B) (lsum l) La 0 1)
    (Cadd (pathint (seg B D) (seg' B D) (lsum l) Lb 0 1)
    (Cadd (pathint (seg D E) (seg' D E) (lsum l) Lc 0 1)
          (pathint (seg E A) (seg' E A) (lsum l) Ld 0 1))))
    (Cadd (pathint (seg A B) (seg' A B) h Wa 0 1)
    (Cadd (pathint (seg B D) (seg' B D) h Wb 0 1)
    (Cadd (pathint (seg D E) (seg' D E) h Wc 0 1)
          (pathint (seg E A) (seg' E A) h Wd 0 1))))).
  - ring.
  - rewrite Hls, Hcof; ring.
Qed.

End Filter.

Print Assumptions lsum_rect_filter.
Print Assumptions arg_principle_rect_filter.

(* ================================================================= *)
(*  END CArgPrincipleFilter.v -- the loop counts what is inside.       *)
(* ================================================================= *)

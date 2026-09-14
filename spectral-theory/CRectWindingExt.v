(* ================================================================= *)
(*  CRectWindingExt.v  --  winding number 0 for a point OUTSIDE the   *)
(*                         rectangle.                                 *)
(*                                                                    *)
(*  RectWindingGen.rect_winding_interior gives 2*pi*i for w strictly   *)
(*  inside.  The complement was missing in general position: the only  *)
(*  exterior result, PerronLt1.rect_winding_right, needs the whole box *)
(*  on one side of the ORIGIN.  This supplies it for any w off the     *)
(*  four boundary lines.                                               *)
(*                                                                    *)
(*  Why it matters: CArgPrincipleRect.arg_principle_rect demands that  *)
(*  EVERY element of the peel list lie inside the box, so the count is *)
(*  length l rather than length (filter Inside l).  That is what makes *)
(*  CRectStretch's stretching outward-only, and what stops             *)
(*  rect_empty_list from reading "F has no zero here".  An exterior    *)
(*  point contributing 0 is the missing induction case.                *)
(*                                                                    *)
(*  The proof is the interior one with the signs left free.  Writing   *)
(*                                                                    *)
(*    A = x1 - Re w,  B = x0 - Re w,  P = y0 - Im w,  Q = y1 - Im w,   *)
(*    Sv x = atan x + atan (/ x)   (= +-pi/2 by atan_compl),           *)
(*                                                                    *)
(*  the eight atan terms pair into                                     *)
(*                                                                    *)
(*    Sv (Q/A) - Sv (P/A) - Sv (B/Q) + Sv (P/B).                       *)
(*                                                                    *)
(*  Inside, all four signs conspire and this is 2*pi.  Outside, the    *)
(*  terms cancel IN PAIRS, and there are only two cases, not four:     *)
(*                                                                    *)
(*    A,B same sign (w left or right of the box)                       *)
(*        ==> Sv (Q/A) = Sv (B/Q)  and  Sv (P/A) = Sv (P/B);           *)
(*    P,Q same sign (w below or above the box)                         *)
(*        ==> Sv (Q/A) = Sv (P/A)  and  Sv (B/Q) = Sv (P/B).           *)
(*                                                                    *)
(*  Either way the sum is 0.  Only the SIGN of each ratio matters, so  *)
(*  no case ever needs the magnitudes.                                 *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis Ratan Lra Lia.
Require Import ComplexField Cmodulus Holomorphic CIntegral2 CSegInt
        CPathIntegral RectWinding RectWindingGen.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- atan x + atan (/x) is +-pi/2, and depends only on sign.  *)
(* ----------------------------------------------------------------- *)

Lemma atan_compl_neg : forall x, x < 0 -> atan x + atan (/ x) = - (PI / 2).
Proof.
  intros x Hx.
  pose proof (atan_compl (- x) ltac:(lra)) as H.
  replace (/ - x) with (- / x) in H by (field; lra).
  rewrite !atan_opp in H; lra.
Qed.

Lemma Sv_eq_of_same_sign : forall x y, 0 < x * y ->
  atan x + atan (/ x) = atan y + atan (/ y).
Proof.
  intros x y Hxy.
  assert (Hx : x <> 0) by (intro E; subst x; nra).
  assert (Hy : y <> 0) by (intro E; subst y; nra).
  destruct (Rdichotomy x 0 Hx) as [Hxn | Hxp].
  - assert (Hyn : y < 0)
      by (destruct (Rdichotomy y 0 Hy) as [H | H]; [ exact H | nra ]).
    rewrite (atan_compl_neg x Hxn), (atan_compl_neg y Hyn); reflexivity.
  - assert (Hyp : 0 < y)
      by (destruct (Rdichotomy y 0 Hy) as [H | H]; [ nra | exact H ]).
    rewrite (atan_compl x Hxp), (atan_compl y Hyp); reflexivity.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the eight-atan identity, with signs left free.           *)
(* ----------------------------------------------------------------- *)

Lemma winding_im_sum : forall A B P Q : R,
  A <> 0 -> B <> 0 -> P <> 0 -> Q <> 0 ->
  (0 < A * B \/ 0 < P * Q) ->
    (atan (Q / A) - atan (P / A))
  + (- (atan (B / Q) - atan (A / Q))
     + ((atan (P / B) - atan (Q / B))
        + - (atan (A / P) - atan (B / P)))) = 0.
Proof.
  intros A B P Q HA HB HP HQ Hdisj.
  (* rewrite the four "wrong way round" ratios as reciprocals *)
  replace (A / Q) with (/ (Q / A)) by (field; auto).
  replace (Q / B) with (/ (B / Q)) by (field; auto).
  replace (A / P) with (/ (P / A)) by (field; auto).
  replace (B / P) with (/ (P / B)) by (field; auto).
  destruct Hdisj as [Hab | Hpq].
  - assert (E1 : atan (Q / A) + atan (/ (Q / A))
               = atan (B / Q) + atan (/ (B / Q))).
    { apply Sv_eq_of_same_sign.
      replace (Q / A * (B / Q)) with (A * B / (A * A)) by (field; auto).
      apply Rdiv_lt_0_compat; nra. }
    assert (E2 : atan (P / A) + atan (/ (P / A))
               = atan (P / B) + atan (/ (P / B))).
    { apply Sv_eq_of_same_sign.
      replace (P / A * (P / B)) with (P * P / (A * B)) by (field; auto).
      apply Rdiv_lt_0_compat; nra. }
    lra.
  - assert (E1 : atan (Q / A) + atan (/ (Q / A))
               = atan (P / A) + atan (/ (P / A))).
    { apply Sv_eq_of_same_sign.
      replace (Q / A * (P / A)) with (P * Q / (A * A)) by (field; auto).
      apply Rdiv_lt_0_compat; nra. }
    assert (E2 : atan (B / Q) + atan (/ (B / Q))
               = atan (P / B) + atan (/ (P / B))).
    { apply Sv_eq_of_same_sign.
      replace (B / Q * (P / B)) with (P * Q / (Q * Q)) by (field; auto).
      apply Rdiv_lt_0_compat; nra. }
    lra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- the winding number.                                      *)
(* ----------------------------------------------------------------- *)

Theorem rect_winding_exterior : forall (w : C) (x0 x1 y0 y1 : R),
  x1 - Re w <> 0 -> x0 - Re w <> 0 ->
  y0 - Im w <> 0 -> y1 - Im w <> 0 ->
  (0 < (x1 - Re w) * (x0 - Re w) \/ 0 < (y0 - Im w) * (y1 - Im w)) ->
  forall (Hf1 : Ccont (fun u => Cmul (Cinv (Cminus (seg (mkC x1 y0) (mkC x1 y1) u) w))
                                     (seg' (mkC x1 y0) (mkC x1 y1) u)))
         (Hf2 : Ccont (fun u => Cmul (Cinv (Cminus (seg (mkC x1 y1) (mkC x0 y1) u) w))
                                     (seg' (mkC x1 y1) (mkC x0 y1) u)))
         (Hf3 : Ccont (fun u => Cmul (Cinv (Cminus (seg (mkC x0 y1) (mkC x0 y0) u) w))
                                     (seg' (mkC x0 y1) (mkC x0 y0) u)))
         (Hf4 : Ccont (fun u => Cmul (Cinv (Cminus (seg (mkC x0 y0) (mkC x1 y0) u) w))
                                     (seg' (mkC x0 y0) (mkC x1 y0) u))),
  Cadd (pathint (seg (mkC x1 y0) (mkC x1 y1)) (seg' (mkC x1 y0) (mkC x1 y1))
                (fun z => Cinv (Cminus z w)) Hf1 0 1)
  (Cadd (pathint (seg (mkC x1 y1) (mkC x0 y1)) (seg' (mkC x1 y1) (mkC x0 y1))
                 (fun z => Cinv (Cminus z w)) Hf2 0 1)
  (Cadd (pathint (seg (mkC x0 y1) (mkC x0 y0)) (seg' (mkC x0 y1) (mkC x0 y0))
                 (fun z => Cinv (Cminus z w)) Hf3 0 1)
        (pathint (seg (mkC x0 y0) (mkC x1 y0)) (seg' (mkC x0 y0) (mkC x1 y0))
                 (fun z => Cinv (Cminus z w)) Hf4 0 1)))
  = C0.
Proof.
  intros w x0 x1 y0 y1 HA HB HP HQ Hdisj Hf1 Hf2 Hf3 Hf4.
  rewrite (vseg_winding_at w x1 y0 y1 HA Hf1).
  rewrite (hseg_winding_at w x1 x0 y1 HQ Hf2).
  rewrite (vseg_winding_at w x0 y1 y0 HB Hf3).
  rewrite (hseg_winding_at w x0 x1 y0 HP Hf4).
  unfold Cadd, C0; apply Ceq; cbn [Re Im].
  - (* the ln terms telescope, after commuting the squared sums *)
    rewrite (ln_sq_comm (y1 - Im w) (x1 - Re w)),
            (ln_sq_comm (y0 - Im w) (x1 - Re w)),
            (ln_sq_comm (x0 - Re w) (y1 - Im w)),
            (ln_sq_comm (y0 - Im w) (x0 - Re w)).
    ring.
  - exact (winding_im_sum (x1 - Re w) (x0 - Re w) (y0 - Im w) (y1 - Im w)
             HA HB HP HQ Hdisj).
Qed.

(* the geometric statement: w off the four boundary lines and not
   strictly inside the box contributes nothing *)
Corollary rect_winding_off_box : forall (w : C) (x0 x1 y0 y1 : R),
  x0 < x1 -> y0 < y1 ->
  x1 - Re w <> 0 -> x0 - Re w <> 0 ->
  y0 - Im w <> 0 -> y1 - Im w <> 0 ->
  ~ (x0 < Re w < x1 /\ y0 < Im w < y1) ->
  forall Hf1 Hf2 Hf3 Hf4,
  Cadd (pathint (seg (mkC x1 y0) (mkC x1 y1)) (seg' (mkC x1 y0) (mkC x1 y1))
                (fun z => Cinv (Cminus z w)) Hf1 0 1)
  (Cadd (pathint (seg (mkC x1 y1) (mkC x0 y1)) (seg' (mkC x1 y1) (mkC x0 y1))
                 (fun z => Cinv (Cminus z w)) Hf2 0 1)
  (Cadd (pathint (seg (mkC x0 y1) (mkC x0 y0)) (seg' (mkC x0 y1) (mkC x0 y0))
                 (fun z => Cinv (Cminus z w)) Hf3 0 1)
        (pathint (seg (mkC x0 y0) (mkC x1 y0)) (seg' (mkC x0 y0) (mkC x1 y0))
                 (fun z => Cinv (Cminus z w)) Hf4 0 1)))
  = C0.
Proof.
  intros w x0 x1 y0 y1 Hbx Hby HA HB HP HQ Hout Hf1 Hf2 Hf3 Hf4.
  apply (rect_winding_exterior w x0 x1 y0 y1 HA HB HP HQ).
  (* off the lines, "not inside" forces one coordinate pair to agree in sign *)
  destruct (Rlt_dec (Re w) x0) as [H | H]; [ left; nra | ].
  destruct (Rlt_dec x1 (Re w)) as [H' | H']; [ left; nra | ].
  right.
  destruct (Rlt_dec (Im w) y0) as [K | K]; [ nra | ].
  destruct (Rlt_dec y1 (Im w)) as [K' | K']; [ nra | ].
  exfalso; apply Hout; repeat split; lra.
Qed.

(* A concrete instance, so the orientation and the non-degeneracy
   conditions are pinned rather than merely plausible: the pole at 5
   sits to the right of the box [-1,1]^2 and contributes nothing.
   Contrast RectWindingGen.rect_winding_origin, the same box with the
   pole inside, which gives 2*pi*i. *)
Example winding_pole_right :
  Cadd (pathint (seg (mkC 1 (-1)) (mkC 1 1)) (seg' (mkC 1 (-1)) (mkC 1 1))
                (fun z => Cinv (Cminus z (mkC 5 0)))
                (vseg_wit (mkC 5 0) 1 (-1) 1 ltac:(cbn; lra)) 0 1)
  (Cadd (pathint (seg (mkC 1 1) (mkC (-1) 1)) (seg' (mkC 1 1) (mkC (-1) 1))
                 (fun z => Cinv (Cminus z (mkC 5 0)))
                 (hseg_wit (mkC 5 0) 1 (-1) 1 ltac:(cbn; lra)) 0 1)
  (Cadd (pathint (seg (mkC (-1) 1) (mkC (-1) (-1))) (seg' (mkC (-1) 1) (mkC (-1) (-1)))
                 (fun z => Cinv (Cminus z (mkC 5 0)))
                 (vseg_wit (mkC 5 0) (-1) 1 (-1) ltac:(cbn; lra)) 0 1)
        (pathint (seg (mkC (-1) (-1)) (mkC 1 (-1))) (seg' (mkC (-1) (-1)) (mkC 1 (-1)))
                 (fun z => Cinv (Cminus z (mkC 5 0)))
                 (hseg_wit (mkC 5 0) (-1) 1 (-1) ltac:(cbn; lra)) 0 1)))
  = C0.
Proof.
  apply rect_winding_off_box; cbn [Re Im]; lra.
Qed.

Print Assumptions rect_winding_exterior.
Print Assumptions rect_winding_off_box.

(* ================================================================= *)
(*  END CRectWindingExt.v -- a pole outside the rectangle winds zero.  *)
(* ================================================================= *)

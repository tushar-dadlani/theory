(* ================================================================= *)
(*  CRectNoZero.v  --  Re F > 0 on the boundary ==> NO ZERO inside.   *)
(*                                                                    *)
(*  The three pieces finally meet:                                     *)
(*                                                                    *)
(*    CArgPrincipleFilter  the loop counts the zeros INSIDE the box,   *)
(*                         length (filter insideb l), so the peel list *)
(*                         may have elements elsewhere;                *)
(*    CTurnLock            Re F > 0 along an edge pins its turning to  *)
(*                         a difference of argseed;                    *)
(*    CRectStretch         those four differences telescope to 0.      *)
(*                                                                    *)
(*  Hence 2*pi*(zeros inside) = 0, so there are none -- and with a     *)
(*  completeness hypothesis for l on the box, no zero of F at all:     *)
(*                                                                    *)
(*    rect_no_zero : Re F > 0 on all four edges                        *)
(*                   ==> forall z, Inside z -> F z <> C0.              *)
(*                                                                    *)
(*  Compare CSquareNoZero.square_no_zero, which clears a square only   *)
(*  when 4*M*r < |f z0|: a derivative bound AND a tight enclosure over *)
(*  the interior, so the box must be small.  Here nothing is asked of  *)
(*  the interior and nothing bounds the size of the box; only the SIGN *)
(*  of Re F on the boundary.                                           *)
(*                                                                    *)
(*  It proves ABSENCE only.  A boundary along which Re F changes sign  *)
(*  yields nothing -- in particular not that a zero exists.            *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis Lra Lia List.
Require Import ComplexField Cmodulus Holomorphic CDeriv CIntegral2 CSegInt
        CPathIntegral CPrimConv JensenMultiZero
        CArgSeed CPathLift CArgPath CPolarPath CArgPathInt
        CArgPrincipleRect CRectTurning CTurnLock CRectStretch
        CRectWindingExt CArgPrincipleFilter.
Import ListNotations.
Open Scope R_scope.

Lemma insideb_of_inside : forall x0 x1 y0 y1 w,
  Inside x0 x1 y0 y1 w -> insideb x0 x1 y0 y1 w = true.
Proof.
  intros x0 x1 y0 y1 w [[Ha Hb] [Hc Hd]]; unfold insideb.
  destruct (Rlt_dec x0 (Re w)); destruct (Rlt_dec (Re w) x1);
  destruct (Rlt_dec y0 (Im w)); destruct (Rlt_dec (Im w) y1);
    cbn; try reflexivity; lra.
Qed.

Section NoZero.

Variables (U : C -> Prop) (F G Fd Gd h : C -> C) (l : list C).

Hypothesis Hcont : CcontC h.
Hypothesis HU  : Convex U.
Hypothesis HO  : Open U.
Hypothesis Hfac : forall u, F u = Cmul (prodfac l u) (G u).
Hypothesis HFdU : forall z, U z -> is_Cderiv F z (Fd z).
Hypothesis HGdU : forall z, U z -> is_Cderiv G z (Gd z).
Hypothesis HGne : forall z, U z -> G z <> C0.
Hypothesis Hhol : forall z, U z -> exists d, is_Cderiv h z d.
Hypothesis Hhag : forall z, U z -> h z = Cmul (Gd z) (Cinv (G z)).

Variables (x0 x1 y0 y1 : R).
Hypothesis Hbx : x0 < x1.
Hypothesis Hby : y0 < y1.

Let RA : C := mkC x1 y0.
Let RB : C := mkC x1 y1.
Let RD : C := mkC x0 y1.
Let RE : C := mkC x0 y0.

Hypothesis HUA : U RA.
Hypothesis HUB : U RB.
Hypothesis HUD : U RD.
Hypothesis HUE : U RE.

(* no zero on any of the four boundary lines -- replaces the old
   "every element of l is inside the box" *)
Hypothesis Hoff : forall w, In w l -> OffLines x0 x1 y0 y1 w.

Lemma edgeU : forall (P Q : C), U P -> U Q ->
  forall u, 0 <= u <= 1 -> U (seg P Q u).
Proof. intros P Q HP HQ u Hu; exact (HU P Q HP HQ u Hu). Qed.

Lemma edgeFd : forall (P Q : C), U P -> U Q ->
  forall u, 0 <= u <= 1 -> is_Cderiv F (seg P Q u) (Fd (seg P Q u)).
Proof. intros P Q HP HQ u Hu; apply HFdU, edgeU; assumption. Qed.

(* F misses zero on each edge: G does on U, and no element of l is on
   an edge because none is even on the LINES *)
Lemma edgeFne_AB : forall u, 0 <= u <= 1 -> F (seg RA RB u) <> C0.
Proof.
  intros u Hu; rewrite Hfac; apply Cmul_ne0.
  - apply prodfac_ne0_gen; intros w Hw;
    exact (proj1 (offlines_edge_ne x0 x1 y0 y1 w (Hoff w Hw) u)).
  - apply HGne, edgeU; assumption.
Qed.

Lemma edgeFne_BD : forall u, 0 <= u <= 1 -> F (seg RB RD u) <> C0.
Proof.
  intros u Hu; rewrite Hfac; apply Cmul_ne0.
  - apply prodfac_ne0_gen; intros w Hw;
    exact (proj1 (proj2 (offlines_edge_ne x0 x1 y0 y1 w (Hoff w Hw) u))).
  - apply HGne, edgeU; assumption.
Qed.

Lemma edgeFne_DE : forall u, 0 <= u <= 1 -> F (seg RD RE u) <> C0.
Proof.
  intros u Hu; rewrite Hfac; apply Cmul_ne0.
  - apply prodfac_ne0_gen; intros w Hw;
    exact (proj1 (proj2 (proj2
             (offlines_edge_ne x0 x1 y0 y1 w (Hoff w Hw) u)))).
  - apply HGne, edgeU; assumption.
Qed.

Lemma edgeFne_EA : forall u, 0 <= u <= 1 -> F (seg RE RA u) <> C0.
Proof.
  intros u Hu; rewrite Hfac; apply Cmul_ne0.
  - apply prodfac_ne0_gen; intros w Hw;
    exact (proj2 (proj2 (proj2
             (offlines_edge_ne x0 x1 y0 y1 w (Hoff w Hw) u)))).
  - apply HGne, edgeU; assumption.
Qed.

Variables
  (M1 : Ccont (fun u => Cmul (Cmul (Fd (seg RA RB u)) (Cinv (F (seg RA RB u))))
                             (seg' RA RB u)))
  (M2 : Ccont (fun u => Cmul (Cmul (Fd (seg RB RD u)) (Cinv (F (seg RB RD u))))
                             (seg' RB RD u)))
  (M3 : Ccont (fun u => Cmul (Cmul (Fd (seg RD RE u)) (Cinv (F (seg RD RE u))))
                             (seg' RD RE u)))
  (M4 : Ccont (fun u => Cmul (Cmul (Fd (seg RE RA u)) (Cinv (F (seg RE RA u))))
                             (seg' RE RA u))).

(* ----------------------------------------------------------------- *)
(*  The filtered turning count.                                        *)
(* ----------------------------------------------------------------- *)

Lemma rect_split_filter :
  Cadd (mkC (ln (Cmod (F RB)) - ln (Cmod (F RA))) (eturn F Fd RA RB M1))
  (Cadd (mkC (ln (Cmod (F RD)) - ln (Cmod (F RB))) (eturn F Fd RB RD M2))
  (Cadd (mkC (ln (Cmod (F RE)) - ln (Cmod (F RD))) (eturn F Fd RD RE M3))
        (mkC (ln (Cmod (F RA)) - ln (Cmod (F RE))) (eturn F Fd RE RA M4))))
  = Cmul (RtoC (INR (length (filter (insideb x0 x1 y0 y1) l)))) (mkC 0 (2 * PI)).
Proof.
  rewrite <- (edge_int F Fd RA RB (edgeFd RA RB HUA HUB) edgeFne_AB M1),
          <- (edge_int F Fd RB RD (edgeFd RB RD HUB HUD) edgeFne_BD M2),
          <- (edge_int F Fd RD RE (edgeFd RD RE HUD HUE) edgeFne_DE M3),
          <- (edge_int F Fd RE RA (edgeFd RE RA HUE HUA) edgeFne_EA M4).
  exact (arg_principle_rect_filter x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont
           HU HO HUA HUB HUD HUE Hfac HFdU HGdU HGne Hhol Hhag Hoff
           M1 M2 M3 M4).
Qed.

Theorem rect_turning_count_filter :
    eturn F Fd RA RB M1 + eturn F Fd RB RD M2
  + eturn F Fd RD RE M3 + eturn F Fd RE RA M4
  = 2 * PI * INR (length (filter (insideb x0 x1 y0 y1) l)).
Proof.
  pose proof (proj1 (count_eq_phase
    (length (filter (insideb x0 x1 y0 y1) l)) _ _ _ _ _ _ _ _
    rect_split_filter)) as H; lra.
Qed.

(* ----------------------------------------------------------------- *)
(*  The half-plane on the boundary, and the conclusion.                *)
(* ----------------------------------------------------------------- *)

Hypothesis Hp1 : forall u, 0 <= u <= 1 -> 0 < Re (F (seg RA RB u)).
Hypothesis Hp2 : forall u, 0 <= u <= 1 -> 0 < Re (F (seg RB RD u)).
Hypothesis Hp3 : forall u, 0 <= u <= 1 -> 0 < Re (F (seg RD RE u)).
Hypothesis Hp4 : forall u, 0 <= u <= 1 -> 0 < Re (F (seg RE RA u)).

Theorem rect_filter_empty : filter (insideb x0 x1 y0 y1) l = nil.
Proof.
  pose proof rect_turning_count_filter as Hc.
  unfold RA, RB, RD, RE in Hc.
  rewrite (rect_no_winding U F Fd HU HFdU x0 x1 y0 y1 HUA HUB HUD HUE
             Hp1 Hp2 Hp3 Hp4 M1 M2 M3 M4) in Hc.
  apply length_zero_iff_nil, INR_eq.
  pose proof PI_RGT_0; simpl; nra.
Qed.

(* no element of the peel list is inside the box *)
Corollary rect_no_listed_zero : forall z, Inside x0 x1 y0 y1 z -> ~ In z l.
Proof.
  intros z Hz Hin.
  assert (Hf : In z (filter (insideb x0 x1 y0 y1) l))
    by (apply filter_In; split;
        [ exact Hin | exact (insideb_of_inside x0 x1 y0 y1 z Hz) ]).
  rewrite rect_filter_empty in Hf; exact Hf.
Qed.

(* and with l complete on the box, F has no zero there at all *)
Hypothesis Hcomplete : forall z, Inside x0 x1 y0 y1 z -> F z = C0 -> In z l.

Theorem rect_no_zero : forall z, Inside x0 x1 y0 y1 z -> F z <> C0.
Proof.
  intros z Hz Hc.
  exact (rect_no_listed_zero z Hz (Hcomplete z Hz Hc)).
Qed.

End NoZero.

(* ================================================================= *)
(*  DEFORMATION, NOW BOTH WAYS.                                        *)
(*                                                                    *)
(*  CRectStretch.rect_turn_stretch could only push a box OUTWARD: it   *)
(*  went through arg_principle_rect, which demanded every element of l *)
(*  be inside, so shrinking past a zero broke the hypothesis.  With    *)
(*  the filtered count both boxes are legal, and the turnings agree    *)
(*  exactly when the boxes enclose the same number of listed zeros --  *)
(*  no containment required, and the two boxes need not be nested.     *)
(* ================================================================= *)

(* the Ccont witness every edge integral needs, named so the statement
   below stays readable *)
Definition EdgeCont (F Fd : C -> C) (P Q : C) : Prop :=
  Ccont (fun u => Cmul (Cmul (Fd (seg P Q u)) (Cinv (F (seg P Q u))))
                       (seg' P Q u)).

Theorem rect_turn_deform :
  forall (U : C -> Prop) (F G Fd Gd h : C -> C) (l : list C) (Hcont : CcontC h)
    (HU : Convex U) (HO : Open U)
    (Hfac : forall u, F u = Cmul (prodfac l u) (G u))
    (HFdU : forall z, U z -> is_Cderiv F z (Fd z))
    (HGdU : forall z, U z -> is_Cderiv G z (Gd z))
    (HGne : forall z, U z -> G z <> C0)
    (Hhol : forall z, U z -> exists d, is_Cderiv h z d)
    (Hhag : forall z, U z -> h z = Cmul (Gd z) (Cinv (G z)))
    (x0 x1 y0 y1 x0' x1' y0' y1' : R)
    (Hbx : x0 < x1) (Hby : y0 < y1) (Hbx' : x0' < x1') (Hby' : y0' < y1')
    (HUA : U (mkC x1 y0)) (HUB : U (mkC x1 y1))
    (HUD : U (mkC x0 y1)) (HUE : U (mkC x0 y0))
    (HUA' : U (mkC x1' y0')) (HUB' : U (mkC x1' y1'))
    (HUD' : U (mkC x0' y1')) (HUE' : U (mkC x0' y0'))
    (Hoff  : forall w, In w l -> OffLines x0 x1 y0 y1 w)
    (Hoff' : forall w, In w l -> OffLines x0' x1' y0' y1' w)
    (M1 : EdgeCont F Fd (mkC x1 y0) (mkC x1 y1))
    (M2 : EdgeCont F Fd (mkC x1 y1) (mkC x0 y1))
    (M3 : EdgeCont F Fd (mkC x0 y1) (mkC x0 y0))
    (M4 : EdgeCont F Fd (mkC x0 y0) (mkC x1 y0))
    (N1 : EdgeCont F Fd (mkC x1' y0') (mkC x1' y1'))
    (N2 : EdgeCont F Fd (mkC x1' y1') (mkC x0' y1'))
    (N3 : EdgeCont F Fd (mkC x0' y1') (mkC x0' y0'))
    (N4 : EdgeCont F Fd (mkC x0' y0') (mkC x1' y0')),
  length (filter (insideb x0 x1 y0 y1) l)
    = length (filter (insideb x0' x1' y0' y1') l) ->
    eturn F Fd (mkC x1 y0) (mkC x1 y1) M1 + eturn F Fd (mkC x1 y1) (mkC x0 y1) M2
  + eturn F Fd (mkC x0 y1) (mkC x0 y0) M3 + eturn F Fd (mkC x0 y0) (mkC x1 y0) M4
  =   eturn F Fd (mkC x1' y0') (mkC x1' y1') N1
    + eturn F Fd (mkC x1' y1') (mkC x0' y1') N2
    + eturn F Fd (mkC x0' y1') (mkC x0' y0') N3
    + eturn F Fd (mkC x0' y0') (mkC x1' y0') N4.
Proof.
  intros U F G Fd Gd h l Hcont HU HO Hfac HFdU HGdU HGne Hhol Hhag
         x0 x1 y0 y1 x0' x1' y0' y1' Hbx Hby Hbx' Hby'
         HUA HUB HUD HUE HUA' HUB' HUD' HUE' Hoff Hoff'
         M1 M2 M3 M4 N1 N2 N3 N4 Hcount.
  rewrite (rect_turning_count_filter U F G Fd Gd h l Hcont HU HO Hfac HFdU
             HGdU HGne Hhol Hhag x0 x1 y0 y1 Hbx Hby HUA HUB HUD HUE Hoff
             M1 M2 M3 M4).
  rewrite (rect_turning_count_filter U F G Fd Gd h l Hcont HU HO Hfac HFdU
             HGdU HGne Hhol Hhag x0' x1' y0' y1' Hbx' Hby' HUA' HUB' HUD' HUE'
             Hoff' N1 N2 N3 N4).
  rewrite Hcount; reflexivity.
Qed.

Print Assumptions rect_turning_count_filter.
Print Assumptions rect_filter_empty.
Print Assumptions rect_no_zero.

(* ================================================================= *)
(*  END CRectNoZero.v -- a sign on the boundary clears the whole box.  *)
(* ================================================================= *)

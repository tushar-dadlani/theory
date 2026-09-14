(* ================================================================= *)
(*  CRectStretch.v  --  the winding path is stretchable, and a        *)
(*                      half-plane on the boundary forbids winding.   *)
(*                                                                    *)
(*  Two facts about CRectTurning.rect_turning_count.                  *)
(*                                                                    *)
(*  (a) STRETCH.  Two rectangles enclosing the same zeros have the     *)
(*      SAME total turning, because both sides are 2*pi*(length l).    *)
(*      So the contour may be pushed outward freely -- put an edge     *)
(*      wherever it is cheapest to certify.                            *)
(*                                                                    *)
(*      Outward only.  arg_principle_rect demands that EVERY element   *)
(*      of l lie inside the box, and inner-inside implies outer-inside *)
(*      but not the reverse.  There is no filtered form of the         *)
(*      argument principle (count = length (filter Inside l)) and no   *)
(*      exterior-point winding lemma in general position, so the band  *)
(*      stretches out at will but snags on a zero when pulled in.      *)
(*                                                                    *)
(*  (b) NO WINDING.  If Re F > 0 on all four edges then CTurnLock      *)
(*      pins each edge turning to argseed (F end) - argseed (F start), *)
(*      and round the rectangle those telescope to 0.  Hence           *)
(*      2*pi*(length l) = 0 and the list is empty.                     *)
(*                                                                    *)
(*  (b) is a zero-exclusion criterion of a different KIND from         *)
(*  CSquareNoZero.square_no_zero.  That one needs 4*M*r < |f z0|: a    *)
(*  derivative bound and a tight enclosure over the interior, which    *)
(*  forces small boxes.  This one needs only the SIGN of Re F, on the  *)
(*  boundary, with no constraint on the size of the box.               *)
(*                                                                    *)
(*  It proves ABSENCE only.  A boundary on which Re F changes sign     *)
(*  says nothing -- not that there is a zero.                          *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis Ratan Lra Lia List FunctionalExtensionality.
Require Import ComplexField Cmodulus Holomorphic CDeriv CIntegral2 CSegInt
        CPathIntegral CPrimConv JensenMultiZero
        CArgSeed CPathLift CArgPath CPolarPath CArgPathInt
        CArgPrincipleRect CRectTurning CTurnLock
        EulerFormula CexpFull CexpfDeriv PhiThreeFourOne CPrimitive.
Import ListNotations.
Open Scope R_scope.

(* ================================================================= *)
(*  ONE EDGE: positivity of Re F pins the turning to a seed difference.*)
(* ================================================================= *)

Section EdgeLock.

Variables (F Fd : C -> C) (P Q : C).

Hypothesis HFd  : forall u, 0 <= u <= 1 -> is_Cderiv F (seg P Q u) (Fd (seg P Q u)).
Hypothesis HRe  : forall u, 0 <= u <= 1 -> 0 < Re (F (seg P Q u)).

Variable M : Ccont (fun u =>
  Cmul (Cmul (Fd (seg P Q u)) (Cinv (F (seg P Q u)))) (seg' P Q u)).

(* positivity already gives non-vanishing, so Hne need not be assumed *)
Lemma edge_ne_of_pos : forall u, 0 <= u <= 1 -> F (seg P Q u) <> C0.
Proof.
  intros u Hu Hc; pose proof (HRe u Hu) as Hp; rewrite Hc in Hp; cbn in Hp; lra.
Qed.

Theorem edge_turn_seed : eturn F Fd P Q M = argseed (F Q) - argseed (F P).
Proof.
  unfold eturn, eph.
  rewrite (turn_is_seed_diff F Fd (seg P Q) (seg' P Q) 0 1 Rle_0_1'
             (seg_dR' P Q) (seg_dI' P Q) HFd edge_ne_of_pos
             (Hq1e F Fd P Q M) (Hq2e F Fd P Q M) HRe).
  rewrite seg_0, seg_1; reflexivity.
Qed.

End EdgeLock.

(* ================================================================= *)
(*  THE RECTANGLE.                                                     *)
(* ================================================================= *)

Section Stretch.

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

(* ----------------------------------------------------------------- *)
(*  (a) STRETCHING OUTWARD.                                            *)
(* ----------------------------------------------------------------- *)

Lemma Inside_stretch : forall x0 x1 y0 y1 x0' x1' y0' y1' w,
  x0' <= x0 -> x1 <= x1' -> y0' <= y0 -> y1 <= y1' ->
  Inside x0 x1 y0 y1 w -> Inside x0' x1' y0' y1' w.
Proof.
  intros x0 x1 y0 y1 x0' x1' y0' y1' w H1 H2 H3 H4 [[Ha Hb] [Hc Hd]].
  repeat split; lra.
Qed.

(* both rectangles report the same integer, so the same total turning *)
Theorem rect_turn_stretch :
  forall x0 x1 y0 y1 x0' x1' y0' y1',
  x0' <= x0 -> x1 <= x1' -> y0' <= y0 -> y1 <= y1' ->
  U (mkC x1 y0) -> U (mkC x1 y1) -> U (mkC x0 y1) -> U (mkC x0 y0) ->
  U (mkC x1' y0') -> U (mkC x1' y1') -> U (mkC x0' y1') -> U (mkC x0' y0') ->
  (forall w, In w l -> Inside x0 x1 y0 y1 w) ->
  forall M1 M2 M3 M4 N1 N2 N3 N4,
    eturn F Fd (mkC x1 y0) (mkC x1 y1) M1
  + eturn F Fd (mkC x1 y1) (mkC x0 y1) M2
  + eturn F Fd (mkC x0 y1) (mkC x0 y0) M3
  + eturn F Fd (mkC x0 y0) (mkC x1 y0) M4
  =   eturn F Fd (mkC x1' y0') (mkC x1' y1') N1
    + eturn F Fd (mkC x1' y1') (mkC x0' y1') N2
    + eturn F Fd (mkC x0' y1') (mkC x0' y0') N3
    + eturn F Fd (mkC x0' y0') (mkC x1' y0') N4.
Proof.
  intros x0 x1 y0 y1 x0' x1' y0' y1' H1 H2 H3 H4
         Ua Ub Ud Ue Ua' Ub' Ud' Ue' Hin M1 M2 M3 M4 N1 N2 N3 N4.
  rewrite (rect_turning_count x0 x1 y0 y1 U F G Fd Gd h l Hcont HU HO
             Ua Ub Ud Ue Hfac HFdU HGdU HGne Hhol Hhag Hin M1 M2 M3 M4).
  rewrite (rect_turning_count x0' x1' y0' y1' U F G Fd Gd h l Hcont HU HO
             Ua' Ub' Ud' Ue' Hfac HFdU HGdU HGne Hhol Hhag
             (fun w Hw => Inside_stretch x0 x1 y0 y1 x0' x1' y0' y1' w
                            H1 H2 H3 H4 (Hin w Hw)) N1 N2 N3 N4).
  reflexivity.
Qed.

(* ----------------------------------------------------------------- *)
(*  (b) A HALF-PLANE ON THE BOUNDARY FORBIDS WINDING.                  *)
(* ----------------------------------------------------------------- *)

Section NoWind.

Variables (x0 x1 y0 y1 : R).

Let RA : C := mkC x1 y0.
Let RB : C := mkC x1 y1.
Let RD : C := mkC x0 y1.
Let RE : C := mkC x0 y0.

Hypothesis HUA : U RA.
Hypothesis HUB : U RB.
Hypothesis HUD : U RD.
Hypothesis HUE : U RE.
Hypothesis Hin : forall w, In w l -> Inside x0 x1 y0 y1 w.

Hypothesis Hp1 : forall u, 0 <= u <= 1 -> 0 < Re (F (seg RA RB u)).
Hypothesis Hp2 : forall u, 0 <= u <= 1 -> 0 < Re (F (seg RB RD u)).
Hypothesis Hp3 : forall u, 0 <= u <= 1 -> 0 < Re (F (seg RD RE u)).
Hypothesis Hp4 : forall u, 0 <= u <= 1 -> 0 < Re (F (seg RE RA u)).

Variables
  (M1 : Ccont (fun u => Cmul (Cmul (Fd (seg RA RB u)) (Cinv (F (seg RA RB u))))
                             (seg' RA RB u)))
  (M2 : Ccont (fun u => Cmul (Cmul (Fd (seg RB RD u)) (Cinv (F (seg RB RD u))))
                             (seg' RB RD u)))
  (M3 : Ccont (fun u => Cmul (Cmul (Fd (seg RD RE u)) (Cinv (F (seg RD RE u))))
                             (seg' RD RE u)))
  (M4 : Ccont (fun u => Cmul (Cmul (Fd (seg RE RA u)) (Cinv (F (seg RE RA u))))
                             (seg' RE RA u))).

Lemma edge_in_U' : forall (P Q : C), U P -> U Q ->
  forall u, 0 <= u <= 1 -> U (seg P Q u).
Proof. intros P Q HP HQ u Hu; exact (HU P Q HP HQ u Hu). Qed.

Lemma edge_Fd' : forall (P Q : C), U P -> U Q ->
  forall u, 0 <= u <= 1 -> is_Cderiv F (seg P Q u) (Fd (seg P Q u)).
Proof. intros P Q HP HQ u Hu; apply HFdU, edge_in_U'; assumption. Qed.

(* the four turnings telescope round the corners A -> B -> D -> E -> A.
   The order is arg_principle_rect's, NOT intuition's -- a transposed
   corner would still telescope while flipping the orientation. *)
Theorem rect_no_winding :
    eturn F Fd RA RB M1 + eturn F Fd RB RD M2
  + eturn F Fd RD RE M3 + eturn F Fd RE RA M4 = 0.
Proof.
  rewrite (edge_turn_seed F Fd RA RB (edge_Fd' RA RB HUA HUB) Hp1 M1),
          (edge_turn_seed F Fd RB RD (edge_Fd' RB RD HUB HUD) Hp2 M2),
          (edge_turn_seed F Fd RD RE (edge_Fd' RD RE HUD HUE) Hp3 M3),
          (edge_turn_seed F Fd RE RA (edge_Fd' RE RA HUE HUA) Hp4 M4).
  ring.
Qed.

(* hence the count is zero *)
Corollary rect_empty_list : l = nil.
Proof.
  pose proof (rect_turning_count x0 x1 y0 y1 U F G Fd Gd h l Hcont HU HO
                HUA HUB HUD HUE Hfac HFdU HGdU HGne Hhol Hhag Hin
                M1 M2 M3 M4) as Hc.
  pose proof rect_no_winding as Hw; unfold RA, RB, RD, RE in Hw.
  rewrite Hw in Hc.
  assert (Hz : INR (length l) = 0)
    by (pose proof PI_RGT_0; nra).
  apply length_zero_iff_nil.
  apply INR_eq; rewrite Hz; reflexivity.
Qed.

End NoWind.

(* the contrapositive -- the form a caller actually uses *)
Corollary rect_zero_forces_sign_change :
  forall x0 x1 y0 y1,
  U (mkC x1 y0) -> U (mkC x1 y1) -> U (mkC x0 y1) -> U (mkC x0 y0) ->
  (forall w, In w l -> Inside x0 x1 y0 y1 w) ->
  forall
    (M1 : Ccont (fun u => Cmul (Cmul (Fd (seg (mkC x1 y0) (mkC x1 y1) u))
                                     (Cinv (F (seg (mkC x1 y0) (mkC x1 y1) u))))
                               (seg' (mkC x1 y0) (mkC x1 y1) u)))
    (M2 : Ccont (fun u => Cmul (Cmul (Fd (seg (mkC x1 y1) (mkC x0 y1) u))
                                     (Cinv (F (seg (mkC x1 y1) (mkC x0 y1) u))))
                               (seg' (mkC x1 y1) (mkC x0 y1) u)))
    (M3 : Ccont (fun u => Cmul (Cmul (Fd (seg (mkC x0 y1) (mkC x0 y0) u))
                                     (Cinv (F (seg (mkC x0 y1) (mkC x0 y0) u))))
                               (seg' (mkC x0 y1) (mkC x0 y0) u)))
    (M4 : Ccont (fun u => Cmul (Cmul (Fd (seg (mkC x0 y0) (mkC x1 y0) u))
                                     (Cinv (F (seg (mkC x0 y0) (mkC x1 y0) u))))
                               (seg' (mkC x0 y0) (mkC x1 y0) u))),
  l <> nil ->
  ~ ((forall u, 0 <= u <= 1 -> 0 < Re (F (seg (mkC x1 y0) (mkC x1 y1) u)))
     /\ (forall u, 0 <= u <= 1 -> 0 < Re (F (seg (mkC x1 y1) (mkC x0 y1) u)))
     /\ (forall u, 0 <= u <= 1 -> 0 < Re (F (seg (mkC x0 y1) (mkC x0 y0) u)))
     /\ (forall u, 0 <= u <= 1 -> 0 < Re (F (seg (mkC x0 y0) (mkC x1 y0) u)))).
Proof.
  intros x0 x1 y0 y1 Ua Ub Ud Ue Hin M1 M2 M3 M4 Hne [H1 [H2 [H3 H4]]].
  apply Hne.
  exact (rect_empty_list x0 x1 y0 y1 Ua Ub Ud Ue Hin H1 H2 H3 H4 M1 M2 M3 M4).
Qed.

End Stretch.

(* ================================================================= *)
(*  NON-VACUITY.                                                       *)
(*                                                                    *)
(*  A criterion whose hypotheses cannot all hold at once would compile *)
(*  perfectly and mean nothing.  So instantiate the whole of           *)
(*  rect_empty_list on a concrete NON-CONSTANT function with no zeros: *)
(*                                                                    *)
(*      F = Fd = G = Gd = Cexpf,   h = 1,   l = nil,   U = everything, *)
(*      the box [-1,1] x [-1,1].                                       *)
(*                                                                    *)
(*  Re (exp z) = e^(Re z) cos (Im z), and every point of that box has  *)
(*  |Im| <= 1 < 3/2 < pi/2 (Ratan.PI2_3_2), so Re F > 0 on all four    *)
(*  edges.  exp is its own derivative and never vanishes, and its      *)
(*  log-derivative is the constant 1, which is what keeps the global   *)
(*  CcontC h hypothesis satisfiable -- a non-constant cofactor would   *)
(*  need 1/G continuous on ALL of C, which it is not.                  *)
(* ================================================================= *)

Lemma Im_seg : forall P Q u, Im (seg P Q u) = Im P + u * (Im Q - Im P).
Proof.
  intros P Q u; unfold seg, Cadd, Cmul, Cminus, Copp, RtoC; cbn [Re Im]; ring.
Qed.

Lemma Re_Cexpf_pos : forall w, -1 <= Im w <= 1 -> 0 < Re (Cexpf w).
Proof.
  intros w Hw; rewrite Re_Cexpf.
  pose proof PI2_3_2 as HP.
  apply Rmult_lt_0_compat; [ apply exp_pos | apply cos_gt_0; lra ].
Qed.

Lemma Mwit : forall P Q, Ccont (fun u =>
  Cmul (Cmul (Cexpf (seg P Q u)) (Cinv (Cexpf (seg P Q u)))) (seg' P Q u)).
Proof.
  intros P Q.
  assert (Heq : (fun u => Cmul (Cmul (Cexpf (seg P Q u))
                                     (Cinv (Cexpf (seg P Q u))))
                               (seg' P Q u))
              = (fun _ : R => Cminus Q P)).
  { apply functional_extensionality; intro u.
    assert (K : Cmul (Cexpf (seg P Q u)) (Cinv (Cexpf (seg P Q u))) = C1)
      by (rewrite <- (Cinv_l (Cexpf (seg P Q u)) (Cexpf_ne0 _)); ring).
    rewrite K; unfold seg'; ring. }
  rewrite Heq; apply Ccont_const.
Qed.

Example exp_box_hypotheses_hold : @nil C = nil.
Proof.
  apply (rect_empty_list (fun _ => True) Cexpf Cexpf Cexpf Cexpf
           (fun _ => C1) nil
           (CcontC_const C1)
           (fun a b _ _ s _ => I)                            (* Convex *)
           (fun z _ => ex_intro _ 1 (conj Rlt_0_1 (fun w _ => I)))  (* Open *)
           (fun u => ltac:(simpl prodfac; ring))             (* Hfac *)
           (fun z _ => Cexpf_deriv z)
           (fun z _ => Cexpf_deriv z)
           (fun z _ => Cexpf_ne0 z)
           (fun z _ => ex_intro _ C0 (Cderiv_const C1 z))
           (fun z _ => ltac:(rewrite <- (Cinv_l (Cexpf z) (Cexpf_ne0 z)); ring))
           (-1) 1 (-1) 1 I I I I
           (fun w Hw => match Hw with end));
  try (intros u Hu; apply Re_Cexpf_pos; rewrite Im_seg; cbn [Im]; lra);
  apply Mwit.
Qed.

(* The sharper form: a genuine numeric claim, not just "the hypotheses
   elaborate".  The total turning of exp around the boundary of the box
   [-1,1]^2 -- a sum of four Riemann integrals of Im (exp'/exp . seg') --
   is exactly 0.  Which is right: exp has no zeros to wind around. *)
Example exp_box_turning_zero :
    eturn Cexpf Cexpf (mkC 1 (-1))    (mkC 1 1)       (Mwit _ _)
  + eturn Cexpf Cexpf (mkC 1 1)       (mkC (-1) 1)    (Mwit _ _)
  + eturn Cexpf Cexpf (mkC (-1) 1)    (mkC (-1) (-1)) (Mwit _ _)
  + eturn Cexpf Cexpf (mkC (-1) (-1)) (mkC 1 (-1))    (Mwit _ _) = 0.
Proof.
  apply (rect_no_winding (fun _ => True) Cexpf Cexpf
           (fun a b _ _ s _ => I)
           (fun z _ => Cexpf_deriv z)
           (-1) 1 (-1) 1 I I I I);
  intros u Hu; apply Re_Cexpf_pos; rewrite Im_seg; cbn [Im]; lra.
Qed.

Print Assumptions edge_turn_seed.
Print Assumptions rect_turn_stretch.
Print Assumptions rect_no_winding.
Print Assumptions rect_empty_list.

(* ================================================================= *)
(*  END CRectStretch.v -- stretch the box until Re F > 0 on its        *)
(*  boundary, and the band cannot wind, so there is nothing inside.    *)
(* ================================================================= *)

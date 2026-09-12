(* ================================================================= *)
(*  CRectTurning.v  --  the zero count of a rectangle IS a sum of     *)
(*                      four real turnings.                            *)
(*                                                                    *)
(*  CArgPrincipleRect.arg_principle_rect already turns counting zeros  *)
(*  into evaluating four contour integrals.  CArgPathInt turns one     *)
(*  such integral into a log-modulus change plus a constructed phase   *)
(*  change.  Putting them together:                                    *)
(*                                                                    *)
(*      turn A B + turn B D + turn D E + turn E A = 2*pi*(length l)    *)
(*                                                                    *)
(*  where each `turn P Q` is the increment of an honest real function  *)
(*  -- a Riemann integral of Im (F'/F . seg') over [0,1] -- and the    *)
(*  right side counts the zeros strictly inside the rectangle.         *)
(*                                                                    *)
(*  The branch choice does not appear.  eturn is a DIFFERENCE of phfun *)
(*  at 1 and at 0, and phfun's seed argseed (F P) is an additive       *)
(*  constant, so it cancels.  An arbitrary decision at one point       *)
(*  cannot, and does not, move the count.                              *)
(*                                                                    *)
(*  Companion fact, proved rather than assumed: the four log-moduli    *)
(*  telescope round the rectangle and sum to 0 (rect_logmod_zero).     *)
(*                                                                    *)
(*  What is NOT here: any bound on an individual turning.  That is the *)
(*  analytic content of S(T), and it is the next thing, not this.      *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis Lra Lia List FunctionalExtensionality.
Require Import ComplexField Cmodulus Holomorphic CDeriv CIntegral2 CSegInt
        CPathIntegral CPathFTC CPrimConv JensenMultiZero
        CArgSeed CPathLift CArgPath CPolarPath CArgPathInt CArgPrincipleRect.
Import ListNotations.
Open Scope R_scope.

Lemma Rle_0_1' : (0:R) <= 1. Proof. lra. Qed.

(* prodfac vanishes only at its own roots -- the general form of
   JensenMultiZero.prodfac_arc_ne0, which is stated for arcs only *)
Lemma prodfac_ne0_gen : forall (l : list C) (z : C),
  (forall w, In w l -> Cminus z w <> C0) -> prodfac l z <> C0.
Proof.
  induction l as [ | r l' IH ]; intros z H; simpl.
  - intro Hc; apply (f_equal Re) in Hc; cbn in Hc; lra.
  - apply Cmul_ne0.
    + apply H; left; reflexivity.
    + apply IH; intros w Hw; apply H; right; exact Hw.
Qed.

(* ================================================================= *)
(*  ONE EDGE.                                                          *)
(* ================================================================= *)

Section Edge.

Variables (F Fd : C -> C) (P Q : C).

Hypothesis HFd  : forall u, 0 <= u <= 1 -> is_Cderiv F (seg P Q u) (Fd (seg P Q u)).
Hypothesis HFne : forall u, 0 <= u <= 1 -> F (seg P Q u) <> C0.

Variable M : Ccont (fun u =>
  Cmul (Cmul (Fd (seg P Q u)) (Cinv (F (seg P Q u)))) (seg' P Q u)).

(* a segment is affine, so its components differentiate to seg' *)
Lemma seg_dR : forall u,
  derivable_pt_lim (fun s => Re (seg P Q s)) u (Re (seg' P Q u)).
Proof.
  intro u.
  assert (Heq : (fun s => Re (seg P Q s))
              = (fun s => Re P + (Re Q - Re P) * s)).
  { apply functional_extensionality; intro s;
    unfold seg, Cadd, Cmul, Cminus, Copp, RtoC; cbn [Re Im]; ring. }
  rewrite Heq.
  replace (Re (seg' P Q u)) with (0 + (0 * u + (Re Q - Re P) * 1))
    by (unfold seg', Cminus, Copp; cbn [Re Im]; ring).
  apply derivable_pt_lim_plus; [ apply derivable_pt_lim_const | ].
  apply (derivable_pt_lim_mult (fun _ => Re Q - Re P) (fun s => s) u 0 1);
    [ apply derivable_pt_lim_const | apply derivable_pt_lim_id ].
Qed.

Lemma seg_dI : forall u,
  derivable_pt_lim (fun s => Im (seg P Q s)) u (Im (seg' P Q u)).
Proof.
  intro u.
  assert (Heq : (fun s => Im (seg P Q s))
              = (fun s => Im P + (Im Q - Im P) * s)).
  { apply functional_extensionality; intro s;
    unfold seg, Cadd, Cmul, Cminus, Copp, RtoC; cbn [Re Im]; ring. }
  rewrite Heq.
  replace (Im (seg' P Q u)) with (0 + (0 * u + (Im Q - Im P) * 1))
    by (unfold seg', Cminus, Copp; cbn [Re Im]; ring).
  apply derivable_pt_lim_plus; [ apply derivable_pt_lim_const | ].
  apply (derivable_pt_lim_mult (fun _ => Im Q - Im P) (fun s => s) u 0 1);
    [ apply derivable_pt_lim_const | apply derivable_pt_lim_id ].
Qed.

(* the integrand's components are continuous because M says so *)
Lemma Hq1e : forall u, 0 <= u <= 1 ->
  continuity_pt (q1 F Fd (seg P Q) (seg' P Q)) u.
Proof. intros u _; exact (proj1 M u). Qed.

Lemma Hq2e : forall u, 0 <= u <= 1 ->
  continuity_pt (q2 F Fd (seg P Q) (seg' P Q)) u.
Proof. intros u _; exact (proj2 M u). Qed.

Definition eph : R -> R :=
  phfun F Fd (seg P Q) (seg' P Q) 0 1 Rle_0_1' Hq2e.

(* the turning along the edge: seed-free, since it is a difference *)
Definition eturn : R := eph 1 - eph 0.

Lemma seg_dR' : forall u, 0 <= u <= 1 ->
  derivable_pt_lim (fun s => Re (seg P Q s)) u (Re (seg' P Q u)).
Proof. intros u _; apply seg_dR. Qed.

Lemma seg_dI' : forall u, 0 <= u <= 1 ->
  derivable_pt_lim (fun s => Im (seg P Q s)) u (Im (seg' P Q u)).
Proof. intros u _; apply seg_dI. Qed.

Theorem edge_int :
  pathint (seg P Q) (seg' P Q) (fun z => Cmul (Fd z) (Cinv (F z))) M 0 1
  = mkC (ln (Cmod (F Q)) - ln (Cmod (F P))) eturn.
Proof.
  apply Ceq.
  - rewrite (path_logderiv_mod F Fd (seg P Q) (seg' P Q) 0 1 Rle_0_1'
               seg_dR' seg_dI' HFd HFne Hq1e Hq2e M); cbn [Re].
    rewrite seg_0, seg_1; reflexivity.
  - rewrite (path_logderiv_int F Fd (seg P Q) (seg' P Q) 0 1 Rle_0_1'
               Hq1e Hq2e M); cbn [Im]; reflexivity.
Qed.

End Edge.

(* ================================================================= *)
(*  THE RECTANGLE.                                                     *)
(* ================================================================= *)

Section RectTurn.

Variables (x0 x1 y0 y1 : R).

Let RA : C := mkC x1 y0.
Let RB : C := mkC x1 y1.
Let RD : C := mkC x0 y1.
Let RE : C := mkC x0 y0.

Variables (U : C -> Prop) (F G Fd Gd h : C -> C) (l : list C).

Hypothesis Hcont : CcontC h.
Hypothesis HU  : Convex U.
Hypothesis HO  : Open U.
Hypothesis HUA : U RA.
Hypothesis HUB : U RB.
Hypothesis HUD : U RD.
Hypothesis HUE : U RE.
Hypothesis Hfac : forall u, F u = Cmul (prodfac l u) (G u).
Hypothesis HFdU : forall z, U z -> is_Cderiv F z (Fd z).
Hypothesis HGdU : forall z, U z -> is_Cderiv G z (Gd z).
Hypothesis HGne : forall z, U z -> G z <> C0.
Hypothesis Hhol : forall z, U z -> exists d, is_Cderiv h z d.
Hypothesis Hhag : forall z, U z -> h z = Cmul (Gd z) (Cinv (G z)).
Hypothesis Hin  : forall w, In w l -> Inside x0 x1 y0 y1 w.

(* every edge lies in U, so F is differentiable along it *)
Lemma edge_in_U : forall (P Q : C), U P -> U Q ->
  forall u, 0 <= u <= 1 -> U (seg P Q u).
Proof. intros P Q HP HQ u Hu; exact (HU P Q HP HQ u Hu). Qed.

Lemma edge_Fd : forall (P Q : C), U P -> U Q ->
  forall u, 0 <= u <= 1 -> is_Cderiv F (seg P Q u) (Fd (seg P Q u)).
Proof. intros P Q HP HQ u Hu; apply HFdU, edge_in_U; assumption. Qed.

(* F does not vanish on an edge: G does not vanish on U, and no root of
   prodfac lies on an edge because every root is strictly inside *)
Lemma edge_Fne_AB : forall u, 0 <= u <= 1 -> F (seg RA RB u) <> C0.
Proof.
  intros u Hu; rewrite Hfac; apply Cmul_ne0.
  - apply prodfac_ne0_gen; intros w Hw;
    exact (proj1 (edge_ne x0 x1 y0 y1 w (Hin w Hw) u)).
  - apply HGne, edge_in_U; assumption.
Qed.

Lemma edge_Fne_BD : forall u, 0 <= u <= 1 -> F (seg RB RD u) <> C0.
Proof.
  intros u Hu; rewrite Hfac; apply Cmul_ne0.
  - apply prodfac_ne0_gen; intros w Hw;
    exact (proj1 (proj2 (edge_ne x0 x1 y0 y1 w (Hin w Hw) u))).
  - apply HGne, edge_in_U; assumption.
Qed.

Lemma edge_Fne_DE : forall u, 0 <= u <= 1 -> F (seg RD RE u) <> C0.
Proof.
  intros u Hu; rewrite Hfac; apply Cmul_ne0.
  - apply prodfac_ne0_gen; intros w Hw;
    exact (proj1 (proj2 (proj2 (edge_ne x0 x1 y0 y1 w (Hin w Hw) u)))).
  - apply HGne, edge_in_U; assumption.
Qed.

Lemma edge_Fne_EA : forall u, 0 <= u <= 1 -> F (seg RE RA u) <> C0.
Proof.
  intros u Hu; rewrite Hfac; apply Cmul_ne0.
  - apply prodfac_ne0_gen; intros w Hw;
    exact (proj2 (proj2 (proj2 (edge_ne x0 x1 y0 y1 w (Hin w Hw) u)))).
  - apply HGne, edge_in_U; assumption.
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

Lemma rect_split :
  Cadd (mkC (ln (Cmod (F RB)) - ln (Cmod (F RA))) (eturn F Fd RA RB M1))
  (Cadd (mkC (ln (Cmod (F RD)) - ln (Cmod (F RB))) (eturn F Fd RB RD M2))
  (Cadd (mkC (ln (Cmod (F RE)) - ln (Cmod (F RD))) (eturn F Fd RD RE M3))
        (mkC (ln (Cmod (F RA)) - ln (Cmod (F RE))) (eturn F Fd RE RA M4))))
  = Cmul (RtoC (INR (length l))) (mkC 0 (2 * PI)).
Proof.
  rewrite <- (edge_int F Fd RA RB (edge_Fd RA RB HUA HUB) edge_Fne_AB M1),
          <- (edge_int F Fd RB RD (edge_Fd RB RD HUB HUD) edge_Fne_BD M2),
          <- (edge_int F Fd RD RE (edge_Fd RD RE HUD HUE) edge_Fne_DE M3),
          <- (edge_int F Fd RE RA (edge_Fd RE RA HUE HUA) edge_Fne_EA M4).
  exact (arg_principle_rect x0 x1 y0 y1 U F G Fd Gd h l Hcont HU HO
           HUA HUB HUD HUE Hfac HFdU HGdU HGne Hhol Hhag Hin M1 M2 M3 M4).
Qed.

(* ---- THE TWO CONSEQUENCES ---- *)

Theorem rect_turning_count :
  eturn F Fd RA RB M1 + eturn F Fd RB RD M2
  + eturn F Fd RD RE M3 + eturn F Fd RE RA M4
  = 2 * PI * INR (length l).
Proof.
  pose proof (proj1 (count_eq_phase (length l) _ _ _ _ _ _ _ _ rect_split)) as H.
  lra.
Qed.

Theorem rect_logmod_zero :
  (ln (Cmod (F RB)) - ln (Cmod (F RA))) + (ln (Cmod (F RD)) - ln (Cmod (F RB)))
  + (ln (Cmod (F RE)) - ln (Cmod (F RD))) + (ln (Cmod (F RA)) - ln (Cmod (F RE)))
  = 0.
Proof.
  pose proof (proj2 (count_eq_phase (length l) _ _ _ _ _ _ _ _ rect_split)) as H.
  lra.
Qed.

End RectTurn.

Print Assumptions edge_int.
Print Assumptions rect_turning_count.
Print Assumptions rect_logmod_zero.

(* ================================================================= *)
(*  END CRectTurning.v -- counting zeros in a rectangle is now adding  *)
(*  four Riemann integrals of a real function.                         *)
(* ================================================================= *)

(* ================================================================= *)
(*  CSquareNoZero.v  --  a value bound plus a derivative bound clears  *)
(*  a whole square of zeros.                                          *)
(*                                                                    *)
(*    square_no_zero : |f'| <= M on the closed square of half-side r   *)
(*      about z0, and 4*M*r < |f z0|  ==>  f has no zero in the square *)
(*                                                                    *)
(*  This is the analytic step that turns "xi has no zero in a region"  *)
(*  into a FINITE check: cover the region by squares, evaluate f at    *)
(*  each centre with a certified enclosure, and compare against the    *)
(*  derivative bound.  Nothing here is specific to xi.                 *)
(*                                                                    *)
(*  The repo had only the HORIZONTAL mean-value bound                  *)
(*  CHorizMVT.horiz_mvt (a segment at fixed height).  The vertical one *)
(*  is not a second proof: rotating by i turns vertical segments into  *)
(*  horizontal ones, and since |i| = 1 the derivative bound is carried *)
(*  across unchanged.  Composing the two gives an L-shaped path across *)
(*  the square, whence the factor 4 = 2 (horiz_mvt's own factor) x 2   *)
(*  (two legs).                                                       *)
(*                                                                    *)
(*  Squares rather than disks because a grid is what a certified       *)
(*  computation actually covers a region with, and because the         *)
(*  hypothesis then splits into two independent coordinate bounds.     *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCalculus
        CAnalyticTower CHorizMVT.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the vertical mean-value bound, by rotation.              *)
(* ----------------------------------------------------------------- *)

Lemma abs_le_inv : forall x b, Rabs x <= b -> - b <= x <= b.
Proof.
  intros x b H. split.
  - pose proof (Rle_abs (- x)) as H1. rewrite Rabs_Ropp in H1. lra.
  - pose proof (Rle_abs x). lra.
Qed.

Lemma Cmod_Ci : Cmod Ci = 1.
Proof.
  unfold Cmod, Cnorm2, Ci; cbn [Re Im].
  replace (0 * 0 + 1 * 1) with 1 by ring. apply sqrt_1.
Qed.

Lemma Cderiv_rot : forall z, is_Cderiv (fun u => Cmul Ci u) z Ci.
Proof.
  intro z.
  assert (H : is_Cderiv (fun u => Cmul Ci u) z (Cmul Ci C1))
    by (apply (Cderiv_scal Ci (fun u => u) z C1); apply Cderiv_id).
  replace (Cmul Ci C1) with Ci in H by ring. exact H.
Qed.

Lemma rot_pt : forall (x u : R), Cmul Ci (mkC u (- x)) = mkC x u.
Proof. intros x u. apply Ceq; unfold Cmul, Ci; cbn [Re Im]; ring. Qed.

Theorem vert_mvt : forall (f fd : C -> C) (b a x M : R),
  b <= a -> 0 <= M ->
  (forall y, b <= y <= a -> is_Cderiv f (mkC x y) (fd (mkC x y))) ->
  (forall y, b <= y <= a -> Cmod (fd (mkC x y)) <= M) ->
  Cmod (Cminus (f (mkC x a)) (f (mkC x b))) <= 2 * (a - b) * M.
Proof.
  intros f fd b a x M Hba HM Hder Hbd.
  set (g := fun w => f (Cmul Ci w)).
  set (gd := fun w => Cmul (fd (Cmul Ci w)) Ci).
  assert (Hgd : forall u, b <= u <= a -> is_Cderiv g (mkC u (- x)) (gd (mkC u (- x)))).
  { intros u Hu. unfold g, gd.
    apply (Cderiv_comp f (fun w => Cmul Ci w) (mkC u (- x))
             (fd (Cmul Ci (mkC u (- x)))) Ci).
    - rewrite rot_pt. apply Hder. exact Hu.
    - apply Cderiv_rot. }
  assert (Hgb : forall u, b <= u <= a -> Cmod (gd (mkC u (- x))) <= M).
  { intros u Hu. unfold gd. rewrite Cmod_mul, Cmod_Ci, Rmult_1_r, rot_pt.
    apply Hbd. exact Hu. }
  pose proof (horiz_mvt g gd b a (- x) M Hba HM Hgd Hgb) as H.
  unfold g in H. rewrite !rot_pt in H. exact H.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- across a square, by an L-shaped path.                    *)
(* ----------------------------------------------------------------- *)

Section Square.

Variable f fd : C -> C.
Variable z0 : C.
Variable r M : R.
Hypothesis Hr : 0 < r.
Hypothesis HM : 0 <= M.

Definition inbox (u : C) : Prop :=
  Rabs (Re u - Re z0) <= r /\ Rabs (Im u - Im z0) <= r.

Hypothesis Hder : forall u, inbox u -> is_Cderiv f u (fd u).
Hypothesis Hbd  : forall u, inbox u -> Cmod (fd u) <= M.

Lemma inbox_mk : forall x y,
  Rabs (x - Re z0) <= r -> Rabs (y - Im z0) <= r -> inbox (mkC x y).
Proof. intros x y Hx Hy. unfold inbox; cbn [Re Im]. split; assumption. Qed.

Theorem box_mvt : forall z, inbox z ->
  Cmod (Cminus (f z) (f z0)) <= 4 * M * r.
Proof.
  intros z [Hx Hy].
  (* corner: same real part as z, same imaginary part as z0 *)
  set (c := mkC (Re z) (Im z0)).
  assert (Hz : z = mkC (Re z) (Im z)) by (destruct z; reflexivity).
  assert (Hz0 : z0 = mkC (Re z0) (Im z0)) by (destruct z0; reflexivity).
  (* leg 1: horizontal from z0 to c, at height Im z0 *)
  assert (Hleg1 : Cmod (Cminus (f c) (f z0)) <= 2 * r * M).
  { apply abs_le_inv in Hx.
    destruct (Rle_lt_dec (Re z0) (Re z)) as [Hle | Hlt].
    - pose proof (horiz_mvt f fd (Re z0) (Re z) (Im z0) M Hle HM
        ltac:(intros x Hxx; apply Hder; apply inbox_mk;
              [ apply Rabs_le; lra | replace (Im z0 - Im z0) with 0 by ring;
                rewrite Rabs_R0; lra ])
        ltac:(intros x Hxx; apply Hbd; apply inbox_mk;
              [ apply Rabs_le; lra | replace (Im z0 - Im z0) with 0 by ring;
                rewrite Rabs_R0; lra ])) as H.
      unfold c. rewrite <- Hz0 in H. nra.
    - pose proof (horiz_mvt f fd (Re z) (Re z0) (Im z0) M ltac:(lra) HM
        ltac:(intros x Hxx; apply Hder; apply inbox_mk;
              [ apply Rabs_le; lra | replace (Im z0 - Im z0) with 0 by ring;
                rewrite Rabs_R0; lra ])
        ltac:(intros x Hxx; apply Hbd; apply inbox_mk;
              [ apply Rabs_le; lra | replace (Im z0 - Im z0) with 0 by ring;
                rewrite Rabs_R0; lra ])) as H.
      unfold c. rewrite <- Hz0 in H.
      rewrite <- (Cmod_opp (Cminus (f (mkC (Re z) (Im z0))) (f z0))).
      replace (Copp (Cminus (f (mkC (Re z) (Im z0))) (f z0)))
        with (Cminus (f z0) (f (mkC (Re z) (Im z0)))) by ring.
      nra. }
  (* leg 2: vertical from c to z, at real part Re z *)
  assert (Hleg2 : Cmod (Cminus (f z) (f c)) <= 2 * r * M).
  { apply abs_le_inv in Hy. apply abs_le_inv in Hx.
    destruct (Rle_lt_dec (Im z0) (Im z)) as [Hle | Hlt].
    - pose proof (vert_mvt f fd (Im z0) (Im z) (Re z) M Hle HM
        ltac:(intros y Hyy; apply Hder; apply inbox_mk;
              [ apply Rabs_le; lra | apply Rabs_le; lra ])
        ltac:(intros y Hyy; apply Hbd; apply inbox_mk;
              [ apply Rabs_le; lra | apply Rabs_le; lra ])) as H.
      unfold c. rewrite <- Hz in H. nra.
    - pose proof (vert_mvt f fd (Im z) (Im z0) (Re z) M ltac:(lra) HM
        ltac:(intros y Hyy; apply Hder; apply inbox_mk;
              [ apply Rabs_le; lra | apply Rabs_le; lra ])
        ltac:(intros y Hyy; apply Hbd; apply inbox_mk;
              [ apply Rabs_le; lra | apply Rabs_le; lra ])) as H.
      unfold c. rewrite <- Hz in H.
      rewrite <- (Cmod_opp (Cminus (f z) (f (mkC (Re z) (Im z0))))).
      replace (Copp (Cminus (f z) (f (mkC (Re z) (Im z0)))))
        with (Cminus (f (mkC (Re z) (Im z0))) (f z)) by ring.
      nra. }
  assert (Htri : Cmod (Cminus (f z) (f z0))
                 <= Cmod (Cminus (f z) (f c)) + Cmod (Cminus (f c) (f z0))).
  { assert (He : Cminus (f z) (f z0)
                 = Cadd (Cminus (f z) (f c)) (Cminus (f c) (f z0))) by ring.
    rewrite He. apply Cmod_triangle. }
  lra.
Qed.

Theorem square_no_zero : 4 * M * r < Cmod (f z0) ->
  forall z, inbox z -> f z <> C0.
Proof.
  intros Hgap z Hz Hc.
  pose proof (box_mvt z Hz) as Hb.
  rewrite Hc in Hb.
  assert (He : Cminus C0 (f z0) = Copp (f z0)) by ring.
  rewrite He, Cmod_opp in Hb. lra.
Qed.

End Square.

Print Assumptions vert_mvt.
Print Assumptions square_no_zero.

(* ================================================================= *)
(*  END CSquareNoZero.v                                               *)
(* ================================================================= *)

(* ================================================================= *)
(*  XiPeelEntire.v  --  XiPeel, for a CONCRETE list, unconditionally.  *)
(*                                                                    *)
(*    xi_XiPeel : forall R, 0 < R -> exists l,                        *)
(*      XiPeel l                                                      *)
(*      /\ (forall w, In w l -> Cmod w < R)                           *)
(*      /\ (forall z, Cmod z < R -> XiC z = C0 -> In z l)             *)
(*                                                                    *)
(*  No file in the repo had ever proved XiPeel of anything.  The only  *)
(*  occurrences (XiProdLower.take_peel, filt_peel, and ZeroEnum's own  *)
(*  clause 3) are all downstream of the ZeroEnumG hypothesis, which is *)
(*  assumed in 13 files and proved in none.                           *)
(*                                                                    *)
(*  TWO CORRECTIONS TO MY OWN EARLIER NOTES.                          *)
(*                                                                    *)
(*  1. XiPeelComplete.v's header, and blocker 3 of                     *)
(*     docs/zero_enumeration_gap.md, said the disk-local cofactor of   *)
(*     CZeroFree.cofactor_zero_free could not be made entire without a *)
(*     directedness lemma.  XiFiniteFactor already refuted that, but   *)
(*     under a finiteness hypothesis.  The hypothesis was never used:  *)
(*     the entirety argument needs only that the factorisation         *)
(*     identity is GLOBAL (`forall z`) and that prodfac l cannot       *)
(*     vanish beyond maxmod l.  peel_cofactor_entire below is that     *)
(*     argument with the hypothesis dropped.                           *)
(*                                                                    *)
(*  2. The correction I then wrote said directedness "is still needed  *)
(*     to make the LIST radius-independent, which is what XiPeel       *)
(*     asks".  XiPeel asks no such thing --                            *)
(*        XiPeel s := exists G, (forall z, XiC z = prodfac s z * G z)  *)
(*                              /\ ptcont G /\ forall R2, disk_holo G R2
*)
(*     is about ONE list and an ENTIRE cofactor, with no reference to  *)
(*     any radius.  So XiPeel was available all along.                 *)
(*                                                                    *)
(*  WHAT DIRECTEDNESS IS ACTUALLY FOR, and what is still missing.      *)
(*  Relating the lists at two radii.  Set-level containment is easy    *)
(*  and is peel_incl below: every element of the inner list is a zero  *)
(*  inside the outer radius, and the outer list is complete there.     *)
(*  MULTISET containment -- that a zero of multiplicity k in the inner *)
(*  list still has multiplicity k in the outer one -- is not, and      *)
(*  cannot be had from this machinery: CZeroListFactor.v:30 records    *)
(*  that "w has multiplicity >= 2" IS the proposition H w = C0 for the *)
(*  current cofactor, i.e. it needs an order-of-vanishing theory that  *)
(*  the development deliberately avoids.  That is the honest residue   *)
(*  of blocker 3.                                                      *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Classical_Prop.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCalculus CCutoff
        JensenMultiZero JensenCountComplete CZeroListFactor CDyadicSum
        RiemannXiEntire XiZeroCount XiZeroDensity XiHgrow XiPeelComplete.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- a disk-local cofactor of a GLOBAL factorisation is       *)
(*  automatically entire.                                             *)
(* ----------------------------------------------------------------- *)

Lemma peel_cofactor_entire :
  forall (l : list C) (G : C -> C) (R Rh : R),
    0 < R -> R < Rh ->
    (forall z, XiC z = Cmul (prodfac l z) (G z)) ->
    (forall z, Cmod z < Rh -> exists d, is_Cderiv G z d) ->
    (forall w, In w l -> Cmod w < R) ->
    forall z, exists d, is_Cderiv G z d.
Proof.
  intros l G R Rh HR HRh Hid Hhol Hsm z.
  destruct (Rlt_le_dec (Cmod z) Rh) as [Hin | Hout].
  - exact (Hhol z Hin).
  - assert (Hr : 0 < Cmod z - R) by lra.
    assert (Hball : forall w, Cmod (Cminus w z) < Cmod z - R -> ~ In w l).
    { intros w Hw Hinl.
      pose proof (Hsm w Hinl) as Hwm.
      assert (Ht : Cmod (Cadd (Cminus z w) w) <= Cmod (Cminus z w) + Cmod w)
        by apply Cmod_triangle.
      assert (Heq : Cadd (Cminus z w) w = z) by ring.
      rewrite Heq in Ht.
      assert (Hsym : Cmod (Cminus z w) = Cmod (Cminus w z))
        by (rewrite <- Cmod_opp; f_equal; ring).
      lra. }
    assert (Hpz : prodfac l z <> C0).
    { apply prodfac_ne0_notin. apply Hball.
      assert (Hzz : Cminus z z = C0) by ring.
      rewrite Hzz, (proj2 (Cmod0 C0) eq_refl). lra. }
    destruct (XiC_holo z) as [dX HdX].
    destruct (prodfac_holo l z) as [dP HdP].
    eexists.
    apply (is_Cderiv_ext_local G
             (fun w => Cmul (XiC w) (Cinv (prodfac l w))) z _ (Cmod z - R) Hr).
    + intros w Hw.
      assert (Hpw : prodfac l w <> C0)
        by (apply prodfac_ne0_notin; apply Hball; exact Hw).
      rewrite (Hid w). field. exact Hpw.
    + exact (Cderiv_div XiC (prodfac l) z dX dP HdX HdP Hpz).
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- XiPeel for the complete list at each radius.             *)
(* ----------------------------------------------------------------- *)

Theorem xi_XiPeel : forall R : R, 0 < R ->
  exists l : list C,
    XiPeel l
    /\ (forall w, In w l -> Cmod w < R)
    /\ (forall w, In w l -> XiC w = C0)
    /\ (forall z, Cmod z < R -> XiC z = C0 -> In z l).
Proof.
  intros R HR.
  destruct (xi_peel_complete R HR) as [l [G [Hid [Hhol [Hptc [Hsm Hne0]]]]]].
  assert (Hent : forall z, exists d, is_Cderiv G z d)
    by (apply (peel_cofactor_entire l G R (4 * R + 2)); [ lra | lra | exact Hid
                                                        | exact Hhol | exact Hsm ]).
  exists l. split; [ | split; [ exact Hsm | split ] ].
  - exists G. split; [ exact Hid | split; [ exact Hptc | ] ].
    intros R2 z _. apply Hent.
  - (* every listed point is a zero *)
    intros w Hw. rewrite (Hid w), (prodfac_zero_in l w Hw). ring.
  - (* completeness in the disk *)
    intros z Hz Hzero.
    apply prodfac_zero_inv.
    destruct (classic (prodfac l z = C0)) as [Hp | Hp]; [ exact Hp | ].
    exfalso. apply (Cmul_ne0 (prodfac l z) (G z) Hp (Hne0 z Hz)).
    rewrite <- (Hid z). exact Hzero.
Qed.

Print Assumptions xi_XiPeel.

(* ----------------------------------------------------------------- *)
(*  Part C -- what XiPeel now buys, unconditionally.                   *)
(* ----------------------------------------------------------------- *)

(* the zero count in a disk, WITH multiplicity, against the Jensen majorant *)
Corollary xi_disk_count : forall R : R, 0 < R ->
  exists l : list C,
    (forall z, Cmod z < R -> XiC z = C0 -> In z l)
    /\ (forall w, In w l -> Cmod w < R)
    /\ INR (length l) <= Bxi R.
Proof.
  intros R HR.
  destruct (xi_XiPeel R HR) as [l [Hpeel [Hsm [_ Hcomp]]]].
  exists l. split; [ exact Hcomp | split; [ exact Hsm | ] ].
  apply (xi_count_peel R l HR Hpeel Hsm).
Qed.

Print Assumptions xi_disk_count.

(* the inverse-square sum over the ACTUAL zeros of a disk, with multiplicity *)
Corollary xi_disk_invsq : forall R : R, 0 < R ->
  (forall z, XiC z = C0 -> 1 <= Cmod z) ->
  exists l : list C,
    (forall z, Cmod z < R -> XiC z = C0 -> In z l)
    /\ (forall w, In w l -> Cmod w < R)
    /\ sumlist invsq l <= 4 * agrow.
Proof.
  intros R HR Hlow.
  destruct (xi_XiPeel R HR) as [l [Hpeel [Hsm [Hzero Hcomp]]]].
  exists l. split; [ exact Hcomp | split; [ exact Hsm | ] ].
  apply (xi_sum_inv_sq_mult_uncond l Hpeel Hzero).
  intros x Hx. apply Hlow. apply Hzero; exact Hx.
Qed.

Print Assumptions xi_disk_invsq.

(* ----------------------------------------------------------------- *)
(*  Part D -- directedness, at the level the machinery supports.       *)
(* ----------------------------------------------------------------- *)

Theorem peel_incl : forall (l1 l2 : list C) (R1 R2 : R),
  R1 <= R2 ->
  (forall w, In w l1 -> Cmod w < R1) ->
  (forall w, In w l1 -> XiC w = C0) ->
  (forall z, Cmod z < R2 -> XiC z = C0 -> In z l2) ->
  incl l1 l2.
Proof.
  intros l1 l2 R1 R2 H12 Hsm1 Hz1 Hcomp2 w Hw.
  apply Hcomp2; [ pose proof (Hsm1 w Hw); lra | apply Hz1; exact Hw ].
Qed.

Corollary xi_peel_directed : forall R1 R2 : R, 0 < R1 -> R1 <= R2 ->
  exists l1 l2 : list C,
    XiPeel l1 /\ XiPeel l2
    /\ (forall w, In w l1 -> Cmod w < R1)
    /\ (forall w, In w l2 -> Cmod w < R2)
    /\ (forall z, Cmod z < R2 -> XiC z = C0 -> In z l2)
    /\ incl l1 l2.
Proof.
  intros R1 R2 HR1 H12.
  destruct (xi_XiPeel R1 HR1) as [l1 [Hp1 [Hsm1 [Hz1 _]]]].
  destruct (xi_XiPeel R2 ltac:(lra)) as [l2 [Hp2 [Hsm2 [_ Hcomp2]]]].
  exists l1, l2. repeat split; try assumption.
  exact (peel_incl l1 l2 R1 R2 H12 Hsm1 Hz1 Hcomp2).
Qed.

Print Assumptions xi_peel_directed.

(* ================================================================= *)
(*  END XiPeelEntire.v                                                *)
(* ================================================================= *)

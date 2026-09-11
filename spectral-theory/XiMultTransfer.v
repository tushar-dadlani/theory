(* ================================================================= *)
(*  XiMultTransfer.v  --  multiplicity survives an earlier peel.       *)
(*                                                                    *)
(*    MultTransfers_holds : XiPeelBuild.MultTransfers                 *)
(*                                                                    *)
(*  i.e. if l peels xi with cofactor G and w is not in l, then the     *)
(*  FULL multiplicity of w is still available in G:                   *)
(*      Peels G (repeat w (Mult w)).                                  *)
(*                                                                    *)
(*  This was the single named item left of Gap A, and the one place    *)
(*  CZeroListFactor.v:30's warning bites -- "F = (z - w) . H says      *)
(*  nothing about H w", so peeling w a second time looks circular:     *)
(*  you need the cofactor to vanish at w, which is what multiplicity   *)
(*  means.                                                            *)
(*                                                                    *)
(*  IT IS NOT CIRCULAR, because Mult already knows the answer as a     *)
(*  number (XiMultiplicity), so the two factorisations can be COMPARED:*)
(*                                                                    *)
(*     prodfac l . (z-w)^k . G_k  =  xi  =  (z-w)^m . H,   m = Mult w  *)
(*                                                                    *)
(*  Off w the common factor (z-w)^k cancels, leaving                   *)
(*     prodfac l . G_k = (z-w)^(m-k) . H                               *)
(*  on the punctured plane.  Both sides are pointwise continuous and   *)
(*  agree off the FINITE set {w}, so CFiniteCancel.ptcont_eq_off_finite*)
(*  extends the identity TO w -- and there the right side vanishes     *)
(*  whenever k < m, while prodfac l w <> 0 since w is not in l.  Hence *)
(*  G_k w = 0 and the next factor peels.  Induction on k does the rest.*)
(*                                                                    *)
(*  So the missing ingredient was never an order-of-vanishing theory;  *)
(*  it was having the multiplicity as a NUMBER to compare against,     *)
(*  plus continuity to close a single puncture.                        *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Arith Classical_Prop.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCalculus CCutoff
        CHoloCcontC CWindingOffCenter CFiniteCancel CGoursatConv
        JensenMultiZero JensenCountComplete CZeroListFactor
        RiemannXiEntire XiZeroCount XiZeroDensity XiPeelEntire
        XiCountData XiMultiplicity XiGseqSkolem XiPeelBuild.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- peeling one zero out of an arbitrary entire function.    *)
(* ----------------------------------------------------------------- *)

Lemma peel_one_gen : forall (F : C -> C) (w : C),
  ptcont F -> (forall R2, disk_holo F R2) -> F w = C0 -> Peels F [w].
Proof.
  intros F w Hptc Hhol Hw.
  pose proof (Cmod_nonneg w) as Hm0.
  set (R2 := 2 * Cmod w + 3).
  assert (HR2 : 1 < R2) by (unfold R2; lra).
  destruct (DivBy_distinct F R2 [w] HR2 ltac:(repeat constructor; auto)
              ltac:(intros x [-> | []]; unfold R2; lra)
              ltac:(intros x [-> | []]; exact Hw)
              (Hhol R2) Hptc)
    as [H [HidH [HholH HptcH]]].
  assert (Hent : forall z, exists d, is_Cderiv H z d).
  { apply (cof_entire_gen F [w] H (Cmod w + 1) R2);
      [ lra | unfold R2; lra | | exact HidH | exact HholH | ].
    - intros z. apply (Hhol (Cmod z + 1)). lra.
    - intros x [-> | []]. lra. }
  exists H. split; [ exact HidH | split; [ exact HptcH | ] ].
  intros R3 z _. apply Hent.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the comparison step: the cofactor still vanishes.        *)
(* ----------------------------------------------------------------- *)

Lemma repeat_split : forall (w : C) (k m : nat), (k <= m)%nat ->
  repeat w m = repeat w k ++ repeat w (m - k).
Proof.
  intros w k m H.
  replace m with (k + (m - k))%nat at 1 by lia.
  apply repeat_app.
Qed.

Lemma prodfac_repeat_ne0 : forall (w z : C) (k : nat),
  z <> w -> prodfac (repeat w k) z <> C0.
Proof.
  intros w z k Hne. apply prodfac_ne0_notin.
  intro Hin. apply Hne. exact (repeat_in w z k Hin).
Qed.

Theorem peel_step_vanishes : forall (l : list C) (w : C) (k : nat) (Gk : C -> C),
  (forall z, XiC z = Cmul (prodfac l z) (Cmul (prodfac (repeat w k) z) (Gk z))) ->
  ptcont Gk -> (forall z, exists d, is_Cderiv Gk z d) ->
  ~ In w l -> (k < Mult w)%nat ->
  Gk w = C0.
Proof.
  intros l w k Gk Hid Hptc Hent Hnin Hk.
  destruct (Mult_spec w) as [H [HidH [HptcH HholH]]].
  set (m := Mult w) in *.
  assert (Hkm : (k <= m)%nat) by (unfold m; lia).
  (* the two sides, as functions *)
  set (A := fun z => Cmul (prodfac l z) (Gk z)).
  set (B := fun z => Cmul (prodfac (repeat w (m - k)) z) (H z)).
  assert (HentA : forall z, exists d, is_Cderiv A z d).
  { intro z. destruct (prodfac_holo l z) as [d1 Hd1]. destruct (Hent z) as [d2 Hd2].
    eexists. apply Cderiv_mul; [ exact Hd1 | exact Hd2 ]. }
  assert (HA : ptcont A) by exact (holo_ptcont A HentA).
  assert (HentB : forall z, exists d, is_Cderiv B z d).
  { intro z. destruct (prodfac_holo (repeat w (m - k)) z) as [d1 Hd1].
    destruct (HholH (Cmod z + 1) z ltac:(lra)) as [d2 Hd2].
    eexists. apply Cderiv_mul; [ exact Hd1 | exact Hd2 ]. }
  assert (HB : ptcont B) by exact (holo_ptcont B HentB).
  (* off w the common factor cancels *)
  assert (Hoff : forall z, ~ In z [w] -> A z = B z).
  { intros z Hz.
    assert (Hne : z <> w) by (intro E; apply Hz; left; symmetry; exact E).
    assert (Hp : prodfac (repeat w k) z <> C0)
      by (apply prodfac_repeat_ne0; exact Hne).
    apply (Cmul_cancel_l (prodfac (repeat w k) z) (A z) (B z) Hp).
    unfold A, B. transitivity (XiC z).
    - rewrite (Hid z). ring.
    - rewrite (HidH z), (repeat_split w k m Hkm),
              (prodfac_app (repeat w k) (repeat w (m - k)) z).
      ring. }
  pose proof (ptcont_eq_off_finite [w] A B HA HB Hoff w) as Heqw.
  (* at w the right side vanishes *)
  assert (HBw : B w = C0).
  { unfold B.
    assert (Hin : In w (repeat w (m - k))).
    { destruct (m - k)%nat eqn:E; [ lia | cbn [repeat]; left; reflexivity ]. }
    rewrite (prodfac_zero_in (repeat w (m - k)) w Hin). ring. }
  unfold A in Heqw. rewrite HBw in Heqw.
  apply (Cmul_eq0_l (prodfac l w) (Gk w)); [ | exact Heqw ].
  apply prodfac_ne0_notin. exact Hnin.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- the full transfer, by induction on the exponent.         *)
(* ----------------------------------------------------------------- *)

Lemma peel_mult_upto : forall (k : nat) (l : list C) (G : C -> C) (w : C),
  (forall z, XiC z = Cmul (prodfac l z) (G z)) ->
  ptcont G -> (forall R2, disk_holo G R2) ->
  ~ In w l -> (k <= Mult w)%nat ->
  Peels G (repeat w k).
Proof.
  induction k as [| k IH]; intros l G w Hid Hptc Hhol Hnin Hk.
  - exists G. split; [ | split; assumption ].
    intro z. cbn [repeat prodfac]. ring.
  - destruct (IH l G w Hid Hptc Hhol Hnin ltac:(lia))
      as [Gk [HidGk [HpGk HhGk]]].
    assert (HentGk : forall z, exists d, is_Cderiv Gk z d)
      by (intro z; apply (HhGk (Cmod z + 1)); lra).
    assert (Hfull : forall z,
              XiC z = Cmul (prodfac l z) (Cmul (prodfac (repeat w k) z) (Gk z)))
      by (intro z; rewrite (Hid z), (HidGk z); reflexivity).
    assert (HGkw : Gk w = C0)
      by (apply (peel_step_vanishes l w k Gk Hfull HpGk HentGk Hnin); lia).
    destruct (peel_one_gen Gk w HpGk HhGk HGkw) as [Gs [HidGs [HpGs HhGs]]].
    exists Gs. split; [ | split; assumption ].
    intro z. rewrite (HidGk z), (HidGs z). cbn [repeat prodfac]. ring.
Qed.

Theorem MultTransfers_holds : MultTransfers.
Proof.
  intros l G w Hid Hptc Hhol Hnin.
  apply (peel_mult_upto (Mult w) l G w Hid Hptc Hhol Hnin). lia.
Qed.

Print Assumptions MultTransfers_holds.

(* ----------------------------------------------------------------- *)
(*  Part D -- the immediate consequence: a zero peels to full order.   *)
(* ----------------------------------------------------------------- *)

Corollary xi_peel_full_mult : forall w, XiPeel (repeat w (Mult w)).
Proof. intro w. apply Mult_spec. Qed.

Corollary peel_block : forall l w,
  XiPeel l -> ~ In w l -> XiPeel (l ++ repeat w (Mult w)).
Proof.
  intros l w [G [Hid [Hptc Hhol]]] Hnin.
  apply XiPeel_Peels.
  apply (Peels_app XiC l (repeat w (Mult w)) G Hid).
  apply MultTransfers_holds with (l := l); assumption.
Qed.

Print Assumptions peel_block.

(* ================================================================= *)
(*  END XiMultTransfer.v                                              *)
(* ================================================================= *)

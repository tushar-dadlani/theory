(* ================================================================= *)
(*  XiPeelBuild.v  --  building peel lists: every finite set of        *)
(*  DISTINCT zeros of xi is a peel list.                              *)
(*                                                                    *)
(*    peel_one_more : XiPeel l -> XiC w = C0 -> ~ In w l ->           *)
(*                      XiPeel (l ++ [w])                             *)
(*    distinct_zeros_peel : NoDup s -> (all of s are zeros) ->        *)
(*                      XiPeel s                                      *)
(*                                                                    *)
(*  This is the part of the Gap A assembly that goes through with no   *)
(*  extra input.  A zero not yet peeled can always be peeled once,     *)
(*  because after dividing by prodfac l the cofactor still vanishes    *)
(*  there (prodfac l w <> 0 when w is not in l), so DivBy_distinct     *)
(*  applies to the cofactor and cof_entire_gen makes the result        *)
(*  entire again.  Chaining gives any NoDup list of zeros.             *)
(*                                                                    *)
(*  WHAT IT DOES NOT GIVE, and this is the whole of what remains of    *)
(*  Gap A.  The enumeration must list each zero with MULTIPLICITY, and *)
(*  the step above is exactly the multiplicity-one case.  Peeling w a  *)
(*  SECOND time needs the cofactor to vanish at w again, and that is   *)
(*  the proposition CZeroListFactor.v:30 identifies as the content of  *)
(*  "w has multiplicity >= 2".  XiMultiplicity.Mult knows the          *)
(*  multiplicity as a number, but transferring it PAST an earlier peel *)
(*  is open; MultTransfers below names it precisely.                   *)
(*                                                                    *)
(*  Note: cof_entire_gen is XiPeelEntire.peel_cofactor_entire with the *)
(*  base function freed from XiC, and Peels is XiPeel likewise freed.  *)
(*  The XiC instances could be redefined in terms of these; left as a  *)
(*  tidy-up, along with XiLexCount.gapf subsuming XiJumpRadius.mingap. *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Permutation Classical_Prop.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCalculus CCutoff
        CWindingOffCenter JensenMultiZero JensenCountComplete CZeroListFactor
        CHoloCcontC CFiniteCancel
        RiemannXiEntire XiZeroCount XiZeroDensity XiPeelEntire
        XiCountData XiMultiplicity XiGseqSkolem.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- peeling, for an arbitrary entire base function.          *)
(* ----------------------------------------------------------------- *)

Definition Peels (F : C -> C) (l : list C) : Prop :=
  exists G : C -> C,
    (forall z, F z = Cmul (prodfac l z) (G z))
    /\ ptcont G /\ (forall R2, disk_holo G R2).

Lemma XiPeel_Peels : forall l, XiPeel l <-> Peels XiC l.
Proof. intro l. unfold XiPeel, Peels. reflexivity. Qed.

Lemma cof_entire_gen : forall (F : C -> C) (l : list C) (G : C -> C) (R Rh : R),
  0 < R -> R < Rh ->
  (forall z, exists d, is_Cderiv F z d) ->
  (forall z, F z = Cmul (prodfac l z) (G z)) ->
  (forall z, Cmod z < Rh -> exists d, is_Cderiv G z d) ->
  (forall w, In w l -> Cmod w < R) ->
  forall z, exists d, is_Cderiv G z d.
Proof.
  intros F l G R Rh HR HRh Fent Hid Hhol Hsm z.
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
    destruct (Fent z) as [dF HdF].
    destruct (prodfac_holo l z) as [dP HdP].
    eexists.
    apply (is_Cderiv_ext_local G
             (fun w => Cmul (F w) (Cinv (prodfac l w))) z _ (Cmod z - R) Hr).
    + intros w Hw.
      assert (Hpw : prodfac l w <> C0)
        by (apply prodfac_ne0_notin; apply Hball; exact Hw).
      rewrite (Hid w). field. exact Hpw.
    + exact (Cderiv_div F (prodfac l) z dF dP HdF HdP Hpz).
Qed.

Lemma Peels_app : forall (F : C -> C) (l1 l2 : list C) (G1 : C -> C),
  (forall z, F z = Cmul (prodfac l1 z) (G1 z)) ->
  Peels G1 l2 -> Peels F (l1 ++ l2).
Proof.
  intros F l1 l2 G1 Hid1 [G2 [Hid2 [Hp2 Hh2]]].
  exists G2. split; [ | split; assumption ].
  intro z. rewrite (Hid1 z), (Hid2 z), (prodfac_app l1 l2 z). ring.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- one more zero can always be peeled.                      *)
(* ----------------------------------------------------------------- *)

Theorem peel_one_more : forall l w,
  XiPeel l -> XiC w = C0 -> ~ In w l -> XiPeel (l ++ [w]).
Proof.
  intros l w [G [Hid [Hptc Hhol]]] Hzw Hnin.
  pose proof (Cmod_nonneg w) as Hm0.
  (* the cofactor still vanishes at w *)
  assert (Hpw : prodfac l w <> C0) by (apply prodfac_ne0_notin; exact Hnin).
  assert (HGw : G w = C0)
    by (apply (Cmul_eq0_l (prodfac l w) (G w) Hpw); rewrite <- (Hid w); exact Hzw).
  (* peel it out of G *)
  set (R2 := 2 * Cmod w + 3).
  assert (HR2 : 1 < R2) by (unfold R2; lra).
  destruct (DivBy_distinct G R2 [w] HR2 ltac:(repeat constructor; auto)
              ltac:(intros x [-> | []]; unfold R2; lra)
              ltac:(intros x [-> | []]; exact HGw)
              (Hhol R2) Hptc)
    as [H [HidH [HholH HptcH]]].
  assert (Hent : forall z, exists d, is_Cderiv H z d).
  { apply (cof_entire_gen G [w] H (Cmod w + 1) R2);
      [ lra | unfold R2; lra | | exact HidH | exact HholH | ].
    - intros z. apply (Hhol (Cmod z + 1)). lra.
    - intros x [-> | []]. lra. }
  apply XiPeel_Peels.
  apply (Peels_app XiC l [w] G Hid).
  exists H. split; [ exact HidH | split; [ exact HptcH | ] ].
  intros R3 z _. apply Hent.
Qed.

Print Assumptions peel_one_more.

(* ----------------------------------------------------------------- *)
(*  Part C -- any finite set of distinct zeros is a peel list.         *)
(* ----------------------------------------------------------------- *)

Lemma prodfac_perm : forall l1 l2, Permutation l1 l2 ->
  forall z, prodfac l1 z = prodfac l2 z.
Proof.
  intros l1 l2 Hperm. induction Hperm; intro z; cbn [prodfac].
  - reflexivity.
  - rewrite IHHperm. reflexivity.
  - ring.
  - rewrite IHHperm1, IHHperm2. reflexivity.
Qed.

Lemma XiPeel_perm : forall l1 l2, Permutation l1 l2 -> XiPeel l1 -> XiPeel l2.
Proof.
  intros l1 l2 Hperm [G [Hid [Hp Hh]]].
  exists G. split; [ | split; assumption ].
  intro z. rewrite (Hid z), (prodfac_perm l1 l2 Hperm z). reflexivity.
Qed.

Theorem distinct_zeros_peel : forall s : list C,
  NoDup s -> (forall w, In w s -> XiC w = C0) -> XiPeel s.
Proof.
  induction s as [| a s' IH]; intros Hnd Hz; [ apply XiPeel_nil | ].
  inversion Hnd as [| x l Hnin Hnd' Heq]; subst.
  assert (Hps' : XiPeel s')
    by (apply IH; [ exact Hnd' | intros w Hw; apply Hz; right; exact Hw ]).
  apply (XiPeel_perm (s' ++ [a]) (a :: s')).
  - apply Permutation_sym. apply Permutation_cons_append.
  - apply peel_one_more;
      [ exact Hps' | apply Hz; left; reflexivity | exact Hnin ].
Qed.

Print Assumptions distinct_zeros_peel.

(* ----------------------------------------------------------------- *)
(*  Part D -- the single remaining item of Gap A, named.               *)
(*                                                                    *)
(*  peel_one_more is the multiplicity-ONE transfer: a zero not yet in  *)
(*  the list can be peeled once.  The enumeration needs each zero w to *)
(*  be peelable Mult w times, i.e. the full multiplicity must survive  *)
(*  being carried past the earlier factors.  Stated:                   *)
(* ----------------------------------------------------------------- *)

Definition MultTransfers : Prop :=
  forall (l : list C) (G : C -> C) (w : C),
    (forall z, XiC z = Cmul (prodfac l z) (G z)) ->
    ptcont G -> (forall R2, disk_holo G R2) ->
    ~ In w l ->
    Peels G (repeat w (Mult w)).

(* the multiplicity-one case, which peel_one_more already gives *)
Remark MultTransfers_at_one : forall l G w,
  (forall z, XiC z = Cmul (prodfac l z) (G z)) ->
  ptcont G -> (forall R2, disk_holo G R2) ->
  ~ In w l -> XiC w = C0 ->
  Peels G (repeat w 1).
Proof.
  intros l G w Hid Hptc Hhol Hnin Hzw.
  assert (Hpl : XiPeel l)
    by (exists G; split; [ exact Hid | split; assumption ]).
  destruct (peel_one_more l w Hpl Hzw Hnin) as [H [HidH [HpH HhH]]].
  assert (Hent : forall z, exists d,
            is_Cderiv (fun u => Cmul (prodfac [w] u) (H u)) z d).
  { intro z.
    destruct (prodfac_holo [w] z) as [d1 Hd1].
    destruct (HhH (Cmod z + 1) z ltac:(lra)) as [d2 Hd2].
    eexists. apply Cderiv_mul; [ exact Hd1 | exact Hd2 ]. }
  assert (Hpc : ptcont (fun u => Cmul (prodfac [w] u) (H u)))
    by exact (holo_ptcont (fun u => Cmul (prodfac [w] u) (H u)) Hent).
  assert (Hcancel : forall z, G z = Cmul (prodfac [w] z) (H z)).
  { apply (prodfac_cancel l G (fun u => Cmul (prodfac [w] u) (H u)) Hptc Hpc).
    intro z. rewrite <- (Hid z), (HidH z), (prodfac_app l [w] z). ring. }
  cbn [repeat]. exists H. split; [ exact Hcancel | split; [ exact HpH | exact HhH ] ].
Qed.

Print Assumptions MultTransfers_at_one.

(* ================================================================= *)
(*  END XiPeelBuild.v                                                 *)
(* ================================================================= *)

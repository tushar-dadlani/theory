(* ================================================================= *)
(*  XiPeelExtend.v  --  a peel list extends by any UNSATURATED zero.   *)
(*                                                                    *)
(*    peel_add_one : XiPeel l -> count_occ Ceq_dec l w < Mult w ->    *)
(*                     XiPeel (l ++ [w])                              *)
(*    sub_mult_peel : every multiset of zeros that respects the        *)
(*                     multiplicities is a peel list                   *)
(*                                                                    *)
(*  This is the combinatorial heart of the Gap A assembly.  With       *)
(*  Mult_count (XiMultiplicity) bounding every peel list's count of w  *)
(*  ABOVE by Mult w, sub_mult_peel is the exact converse: the peel     *)
(*  lists are PRECISELY the multisets of zeros dominated by Mult.      *)
(*  So ZeroEnum clause 3 -- every prefix of the enumeration is a peel  *)
(*  list -- reduces to a purely combinatorial property of rho, with no *)
(*  analysis left in it.                                              *)
(*                                                                    *)
(*  XiPeelBuild.peel_one_more needed w to be absent from l, and        *)
(*  XiMultTransfer.peel_block appended a whole block at once.  Neither *)
(*  supports the incremental step the construction actually makes:     *)
(*  append ONE copy of a zero that may already be present.  The fix is *)
(*  to permute l into rest ++ repeat w k with w absent from rest --    *)
(*  peel lists are permutation-stable since prodfac is -- and then     *)
(*  XiMultTransfer.peel_step_vanishes applies verbatim.                *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Arith Permutation Classical_Prop.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCalculus
        CHoloCcontC CRemovableExt CFiniteCancel
        JensenMultiZero JensenCountComplete CZeroListFactor
        RiemannXiEntire XiZeroCount XiZeroDensity XiPeelEntire
        XiZeroEnum XiCountData XiMultiplicity XiGseqSkolem XiPeelBuild
        XiMultTransfer XiPeelComplete.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- splitting a list on a value.                             *)
(* ----------------------------------------------------------------- *)

Lemma filter_partition_perm : forall (p : C -> bool) (l : list C),
  Permutation l (filter (fun x => negb (p x)) l ++ filter p l).
Proof.
  intros p. induction l as [| a l IH]; cbn [filter]; [ apply perm_nil | ].
  destruct (p a) eqn:Ha; cbn [negb].
  - (* a goes to the right block *)
    apply Permutation_trans
      with (a :: (filter (fun x => negb (p x)) l ++ filter p l));
      [ apply perm_skip; exact IH | apply Permutation_middle ].
  - cbn [app]. apply perm_skip. exact IH.
Qed.

Lemma notin_filter_neg : forall (w : C) (l : list C),
  ~ In w (filter (fun x => negb (beqC w x)) l).
Proof.
  intros w l Hin.
  apply filter_In in Hin. destruct Hin as [_ Hb].
  unfold beqC in Hb. destruct (Ceq_dec w w) as [_ | N];
    [ cbn in Hb; discriminate | apply N; reflexivity ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the incremental extension.                               *)
(* ----------------------------------------------------------------- *)

Theorem peel_add_one : forall (l : list C) (w : C),
  XiPeel l -> (count_occ Ceq_dec l w < Mult w)%nat -> XiPeel (l ++ [w]).
Proof.
  intros l w Hpl Hcnt.
  set (rest := filter (fun x => negb (beqC w x)) l).
  set (k := count_occ Ceq_dec l w).
  assert (Hperm : Permutation l (rest ++ repeat w k)).
  { unfold rest, k. rewrite <- filter_beqC_repeat.
    apply filter_partition_perm. }
  assert (Hnin : ~ In w rest) by apply notin_filter_neg.
  (* peel list in the split form *)
  destruct (XiPeel_perm l (rest ++ repeat w k) Hperm Hpl)
    as [G [HidG [HpG HhG]]].
  assert (HentG : forall z, exists d, is_Cderiv G z d)
    by (intro z; apply (HhG (Cmod z + 1)); lra).
  assert (Hfull : forall z,
            XiC z = Cmul (prodfac rest z) (Cmul (prodfac (repeat w k) z) (G z))).
  { intro z. rewrite (HidG z), (prodfac_app rest (repeat w k) z). ring. }
  assert (HGw : G w = C0)
    by (apply (peel_step_vanishes rest w k G Hfull HpG HentG Hnin); exact Hcnt).
  destruct (peel_one_gen G w HpG HhG HGw) as [H [HidH [HpH HhH]]].
  (* reassemble as rest ++ repeat w (S k) *)
  assert (Hnew : XiPeel (rest ++ repeat w (S k))).
  { exists H. split; [ | split; assumption ].
    intro z. rewrite (Hfull z), (HidH z).
    rewrite (prodfac_app rest (repeat w (S k)) z).
    cbn [repeat prodfac]. ring. }
  (* permute back to l ++ [w] *)
  apply (XiPeel_perm (rest ++ repeat w (S k)) (l ++ [w])); [ | exact Hnew ].
  apply Permutation_trans with (rest ++ (repeat w k ++ [w])).
  - apply Permutation_app_head.
    cbn [repeat]. apply Permutation_cons_append.
  - rewrite app_assoc. apply Permutation_app_tail.
    apply Permutation_sym. exact Hperm.
Qed.

Print Assumptions peel_add_one.

(* ----------------------------------------------------------------- *)
(*  Part C -- peel lists ARE the multisets of zeros bounded by Mult.   *)
(* ----------------------------------------------------------------- *)

Theorem sub_mult_peel : forall s : list C,
  (forall w, In w s -> XiC w = C0) ->
  (forall w, (count_occ Ceq_dec s w <= Mult w)%nat) ->
  XiPeel s.
Proof.
  induction s as [| a s' IH]; intros Hz Hc; [ apply XiPeel_nil | ].
  assert (Hs' : XiPeel s').
  { apply IH.
    - intros w Hw. apply Hz. right. exact Hw.
    - intro w. pose proof (Hc w) as Hw.
      pose proof (count_occ_cons_neq Ceq_dec) as _.
      destruct (Ceq_dec a w) as [-> | Hne].
      + rewrite (count_occ_cons_eq Ceq_dec s' (eq_refl w)) in Hw. lia.
      + rewrite (count_occ_cons_neq Ceq_dec s' Hne) in Hw. lia. }
  assert (Hlt : (count_occ Ceq_dec s' a < Mult a)%nat).
  { pose proof (Hc a) as Ha.
    rewrite (count_occ_cons_eq Ceq_dec s' (eq_refl a)) in Ha. lia. }
  apply (XiPeel_perm (s' ++ [a]) (a :: s')).
  - apply Permutation_sym. apply Permutation_cons_append.
  - apply peel_add_one; assumption.
Qed.

Print Assumptions sub_mult_peel.

(* the two halves together: peel lists are exactly those multisets *)
Corollary peel_iff_sub_mult : forall s : list C,
  (forall w, In w s -> XiC w = C0) ->
  (XiPeel s <-> forall w, (count_occ Ceq_dec s w <= Mult w)%nat).
Proof.
  intros s Hz. split.
  - intros Hp w. apply Mult_count. exact Hp.
  - intro Hc. apply sub_mult_peel; assumption.
Qed.

Print Assumptions peel_iff_sub_mult.

(* ----------------------------------------------------------------- *)
(*  Part D -- ZeroEnum reduces to four COMBINATORIAL conditions.       *)
(*                                                                    *)
(*  With peel_iff_sub_mult the analysis is finished: nothing below     *)
(*  differentiates, integrates or estimates anything.  What is left of *)
(*  Gap A is to exhibit a sequence rho satisfying (i)-(iv).            *)
(* ----------------------------------------------------------------- *)

Theorem ZeroEnum_of_spec : forall rho : nat -> C,
  (* (i)   every term is a zero *)
  (forall n, XiC (rho n) = C0) ->
  (* (ii)  no zero is over-counted *)
  (forall N w, (count_occ Ceq_dec (takeN rho N) w <= Mult w)%nat) ->
  (* (iii) the moduli escape *)
  (forall B, exists N, forall n, (N <= n)%nat -> B <= Cmod (rho n)) ->
  (* (iv)  each disk is eventually exhausted, to full multiplicity *)
  (forall R, 0 < R -> exists N, forall z, Cmod z < R -> XiC z = C0 ->
       count_occ Ceq_dec (takeN rho N) z = Mult z) ->
  ZeroEnum rho.
Proof.
  intros rho Hz Hcnt Hesc Hexh.
  assert (Hpeel : forall N, XiPeel (takeN rho N)).
  { intro N. apply sub_mult_peel; [ | intro w; apply Hcnt ].
    intros w Hw. unfold takeN in Hw.
    apply in_map_iff in Hw. destruct Hw as [n [Hn _]]. rewrite <- Hn. apply Hz. }
  split; [ | split; [ exact Hesc | split; [ exact Hpeel | ] ] ].
  - (* clause 1 *)
    intros n Hc. pose proof (Hz n) as HX. rewrite Hc in HX.
    exact (XiC_C0_ne0 HX).
  - (* clause 4 *)
    intros R HR. destruct (Hexh R HR) as [N HN].
    destruct (Hpeel N) as [G [HidG [HpG HhG]]].
    exists N, G. split; [ exact HidG | split; [ exact HpG | split; [ exact HhG | ] ] ].
    intros z0 Hz0 Hc.
    (* a zero of G inside the disk would let one more copy be peeled *)
    assert (Hzero : XiC z0 = C0) by (rewrite (HidG z0), Hc; ring).
    assert (Heq : count_occ Ceq_dec (takeN rho N) z0 = Mult z0)
      by (apply HN; assumption).
    destruct (peel_one_gen G z0 HpG HhG Hc) as [H [HidH [HpH HhH]]].
    assert (Hbig : XiPeel (takeN rho N ++ [z0])).
    { apply XiPeel_Peels.
      apply (Peels_app XiC (takeN rho N) [z0] G HidG).
      exists H. split; [ exact HidH | split; assumption ]. }
    pose proof (Mult_count (takeN rho N ++ [z0]) z0 Hbig) as Hle.
    rewrite count_occ_app in Hle.
    cbn [count_occ] in Hle.
    destruct (Ceq_dec z0 z0) as [_ | N0]; [ | apply N0; reflexivity ].
    lia.
Qed.

Print Assumptions ZeroEnum_of_spec.

(* ================================================================= *)
(*  END XiPeelExtend.v                                                *)
(* ================================================================= *)

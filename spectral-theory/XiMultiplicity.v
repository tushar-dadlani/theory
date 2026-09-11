(* ================================================================= *)
(*  XiMultiplicity.v  --  the order of vanishing of xi, as DATA.       *)
(*                                                                    *)
(*    Mult : C -> nat                                                 *)
(*    Mult_spec       : XiPeel (repeat w (Mult w))                    *)
(*    Mult_max        : XiPeel (repeat w k) -> k <= Mult w            *)
(*    Mult_pos_iff    : 1 <= Mult w  <->  XiC w = C0                  *)
(*    Mult_count      : XiPeel l -> count_occ Ceq_dec l w <= Mult w   *)
(*                                                                    *)
(*  Step (c) of the polar scan, and the piece blocker 3 of             *)
(*  docs/zero_enumeration_gap.md turns on.                             *)
(*                                                                    *)
(*  CZeroListFactor.v:30 states the difficulty and the development's   *)
(*  response to it:                                                    *)
(*                                                                    *)
(*     "a REPEATED zero is not [automated].  F = (z - w) . H says      *)
(*      nothing about H w.  'w has multiplicity >= 2' IS the           *)
(*      proposition H w = C0"                                          *)
(*                                                                    *)
(*  -- i.e. multiplicity is a Prop about the current cofactor, and the *)
(*  chain was built to avoid ever needing it as a number.  It is a     *)
(*  number now, by exactly the route that gave XiCountData.Ncount:     *)
(*  "w has multiplicity at least k" is XiPeel (repeat w k), a Prop     *)
(*  that is downward closed in k and bounded above (xi_count_peel at   *)
(*  radius |w|+1), so CDescription.prop_dec decides it into Type and   *)
(*  ConstructiveEpsilon.epsilon_smallest finds the largest k.  Search  *)
(*  over nat again; no choice.                                        *)
(*                                                                    *)
(*  Mult_count is the structural payoff: NO peel list can contain w    *)
(*  more than Mult w times.  It follows from XiZeroDensity.XiPeel_     *)
(*  filter -- filtering a peel list to the copies of w leaves a peel   *)
(*  list, and that filtered list IS repeat w (count_occ l w).          *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Arith Classical_Prop ConstructiveEpsilon.
Require Import ComplexField Cmodulus Holomorphic CDeriv
        JensenMultiZero JensenCountComplete CZeroListFactor CRemovableExt
        CDescription RiemannXiEntire XiZeroCount XiZeroDensity XiPeelEntire
        XiInfinitelyManyZeros XiCountData.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- "multiplicity at least k" as a predicate.                *)
(* ----------------------------------------------------------------- *)

Definition MultLen (w : C) (k : nat) : Prop := XiPeel (repeat w k).

Lemma MultLen_0 : forall w, MultLen w 0.
Proof. intro w. unfold MultLen. cbn [repeat]. apply XiPeel_nil. Qed.

Lemma MultLen_down : forall w k, MultLen w (S k) -> MultLen w k.
Proof.
  intros w k H. unfold MultLen in *. cbn [repeat] in H.
  exact (XiPeel_tail w (repeat w k) H).
Qed.

Lemma repeat_in : forall (w x : C) (k : nat), In x (repeat w k) -> x = w.
Proof.
  intros w x k. induction k as [| k IH]; cbn [repeat]; [ contradiction | ].
  intros [-> | H]; [ reflexivity | apply IH; exact H ].
Qed.

Lemma MultLen_bound : forall w k, MultLen w k -> INR k <= Bxi (Cmod w + 1).
Proof.
  intros w k H.
  assert (Hr : 0 < Cmod w + 1) by (pose proof (Cmod_nonneg w); lra).
  pose proof (xi_count_peel (Cmod w + 1) (repeat w k) Hr H) as Hb.
  rewrite repeat_length in Hb. apply Hb.
  intros x Hx. rewrite (repeat_in w x k Hx). lra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the multiplicity, as data.                               *)
(* ----------------------------------------------------------------- *)

Definition Mpred (w : C) (k : nat) : Prop := ~ MultLen w (S k).

Lemma Mpred_dec : forall w k, {Mpred w k} + {~ Mpred w k}.
Proof. intros w k. apply prop_dec. Qed.

Lemma Mpred_ex : forall w, exists k, Mpred w k.
Proof.
  intro w.
  set (T := Rmax (Bxi (Cmod w + 1)) 1).
  assert (HT : 0 < T) by (pose proof (Rmax_r (Bxi (Cmod w + 1)) 1); unfold T; lra).
  exists (Z.to_nat (up T)).
  intro Hc.
  pose proof (MultLen_bound w (S (Z.to_nat (up T))) Hc) as Hb.
  pose proof (INR_to_nat_up T HT) as Hup.
  assert (HBT : Bxi (Cmod w + 1) <= T) by (unfold T; apply Rmax_l).
  assert (Hle : INR (Z.to_nat (up T)) <= INR (S (Z.to_nat (up T))))
    by (apply le_INR; lia).
  lra.
Qed.

Definition Mult (w : C) : nat :=
  proj1_sig (epsilon_smallest (Mpred w) (Mpred_dec w) (Mpred_ex w)).

Lemma Mult_not_succ : forall w, ~ MultLen w (S (Mult w)).
Proof.
  intro w. unfold Mult.
  exact (proj1 (proj2_sig (epsilon_smallest (Mpred w) (Mpred_dec w) (Mpred_ex w)))).
Qed.

Lemma Mult_min : forall w k, ~ MultLen w (S k) -> (Mult w <= k)%nat.
Proof.
  intros w k Hk. unfold Mult.
  exact (proj2 (proj2_sig
           (epsilon_smallest (Mpred w) (Mpred_dec w) (Mpred_ex w))) k Hk).
Qed.

Theorem Mult_spec : forall w, MultLen w (Mult w).
Proof.
  intro w. destruct (Mult w) eqn:E; [ apply MultLen_0 | ].
  assert (Hn : ~ Mpred w n) by (intro Hq; pose proof (Mult_min w n Hq); lia).
  unfold Mpred in Hn. apply NNPP in Hn. exact Hn.
Qed.

Lemma MultLen_down_le : forall w m k, (m <= k)%nat -> MultLen w k -> MultLen w m.
Proof.
  intros w m k Hmk. induction k as [| k IH]; intro H.
  - replace m with 0%nat by lia. exact H.
  - destruct (Nat.eq_dec m (S k)) as [-> | Hne]; [ exact H | ].
    apply IH; [ lia | apply MultLen_down; exact H ].
Qed.

Theorem Mult_max : forall w k, MultLen w k -> (k <= Mult w)%nat.
Proof.
  intros w k Hk. destruct (le_lt_dec k (Mult w)) as [H | H]; [ exact H | ].
  exfalso. apply (Mult_not_succ w).
  apply (MultLen_down_le w (S (Mult w)) k); [ lia | exact Hk ].
Qed.

Print Assumptions Mult_spec.

(* ----------------------------------------------------------------- *)
(*  Part C -- Mult w >= 1 exactly when w is a zero.                     *)
(* ----------------------------------------------------------------- *)

Lemma XiPeel_single : forall w, XiC w = C0 -> XiPeel [w].
Proof.
  intros w Hw.
  set (R2 := 2 * Cmod w + 3).
  pose proof (Cmod_nonneg w) as Hm0.
  assert (HR2 : 1 < R2) by (unfold R2; lra).
  destruct (DivBy_distinct XiC R2 [w] HR2 ltac:(repeat constructor; auto)
              ltac:(intros x [-> | []]; unfold R2; lra)
              ltac:(intros x [-> | []]; exact Hw)
              (XiC_disk_holo R2) XiC_ptcont)
    as [G [Hid [Hhol Hptc]]].
  assert (Hent : forall z, exists d, is_Cderiv G z d).
  { apply (peel_cofactor_entire [w] G (Cmod w + 1) R2);
      [ lra | unfold R2; lra | exact Hid | exact Hhol | ].
    intros x [-> | []]. lra. }
  exists G. split; [ exact Hid | split; [ exact Hptc | ] ].
  intros R3 z _. apply Hent.
Qed.

Theorem Mult_pos_iff : forall w, (1 <= Mult w)%nat <-> XiC w = C0.
Proof.
  intro w. split.
  - intro H.
    pose proof (Mult_spec w) as Hp.
    assert (H1 : MultLen w 1) by (apply (MultLen_down_le w 1 (Mult w)); assumption).
    unfold MultLen in H1. cbn [repeat] in H1.
    destruct H1 as [G [Hid _]].
    rewrite (Hid w), (prodfac_zero_in [w] w ltac:(left; reflexivity)). ring.
  - intro H. apply Mult_max. unfold MultLen. cbn [repeat].
    apply XiPeel_single; exact H.
Qed.

Print Assumptions Mult_pos_iff.

(* ----------------------------------------------------------------- *)
(*  Part D -- no peel list can over-count a zero.                      *)
(* ----------------------------------------------------------------- *)

Definition beqC (w x : C) : bool := if Ceq_dec x w then true else false.

Lemma filter_beqC_repeat : forall (w : C) (l : list C),
  filter (beqC w) l = repeat w (count_occ Ceq_dec l w).
Proof.
  intros w l. induction l as [| a l' IH]; cbn [filter count_occ]; [ reflexivity | ].
  unfold beqC at 1. destruct (Ceq_dec a w) as [-> | Hne].
  - cbn [repeat]. rewrite IH. reflexivity.
  - exact IH.
Qed.

Theorem Mult_count : forall (l : list C) (w : C),
  XiPeel l -> (count_occ Ceq_dec l w <= Mult w)%nat.
Proof.
  intros l w Hp. apply Mult_max. unfold MultLen.
  rewrite <- filter_beqC_repeat. apply XiPeel_filter. exact Hp.
Qed.

Print Assumptions Mult_count.

(* ================================================================= *)
(*  END XiMultiplicity.v                                              *)
(* ================================================================= *)

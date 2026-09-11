(* ================================================================= *)
(*  XiCountData.v  --  the zero count as DATA.                         *)
(*                                                                    *)
(*    Ncount : R -> nat                                                *)
(*    Ncount_spec : PeelLenR R (Ncount R)                              *)
(*    Ncount_max  : PeelLenR R n -> n <= Ncount R                      *)
(*    Ncount_mono : R1 <= R2 -> Ncount R1 <= Ncount R2                 *)
(*    Ncount_jump : Ncount R1 < Ncount R2 ->                           *)
(*                    exists z, XiC z = C0 /\ R1 <= Cmod z < R2        *)
(*                                                                    *)
(*  This closes blocker 2 of docs/zero_enumeration_gap.md.  Every      *)
(*  count in the repo has the shape INR (length L) <= bound with L an  *)
(*  INPUT -- statements that are true of a function with no zeros at   *)
(*  all -- and the one place a list is produced (CZeroFree.v:98,       *)
(*  bounded_has_max + classic) yields an opaque Prop witness that      *)
(*  cannot be eliminated into Type.  So nothing in the repo could      *)
(*  COUNT; it could only bound.                                       *)
(*                                                                    *)
(*  WHY IT IS NOW AVAILABLE.  Two things landed that were not there    *)
(*  before.  XiPeelEntire.xi_XiPeel gives XiPeel for a concrete list   *)
(*  at each radius, so the predicate                                   *)
(*    PeelLenR R n := exists l, XiPeel l /\ moduli < R /\ length l = n *)
(*  is inhabited and bounded (XiZeroDensity.xi_count_peel).  And       *)
(*  CDescription.prop_dec decides ANY Prop into Type from sig_not_dec  *)
(*  + classic, so ConstructiveEpsilon.epsilon_smallest -- itself       *)
(*  axiom-free -- can search nat for the least n with no peel of       *)
(*  length n+1.  That n is the count.                                  *)
(*                                                                    *)
(*  The search is over NAT, which is exactly the case the four-axiom   *)
(*  budget affords (XiTMSelect.v:13-20 makes the same point for its    *)
(*  own selector).  No choice is used and none is needed: the count is *)
(*  a natural number determined by a decidable-into-Type predicate.    *)
(*                                                                    *)
(*  Ncount_jump is the payoff and the reason blocker 2 mattered: the   *)
(*  count as data is monotone in the radius, and WHERE IT JUMPS THERE  *)
(*  IS A ZERO.  That is the scan step -- sweep the radius outward and  *)
(*  read off zeros from the jumps -- without ever selecting one.       *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Znat
        Classical_Prop Classical_Pred_Type ConstructiveEpsilon.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCcontC
        JensenMultiZero JensenCountComplete CDyadicSum CDescription
        RiemannXiEntire XiZeroCount XiZeroDensity XiPeelEntire
        XiInfinitelyManyZeros ZeroCountSandwich.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the length predicate.                                    *)
(* ----------------------------------------------------------------- *)

Definition PeelLenR (R : R) (n : nat) : Prop :=
  exists l : list C,
    XiPeel l /\ (forall w, In w l -> Cmod w < R) /\ length l = n.

Lemma XiPeel_nil : XiPeel nil.
Proof.
  exists XiC. split; [ | split ].
  - intro z. cbn [prodfac]. ring.
  - exact XiC_ptcont.
  - intros R2. apply XiC_disk_holo.
Qed.

Lemma XiPeel_tail : forall a l, XiPeel (a :: l) -> XiPeel l.
Proof.
  intros a l [G [Hid [_ Hhol]]].
  assert (Hent : forall z, exists d, is_Cderiv (fun w => Cmul (Cminus w a) (G w)) z d).
  { intro z.
    destruct (Hhol (Cmod z + 1) z ltac:(lra)) as [dG HdG].
    eexists. apply Cderiv_mul; [ | exact HdG ].
    apply (Cderiv_minus (fun w => w) (fun _ => a) z C1 C0);
      [ apply Cderiv_id | apply Cderiv_const ]. }
  exists (fun w => Cmul (Cminus w a) (G w)). split; [ | split ].
  - intro z. rewrite (Hid z). cbn [prodfac]. ring.
  - exact (holo_ptcont (fun w => Cmul (Cminus w a) (G w)) Hent).
  - intros R2 z _. apply Hent.
Qed.

Lemma PeelLenR_0 : forall R, PeelLenR R 0.
Proof. intro R. exists nil. split; [ apply XiPeel_nil | split; [ | reflexivity ] ].
       intros w []. Qed.

Lemma PeelLenR_down : forall R n, PeelLenR R (S n) -> PeelLenR R n.
Proof.
  intros R n [l [Hp [Hsm Hlen]]].
  destruct l as [| a l']; [ discriminate | ].
  exists l'. split; [ exact (XiPeel_tail a l' Hp) | split ].
  - intros w Hw. apply Hsm. right. exact Hw.
  - cbn [length] in Hlen. lia.
Qed.

Lemma PeelLenR_down_le : forall R m n, (m <= n)%nat -> PeelLenR R n -> PeelLenR R m.
Proof.
  intros R m n Hmn. induction n as [| n IH]; intro H.
  - replace m with 0%nat by lia. exact H.
  - destruct (Nat.eq_dec m (S n)) as [-> | Hne]; [ exact H | ].
    apply IH; [ lia | apply PeelLenR_down; exact H ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the predicate is bounded, so the search terminates.      *)
(* ----------------------------------------------------------------- *)

Definition Qpred (R : R) (n : nat) : Prop := ~ PeelLenR R (S n).

Lemma Qpred_dec : forall R n, {Qpred R n} + {~ Qpred R n}.
Proof. intros R n. apply prop_dec. Qed.

Lemma Qpred_ex : forall R, exists n, Qpred R n.
Proof.
  intro R. destruct (Rlt_le_dec 0 R) as [Hpos | Hnp].
  - set (T := Rmax (Bxi R) 1).
    assert (HT : 0 < T) by (pose proof (Rmax_r (Bxi R) 1); unfold T; lra).
    exists (Z.to_nat (up T)).
    intros [l [Hp [Hsm Hlen]]].
    pose proof (xi_count_peel R l Hpos Hp Hsm) as Hb.
    rewrite Hlen in Hb.
    pose proof (INR_to_nat_up T HT) as Hup.
    assert (HBT : Bxi R <= T) by (unfold T; apply Rmax_l).
    assert (Hle : INR (Z.to_nat (up T)) <= INR (S (Z.to_nat (up T))))
      by (apply le_INR; lia).
    lra.
  - exists 0%nat. intros [l [_ [Hsm Hlen]]].
    destruct l as [| w l']; [ discriminate | ].
    pose proof (Hsm w ltac:(left; reflexivity)) as Hw.
    pose proof (Cmod_nonneg w). lra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- the count, as data.                                      *)
(* ----------------------------------------------------------------- *)

Definition Ncount (R : R) : nat :=
  proj1_sig (epsilon_smallest (Qpred R) (Qpred_dec R) (Qpred_ex R)).

Lemma Ncount_not_succ : forall R, ~ PeelLenR R (S (Ncount R)).
Proof.
  intro R. unfold Ncount.
  exact (proj1 (proj2_sig (epsilon_smallest (Qpred R) (Qpred_dec R) (Qpred_ex R)))).
Qed.

Lemma Ncount_min : forall R k, ~ PeelLenR R (S k) -> (Ncount R <= k)%nat.
Proof.
  intros R k Hk. unfold Ncount.
  exact (proj2 (proj2_sig (epsilon_smallest (Qpred R) (Qpred_dec R) (Qpred_ex R))) k Hk).
Qed.

Theorem Ncount_spec : forall R, PeelLenR R (Ncount R).
Proof.
  intro R. destruct (Ncount R) eqn:E; [ apply PeelLenR_0 | ].
  assert (Hn : ~ Qpred R n).
  { intro Hq. pose proof (Ncount_min R n Hq). lia. }
  unfold Qpred in Hn. apply NNPP in Hn. exact Hn.
Qed.

Theorem Ncount_max : forall R n, PeelLenR R n -> (n <= Ncount R)%nat.
Proof.
  intros R n Hn. destruct (le_lt_dec n (Ncount R)) as [H | H]; [ exact H | ].
  exfalso. apply (Ncount_not_succ R).
  apply (PeelLenR_down_le R (S (Ncount R)) n); [ lia | exact Hn ].
Qed.

Print Assumptions Ncount_spec.

(* ----------------------------------------------------------------- *)
(*  Part D -- monotone, and it jumps exactly at zeros.                 *)
(* ----------------------------------------------------------------- *)

Theorem Ncount_mono : forall R1 R2, R1 <= R2 -> (Ncount R1 <= Ncount R2)%nat.
Proof.
  intros R1 R2 H12.
  destruct (Ncount_spec R1) as [l [Hp [Hsm Hlen]]].
  apply Ncount_max. exists l. split; [ exact Hp | split; [ | exact Hlen ] ].
  intros w Hw. pose proof (Hsm w Hw). lra.
Qed.

Theorem Ncount_jump : forall R1 R2, R1 <= R2 ->
  (Ncount R1 < Ncount R2)%nat ->
  exists z, XiC z = C0 /\ R1 <= Cmod z /\ Cmod z < R2.
Proof.
  intros R1 R2 H12 Hlt.
  destruct (Ncount_spec R2) as [l2 [Hp2 [Hsm2 Hlen2]]].
  destruct (classic (forall w, In w l2 -> Cmod w < R1)) as [Hall | Hno].
  - exfalso.
    assert (Hpl : PeelLenR R1 (Ncount R2))
      by (exists l2; split; [ exact Hp2 | split; [ exact Hall | exact Hlen2 ] ]).
    pose proof (Ncount_max R1 (Ncount R2) Hpl). lia.
  - apply not_all_ex_not in Hno. destruct Hno as [w Hw].
    apply imply_to_and in Hw. destruct Hw as [Hin Hnlt].
    exists w. split; [ | split ].
    + destruct Hp2 as [G [Hid _]].
      rewrite (Hid w), (prodfac_zero_in l2 w Hin). ring.
    + apply Rnot_lt_le. exact Hnlt.
    + apply Hsm2. exact Hin.
Qed.

Print Assumptions Ncount_jump.

(* ----------------------------------------------------------------- *)
(*  Part E -- the count is unbounded, since the zeros are.             *)
(* ----------------------------------------------------------------- *)

Lemma many_distinct_zeros : forall k : nat,
  exists s : list C, NoDup s /\ length s = k /\ (forall w, In w s -> XiC w = C0).
Proof.
  induction k as [| k [s [Hnd [Hlen Hz]]]].
  - exists nil. split; [ constructor | split; [ reflexivity | intros w [] ] ].
  - destruct (xi_zero_outside s) as [z [Hz0 Hnin]].
    exists (z :: s). split; [ constructor; assumption | split ].
    + cbn [length]. lia.
    + intros w [-> | Hw]; [ exact Hz0 | apply Hz; exact Hw ].
Qed.

Theorem Ncount_unbounded : forall k : nat, exists R, 0 < R /\ (k <= Ncount R)%nat.
Proof.
  intro k. destruct (many_distinct_zeros k) as [s [Hnd [Hlen Hz]]].
  set (Rk := maxmod s + 1).
  assert (HR : 0 < Rk) by (pose proof (maxmod_nonneg s); unfold Rk; lra).
  destruct (xi_XiPeel Rk HR) as [l [Hp [Hsm [_ Hcomp]]]].
  assert (Hincl : incl s l).
  { intros w Hw. apply Hcomp.
    - pose proof (maxmod_ub s w Hw). unfold Rk. lra.
    - apply Hz; exact Hw. }
  assert (Hlen2 : (length s <= length l)%nat)
    by (apply NoDup_incl_length; assumption).
  assert (Hpl : PeelLenR Rk (length l))
    by (exists l; split; [ exact Hp | split; [ exact Hsm | reflexivity ] ]).
  pose proof (Ncount_max Rk (length l) Hpl).
  exists Rk. split; [ exact HR | lia ].
Qed.

Print Assumptions Ncount_unbounded.

(* ----------------------------------------------------------------- *)
(*  Part F -- a concrete value check.  ZeroCountSandwich exhibits nine *)
(*  distinct zeros of modulus < 50 (NineZeros, by IVT on sign changes  *)
(*  of Re Xi(1/2+it) with vm_compute quadrature), so the abstract      *)
(*  count must see them.                                              *)
(* ----------------------------------------------------------------- *)

Corollary Ncount_50_ge_9 : (9 <= Ncount 50)%nat.
Proof.
  destruct zero_count_sandwich as [s [Hnd [Hlen [Hprop _]]]].
  destruct (xi_XiPeel 50 ltac:(lra)) as [l [Hp [Hsm [_ Hcomp]]]].
  assert (Hincl : incl s l).
  { intros w Hw. destruct (Hprop w Hw) as [Hz [_ Hm]].
    apply Hcomp; assumption. }
  assert (Hlen2 : (length s <= length l)%nat)
    by (apply NoDup_incl_length; assumption).
  assert (Hpl : PeelLenR 50 (length l))
    by (exists l; split; [ exact Hp | split; [ exact Hsm | reflexivity ] ]).
  pose proof (Ncount_max 50 (length l) Hpl). lia.
Qed.

Print Assumptions Ncount_50_ge_9.

(* ================================================================= *)
(*  END XiCountData.v                                                 *)
(* ================================================================= *)

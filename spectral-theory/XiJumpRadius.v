(* ================================================================= *)
(*  XiJumpRadius.v  --  the jump radii of the zero count are ATTAINED. *)
(*                                                                    *)
(*    rjump : nat -> R                                                *)
(*    rjump_attained : forall n, exists z, XiC z = C0 /\ Cmod z = rjump n
*)
(*                                                                    *)
(*  Step (a) of the polar-scan construction, and the one genuinely     *)
(*  new mathematical step in it.                                      *)
(*                                                                    *)
(*  THE PICTURE.  XiCountData.Ncount is a staircase in the radius:     *)
(*  flat except at isolated radii where it steps up, and by            *)
(*  Ncount_jump every riser pins a zero into the annulus it spans.     *)
(*  rjump n is the n-th riser, defined as                              *)
(*      rjump n := sup { r >= 0 | Ncount r <= n },                     *)
(*  which is DATA -- Raxioms.completeness turns an arbitrary Prop      *)
(*  predicate on R into a real -- with no choice anywhere.  The        *)
(*  content of this file is that a zero sits at modulus EXACTLY        *)
(*  rjump n, not merely arbitrarily close to it.                       *)
(*                                                                    *)
(*  WHY NO LIMIT IS TAKEN.  Ncount_jump gives, for every eps, a zero   *)
(*  with modulus within eps of rjump n.  Pushing eps to 0 would need a *)
(*  convergent subsequence, i.e. choice, which the four-axiom budget   *)
(*  forbids.  The way through is finiteness instead: XiPeelEntire.     *)
(*  xi_XiPeel gives a FINITE list containing every zero of modulus     *)
(*  < rjump n + 1, so only finitely many moduli occur near rjump n,    *)
(*  so there is a genuine GAP around it unless some zero sits on it.   *)
(*  mingap below measures that gap; taking eps smaller than it forces  *)
(*  the zero produced by Ncount_jump to have modulus exactly rjump n.  *)
(*  Finiteness replaces compactness, and the argument stays choice-free.*)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Classical_Prop.
Require Import ComplexField Cmodulus Holomorphic CDeriv
        JensenMultiZero JensenCountComplete CDyadicSum
        RiemannXiEntire XiZeroCount XiZeroDensity XiZeroModulus
        XiPeelEntire XiInfinitelyManyZeros XiCountData.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the gap between a real and the moduli of a finite list.  *)
(* ----------------------------------------------------------------- *)

Fixpoint mingap (l : list C) (t : R) : R :=
  match l with
  | nil => 1
  | w :: l' => if Req_EM_T (Cmod w) t
               then mingap l' t
               else Rmin (Rabs (Cmod w - t)) (mingap l' t)
  end.

Lemma mingap_pos : forall l t, 0 < mingap l t.
Proof.
  induction l as [| w l' IH]; intro t; cbn [mingap]; [ lra | ].
  destruct (Req_EM_T (Cmod w) t) as [He | Hne]; [ apply IH | ].
  unfold Rmin; destruct (Rle_dec (Rabs (Cmod w - t)) (mingap l' t)).
  - apply Rabs_pos_lt. lra.
  - apply IH.
Qed.

Lemma mingap_le : forall l t w,
  In w l -> Cmod w <> t -> mingap l t <= Rabs (Cmod w - t).
Proof.
  induction l as [| a l' IH]; intros t w Hin Hne; [ contradiction | ].
  cbn [mingap]. destruct Hin as [-> | Hin].
  - destruct (Req_EM_T (Cmod w) t) as [He | _]; [ contradiction | apply Rmin_l ].
  - destruct (Req_EM_T (Cmod a) t) as [_ | _];
      [ apply IH; assumption | ].
    apply Rle_trans with (mingap l' t); [ apply Rmin_r | apply IH; assumption ].
Qed.

(* the contrapositive, in the form the attainment argument uses *)
Lemma mingap_forces_eq : forall l t w,
  In w l -> Rabs (Cmod w - t) < mingap l t -> Cmod w = t.
Proof.
  intros l t w Hin Hlt.
  destruct (Req_EM_T (Cmod w) t) as [He | Hne]; [ exact He | ].
  exfalso. pose proof (mingap_le l t w Hin Hne). lra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- attainment at any strict jump point.                     *)
(* ----------------------------------------------------------------- *)

Theorem jump_attained : forall t : R, 0 < t ->
  (forall r, 0 <= r -> r < t -> (Ncount r <= Ncount t)%nat) ->
  (forall r, t < r -> (Ncount t < Ncount r)%nat) ->
  exists z, XiC z = C0 /\ Cmod z = t.
Proof.
  intros t Ht Hbelow Habove.
  destruct (xi_XiPeel (t + 1) ltac:(lra)) as [l [_ [_ [_ Hcomp]]]].
  set (d := Rmin (mingap l t) 1).
  assert (Hd : 0 < d)
    by (unfold d; pose proof (mingap_pos l t); unfold Rmin;
        destruct (Rle_dec (mingap l t) 1); lra).
  assert (Hdg : d <= mingap l t) by (unfold d; apply Rmin_l).
  assert (Hd1 : d <= 1) by (unfold d; apply Rmin_r).
  set (R1 := Rmax (t - d / 2) 0).
  set (R2 := t + d / 2).
  assert (HR1t : R1 < t)
    by (unfold R1; unfold Rmax; destruct (Rle_dec (t - d / 2) 0); lra).
  assert (HR10 : 0 <= R1) by (unfold R1; apply Rmax_r).
  assert (H12 : R1 <= R2) by (unfold R2; lra).
  assert (Hjump : (Ncount R1 < Ncount R2)%nat).
  { apply Nat.le_lt_trans with (Ncount t).
    - apply Hbelow; assumption.
    - apply Habove. unfold R2. lra. }
  destruct (Ncount_jump R1 R2 H12 Hjump) as [z [Hz [Hlo Hhi]]].
  exists z. split; [ exact Hz | ].
  apply (mingap_forces_eq l t z).
  - apply Hcomp; [ unfold R2 in Hhi; lra | exact Hz ].
  - assert (HloT : t - d / 2 <= Cmod z)
      by (unfold R1 in Hlo; pose proof (Rmax_l (t - d / 2) 0); lra).
    unfold R2 in Hhi.
    apply Rabs_def1; lra.
Qed.

Print Assumptions jump_attained.

(* ----------------------------------------------------------------- *)
(*  Part C -- the jump radii, as data.                                 *)
(* ----------------------------------------------------------------- *)

Definition Ejump (n : nat) (r : R) : Prop := 0 <= r /\ (Ncount r <= n)%nat.

Lemma Ncount_0 : Ncount 0 = 0%nat.
Proof.
  assert (Hq : ~ PeelLenR 0 1).
  { intros [l [_ [Hsm Hlen]]].
    destruct l as [| w l']; [ discriminate | ].
    pose proof (Hsm w ltac:(left; reflexivity)).
    pose proof (Cmod_nonneg w). lra. }
  pose proof (Ncount_min 0 0 Hq). lia.
Qed.

Lemma Ejump_ne : forall n, exists r, Ejump n r.
Proof. intro n. exists 0. split; [ lra | rewrite Ncount_0; lia ]. Qed.

Lemma Ejump_bound : forall n, bound (Ejump n).
Proof.
  intro n. destruct (Ncount_unbounded (S n)) as [Rb [HRb Hge]].
  exists Rb. intros r [Hr0 Hrn].
  destruct (Rle_lt_dec r Rb) as [H | H]; [ exact H | ].
  exfalso. pose proof (Ncount_mono Rb r ltac:(lra)). lia.
Qed.

Definition rjump (n : nat) : R :=
  proj1_sig (completeness (Ejump n) (Ejump_bound n) (Ejump_ne n)).

Lemma rjump_lub : forall n, is_lub (Ejump n) (rjump n).
Proof.
  intro n. unfold rjump.
  exact (proj2_sig (completeness (Ejump n) (Ejump_bound n) (Ejump_ne n))).
Qed.

Lemma rjump_below : forall n r, 0 <= r -> r < rjump n -> (Ncount r <= n)%nat.
Proof.
  intros n r Hr0 Hlt.
  destruct (rjump_lub n) as [_ Hleast].
  destruct (classic (Ncount r <= n)%nat) as [H | H]; [ exact H | exfalso ].
  (* r would then be an upper bound for Ejump n *)
  assert (Hub : is_upper_bound (Ejump n) r).
  { intros x [Hx0 Hxn].
    destruct (Rle_lt_dec x r) as [Hle | Hgt]; [ exact Hle | exfalso ].
    pose proof (Ncount_mono r x ltac:(lra)). lia. }
  pose proof (Hleast r Hub). lra.
Qed.

Lemma rjump_above : forall n r, rjump n < r -> (n < Ncount r)%nat.
Proof.
  intros n r Hlt.
  destruct (rjump_lub n) as [Hub _].
  destruct (classic (n < Ncount r)%nat) as [H | H]; [ exact H | exfalso ].
  assert (Hj0 : 0 <= rjump n)
    by (apply Hub; split; [ lra | rewrite Ncount_0; lia ]).
  assert (Hr0 : 0 <= r) by lra.
  assert (Hle : (Ncount r <= n)%nat) by lia.
  pose proof (Hub r (conj Hr0 Hle)). lra.
Qed.

Lemma rjump_pos : forall n, 0 < rjump n.
Proof.
  intro n. destruct xi_zero_modulus_lower as [r0 [Hr0 Hall]].
  destruct (rjump_lub n) as [Hub _].
  assert (Hc : (Ncount r0 <= 0)%nat).
  { assert (Hq : ~ PeelLenR r0 1).
    { intros [l [Hp [Hsm Hlen]]].
      destruct l as [| w l']; [ discriminate | ].
      assert (Hin : In w (w :: l')) by (left; reflexivity).
      pose proof (Hsm w Hin) as Hlt.
      destruct Hp as [G [Hid _]].
      assert (Hzw : XiC w = C0)
        by (rewrite (Hid w), (prodfac_zero_in (w :: l') w Hin); ring).
      pose proof (Hall w Hzw). lra. }
    pose proof (Ncount_min r0 0 Hq). lia. }
  assert (Hr00 : 0 <= r0) by lra.
  assert (Hcn : (Ncount r0 <= n)%nat) by lia.
  pose proof (Hub r0 (conj Hr00 Hcn)). lra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part D -- the staircase is LEFT-CONTINUOUS, by finiteness.         *)
(*                                                                    *)
(*  A peel list at radius t has finitely many elements, every one of   *)
(*  modulus STRICTLY below t, so it is already a peel list at some     *)
(*  smaller radius.  Hence Ncount does not actually rise AT t: it      *)
(*  agrees with its value slightly to the left.  That is what pins     *)
(*  Ncount (rjump n) <= n, and it is again finiteness doing the work   *)
(*  that a limit would otherwise have to do.                           *)
(* ----------------------------------------------------------------- *)

Lemma maxmod_lt : forall l t, 0 < t ->
  (forall w, In w l -> Cmod w < t) -> maxmod l < t.
Proof.
  induction l as [| a l' IH]; intros t Ht H; cbn [maxmod]; [ lra | ].
  apply Rmax_lub_lt.
  - apply H. left; reflexivity.
  - apply IH; [ exact Ht | intros w Hw; apply H; right; exact Hw ].
Qed.

Lemma Ncount_left : forall t, 0 < t ->
  exists r, 0 <= r /\ r < t /\ Ncount t = Ncount r.
Proof.
  intros t Ht.
  destruct (Ncount_spec t) as [l [Hp [Hsm Hlen]]].
  assert (Hmx : maxmod l < t) by (apply maxmod_lt; assumption).
  assert (Hm0 : 0 <= maxmod l) by apply maxmod_nonneg.
  set (r := (maxmod l + t) / 2).
  assert (Hr0 : 0 <= r) by (unfold r; lra).
  assert (Hrt : r < t) by (unfold r; lra).
  exists r. split; [ exact Hr0 | split; [ exact Hrt | ] ].
  apply Nat.le_antisymm.
  - (* Ncount t <= Ncount r : l is already a peel at radius r *)
    rewrite <- Hlen. apply Ncount_max.
    exists l. split; [ exact Hp | split; [ | reflexivity ] ].
    intros w Hw. pose proof (maxmod_ub l w Hw). unfold r. lra.
  - apply Ncount_mono. lra.
Qed.

Lemma Ncount_rjump_le : forall n, (Ncount (rjump n) <= n)%nat.
Proof.
  intro n. destruct (Ncount_left (rjump n) (rjump_pos n)) as [r [Hr0 [Hrt Heq]]].
  rewrite Heq. apply rjump_below; assumption.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part E -- every jump radius is the modulus of an actual zero.      *)
(* ----------------------------------------------------------------- *)

Theorem rjump_attained : forall n, exists z, XiC z = C0 /\ Cmod z = rjump n.
Proof.
  intro n. apply jump_attained; [ apply rjump_pos | | ].
  - intros r Hr0 Hlt. apply Ncount_mono. lra.
  - intros r Hlt.
    apply Nat.le_lt_trans with n;
      [ apply Ncount_rjump_le | apply rjump_above; exact Hlt ].
Qed.

Print Assumptions rjump_attained.

Theorem rjump_mono : forall m n, (m <= n)%nat -> rjump m <= rjump n.
Proof.
  intros m n Hmn.
  destruct (rjump_lub m) as [_ Hleastm].
  apply Hleastm. intros x [Hx0 Hxm].
  destruct (rjump_lub n) as [Hubn _].
  apply Hubn. split; [ exact Hx0 | lia ].
Qed.

Print Assumptions rjump_mono.

(* ================================================================= *)
(*  END XiJumpRadius.v                                                *)
(* ================================================================= *)

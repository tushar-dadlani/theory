(* ================================================================= *)
(*  XiLexCount.v  --  the angular tie-break: counting zeros in the     *)
(*  LEXICOGRAPHIC order on (|z|, Im z), and attainment in the second   *)
(*  coordinate.                                                       *)
(*                                                                    *)
(*    Nlex : R -> R -> nat                                            *)
(*    Nlex_jump : Nlex r t1 < Nlex r t2 ->                            *)
(*      exists z, XiC z = C0 /\ Cmod z = r /\ t1 <= Im z < t2         *)
(*    lex_jump_attained : at a jump in t, a zero sits at (r, t) exactly*)
(*                                                                    *)
(*  Step (b) of the polar scan.  XiJumpRadius.rjump_attained pins the  *)
(*  MODULUS of the n-th zero; this pins the second coordinate, and     *)
(*  together they pin the zero, because                               *)
(*  ZetaOpenStrip.XiC_zeros_in_open_strip gives 0 < Re z for every     *)
(*  zero, so Re z = +sqrt(|z|^2 - (Im z)^2) is forced.  Two            *)
(*  coordinates suffice; no third tie-break is needed, and in          *)
(*  particular no total order on C has to be invented (which           *)
(*  XiZeroEnum.v:21-26 rightly refused to do).                        *)
(*                                                                    *)
(*  Everything is the XiCountData.Ncount construction again, with      *)
(*  "modulus below r" replaced by "lexicographically below (r,t)":     *)
(*  the predicate is downward closed in the length (drop the head) and *)
(*  bounded above (every element has modulus <= r, so xi_count_peel at *)
(*  radius r+1 applies), so CDescription.prop_dec decides it into Type *)
(*  and ConstructiveEpsilon.epsilon_smallest finds the largest length. *)
(*                                                                    *)
(*  gapf generalises XiJumpRadius.mingap from Cmod to an arbitrary     *)
(*  coordinate function; mingap is its Cmod instance and could be      *)
(*  replaced by it, which is left as a tidy-up rather than done here.  *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Arith
        Classical_Prop Classical_Pred_Type ConstructiveEpsilon.
Require Import ComplexField Cmodulus Holomorphic CDeriv
        JensenMultiZero JensenCountComplete CDescription
        RiemannXiEntire XiZeroCount XiZeroDensity XiPeelEntire
        XiInfinitelyManyZeros XiCountData ZetaOpenStrip.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the lexicographic region and its peel lengths.           *)
(* ----------------------------------------------------------------- *)

Definition lexlt (r t : R) (w : C) : Prop :=
  Cmod w < r \/ (Cmod w = r /\ Im w < t).

Lemma lexlt_mod : forall r t w, lexlt r t w -> Cmod w <= r.
Proof. intros r t w [H | [H _]]; lra. Qed.

Definition PeelLex (r t : R) (n : nat) : Prop :=
  exists l : list C,
    XiPeel l /\ (forall w, In w l -> lexlt r t w) /\ length l = n.

Lemma PeelLex_0 : forall r t, PeelLex r t 0.
Proof.
  intros r t. exists nil.
  split; [ apply XiPeel_nil | split; [ intros w [] | reflexivity ] ].
Qed.

Lemma PeelLex_down : forall r t n, PeelLex r t (S n) -> PeelLex r t n.
Proof.
  intros r t n [l [Hp [Hsm Hlen]]].
  destruct l as [| a l']; [ discriminate | ].
  exists l'. split; [ exact (XiPeel_tail a l' Hp) | split ].
  - intros w Hw. apply Hsm. right. exact Hw.
  - cbn [length] in Hlen. lia.
Qed.

Lemma PeelLex_down_le : forall r t m n,
  (m <= n)%nat -> PeelLex r t n -> PeelLex r t m.
Proof.
  intros r t m n Hmn. induction n as [| n IH]; intro H.
  - replace m with 0%nat by lia. exact H.
  - destruct (Nat.eq_dec m (S n)) as [-> | Hne]; [ exact H | ].
    apply IH; [ lia | apply PeelLex_down; exact H ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the lexicographic count, as data.                        *)
(* ----------------------------------------------------------------- *)

Definition Lpred (r t : R) (n : nat) : Prop := ~ PeelLex r t (S n).

Lemma Lpred_dec : forall r t n, {Lpred r t n} + {~ Lpred r t n}.
Proof. intros. apply prop_dec. Qed.

Lemma Lpred_ex : forall r t, exists n, Lpred r t n.
Proof.
  intros r t. destruct (Rlt_le_dec r 0) as [Hneg | Hpos].
  - exists 0%nat. intros [l [_ [Hsm Hlen]]].
    destruct l as [| w l']; [ discriminate | ].
    pose proof (lexlt_mod r t w (Hsm w ltac:(left; reflexivity))).
    pose proof (Cmod_nonneg w). lra.
  - set (T := Rmax (Bxi (r + 1)) 1).
    assert (HT : 0 < T) by (pose proof (Rmax_r (Bxi (r + 1)) 1); unfold T; lra).
    exists (Z.to_nat (up T)).
    intros [l [Hp [Hsm Hlen]]].
    assert (Hr1 : 0 < r + 1) by lra.
    pose proof (xi_count_peel (r + 1) l Hr1 Hp
                  ltac:(intros x Hx; pose proof (lexlt_mod r t x (Hsm x Hx)); lra)) as Hb.
    rewrite Hlen in Hb.
    pose proof (INR_to_nat_up T HT) as Hup.
    assert (HBT : Bxi (r + 1) <= T) by (unfold T; apply Rmax_l).
    assert (Hle : INR (Z.to_nat (up T)) <= INR (S (Z.to_nat (up T))))
      by (apply le_INR; lia).
    lra.
Qed.

Definition Nlex (r t : R) : nat :=
  proj1_sig (epsilon_smallest (Lpred r t) (Lpred_dec r t) (Lpred_ex r t)).

Lemma Nlex_not_succ : forall r t, ~ PeelLex r t (S (Nlex r t)).
Proof.
  intros r t. unfold Nlex.
  exact (proj1 (proj2_sig
           (epsilon_smallest (Lpred r t) (Lpred_dec r t) (Lpred_ex r t)))).
Qed.

Lemma Nlex_min : forall r t k, ~ PeelLex r t (S k) -> (Nlex r t <= k)%nat.
Proof.
  intros r t k Hk. unfold Nlex.
  exact (proj2 (proj2_sig
           (epsilon_smallest (Lpred r t) (Lpred_dec r t) (Lpred_ex r t))) k Hk).
Qed.

Theorem Nlex_spec : forall r t, PeelLex r t (Nlex r t).
Proof.
  intros r t. destruct (Nlex r t) eqn:E; [ apply PeelLex_0 | ].
  assert (Hn : ~ Lpred r t n) by (intro Hq; pose proof (Nlex_min r t n Hq); lia).
  unfold Lpred in Hn. apply NNPP in Hn. exact Hn.
Qed.

Theorem Nlex_max : forall r t n, PeelLex r t n -> (n <= Nlex r t)%nat.
Proof.
  intros r t n Hn. destruct (le_lt_dec n (Nlex r t)) as [H | H]; [ exact H | ].
  exfalso. apply (Nlex_not_succ r t).
  apply (PeelLex_down_le r t (S (Nlex r t)) n); [ lia | exact Hn ].
Qed.

Print Assumptions Nlex_spec.

(* ----------------------------------------------------------------- *)
(*  Part C -- monotone in t, and above the open-disk count.            *)
(* ----------------------------------------------------------------- *)

Theorem Nlex_mono_t : forall r t1 t2, t1 <= t2 -> (Nlex r t1 <= Nlex r t2)%nat.
Proof.
  intros r t1 t2 H12.
  destruct (Nlex_spec r t1) as [l [Hp [Hsm Hlen]]].
  apply Nlex_max. exists l. split; [ exact Hp | split; [ | exact Hlen ] ].
  intros w Hw. destruct (Hsm w Hw) as [H | [Hm Hi]];
    [ left; exact H | right; split; [ exact Hm | lra ] ].
Qed.

Theorem Ncount_le_Nlex : forall r t, (Ncount r <= Nlex r t)%nat.
Proof.
  intros r t.
  destruct (Ncount_spec r) as [l [Hp [Hsm Hlen]]].
  apply Nlex_max. exists l. split; [ exact Hp | split; [ | exact Hlen ] ].
  intros w Hw. left. apply Hsm. exact Hw.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part D -- where the lexicographic count jumps, there is a zero.    *)
(* ----------------------------------------------------------------- *)

Theorem Nlex_jump : forall r t1 t2, t1 <= t2 ->
  (Nlex r t1 < Nlex r t2)%nat ->
  exists z, XiC z = C0 /\ Cmod z = r /\ t1 <= Im z /\ Im z < t2.
Proof.
  intros r t1 t2 H12 Hlt.
  destruct (Nlex_spec r t2) as [l2 [Hp2 [Hsm2 Hlen2]]].
  destruct (classic (forall w, In w l2 -> lexlt r t1 w)) as [Hall | Hno].
  - exfalso.
    assert (Hpl : PeelLex r t1 (Nlex r t2))
      by (exists l2; split; [ exact Hp2 | split; [ exact Hall | exact Hlen2 ] ]).
    pose proof (Nlex_max r t1 (Nlex r t2) Hpl). lia.
  - apply not_all_ex_not in Hno. destruct Hno as [w Hw].
    apply imply_to_and in Hw. destruct Hw as [Hin Hnlex].
    (* w is lex-below (r,t2) but not lex-below (r,t1) *)
    assert (Hnm : ~ (Cmod w < r)) by (intro H; apply Hnlex; left; exact H).
    destruct (Hsm2 w Hin) as [Hc | [Hm Hi2]]; [ contradiction | ].
    assert (Hi1 : t1 <= Im w).
    { destruct (Rlt_le_dec (Im w) t1) as [H | H]; [ | exact H ].
      exfalso. apply Hnlex. right. split; [ exact Hm | exact H ]. }
    exists w. split; [ | split; [ exact Hm | split; [ exact Hi1 | exact Hi2 ] ] ].
    destruct Hp2 as [G [Hid _]].
    rewrite (Hid w), (prodfac_zero_in l2 w Hin). ring.
Qed.

Print Assumptions Nlex_jump.

(* ----------------------------------------------------------------- *)
(*  Part E -- the gap of a coordinate function over a finite list.     *)
(*  (XiJumpRadius.mingap is the Cmod instance of this.)                *)
(* ----------------------------------------------------------------- *)

Fixpoint gapf (f : C -> R) (l : list C) (t : R) : R :=
  match l with
  | nil => 1
  | w :: l' => if Req_EM_T (f w) t
               then gapf f l' t
               else Rmin (Rabs (f w - t)) (gapf f l' t)
  end.

Lemma gapf_pos : forall f l t, 0 < gapf f l t.
Proof.
  intros f. induction l as [| w l' IH]; intro t; cbn [gapf]; [ lra | ].
  destruct (Req_EM_T (f w) t) as [He | Hne]; [ apply IH | ].
  unfold Rmin; destruct (Rle_dec (Rabs (f w - t)) (gapf f l' t)).
  - apply Rabs_pos_lt. lra.
  - apply IH.
Qed.

Lemma gapf_le : forall f l t w,
  In w l -> f w <> t -> gapf f l t <= Rabs (f w - t).
Proof.
  intros f. induction l as [| a l' IH]; intros t w Hin Hne; [ contradiction | ].
  cbn [gapf]. destruct Hin as [-> | Hin].
  - destruct (Req_EM_T (f w) t) as [He | _]; [ contradiction | apply Rmin_l ].
  - destruct (Req_EM_T (f a) t) as [_ | _]; [ apply IH; assumption | ].
    apply Rle_trans with (gapf f l' t); [ apply Rmin_r | apply IH; assumption ].
Qed.

Lemma gapf_forces_eq : forall f l t w,
  In w l -> Rabs (f w - t) < gapf f l t -> f w = t.
Proof.
  intros f l t w Hin Hlt.
  destruct (Req_EM_T (f w) t) as [He | Hne]; [ exact He | ].
  exfalso. pose proof (gapf_le f l t w Hin Hne). lra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part F -- attainment in the second coordinate.                     *)
(* ----------------------------------------------------------------- *)

Theorem lex_jump_attained : forall r t : R, 0 < r ->
  (forall s, s < t -> (Nlex r s <= Nlex r t)%nat) ->
  (forall s, t < s -> (Nlex r t < Nlex r s)%nat) ->
  exists z, XiC z = C0 /\ Cmod z = r /\ Im z = t.
Proof.
  intros r t Hr Hbelow Habove.
  destruct (xi_XiPeel (r + 1) ltac:(lra)) as [l [_ [_ [_ Hcomp]]]].
  set (d := Rmin (gapf Im l t) 1).
  assert (Hd : 0 < d)
    by (unfold d; pose proof (gapf_pos Im l t); unfold Rmin;
        destruct (Rle_dec (gapf Im l t) 1); lra).
  assert (Hdg : d <= gapf Im l t) by (unfold d; apply Rmin_l).
  assert (H12 : t - d / 2 <= t + d / 2) by lra.
  assert (Hjump : (Nlex r (t - d / 2) < Nlex r (t + d / 2))%nat).
  { apply Nat.le_lt_trans with (Nlex r t);
      [ apply Hbelow; lra | apply Habove; lra ]. }
  destruct (Nlex_jump r (t - d / 2) (t + d / 2) H12 Hjump)
    as [z [Hz [Hm [Hlo Hhi]]]].
  exists z. split; [ exact Hz | split; [ exact Hm | ] ].
  apply (gapf_forces_eq Im l t z).
  - apply Hcomp; [ lra | exact Hz ].
  - apply Rabs_def1; lra.
Qed.

Print Assumptions lex_jump_attained.

(* ----------------------------------------------------------------- *)
(*  Part G -- why two coordinates suffice.                             *)
(*                                                                    *)
(*  ZetaOpenStrip.XiC_zeros_in_open_strip gives 0 < Re z for every     *)
(*  zero, so Re z is the POSITIVE root of |z|^2 - (Im z)^2 and is      *)
(*  determined by the other two.  Hence the lexicographic order on     *)
(*  (|z|, Im z) is a total order ON THE ZEROS, with no third           *)
(*  tie-break and no invented order on C.                              *)
(* ----------------------------------------------------------------- *)

Theorem zero_determined : forall z1 z2,
  XiC z1 = C0 -> XiC z2 = C0 ->
  Cmod z1 = Cmod z2 -> Im z1 = Im z2 -> z1 = z2.
Proof.
  intros z1 z2 Hz1 Hz2 Hm Hi.
  destruct (XiC_zeros_in_open_strip z1 Hz1) as [Hr1 _].
  destruct (XiC_zeros_in_open_strip z2 Hz2) as [Hr2 _].
  apply Ceq; [ | exact Hi ].
  assert (Hsq : Cnorm2 z1 = Cnorm2 z2)
    by (rewrite <- !Cmod_sqr, Hm; reflexivity).
  unfold Cnorm2 in Hsq. rewrite Hi in Hsq. nra.
Qed.

Print Assumptions zero_determined.

(* ================================================================= *)
(*  END XiLexCount.v                                                  *)
(* ================================================================= *)

(* ================================================================= *)
(*  XiGreedyEnum.v  --  THE ZERO ENUMERATION OF xi, CONSTRUCTED.       *)
(*                                                                    *)
(*    xi_zero_enum_exists  : exists rho, ZeroEnum rho                 *)
(*    xi_zero_enumG_exists : exists rho Gseq, ZeroEnumG rho Gseq      *)
(*                                                                    *)
(*  This closes Gap A.  ZeroEnumG was assumed in 13 files and proved  *)
(*  in none; XiZeroEnum.v:9-16 deferred its existence as "exactly     *)
(*  `choice`".  It is not choice, and here is the sequence.           *)
(*                                                                    *)
(*  THE GEOMETRY.  Order the zeros by (distance from origin, then     *)
(*  height).  That is a genuine total order ON THE ZEROS -- not an    *)
(*  invented order on C -- because XiLexCount.zero_determined shows    *)
(*  (|z|, Im z) pins a zero: ZetaOpenStrip forces 0 < Re z, so Re z   *)
(*  is the POSITIVE root of |z|^2 - (Im z)^2.                          *)
(*                                                                    *)
(*  The enumeration is a SWEEP.  Expand a circle from the origin;     *)
(*  each time its edge meets new zeros, run a ray upward through      *)
(*  them.  Multiplicity is the DEPTH of each stop: a zero of order m  *)
(*  occupies m consecutive slots, and XiPeelExtend.peel_iff_sub_mult  *)
(*  says a list of zeros is a peel list exactly when it never exceeds *)
(*  any zero's depth.  So every prefix is legal precisely because the *)
(*  sweep never over-fills a stop.                                    *)
(*                                                                    *)
(*  GREEDY = SORTED, WITH NO BACKTRACKING.  At each step take the     *)
(*  lex-least UNSATURATED zero.  A zero unsaturated now was           *)
(*  unsaturated earlier too (counts only grow), so if it were         *)
(*  lex-smaller it would already have been taken.  Hence rho_mono --  *)
(*  the sequence is lex-nondecreasing -- and that one fact drives     *)
(*  both remaining conditions.                                       *)
(*                                                                    *)
(*  AND NO SUPREMA.  The polar scan defined the n-th radius as a sup  *)
(*  and had to prove attainment (XiJumpRadius).  Greedy takes a       *)
(*  MINIMUM OVER A FINITE CANDIDATE SET at each step: a lex-least     *)
(*  candidate must lie within |z| <= |w0| for any known unsaturated   *)
(*  w0, and XiPeelEntire.xi_XiPeel makes that disk's zeros a finite   *)
(*  list.  Finiteness instead of limits, once more -- which is why    *)
(*  rjump and lex_jump_attained are NOT used here, despite having     *)
(*  been built for this step.  They remain the sharper statements     *)
(*  about where the count jumps; the enumeration needs only that a    *)
(*  minimum exists.                                                   *)
(*                                                                    *)
(*  Escape is pigeonhole on the sweep: a disk holds only Ncount B     *)
(*  slots counted with multiplicity, and greedy fills a disk before   *)
(*  leaving it, so after Ncount B picks one is permanently outside.   *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Arith Permutation
        Classical_Prop FunctionalExtensionality.
Require Import ComplexField Cmodulus Holomorphic CDeriv
        CRemovableExt CDescription
        JensenMultiZero JensenCountComplete CZeroListFactor
        RiemannXiEntire XiZeroCount XiZeroDensity XiZeroEnum
        XiPeelEntire XiInfinitelyManyZeros XiCountData XiMultiplicity
        XiLexCount XiHcof XiGseqSkolem XiPeelBuild XiMultTransfer XiPeelExtend.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the lexicographic order on C, as a binary relation.      *)
(* ----------------------------------------------------------------- *)

Definition lexle (a b : C) : Prop :=
  Cmod a < Cmod b \/ (Cmod a = Cmod b /\ Im a <= Im b).

Lemma lexle_refl : forall a, lexle a a.
Proof. intro a. right. split; [ reflexivity | lra ]. Qed.

Lemma lexle_mod : forall a b, lexle a b -> Cmod a <= Cmod b.
Proof. intros a b [H | [H _]]; lra. Qed.

Lemma lexle_trans : forall a b c, lexle a b -> lexle b c -> lexle a c.
Proof.
  intros a b c [H1 | [H1 H1']] [H2 | [H2 H2']].
  - left; lra.
  - left; lra.
  - left; lra.
  - right; split; [ lra | lra ].
Qed.

Lemma lexle_total : forall a b, lexle a b \/ lexle b a.
Proof.
  intros a b.
  destruct (Rtotal_order (Cmod a) (Cmod b)) as [H | [H | H]].
  - left. left. exact H.
  - destruct (Rle_lt_dec (Im a) (Im b)) as [Hi | Hi].
    + left. right. split; assumption.
    + right. right. split; [ lra | lra ].
  - right. left. exact H.
Qed.

(* antisymmetry holds ON THE ZEROS, which is all that is needed *)
Lemma lexle_antisym_zero : forall a b,
  XiC a = C0 -> XiC b = C0 -> lexle a b -> lexle b a -> a = b.
Proof.
  intros a b Ha Hb Hab Hba.
  assert (Hm : Cmod a = Cmod b)
    by (pose proof (lexle_mod a b Hab); pose proof (lexle_mod b a Hba); lra).
  assert (Hi : Im a = Im b).
  { destruct Hab as [H1 | [_ H1]]; [ lra | ].
    destruct Hba as [H2 | [_ H2]]; [ lra | lra ]. }
  exact (zero_determined a b Ha Hb Hm Hi).
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- a non-empty finite list has a lex-least element.         *)
(* ----------------------------------------------------------------- *)

Lemma list_lex_min : forall s : list C, s <> nil ->
  exists w, In w s /\ forall v, In v s -> lexle w v.
Proof.
  induction s as [| a s' IH]; intro Hne; [ contradiction | ].
  destruct s' as [| b s''].
  - exists a. split; [ left; reflexivity | ].
    intros v [-> | []]. apply lexle_refl.
  - destruct (IH ltac:(discriminate)) as [m [Hm Hmin]].
    destruct (lexle_total a m) as [Ham | Hma].
    + exists a. split; [ left; reflexivity | ].
      intros v [-> | Hv]; [ apply lexle_refl | ].
      exact (lexle_trans a m v Ham (Hmin v Hv)).
    + exists m. split; [ right; exact Hm | ].
      intros v [-> | Hv]; [ exact Hma | exact (Hmin v Hv) ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- the greedy step.                                         *)
(* ----------------------------------------------------------------- *)

Definition unsat (l : list C) (w : C) : Prop :=
  XiC w = C0 /\ (count_occ Ceq_dec l w < Mult w)%nat.

Definition unsatb (l : list C) (x : C) : bool :=
  if lt_dec (count_occ Ceq_dec l x) (Mult x) then true else false.

Lemma unsatb_true : forall l x,
  unsatb l x = true -> (count_occ Ceq_dec l x < Mult x)%nat.
Proof.
  intros l x H. unfold unsatb in H.
  destruct (lt_dec (count_occ Ceq_dec l x) (Mult x)); [ assumption | discriminate ].
Qed.

Lemma unsatb_of : forall l x,
  (count_occ Ceq_dec l x < Mult x)%nat -> unsatb l x = true.
Proof.
  intros l x H. unfold unsatb.
  destruct (lt_dec (count_occ Ceq_dec l x) (Mult x)); [ reflexivity | lia ].
Qed.

Definition Pnext (l : list C) (w : C) : Prop :=
  unsat l w /\ forall v, unsat l v -> lexle w v.

Lemma next_ex : forall l, exists w, Pnext l w.
Proof.
  intro l.
  (* some unsaturated zero exists: one outside l altogether *)
  destruct (xi_zero_outside l) as [w0 [Hz0 Hnin0]].
  assert (Hc0 : count_occ Ceq_dec l w0 = 0%nat)
    by (apply (count_occ_not_In Ceq_dec); exact Hnin0).
  assert (Hm0 : (1 <= Mult w0)%nat) by (apply Mult_pos_iff; exact Hz0).
  assert (Hu0 : unsat l w0) by (split; [ exact Hz0 | lia ]).
  (* the candidates inside |z| < |w0| + 1 form a finite list *)
  pose proof (Cmod_nonneg w0) as Hmm.
  destruct (xi_XiPeel (Cmod w0 + 1) ltac:(lra))
    as [l0 [_ [_ [Hzl0 Hcomp0]]]].
  set (cands := filter (unsatb l) l0).
  assert (Hin0 : In w0 cands).
  { unfold cands. apply filter_In. split.
    - apply Hcomp0; [ lra | exact Hz0 ].
    - apply unsatb_of. lia. }
  assert (Hcne : cands <> nil)
    by (intro E; rewrite E in Hin0; contradiction).
  destruct (list_lex_min cands Hcne) as [m [Hm Hmin]].
  assert (Hmu : unsat l m).
  { unfold cands in Hm. apply filter_In in Hm. destruct Hm as [Hml Hmb].
    split; [ apply Hzl0; exact Hml | apply unsatb_true; exact Hmb ]. }
  exists m. split; [ exact Hmu | ].
  intros v Hv.
  destruct (lexle_total m v) as [H | H]; [ exact H | ].
  (* v is lex-below m, hence below w0, hence a candidate *)
  assert (Hmw0 : lexle m w0) by (apply Hmin; exact Hin0).
  assert (Hvw0 : lexle v w0) by (exact (lexle_trans v m w0 H Hmw0)).
  assert (Hvm : Cmod v <= Cmod w0) by (apply lexle_mod; exact Hvw0).
  apply Hmin. unfold cands. apply filter_In. split.
  - apply Hcomp0; [ lra | apply (proj1 Hv) ].
  - apply unsatb_of. apply (proj2 Hv).
Qed.

Lemma next_uniq : forall l w1 w2, Pnext l w1 -> Pnext l w2 -> w1 = w2.
Proof.
  intros l w1 w2 [Hu1 Hm1] [Hu2 Hm2].
  apply (lexle_antisym_zero w1 w2 (proj1 Hu1) (proj1 Hu2));
    [ apply Hm1; exact Hu2 | apply Hm2; exact Hu1 ].
Qed.

Definition nextz (l : list C) : C :=
  proj1_sig (C_definite_description (Pnext l) (next_ex l) (next_uniq l)).

Lemma nextz_spec : forall l, Pnext l (nextz l).
Proof.
  intro l. unfold nextz.
  exact (proj2_sig (C_definite_description (Pnext l) (next_ex l) (next_uniq l))).
Qed.

(* ----------------------------------------------------------------- *)
(*  Part D -- the sequence.                                            *)
(* ----------------------------------------------------------------- *)

Fixpoint L (n : nat) : list C :=
  match n with
  | O => nil
  | S m => L m ++ [nextz (L m)]
  end.

Definition grho (n : nat) : C := nextz (L n).

Lemma L_length : forall n, length (L n) = n.
Proof.
  induction n as [| n IH]; [ reflexivity | ].
  cbn [L]. rewrite length_app, IH. cbn [length]. lia.
Qed.

Lemma takeN_L : forall N, takeN grho N = L N.
Proof.
  induction N as [| N IH]; [ reflexivity | ].
  unfold takeN in *. rewrite seq_S, map_app, IH.
  cbn [L map]. rewrite Nat.add_0_l. reflexivity.
Qed.

Lemma L_split : forall m n, (m <= n)%nat -> exists r, L n = L m ++ r.
Proof.
  intros m n Hmn. induction n as [| n IH].
  - replace m with 0%nat by lia. exists nil. cbn [L]. rewrite app_nil_r. reflexivity.
  - destruct (Nat.eq_dec m (S n)) as [-> | Hne].
    + exists nil. rewrite app_nil_r. reflexivity.
    + destruct (IH ltac:(lia)) as [r Hr].
      exists (r ++ [nextz (L n)]). cbn [L]. rewrite Hr, app_assoc. reflexivity.
Qed.

Lemma L_count_mono : forall m n w, (m <= n)%nat ->
  (count_occ Ceq_dec (L m) w <= count_occ Ceq_dec (L n) w)%nat.
Proof.
  intros m n w Hmn. destruct (L_split m n Hmn) as [r Hr].
  rewrite Hr, count_occ_app. lia.
Qed.

Lemma L_in_zero : forall n w, In w (L n) -> XiC w = C0.
Proof.
  intros n w Hw. rewrite <- takeN_L in Hw. unfold takeN in Hw.
  apply in_map_iff in Hw. destruct Hw as [k [Hk _]].
  rewrite <- Hk. unfold grho. apply (proj1 (proj1 (nextz_spec (L k)))).
Qed.

Lemma L_in_index : forall n w, In w (L n) -> exists k, (k < n)%nat /\ w = grho k.
Proof.
  intros n w Hw. rewrite <- takeN_L in Hw. unfold takeN in Hw.
  apply in_map_iff in Hw. destruct Hw as [k [Hk Hs]].
  apply in_seq in Hs. exists k. split; [ lia | symmetry; exact Hk ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part E -- greedy is monotone: no backtracking.                     *)
(* ----------------------------------------------------------------- *)

Theorem grho_mono : forall m n, (m <= n)%nat -> lexle (grho m) (grho n).
Proof.
  intros m n Hmn.
  destruct (nextz_spec (L m)) as [_ Hminm].
  destruct (nextz_spec (L n)) as [[Hz Hcnt] _].
  apply Hminm. split; [ exact Hz | ].
  apply Nat.le_lt_trans with (count_occ Ceq_dec (L n) (grho n));
    [ apply L_count_mono; exact Hmn | exact Hcnt ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part F -- the four conditions of ZeroEnum_of_spec.                 *)
(* ----------------------------------------------------------------- *)

Lemma cond_i : forall n, XiC (grho n) = C0.
Proof. intro n. exact (proj1 (proj1 (nextz_spec (L n)))). Qed.

Lemma cond_ii : forall N w,
  (count_occ Ceq_dec (takeN grho N) w <= Mult w)%nat.
Proof.
  intros N w. rewrite takeN_L.
  induction N as [| N IH]; [ cbn [L count_occ]; lia | ].
  cbn [L]. rewrite count_occ_app. cbn [count_occ].
  destruct (Ceq_dec (nextz (L N)) w) as [He | Hne].
  - (* the appended element is w itself: it was unsaturated *)
    destruct (nextz_spec (L N)) as [[_ Hlt] _].
    rewrite He in Hlt. lia.
  - lia.
Qed.

Lemma L_XiPeel : forall n, XiPeel (L n).
Proof.
  intro n. apply sub_mult_peel.
  - intros w Hw. exact (L_in_zero n w Hw).
  - intro w. rewrite <- takeN_L. apply cond_ii.
Qed.

Lemma L_small_bound : forall n B,
  (forall m, (m < n)%nat -> Cmod (grho m) < B) -> (n <= Ncount B)%nat.
Proof.
  intros n B Hsm. apply Ncount_max.
  exists (L n). split; [ apply L_XiPeel | split; [ | apply L_length ] ].
  intros w Hw. destruct (L_in_index n w Hw) as [k [Hk ->]]. apply Hsm. exact Hk.
Qed.

Lemma cond_iii : forall B, exists N, forall n, (N <= n)%nat -> B <= Cmod (grho n).
Proof.
  intro B. exists (S (Ncount B)). intros n Hn.
  destruct (Rle_lt_dec B (Cmod (grho n))) as [H | H]; [ exact H | exfalso ].
  assert (Hall : forall m, (m < n)%nat -> Cmod (grho m) < B).
  { intros m Hm.
    pose proof (lexle_mod (grho m) (grho n) (grho_mono m n ltac:(lia))). lra. }
  pose proof (L_small_bound n B Hall). lia.
Qed.

Lemma cond_iv : forall R, 0 < R -> exists N,
  forall z, Cmod z < R -> XiC z = C0 ->
    count_occ Ceq_dec (takeN grho N) z = Mult z.
Proof.
  intros R HR. exists (S (Ncount R)). intros z Hz Hzero.
  set (N := S (Ncount R)).
  assert (Hle : (count_occ Ceq_dec (takeN grho N) z <= Mult z)%nat)
    by apply cond_ii.
  destruct (le_lt_dec (Mult z) (count_occ Ceq_dec (takeN grho N) z)) as [H | H];
    [ lia | exfalso ].
  (* z is still unsaturated at step N, so the pick there is lex-below z *)
  rewrite takeN_L in H.
  assert (Hu : unsat (L N) z) by (split; [ exact Hzero | exact H ]).
  destruct (nextz_spec (L N)) as [_ Hmin].
  assert (Hlex : lexle (grho N) z) by (apply Hmin; exact Hu).
  assert (HmodN : Cmod (grho N) < R)
    by (pose proof (lexle_mod (grho N) z Hlex); lra).
  assert (Hall : forall m, (m < N)%nat -> Cmod (grho m) < R).
  { intros m Hm.
    pose proof (lexle_mod (grho m) (grho N) (grho_mono m N ltac:(lia))). lra. }
  pose proof (L_small_bound N R Hall). unfold N in *. lia.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part G -- THE ENUMERATION.                                         *)
(* ----------------------------------------------------------------- *)

Theorem xi_zero_enum : ZeroEnum grho.
Proof.
  apply ZeroEnum_of_spec.
  - exact cond_i.
  - exact cond_ii.
  - exact cond_iii.
  - exact cond_iv.
Qed.

Print Assumptions xi_zero_enum.

Theorem xi_zero_enum_exists : exists rho, ZeroEnum rho.
Proof. exists grho. exact xi_zero_enum. Qed.

Theorem xi_zero_enumG_exists : exists rho Gseq, ZeroEnumG rho Gseq.
Proof.
  destruct (ZeroEnum_to_ZeroEnumG grho xi_zero_enum) as [Gseq HG].
  exists grho, Gseq. exact HG.
Qed.

Print Assumptions xi_zero_enumG_exists.

(* ================================================================= *)
(*  END XiGreedyEnum.v                                                *)
(* ================================================================= *)

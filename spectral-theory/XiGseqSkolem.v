(* ================================================================= *)
(*  XiGseqSkolem.v  --  the cofactor family is DESCRIPTION, not choice.*)
(*                                                                    *)
(*    ZeroEnum_to_ZeroEnumG :                                         *)
(*      forall rho, ZeroEnum rho -> exists Gseq, ZeroEnumG rho Gseq   *)
(*                                                                    *)
(*  XiHcof.v:15-22 introduces ZeroEnumG with this justification:       *)
(*                                                                    *)
(*    "BUT G_N sits behind a per-N existential in ZeroEnum, and        *)
(*     turning that family into a function nat -> C -> C is exactly    *)
(*     the `choice` we deferred. ... it just declines to conjure a     *)
(*     function out of an existential."                                *)
(*                                                                    *)
(*  It is not choice.  The cofactor of a given list is UNIQUE --       *)
(*  CFiniteCancel.prodfac_cancel: two pointwise-continuous G with      *)
(*  prodfac l . G agreeing everywhere are equal everywhere, because    *)
(*  they agree off the finitely many zeros of prodfac l and continuity *)
(*  closes the gap.  A unique object may be NAMED without choosing:    *)
(*  CDescription.C_definite_description turns "there is exactly one v  *)
(*  with P v" into data, out of Raxioms.completeness alone.            *)
(*                                                                    *)
(*  So cofval below defines the cofactor POINTWISE by description, and *)
(*  functional_extensionality -- already in the four-axiom budget --   *)
(*  promotes the pointwise agreement to equality of functions, so the  *)
(*  described family inherits ptcont and entirety from the witness.    *)
(*  CDescription.prop_dec makes cofval total, so no proof term is      *)
(*  carried around.                                                   *)
(*                                                                    *)
(*  CONSEQUENCE FOR GAP A.  ZeroEnumG is no stronger than ZeroEnum.    *)
(*  The whole Hadamard chain -- assumed in 13 files -- now rests on    *)
(*  ZeroEnum alone, i.e. on producing the SEQUENCE rho.  The cofactor  *)
(*  half of the obstruction is gone.                                  *)
(*                                                                    *)
(*  Clause 4 needs one extra step, since ZeroEnumG asks for the        *)
(*  eventually-form: if a prefix's cofactor is zero-free on a disk, so *)
(*  is every longer prefix's, because the longer cofactor divides the  *)
(*  shorter one (prodfac_app + prodfac_cancel).                        *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List Arith FunctionalExtensionality.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCcontC
        JensenMultiZero CZeroListFactor CFiniteCancel CDescription
        RiemannXiEntire XiZeroDensity XiZeroEnum XiHcof.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- being a cofactor, and uniqueness.                        *)
(* ----------------------------------------------------------------- *)

Definition IsCof (l : list C) (G : C -> C) : Prop :=
  (forall z, XiC z = Cmul (prodfac l z) (G z))
  /\ ptcont G /\ (forall R2, disk_holo G R2).

Lemma XiPeel_IsCof : forall l, XiPeel l -> exists G, IsCof l G.
Proof. intros l [G [H1 [H2 H3]]]. exists G. split; [ exact H1 | split; assumption ]. Qed.

Lemma cof_unique : forall l G1 G2,
  IsCof l G1 -> IsCof l G2 -> forall z, G1 z = G2 z.
Proof.
  intros l G1 G2 [Hid1 [Hp1 _]] [Hid2 [Hp2 _]].
  apply (prodfac_cancel l G1 G2 Hp1 Hp2).
  intro z. rewrite <- (Hid1 z), <- (Hid2 z). reflexivity.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- the cofactor, pointwise, by description.                 *)
(* ----------------------------------------------------------------- *)

Lemma cof_val_ex : forall l z, XiPeel l ->
  exists v : C, forall G, IsCof l G -> G z = v.
Proof.
  intros l z Hp. destruct (XiPeel_IsCof l Hp) as [G0 HG0].
  exists (G0 z). intros G HG. exact (cof_unique l G G0 HG HG0 z).
Qed.

Lemma cof_val_uniq : forall l z, XiPeel l ->
  forall v1 v2, (forall G, IsCof l G -> G z = v1) ->
                (forall G, IsCof l G -> G z = v2) -> v1 = v2.
Proof.
  intros l z Hp v1 v2 H1 H2.
  destruct (XiPeel_IsCof l Hp) as [G0 HG0].
  rewrite <- (H1 G0 HG0), <- (H2 G0 HG0). reflexivity.
Qed.

Definition cofval (l : list C) (z : C) : C :=
  match prop_dec (XiPeel l) with
  | left H => proj1_sig (C_definite_description
                           (fun v => forall G, IsCof l G -> G z = v)
                           (cof_val_ex l z H) (cof_val_uniq l z H))
  | right _ => C0
  end.

Lemma cofval_eq : forall l G, IsCof l G -> forall z, cofval l z = G z.
Proof.
  intros l G HG z. unfold cofval.
  destruct (prop_dec (XiPeel l)) as [H | H].
  - symmetry.
    exact (proj2_sig (C_definite_description
                        (fun v => forall G' : C -> C, IsCof l G' -> G' z = v)
                        (cof_val_ex l z H) (cof_val_uniq l z H)) G HG).
  - exfalso. apply H. destruct HG as [H1 [H2 H3]].
    exists G. split; [ exact H1 | split; assumption ].
Qed.

Theorem cofval_spec : forall l, XiPeel l -> IsCof l (cofval l).
Proof.
  intros l Hp. destruct (XiPeel_IsCof l Hp) as [G HG].
  assert (Heq : cofval l = G)
    by (apply functional_extensionality; apply cofval_eq; exact HG).
  rewrite Heq. exact HG.
Qed.

Print Assumptions cofval_spec.

(* ----------------------------------------------------------------- *)
(*  Part C -- longer prefixes keep the zero-freeness.                  *)
(* ----------------------------------------------------------------- *)

Lemma prodfac_app : forall l1 l2 z,
  prodfac (l1 ++ l2) z = Cmul (prodfac l1 z) (prodfac l2 z).
Proof.
  induction l1 as [| a l1 IH]; intros l2 z; cbn [app prodfac];
    [ ring | rewrite IH; ring ].
Qed.

Lemma takeN_split : forall rho N0 N, (N0 <= N)%nat ->
  takeN rho N = takeN rho N0 ++ map rho (seq N0 (N - N0)).
Proof.
  intros rho N0 N H. unfold takeN.
  replace N with (N0 + (N - N0))%nat at 1 by lia.
  rewrite seq_app, map_app, Nat.add_0_l. reflexivity.
Qed.

Lemma cof_divides : forall l1 l2,
  XiPeel l1 -> XiPeel (l1 ++ l2) ->
  forall z, cofval l1 z = Cmul (prodfac l2 z) (cofval (l1 ++ l2) z).
Proof.
  intros l1 l2 Hp1 Hp12.
  pose proof (cofval_spec l1 Hp1) as [Hid1 [Hpc1 _]].
  pose proof (cofval_spec (l1 ++ l2) Hp12) as [Hid12 [_ Hh12]].
  assert (Hent2 : forall z, exists d,
            is_Cderiv (fun w => Cmul (prodfac l2 w) (cofval (l1 ++ l2) w)) z d).
  { intro z.
    destruct (prodfac_holo l2 z) as [d1 Hd1].
    destruct (Hh12 (Cmod z + 1) z ltac:(lra)) as [d2 Hd2].
    eexists. apply Cderiv_mul; [ exact Hd1 | exact Hd2 ]. }
  assert (Hpc2 : ptcont (fun z => Cmul (prodfac l2 z) (cofval (l1 ++ l2) z)))
    by exact (holo_ptcont
                (fun w => Cmul (prodfac l2 w) (cofval (l1 ++ l2) w)) Hent2).
  apply (prodfac_cancel l1 (cofval l1)
           (fun z => Cmul (prodfac l2 z) (cofval (l1 ++ l2) z)) Hpc1 Hpc2).
  intro z. rewrite <- (Hid1 z).
  rewrite (Hid12 z), (prodfac_app l1 l2 z). ring.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part D -- ZeroEnumG from ZeroEnum.                                 *)
(* ----------------------------------------------------------------- *)

Theorem ZeroEnum_to_ZeroEnumG : forall rho,
  ZeroEnum rho -> exists Gseq, ZeroEnumG rho Gseq.
Proof.
  intros rho Henum.
  pose proof Henum as [Hne [Hesc [Hpre Hcomp]]].
  exists (fun N => cofval (takeN rho N)).
  split; [ exact Hne | split; [ exact Hesc | split ] ].
  - (* clause 3 *)
    intro N. destruct (cofval_spec (takeN rho N) (Hpre N)) as [H1 [H2 H3]].
    split; [ exact H1 | split; assumption ].
  - (* clause 4, in the eventually-form *)
    intros R HR. destruct (Hcomp R HR) as [N0 [G [Hid [Hptc [Hhol Hfree]]]]].
    exists N0. intros N HN z Hz.
    assert (HGcof : IsCof (takeN rho N0) G)
      by (split; [ exact Hid | split; assumption ]).
    assert (HG0 : cofval (takeN rho N0) z <> C0)
      by (rewrite (cofval_eq (takeN rho N0) G HGcof z); apply Hfree; exact Hz).
    set (rest := map rho (seq N0 (N - N0))).
    assert (Hsplit : takeN rho N = takeN rho N0 ++ rest)
      by (unfold rest; apply takeN_split; exact HN).
    assert (Hdiv : cofval (takeN rho N0) z
                   = Cmul (prodfac rest z) (cofval (takeN rho N0 ++ rest) z)).
    { apply cof_divides; [ exact (Hpre N0) | rewrite <- Hsplit; exact (Hpre N) ]. }
    intro Hc. apply HG0. rewrite Hdiv, <- Hsplit, Hc. ring.
Qed.

Print Assumptions ZeroEnum_to_ZeroEnumG.

(* ================================================================= *)
(*  END XiGseqSkolem.v                                                *)
(* ================================================================= *)

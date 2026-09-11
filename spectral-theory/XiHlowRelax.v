(* ================================================================= *)
(*  XiHlowRelax.v  --  the two places the constant 1 in Hlow does      *)
(*  mathematical work, relaxed to an arbitrary r0 > 0.                *)
(*                                                                    *)
(*    Efac_dev_le_gen   : r0 <= |rho| ->                              *)
(*        |Efac z rho - 1| <= KRs r0 (Cmod z) / |rho|^2               *)
(*    xi_sum_inv_sq_r0  : r0 <= |x| on a peel list of zeros ->        *)
(*        sumlist invsq s <= Bxi 1 / r0^2 + 4 * agrow                 *)
(*                                                                    *)
(*  CONTEXT.  Gap A is closed (XiGreedyEnum), so the Hadamard chain    *)
(*  now rests on one hypothesis only:                                 *)
(*      Hlow : forall n, 1 <= Cmod (rho n)                            *)
(*  carried by twelve files.  It says xi has no zero in the closed    *)
(*  unit disk -- equivalently, since ZetaOpenStrip pins zeros to       *)
(*  0 < Re z < 1, no zero of height below 1.  True (the first is at    *)
(*  14.134...) but unproved, and proving it is 2-D numerics.          *)
(*                                                                    *)
(*  The alternative is to relax the constant, since                    *)
(*  XiZeroModulus.xi_zero_modulus_lower already gives, unconditionally,*)
(*  an r0 > 0 below every zero's modulus.  That turns Hlow into a      *)
(*  theorem.  This file does the two steps where the constant is       *)
(*  actually load-bearing; the rest of the change is threading r0      *)
(*  through sections as an extra variable.                            *)
(*                                                                    *)
(*  CORRECTION.  I previously said the constant was load-bearing in    *)
(*  exactly one place (XiHadamardUnif.dev_unif, via Efac_dev_le).      *)
(*  That was from grepping `Hlow` only.  There is a SECOND, under a    *)
(*  different hypothesis name: CDyadicSum.v:148,218 require            *)
(*  1 <= Cmod x because the dyadic shells are [2^k, 2^(k+1)) starting  *)
(*  at k = 0, i.e. at radius 1.  That one is handled here WITHOUT      *)
(*  rescaling the shells: the zeros with r0 <= |x| < 1 are finitely    *)
(*  many (xi_count_peel at radius 1 bounds them by Bxi 1), so they     *)
(*  are split off with CDyadicSum.sumlist_split and bounded crudely,   *)
(*  and the existing dyadic result applies unchanged to the rest.      *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List.
Require Import ComplexField Cmodulus Holomorphic CDeriv CexpFull
        CWeierFactor CSeries CInfProd CDyadicSum
        RiemannXiEntire XiZeroCount XiZeroDensity XiHgrow XiHadamardProd
        XiPeelEntire XiZeroEnum XiRmin.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the Weierstrass deviation, with the units freed.         *)
(*                                                                    *)
(*  The constant 1 enters Efac_dev_le at exactly one step: |w| <= |z|  *)
(*  for w = -z/rho, which needs 1/|rho| <= 1.  With r0 instead one     *)
(*  gets |w| <= |z|/r0, so only the MONOTONE factor of KR has to be    *)
(*  evaluated at |z|/r0; the |z|^2 in front is untouched, because it   *)
(*  is paired with 1/|rho|^2 which is already exact.                   *)
(* ----------------------------------------------------------------- *)

Definition KRs (r0 r : R) : R := r ^ 2 * (1 + 3 * (1 + r / r0) * exp (r / r0)).

Lemma KRs_at_one : forall r, KRs 1 r = KR r.
Proof. intro r. unfold KRs, KR. replace (r / 1) with r by field. reflexivity. Qed.

Lemma KRs_mono : forall r0 r1 r2, 0 < r0 -> 0 <= r1 -> r1 <= r2 ->
  KRs r0 r1 <= KRs r0 r2.
Proof.
  intros r0 r1 r2 H0 H1 H12. unfold KRs.
  assert (Hd : r1 / r0 <= r2 / r0)
    by (unfold Rdiv; apply Rmult_le_compat_r;
        [ left; apply Rinv_0_lt_compat; exact H0 | exact H12 ]).
  assert (Hd0 : 0 <= r1 / r0)
    by (unfold Rdiv; apply Rmult_le_pos;
        [ exact H1 | left; apply Rinv_0_lt_compat; exact H0 ]).
  assert (He : exp (r1 / r0) <= exp (r2 / r0)) by (apply exp_le; exact Hd).
  assert (Hep : 0 < exp (r1 / r0)) by apply exp_pos.
  assert (Hfac : (1 + r1 / r0) * exp (r1 / r0) <= (1 + r2 / r0) * exp (r2 / r0))
    by (apply Rmult_le_compat; lra).
  assert (Hsq : r1 ^ 2 <= r2 ^ 2) by nra.
  assert (Hpos : 0 <= 1 + 3 * (1 + r1 / r0) * exp (r1 / r0)) by nra.
  apply Rmult_le_compat; [ apply pow_le; exact H1 | exact Hpos | exact Hsq | lra ].
Qed.

Theorem Efac_dev_le_gen : forall (r0 : R) (z rho : C),
  0 < r0 -> r0 <= Cmod rho ->
  Cmod (Cminus (Efac z rho) C1) <= KRs r0 (Cmod z) * / (Cmod rho) ^ 2.
Proof.
  intros r0 z rho Hr0 Hrho.
  assert (Hrpos : 0 < Cmod rho) by lra.
  assert (Hrne : rho <> C0).
  { intro Hc. rewrite Hc, (proj2 (Cmod0 C0) eq_refl) in Hrpos. lra. }
  set (w := Copp (Cmul z (Cinv rho))).
  assert (Hopp : Copp w = Cmul z (Cinv rho)) by (unfold w; ring).
  assert (Hshape : Efac z rho = Cmul (Cadd C1 w) (Cexpf (Copp w))).
  { rewrite Hopp. unfold Efac, w. ring. }
  rewrite Hshape.
  assert (Hmw : Cmod w = Cmod z / Cmod rho).
  { unfold w. rewrite Cmod_opp, Cmod_mul, (Cmod_inv rho Hrne).
    unfold Rdiv. reflexivity. }
  assert (Hz0 : 0 <= Cmod z) by apply Cmod_nonneg.
  (* the ONE step the constant was doing: |w| <= |z| becomes |w| <= |z|/r0 *)
  assert (HmwZ : Cmod w <= Cmod z / r0).
  { rewrite Hmw. unfold Rdiv.
    apply Rmult_le_compat_l; [ exact Hz0 | ].
    apply Rinv_le_contravar; [ exact Hr0 | exact Hrho ]. }
  assert (Hmwsq : Cmod w ^ 2 = Cmod z ^ 2 * / Cmod rho ^ 2).
  { rewrite Hmw. unfold Rdiv. rewrite Rpow_mult_distr, pow_inv. reflexivity. }
  eapply Rle_trans; [ apply weier_dev_le | ].
  assert (Hw0 : 0 <= Cmod w) by apply Cmod_nonneg.
  assert (Hfac : (1 + Cmod w) * exp (Cmod w)
                 <= (1 + Cmod z / r0) * exp (Cmod z / r0)).
  { apply Rmult_le_compat;
      [ lra | left; apply exp_pos | lra | apply exp_le; exact HmwZ ]. }
  assert (Hmono : 1 + 3 * (1 + Cmod w) * exp (Cmod w)
                  <= 1 + 3 * (1 + Cmod z / r0) * exp (Cmod z / r0)) by lra.
  rewrite Hmwsq. unfold KRs.
  assert (Hpos : 0 <= Cmod z ^ 2 * / Cmod rho ^ 2)
    by (apply Rmult_le_pos; [ apply pow_le; lra
                            | left; apply Rinv_0_lt_compat; apply pow_lt; lra ]).
  apply Rle_trans with (Cmod z ^ 2 * / Cmod rho ^ 2
                        * (1 + 3 * (1 + Cmod z / r0) * exp (Cmod z / r0))).
  - apply Rmult_le_compat_l; [ exact Hpos | exact Hmono ].
  - apply Req_le. ring.
Qed.

Print Assumptions Efac_dev_le_gen.

(* ----------------------------------------------------------------- *)
(*  Part B -- the inverse-square sum, with the dyadic base freed.      *)
(* ----------------------------------------------------------------- *)

Lemma sumlist_le_const : forall (f : C -> R) (l : list C) (M : R),
  0 <= M -> (forall x, In x l -> f x <= M) ->
  sumlist f l <= INR (length l) * M.
Proof.
  intros f l M HM. induction l as [| a l IH]; intro H; cbn [sumlist length].
  - rewrite INR_0. lra.
  - rewrite S_INR.
    assert (Ha : f a <= M) by (apply H; left; reflexivity).
    assert (Hr : sumlist f l <= INR (length l) * M)
      by (apply IH; intros x Hx; apply H; right; exact Hx).
    lra.
Qed.

Theorem xi_sum_inv_sq_r0 : forall (r0 : R) (s : list C),
  0 < r0 -> XiPeel s ->
  (forall x, In x s -> XiC x = C0) ->
  (forall x, In x s -> r0 <= Cmod x) ->
  sumlist invsq s <= Bxi 1 * / r0 ^ 2 + 4 * agrow.
Proof.
  intros r0 s Hr0 Hp Hz Hlow.
  set (q := fun x : C => if Rlt_dec (Cmod x) 1 then true else false).
  rewrite (sumlist_split invsq q s).
  apply Rplus_le_compat.
  - (* the finitely many zeros of modulus < 1 *)
    set (small := filter q s).
    assert (Hsm : forall x, In x small -> Cmod x < 1).
    { intros x Hx. unfold small in Hx. apply filter_In in Hx.
      destruct Hx as [_ Hq]. unfold q in Hq.
      destruct (Rlt_dec (Cmod x) 1); [ assumption | discriminate ]. }
    assert (Hps : XiPeel small) by (unfold small; apply XiPeel_filter; exact Hp).
    assert (Hcount : INR (length small) <= Bxi 1)
      by (apply (xi_count_peel 1 small ltac:(lra) Hps Hsm)).
    assert (Hbd : forall x, In x small -> invsq x <= / r0 ^ 2).
    { intros x Hx. unfold invsq.
      assert (Hx0 : r0 <= Cmod x).
      { apply Hlow. unfold small in Hx. apply filter_In in Hx. apply (proj1 Hx). }
      apply Rinv_le_contravar; [ apply pow_lt; exact Hr0 | nra ]. }
    assert (Hinv0 : 0 <= / r0 ^ 2)
      by (left; apply Rinv_0_lt_compat; apply pow_lt; exact Hr0).
    apply Rle_trans with (INR (length small) * / r0 ^ 2);
      [ apply sumlist_le_const; assumption | ].
    apply Rmult_le_compat_r; [ exact Hinv0 | exact Hcount ].
  - (* the rest: modulus at least 1, so the dyadic bound applies unchanged *)
    set (big := filter (fun x => negb (q x)) s).
    assert (Hbig1 : forall x, In x big -> 1 <= Cmod x).
    { intros x Hx. unfold big in Hx. apply filter_In in Hx.
      destruct Hx as [_ Hq]. unfold q in Hq.
      destruct (Rlt_dec (Cmod x) 1); [ cbn in Hq; discriminate | lra ]. }
    apply xi_sum_inv_sq_mult_uncond.
    + unfold big. apply XiPeel_filter. exact Hp.
    + intros x Hx. apply Hz. unfold big in Hx. apply filter_In in Hx.
      apply (proj1 Hx).
    + exact Hbig1.
Qed.

Print Assumptions xi_sum_inv_sq_r0.

(* ----------------------------------------------------------------- *)
(*  Part C -- the majorant instantiated at rmin.                       *)
(*                                                                    *)
(*  Downstream (XiHadamardUnif, XiTailProd, XiTMSelect) KR is used     *)
(*  only as an abstract increasing nonnegative majorant, so swapping   *)
(*  it for KRm = KRs rmin leaves those proofs intact.                  *)
(* ----------------------------------------------------------------- *)

Definition KRm (r : R) : R := KRs rmin r.

Lemma KRm_mono : forall r1 r2, 0 <= r1 -> r1 <= r2 -> KRm r1 <= KRm r2.
Proof. intros. unfold KRm. apply KRs_mono; [ apply rmin_pos | assumption | assumption ]. Qed.

Lemma KRm_pos : forall r, 0 < r -> 0 < KRm r.
Proof.
  intros r Hr. unfold KRm, KRs.
  pose proof rmin_pos as Hm.
  assert (Hd : 0 <= r / rmin)
    by (unfold Rdiv; apply Rmult_le_pos;
        [ lra | left; apply Rinv_0_lt_compat; exact Hm ]).
  pose proof (exp_pos (r / rmin)).
  apply Rmult_lt_0_compat; [ nra | nra ].
Qed.

Lemma KRm_nonneg : forall r, 0 <= r -> 0 <= KRm r.
Proof.
  intros r Hr. unfold KRm, KRs.
  pose proof rmin_pos as Hm.
  assert (Hd : 0 <= r / rmin)
    by (unfold Rdiv; apply Rmult_le_pos;
        [ exact Hr | left; apply Rinv_0_lt_compat; exact Hm ]).
  pose proof (exp_pos (r / rmin)).
  apply Rmult_le_pos; [ apply pow_le; exact Hr | nra ].
Qed.

Lemma Efac_dev_le_m : forall z rho, rmin <= Cmod rho ->
  Cmod (Cminus (Efac z rho) C1) <= KRm (Cmod z) * / (Cmod rho) ^ 2.
Proof.
  intros z rho H. unfold KRm.
  apply (Efac_dev_le_gen rmin z rho rmin_pos H).
Qed.

Print Assumptions Efac_dev_le_m.

(* ----------------------------------------------------------------- *)
(*  Part D -- the enumeration-level bounds, at rmin.                   *)
(*                                                                    *)
(*  These replicate XiHadamardProd.enum_invsq_cap / Efac_devsum_cv_gen *)
(*  / hadamard_prod_cv_gen with 1 relaxed to rmin.  They are written   *)
(*  here rather than edited in place because XiHadamardProd is         *)
(*  UPSTREAM of XiRmin: rmin is built from xi_zero_modulus_lower and   *)
(*  xi_zero_outside, whose own closure would otherwise become cyclic.  *)
(* ----------------------------------------------------------------- *)

Definition Scap : R := Bxi 1 * / rmin ^ 2 + 4 * agrow.

Lemma enum_invsq_cap_m : forall rho, ZeroEnum rho ->
  (forall n, rmin <= Cmod (rho n)) ->
  forall N, sum_f_R0 (fun n => invsq (rho n)) N <= Scap.
Proof.
  intros rho He Hl N. rewrite <- sumlist_takeN. unfold Scap.
  apply xi_sum_inv_sq_r0.
  - apply rmin_pos.
  - destruct He as [_ [_ [Hpre _]]]. apply Hpre.
  - intros x Hx. apply (enum_is_zero rho He x (S N)). exact Hx.
  - intros x Hx. unfold takeN in Hx. apply in_map_iff in Hx.
    destruct Hx as [k [Hk _]]. rewrite <- Hk. apply Hl.
Qed.

Theorem Efac_devsum_cv_gen_m : forall (rho : nat -> C) (Sb : R),
  (forall n, rmin <= Cmod (rho n)) ->
  (forall N, sum_f_R0 (fun n => invsq (rho n)) N <= Sb) ->
  forall z, { T | Un_cv (sum_f_R0 (dev (fun n => Efac z (rho n)))) T }.
Proof.
  intros rho Sb Hlow Hsum z.
  set (g := fun n => Efac z (rho n)).
  set (Un := sum_f_R0 (dev g)).
  assert (Hgrow : Un_growing Un).
  { intro N. unfold Un. rewrite tech5.
    pose proof (Cmod_nonneg (Cminus (g (S N)) C1)). unfold dev. lra. }
  assert (Hub : has_ub Un).
  { exists (KRm (Cmod z) * Sb). intros v [N ->]. unfold Un.
    apply Rle_trans with (sum_f_R0 (fun n => invsq (rho n) * KRm (Cmod z)) N).
    - apply sumR0_le. intro i. unfold dev, g, invsq.
      rewrite Rmult_comm. apply Efac_dev_le_m. apply Hlow.
    - rewrite <- (scal_sum (fun n => invsq (rho n)) N (KRm (Cmod z))).
      apply Rmult_le_compat_l;
        [ apply KRm_nonneg; apply Cmod_nonneg | ]. apply Hsum. }
  destruct (growing_cv Un Hgrow Hub) as [l Hl]. exists l; exact Hl.
Defined.

Theorem hadamard_prod_cv_gen_m : forall (rho : nat -> C) (Sb : R),
  (forall n, rmin <= Cmod (rho n)) ->
  (forall N, sum_f_R0 (fun n => invsq (rho n)) N <= Sb) ->
  forall z, { P : C | CUn_cv (Pprod (fun n => Efac z (rho n))) P }.
Proof.
  intros rho Sb Hlow Hsum z.
  destruct (Efac_devsum_cv_gen_m rho Sb Hlow Hsum z) as [T HT].
  exact (Pprod_cv (fun n => Efac z (rho n)) T HT).
Defined.

Definition Efac_devsum_cv_m (rho : nat -> C) (He : ZeroEnum rho)
  (Hl : forall n, rmin <= Cmod (rho n)) (z : C)
  : { T | Un_cv (sum_f_R0 (dev (fun n => Efac z (rho n)))) T } :=
  Efac_devsum_cv_gen_m rho Scap Hl (enum_invsq_cap_m rho He Hl) z.

Definition hadamard_prod_cv_m (rho : nat -> C) (He : ZeroEnum rho)
  (Hl : forall n, rmin <= Cmod (rho n)) (z : C)
  : { P : C | CUn_cv (Pprod (fun n => Efac z (rho n))) P } :=
  hadamard_prod_cv_gen_m rho Scap Hl (enum_invsq_cap_m rho He Hl) z.

Print Assumptions hadamard_prod_cv_m.

(* ================================================================= *)
(*  END XiHlowRelax.v                                                 *)
(* ================================================================= *)

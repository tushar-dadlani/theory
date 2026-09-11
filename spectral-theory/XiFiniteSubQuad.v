(* ================================================================= *)
(*  XiFiniteSubQuad.v  --  SubQuadLog for the finite-zero cofactor.    *)
(*                                                                    *)
(*  Completes the input to CBorelBound.order_one_step_uncond: given    *)
(*  that every zero of XiC lies in |z| < R0, the cofactor G of         *)
(*  XiFiniteFactor is entire, zero-free, AND has sub-quadratic log.    *)
(*                                                                    *)
(*  This is a strictly easier version of XiHDiskBound + XiSubQuadLog.  *)
(*  Those had to bound |1/Pinf| for an INFINITE Weierstrass product,   *)
(*  which needed XiGoodRadius, XiProdLower, XiBubBound and LBexp --    *)
(*  roughly 800 lines of choosing a radius on which the product is not *)
(*  small.  A FINITE prodfac needs none of it: on |z| = Rr every       *)
(*  factor |z - rho| is at least Rr - R0, so                           *)
(*      |prodfac l z| >= (Rr - R0)^(length l) >= 1                     *)
(*  as soon as Rr >= R0 + 1, and the circle bound for G is just the    *)
(*  circle bound for XiC.                                             *)
(*                                                                    *)
(*  From the circle to the interior is CCauchyEstimate.disk_value_bound*)
(*  (the repo has no maximum-modulus principle; this is its stand-in,  *)
(*  at the cost of a factor 4).  Taking logs then lands exactly on     *)
(*  XiLnBound.Lxi, whose monotone shifted form is already known        *)
(*  sub-quadratic -- XiLxiMajor.Lsh_subquad -- except that Lsh's shift *)
(*  is the hardcoded constant 80 and ours must exceed R0.  Lgen below  *)
(*  is Lsh with the shift freed; the proof is XiLxiMajor's verbatim    *)
(*  with 80 replaced by Cc.                                           *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List.
Require Import ComplexField Cmodulus Holomorphic CDeriv CPathIntegral
        CCauchyEstimate COrderOne RSubQuad RLogPower
        JensenMultiZero CZeroListFactor
        RiemannXiEntire XiZeroCount XiHgrow XiLnBound XiLxiMajor
        XiPeelComplete XiFiniteFactor.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- Lsh with the shift freed.                                *)
(* ----------------------------------------------------------------- *)

Section SubQ.
Variable Cc : R.
Hypothesis HCc : 80 <= Cc.

Definition Lgen (r : R) : R := Lxi (4 * (Rmax r 0 + Cc)).

Lemma Lgen_monoR : MonoR Lgen.
Proof.
  intros a b Hab. unfold Lgen.
  assert (Hm : Rmax a 0 <= Rmax b 0).
  { apply Rmax_lub; [ apply Rle_trans with b; [ exact Hab | apply Rmax_l ]
                    | apply Rmax_r ]. }
  assert (Ha0 : 0 <= Rmax a 0) by apply Rmax_r.
  apply Lxi_mono; lra.
Qed.

Lemma Lgen_subquad : SubQuad Lgen.
Proof.
  apply (SubQuad_le Lgen (fun r => ln M0 + 40 * (r * (ln r) ^ 2))).
  - apply SubQuad_plus; [ apply SubQuad_const | ].
    apply SubQuad_scal; [ lra | apply SubQuad_rln2 ].
  - exists Cc. intros r Hr.
    assert (Hmax : Rmax r 0 = r) by (apply Rmax_left; lra).
    unfold Lgen. rewrite Hmax.
    pose proof (ln_ge1 r ltac:(lra)) as Hlnr.
    assert (Hle : 4 * (r + Cc) <= 8 * r) by lra.
    assert (Hge : 5 <= 4 * (r + Cc)) by lra.
    pose proof (Lxi_le (4 * (r + Cc)) Hge) as HL.
    assert (Hln8 : ln (4 * (r + Cc)) <= 2 * ln r).
    { apply Rle_trans with (ln (8 * r));
        [ apply ln_mono_le; lra | apply ln_scal_le; lra ]. }
    assert (Hln0 : 0 <= ln (4 * (r + Cc)))
      by (rewrite <- ln_1; apply ln_mono_le; lra).
    assert (Hpr : 4 * (r + Cc) * ln (4 * (r + Cc)) <= 8 * r * (2 * ln r))
      by (apply Rmult_le_compat; lra).
    assert (Hs1 : ln r <= r * (ln r) ^ 2) by nra.
    assert (Hs2 : r * ln r <= r * (ln r) ^ 2) by nra.
    lra.
Qed.

End SubQ.

(* ----------------------------------------------------------------- *)
(*  Part B -- the finite product is large far from its zeros.          *)
(* ----------------------------------------------------------------- *)

Lemma Cmod_C1_is1 : Cmod C1 = 1.
Proof.
  unfold Cmod, Cnorm2, C1; cbn [Re Im].
  replace (1 * 1 + 0 * 0) with 1 by ring. apply sqrt_1.
Qed.

Lemma prodfac_lower : forall (l : list C) (b : R) (z : C),
  0 <= b -> (forall w, In w l -> Cmod w <= b) -> b <= Cmod z ->
  (Cmod z - b) ^ (length l) <= Cmod (prodfac l z).
Proof.
  induction l as [| a l IH]; intros b z Hb0 Hb Hbz; cbn [prodfac length].
  - simpl. rewrite Cmod_C1_is1. lra.
  - rewrite Cmod_mul.
    assert (Hfac : Cmod z - b <= Cmod (Cminus z a)).
    { assert (Ha : Cmod a <= b) by (apply Hb; left; reflexivity).
      assert (Ht : Cmod (Cadd (Cminus z a) a) <= Cmod (Cminus z a) + Cmod a)
        by apply Cmod_triangle.
      assert (Heq : Cadd (Cminus z a) a = z) by ring.
      rewrite Heq in Ht. lra. }
    assert (Hrest : (Cmod z - b) ^ (length l) <= Cmod (prodfac l z))
      by (apply (IH b); [ exact Hb0
                        | intros w Hw; apply Hb; right; exact Hw
                        | exact Hbz ]).
    assert (Hpos : 0 <= Cmod z - b) by lra.
    assert (Hpowpos : 0 <= (Cmod z - b) ^ (length l)) by (apply pow_le; lra).
    simpl. apply Rmult_le_compat; assumption.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- SubQuadLog for the cofactor.                             *)
(* ----------------------------------------------------------------- *)

Section Finite.

Variable R0 : R.
Hypothesis HR0 : 0 < R0.
Hypothesis Hall : forall z, XiC z = C0 -> Cmod z < R0.

Theorem xi_finite_subquadlog :
  exists (l : list C) (G : C -> C),
    (forall z, XiC z = Cmul (prodfac l z) (G z))
    /\ (forall z, exists d, is_Cderiv G z d)
    /\ ptcont G
    /\ (forall z, G z <> C0)
    /\ (forall w, In w l -> Cmod w <= R0)
    /\ SubQuadLog G.
Proof.
  destruct (xi_finite_factor R0 HR0 Hall)
    as [l [G [Hid [Hent [Hptc [Hfree Hsm]]]]]].
  exists l, G.
  assert (Hsm' : forall w, In w l -> Cmod w <= R0)
    by (intros w Hw; left; apply Hsm; exact Hw).
  repeat split; try assumption.
  set (Cc := R0 + 80).
  assert (HCc : 80 <= Cc) by (unfold Cc; lra).
  (* ---- the circle bound: |G| <= XiM Rr for Rr >= 4 Cc ---- *)
  assert (Hcirc : forall Rr, 4 * Cc <= Rr ->
            forall u, Cmod (G (arc Rr u)) <= XiM Rr).
  { intros Rr HRr u.
    assert (HRpos : 0 < Rr) by (unfold Cc in HRr; lra).
    assert (Harc : Cmod (arc Rr u) = Rr) by (apply Cmod_arc; lra).
    assert (Hprod : 1 <= Cmod (prodfac l (arc Rr u))).
    { apply Rle_trans with ((Cmod (arc Rr u) - R0) ^ (length l)).
      - apply pow_R1_Rle. rewrite Harc. unfold Cc in HRr. lra.
      - apply prodfac_lower; [ lra | | rewrite Harc; unfold Cc in HRr; lra ].
        intros w Hw. left. apply Hsm; exact Hw. }
    assert (HX : Cmod (XiC (arc Rr u)) <= XiM Rr)
      by (apply XiC_circle_bound; lra).
    rewrite (Hid (arc Rr u)), Cmod_mul in HX.
    pose proof (Cmod_nonneg (G (arc Rr u))) as Hg0.
    nra. }
  (* ---- the disk bound, then logs ---- *)
  exists (fun t => ln 4 + Lgen Cc t).
  split; [ | split ].
  - (* monotone *)
    intros r1 r2 H12.
    pose proof (Lgen_monoR Cc HCc r1 r2 H12). lra.
  - (* dominates, at every z *)
    intro z.
    set (Rr := 4 * (Cmod z + Cc)).
    assert (Hz0 : 0 <= Cmod z) by apply Cmod_nonneg.
    assert (HRr4 : 4 * Cc <= Rr) by (unfold Rr; lra).
    assert (HRpos : 0 < Rr) by (unfold Cc in HRr4; lra).
    assert (Hw : Cmod z <= Rr / 2) by (unfold Rr; unfold Cc; lra).
    assert (Hval : Cmod (G z) <= 4 * XiM Rr).
    { apply (disk_value_bound G Rr (XiM Rr) z HRpos Hptc (Hcirc Rr HRr4) Hw).
      intros w _. apply Hent. }
    assert (HGpos : 0 < Cmod (G z)).
    { destruct (Rle_lt_or_eq_dec 0 (Cmod (G z)) (Cmod_nonneg (G z))) as [H | H].
      - exact H.
      - exfalso. apply (Hfree z). apply (proj1 (Cmod0 (G z))). auto. }
    assert (HXM : 0 < XiM Rr) by apply XiM_pos.
    apply Rle_trans with (ln (4 * XiM Rr)); [ apply ln_mono_le; lra | ].
    rewrite ln_mult by lra.
    assert (HL : ln (XiM Rr) <= Lxi Rr)
      by (apply XiM_ln_bound; unfold Cc in HRr4; lra).
    assert (HLg : Lgen Cc (Cmod z) = Lxi Rr).
    { unfold Lgen, Rr. rewrite (Rmax_left (Cmod z) 0) by lra. reflexivity. }
    rewrite HLg. lra.
  - (* sub-quadratic *)
    apply (SubQuad_plus (fun _ => ln 4) (Lgen Cc)).
    + apply SubQuad_const.
    + apply Lgen_subquad; exact HCc.
Qed.

End Finite.

Print Assumptions xi_finite_subquadlog.

(* ================================================================= *)
(*  END XiFiniteSubQuad.v                                             *)
(* ================================================================= *)

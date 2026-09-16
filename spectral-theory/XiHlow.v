(* ================================================================= *)
(*  XiHlow.v  --  Xi has NO zero of modulus <= 1.  Hlow, discharged.  *)
(*                                                                    *)
(*    xi_zero_mod_ge1 : forall z, XiC z = C0 -> 1 <= Cmod z           *)
(*                                                                    *)
(*  Hlow is the last hypothesis gating XiLogDerivZeros' Hadamard      *)
(*  chain, where it appears as `forall n, 1 <= Cmod (rho n)`.  Until  *)
(*  now only XiRmin.rmin_le was available, giving an UNSPECIFIED      *)
(*  r0 > 0 -- enough to know the zeros stay off the origin, not       *)
(*  enough to name the constant the chain needs.                      *)
(*                                                                    *)
(*  No contour, no argument principle, no certified evaluation, no    *)
(*  interval arithmetic.  The whole thing is one modulus bound on     *)
(*  material already in the repo.  XiGrowthBound.XiC_factored says    *)
(*                                                                    *)
(*      Xi z = 1/2 + 1/2 . z . (z-1) . (TC z + TC (1-z)),             *)
(*                                                                    *)
(*  so Xi stays within 1/2 . |z| . (|z|+1) . (|TC z| + |TC (1-z)|)    *)
(*  of 1/2.  If that is strictly below 1/2, Xi cannot reach 0.        *)
(*                                                                    *)
(*  On |z| <= 1 both TC arguments have real part at most 2, so        *)
(*  TC_mod_le, T_mono and T_le_Tgb bound each by Tgb 2, and the whole *)
(*  deviation by 2 * Tgb 2.  Numerically Tgb 2 = 0.0324, so the       *)
(*  deviation is 0.065 against a budget of 0.5 -- a factor of 7.7 in  *)
(*  hand.  That slack is why the crudest available exponential        *)
(*  bound, exp_ineq1's 1 + x < exp x, is enough and no numerics are   *)
(*  needed anywhere.                                                  *)
(*                                                                    *)
(*  How far the method reaches: the condition is R(R+1) Tgb(R+1) <    *)
(*  1/2, which holds up to about R = 3.4 and fails by R = 4.  The     *)
(*  true first zero is at |z| = 14.13, so this is far from sharp --   *)
(*  but Hlow asks only for R = 1.                                     *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis Ratan Lra Lia.
Require Import ComplexField Cmodulus RiemannXiEntire ThetaTailEntire MellinTail
        ImproperCv1 CImproperIntegral PerronEdge TGrowthBound XiGrowthBound.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- how far Xi can stray from 1/2.                           *)
(*                                                                    *)
(*  XiGrowthBound.XiC_mod_reduction bounds |Xi z| by 1/2 + (...), one  *)
(*  triangle inequality too late: the constant 1/2 is exactly what we  *)
(*  need to keep, not absorb.                                         *)
(* ----------------------------------------------------------------- *)

Lemma XiC_dev_bound : forall z,
  Cmod (Cminus (XiC z) (RtoC (/ 2)))
  <= / 2 * (Cmod z * (Cmod z + 1))
     * (Cmod (TC z) + Cmod (TC (Cminus C1 z))).
Proof.
  intro z.
  assert (Hfac : Cminus (XiC z) (RtoC (/ 2))
    = Cmul (RtoC (/ 2))
        (Cmul z (Cmul (Cminus z C1) (Cadd (TC z) (TC (Cminus C1 z))))))
    by (rewrite XiC_factored; ring).
  rewrite Hfac.
  assert (H12 : Cmod (RtoC (/ 2)) = / 2)
    by (rewrite Cmod_RtoC, Rabs_right; lra).
  rewrite !Cmod_mul, H12.
  assert (Hzc1 : Cmod (Cminus z C1) <= Cmod z + 1).
  { replace (Cminus z C1) with (Cadd z (Copp C1))
      by (apply Ceq; cbn [Re Im Cadd Copp Cminus]; ring).
    eapply Rle_trans; [ apply Cmod_triangle | ].
    rewrite Cmod_opp, Cmod_C1_eq1; lra. }
  assert (HW : Cmod (Cadd (TC z) (TC (Cminus C1 z)))
             <= Cmod (TC z) + Cmod (TC (Cminus C1 z))) by apply Cmod_triangle.
  (* multiply the two inequalities first; nra will not find this itself *)
  assert (Hin : Cmod (Cminus z C1) * Cmod (Cadd (TC z) (TC (Cminus C1 z)))
              <= (Cmod z + 1) * (Cmod (TC z) + Cmod (TC (Cminus C1 z))))
    by (apply Rmult_le_compat;
        [ apply Cmod_nonneg | apply Cmod_nonneg | exact Hzc1 | exact HW ]).
  pose proof (Cmod_nonneg z).
  nra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- Tgb 2 is small, on the crudest exponential bound.        *)
(* ----------------------------------------------------------------- *)

Lemma PI_gt_3 : 3 < PI.
Proof. pose proof PI2_3_2; lra. Qed.

Lemma Tgb_2_lt_quarter : Tgb 2 < / 4.
Proof.
  pose proof PI_gt_3 as HP3.
  pose proof PI_4 as HP4.
  (* 1 + x < exp x is all the strength required.  exp_ineq1 asks x <> 0,
     not 0 < x, so the side conditions are disequalities. *)
  assert (N1 : (1:R) <> 0) by (intro Hq; lra).
  assert (NP : PI <> 0) by (intro Hq; lra).
  assert (NH : PI / 2 <> 0) by (intro Hq; lra).
  assert (E1 : 2 < exp 1) by (pose proof (exp_ineq1 1 N1); lra).
  assert (EP : 1 + PI < exp PI) by (exact (exp_ineq1 PI NP)).
  assert (EH : 1 + PI / 2 < exp (PI / 2)) by (exact (exp_ineq1 (PI / 2) NH)).
  pose proof (exp_pos 1) as Xp1; pose proof (exp_pos PI) as XpP;
  pose proof (exp_pos (PI / 2)) as XpH.
  unfold Tgb.
  replace (2 / 2) with 1 by lra.
  rewrite Rpower_1 by (apply Rdiv_lt_0_compat; lra).
  (* exp (-x) = / exp x, three times *)
  rewrite !exp_Ropp.
  (* the three factors, bounded separately *)
  assert (F1 : / (1 - / exp PI) < 4 / 3).
  { assert (H : / exp PI < / 4)
      by (apply Rinv_lt_contravar; lra).
    assert (H0 : 0 < / exp PI) by (apply Rinv_0_lt_compat; lra).
    replace (4 / 3) with (/ (3 / 4)) by lra.
    apply Rinv_lt_contravar; lra. }
  assert (F2 : 2 / PI * / exp 1 < / 3).
  { assert (H : / exp 1 < / 2) by (apply Rinv_lt_contravar; lra).
    assert (H0 : 0 < / exp 1) by (apply Rinv_0_lt_compat; lra).
    assert (H1 : 2 / PI < 2 / 3)
      by (apply Rmult_lt_compat_l; [ lra | apply Rinv_lt_contravar; lra ]).
    nra. }
  assert (F3 : / exp (PI / 2) / (PI / 2) < 4 / 15).
  { assert (H : / exp (PI / 2) < / (5 / 2))
      by (apply Rinv_lt_contravar; lra).
    assert (H0 : 0 < / exp (PI / 2)) by (apply Rinv_0_lt_compat; lra).
    assert (H1 : / (PI / 2) < / (3 / 2))
      by (apply Rinv_lt_contravar; lra).
    assert (H2 : 0 < / (PI / 2)) by (apply Rinv_0_lt_compat; lra).
    unfold Rdiv at 1; nra. }
  assert (P1 : 0 < / (1 - / exp PI)).
  { apply Rinv_0_lt_compat.
    assert (H : / exp PI < / 4) by (apply Rinv_lt_contravar; lra). lra. }
  assert (P2 : 0 < 2 / PI * / exp 1)
    by (apply Rmult_lt_0_compat;
        [ apply Rdiv_lt_0_compat; lra | apply Rinv_0_lt_compat; lra ]).
  assert (P3 : 0 < / exp (PI / 2) / (PI / 2)).
  { apply Rdiv_lt_0_compat; [ apply Rinv_0_lt_compat; lra | lra ]. }
  (* (4/3)(1/3)(4/15) = 16/135; take it in two degree-2 steps *)
  assert (Q : / (1 - / exp PI) * (2 / PI * / exp 1) < 4 / 9) by nra.
  assert (QP : 0 < / (1 - / exp PI) * (2 / PI * / exp 1))
    by (apply Rmult_lt_0_compat; assumption).
  nra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- no zero in the closed unit disk.                         *)
(* ----------------------------------------------------------------- *)

Theorem xi_no_zero_unit_disk : forall z, Cmod z <= 1 -> XiC z <> C0.
Proof.
  intros z Hz Hc.
  pose proof (Cmod_nonneg z) as Hz0.
  pose proof (Cmod_Re z) as HRe.
  pose proof (Rle_abs (Re z)) as Hup.
  pose proof (Rle_abs (- Re z)) as Hdn; rewrite Rabs_Ropp in Hdn.
  (* both TC arguments have real part at most 2 *)
  assert (HA : Cmod (TC z) <= Tgb 2).
  { eapply Rle_trans; [ apply TC_mod_le | ].
    apply Rle_trans with (T 2); [ apply T_mono; lra | apply T_le_Tgb; lra ]. }
  assert (HB : Cmod (TC (Cminus C1 z)) <= Tgb 2).
  { eapply Rle_trans; [ apply TC_mod_le | ].
    replace (Re (Cminus C1 z)) with (1 - Re z)
      by (unfold Cminus, C1; cbn [Re]; ring).
    apply Rle_trans with (T 2); [ apply T_mono; lra | apply T_le_Tgb; lra ]. }
  (* a zero would put the deviation at exactly 1/2 *)
  pose proof (XiC_dev_bound z) as Hdev.
  rewrite Hc in Hdev.
  assert (Heq : Cmod (Cminus C0 (RtoC (/ 2))) = / 2).
  { replace (Cminus C0 (RtoC (/ 2))) with (RtoC (- / 2))
      by (apply Ceq; cbn [Re Im Cminus Copp C0 RtoC]; ring).
    rewrite Cmod_RtoC, Rabs_Ropp, Rabs_right; lra. }
  rewrite Heq in Hdev.
  pose proof Tgb_2_lt_quarter as HT.
  pose proof (Cmod_nonneg (TC z)); pose proof (Cmod_nonneg (TC (Cminus C1 z))).
  nra.
Qed.

(* ----------------------------------------------------------------- *)
(*  Part D -- Hlow.                                                    *)
(* ----------------------------------------------------------------- *)

Theorem xi_zero_mod_ge1 : forall z, XiC z = C0 -> 1 <= Cmod z.
Proof.
  intros z Hc.
  destruct (Rle_lt_dec (Cmod z) 1) as [Hle | Hgt].
  - exfalso; exact (xi_no_zero_unit_disk z Hle Hc).
  - lra.
Qed.

(* the shape XiLogDerivZeros' section hypothesis asks for *)
Corollary xi_enum_mod_ge1 : forall (rho : nat -> C),
  (forall n, XiC (rho n) = C0) -> forall n, 1 <= Cmod (rho n).
Proof. intros rho H n; exact (xi_zero_mod_ge1 (rho n) (H n)). Qed.

Print Assumptions xi_no_zero_unit_disk.
Print Assumptions xi_zero_mod_ge1.
Print Assumptions xi_enum_mod_ge1.

(* ================================================================= *)
(*  END XiHlow.v -- the last hypothesis of the Hadamard chain.        *)
(* ================================================================= *)

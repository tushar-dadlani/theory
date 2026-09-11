(* ================================================================= *)
(*  XiInfinitelyManyZeros.v  --  xi has a zero outside every finite    *)
(*  list.  UNCONDITIONAL.                                             *)
(*                                                                    *)
(*    xi_zeros_unbounded_modulus :                                    *)
(*      forall R0, 0 < R0 -> exists z, XiC z = C0 /\ R0 <= Cmod z     *)
(*    xi_zero_outside :                                               *)
(*      forall s : list C, exists z, XiC z = C0 /\ ~ In z s           *)
(*                                                                    *)
(*  This closes blocker 1 of docs/zero_enumeration_gap.md.  Before it, *)
(*  every zero statement in the repo was an UPPER bound on a list      *)
(*  supplied as input -- all of them true of a function with no zeros  *)
(*  at all -- except NineZeros, which exhibits nine.                   *)
(*                                                                    *)
(*  THE ARGUMENT, and why it needs no Jensen.  Suppose every zero lay  *)
(*  in |z| < R0.  Then the cofactor G of the peel is entire and        *)
(*  zero-free (XiFiniteFactor) with sub-quadratic log (XiFiniteSubQuad)*)
(*  so CBorelBound.order_one_step_uncond forces                        *)
(*      XiC z = prodfac l z . A . e^{b z},                            *)
(*  a polynomial times an exponential.  On the positive real axis that *)
(*  is at most C . s^n . e^{|b| s} -- EXPONENTIAL.  But XiRealGrowth   *)
(*  gives ln |XiC(2N)| >= N ln N + O(N), because the Gamma factor at   *)
(*  s = 2N is (N-1)! -- FACTORIAL.  Factorial beats exponential.       *)
(*                                                                    *)
(*  Geometrically this is Jensen's conservation law read backwards:    *)
(*  the circle average of ln|xi| equals ln|xi(0)| plus the sum over    *)
(*  zeros of ln(r/|rho|), so finitely many zeros can pay for at most   *)
(*  O(ln r) of growth while xi demands r ln r.  The zeros are the only *)
(*  account that can be debited.  The proof never mentions Jensen --   *)
(*  the Hadamard factorisation does the same bookkeeping with a        *)
(*  cleaner interface.                                                *)
(*                                                                    *)
(*  The contradiction is EVENTUAL, not immediate: numerically          *)
(*  ln|xi(2N)| overtakes a.N + b.ln N only around N ~ 1500 for         *)
(*  a = b = 5.  Hence eventually_dominates, and the "exists N0" shape. *)
(* ================================================================= *)

From Stdlib Require Import Reals Rpower Lra Lia List Znat Classical_Prop.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCalculus
        CHoloCcontC PerronRemovable CSegInt CDerivGlobal CBorelBound COrderOne
        CexpFull RLogPower JensenMultiZero CDyadicSum
        RiemannXiEntire XiZeroCount XiRealGrowth
        XiPeelComplete XiFiniteFactor XiFiniteSubQuad.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- the finite product is small far from its zeros.          *)
(* ----------------------------------------------------------------- *)

Lemma prodfac_upper : forall (l : list C) (b : R) (z : C),
  0 <= b -> (forall w, In w l -> Cmod w <= b) ->
  Cmod (prodfac l z) <= (Cmod z + b) ^ (length l).
Proof.
  induction l as [| a l IH]; intros b z Hb0 Hb; cbn [prodfac length].
  - simpl. rewrite Cmod_C1_is1. lra.
  - rewrite Cmod_mul. simpl.
    assert (Ha : Cmod a <= b) by (apply Hb; left; reflexivity).
    assert (Hfac : Cmod (Cminus z a) <= Cmod z + b).
    { assert (Ht : Cmod (Cadd z (Copp a)) <= Cmod z + Cmod (Copp a))
        by apply Cmod_triangle.
      assert (Heq : Cadd z (Copp a) = Cminus z a) by ring.
      rewrite Heq, Cmod_opp in Ht. lra. }
    assert (Hrest : Cmod (prodfac l z) <= (Cmod z + b) ^ (length l))
      by (apply (IH b); [ exact Hb0 | intros w Hw; apply Hb; right; exact Hw ]).
    apply Rmult_le_compat;
      [ apply Cmod_nonneg | apply Cmod_nonneg | exact Hfac | exact Hrest ].
Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- N ln N eventually dominates a N + b ln N + c.            *)
(* ----------------------------------------------------------------- *)

Lemma ln_le_id : forall x, 0 < x -> ln x <= x.
Proof.
  intros x Hx.
  assert (H : x <= exp (x - 1)) by (pose proof (exp_ineq1_le (x - 1)); lra).
  apply Rle_trans with (ln (exp (x - 1)));
    [ apply ln_mono_le; [ lra | exact H ] | rewrite ln_exp; lra ].
Qed.

Lemma INR_to_nat_up : forall T : R, 0 < T -> T < INR (Z.to_nat (up T)).
Proof.
  intros T HT. pose proof (archimed T) as [Hup _].
  assert (Hz : (0 <= up T)%Z) by (apply le_IZR; simpl; lra).
  rewrite INR_IZR_INZ, Z2Nat.id by exact Hz. lra.
Qed.

Lemma eventually_dominates : forall a b c : R, 0 <= b ->
  exists N0 : nat, forall M : nat, (N0 <= M)%nat ->
    a * INR M + b * ln (INR M) + c < INR M * ln (INR M).
Proof.
  intros a b c Hb.
  set (T := Rmax (exp (a + b + 1)) (Rmax (c + 1) 3)).
  assert (HT1 : exp (a + b + 1) <= T) by apply Rmax_l.
  assert (HT2 : Rmax (c + 1) 3 <= T) by apply Rmax_r.
  assert (HTc : c + 1 <= T) by (pose proof (Rmax_l (c + 1) 3); lra).
  assert (HT3 : 3 <= T) by (pose proof (Rmax_r (c + 1) 3); lra).
  assert (HTpos : 0 < T) by lra.
  exists (Z.to_nat (up T)). intros M HM.
  assert (HMT : T < INR M).
  { apply Rlt_le_trans with (INR (Z.to_nat (up T)));
      [ apply INR_to_nat_up; exact HTpos | apply le_INR; exact HM ]. }
  assert (HMpos : 0 < INR M) by lra.
  assert (Hlnlow : a + b + 1 <= ln (INR M)).
  { apply Rle_trans with (ln (exp (a + b + 1)));
      [ rewrite ln_exp; lra | apply ln_mono_le; [ apply exp_pos | lra ] ]. }
  assert (Hlnhigh : ln (INR M) <= INR M) by (apply ln_le_id; exact HMpos).
  assert (Hbig : INR M * (a + b + 1) <= INR M * ln (INR M))
    by (apply Rmult_le_compat_l; lra).
  assert (Hbln : b * ln (INR M) <= b * INR M)
    by (apply Rmult_le_compat_l; lra).
  nra.
Qed.

Lemma Re_mul_RtoC : forall (b : C) (s : R), Re (Cmul b (RtoC s)) = Re b * s.
Proof. intros b s. unfold Cmul, RtoC; cbn [Re Im]. ring. Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- the contradiction.                                       *)
(* ----------------------------------------------------------------- *)

Theorem xi_zeros_unbounded_modulus : forall R0 : R, 0 < R0 ->
  exists z, XiC z = C0 /\ R0 <= Cmod z.
Proof.
  intros R0 HR0.
  destruct (classic (exists z, XiC z = C0 /\ R0 <= Cmod z)) as [Hyes | Hno];
    [ exact Hyes | exfalso ].
  assert (Hall : forall z, XiC z = C0 -> Cmod z < R0).
  { intros z Hz. destruct (Rlt_le_dec (Cmod z) R0) as [H | H];
      [ exact H | exfalso; apply Hno; exists z; split; assumption ]. }
  destruct (xi_finite_subquadlog R0 HR0 Hall)
    as [l [G [Hid [Hent [Hptc [Hfree [Hsm Hsq]]]]]]].
  (* ---- order one: G = A e^{b z} ---- *)
  assert (Hgp_spec : forall z, is_Cderiv G z (Fderiv G Hptc z))
    by (apply Fderiv_spec; exact Hent).
  assert (Hgp_holo : forall z, exists d, is_Cderiv (Fderiv G Hptc) z d)
    by (apply Fderiv_holo; exact Hent).
  assert (Hlogd : CcontC (fun w => Cmul (Fderiv G Hptc w) (Cinv (G w)))).
  { apply ptcont_CcontC. apply holo_ptcont. intro z.
    destruct (Hgp_holo z) as [d1 Hd1]. destruct (Hent z) as [d2 Hd2].
    eexists. apply Cderiv_div; [ exact Hd1 | exact Hd2 | apply Hfree ]. }
  destruct (order_one_step_uncond G (Fderiv G Hptc) Hgp_spec Hgp_holo
              Hfree Hlogd Hsq) as [A [bb [HA Hform]]].
  assert (HAm : 0 < Cmod A)
    by (destruct (Rle_lt_or_eq_dec 0 (Cmod A) (Cmod_nonneg A)) as [H | H];
        [ exact H | exfalso; apply HA; apply (proj1 (Cmod0 A)); auto ]).
  (* ---- choose M ---- *)
  destruct (eventually_dominates
              (1 + ln PI + 2 * Rabs (Re bb)) (INR (length l))
              (ln PI + INR (length l) * ln (4 + R0) + ln (Cmod A)
               + 2 * Rabs (Re bb) - 1)
              (pos_INR (length l))) as [N0 Hdom].
  set (M := Nat.max N0 (Nat.max 1 (Z.to_nat (up R0)))).
  assert (HMN0 : (N0 <= M)%nat) by (unfold M; lia).
  assert (HM1 : (1 <= M)%nat) by (unfold M; lia).
  assert (HMR0 : R0 < INR M).
  { apply Rlt_le_trans with (INR (Z.to_nat (up R0)));
      [ apply INR_to_nat_up; exact HR0 | apply le_INR; unfold M; lia ]. }
  set (m := INR M) in *.
  assert (Hm1 : 1 <= m)
    by (unfold m; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  set (s := 2 * INR (S M)) in *.
  assert (HnS : INR (S M) = m + 1) by (unfold m; rewrite S_INR; reflexivity).
  assert (HsE : s = 2 * m + 2) by (unfold s; rewrite HnS; ring).
  assert (Hspos : 0 < s) by lra.
  assert (HsR0 : R0 < s) by lra.
  (* ---- the growth lower bound, folded onto s and m ---- *)
  pose proof (xi_real_growth M HM1) as Hlow.
  assert (Hsfold : 2 * INR (S M) = s) by (unfold s; reflexivity).
  rewrite Hsfold, HnS in Hlow. fold m in Hlow.
  (* ---- the exponential upper bound ---- *)
  assert (HmodR : Cmod (RtoC s) = s)
    by (rewrite Cmod_RtoC; apply Rabs_pos_eq; lra).
  assert (Hplow : 0 < Cmod (prodfac l (RtoC s))).
  { apply Rlt_le_trans with ((Cmod (RtoC s) - R0) ^ (length l)).
    - apply pow_lt. rewrite HmodR. lra.
    - apply prodfac_lower; [ lra | exact Hsm | rewrite HmodR; lra ]. }
  assert (Hpup : Cmod (prodfac l (RtoC s)) <= (s + R0) ^ (length l)).
  { rewrite <- HmodR at 2. apply prodfac_upper; [ lra | exact Hsm ]. }
  assert (Hupper : ln (Cmod (XiC (RtoC s)))
                   <= INR (length l) * ln (s + R0) + ln (Cmod A) + Re bb * s).
  { rewrite (Hid (RtoC s)), (Hform (RtoC s)).
    rewrite !Cmod_mul, Cmod_Cexpf, Re_mul_RtoC.
    assert (Hex : 0 < exp (Re bb * s)) by apply exp_pos.
    rewrite ln_mult by nra. rewrite ln_mult by nra. rewrite ln_exp.
    assert (Hlnp : ln (Cmod (prodfac l (RtoC s)))
                   <= INR (length l) * ln (s + R0)).
    { rewrite <- ln_pow by lra.
      apply ln_mono_le; [ exact Hplow | exact Hpup ]. }
    lra. }
  (* ---- the two bounds are incompatible ---- *)
  assert (Hhead : 0 <= ln ((m + 1) * (s - 1))).
  { rewrite HsE, <- ln_1. apply ln_mono_le; [ lra | nra ]. }
  assert (Hlnarg : ln (s + R0) <= ln m + ln (4 + R0)).
  { rewrite <- ln_mult by lra. apply ln_mono_le; [ lra | nra ]. }
  assert (Hnl : 0 <= INR (length l)) by apply pos_INR.
  assert (Hmul : INR (length l) * ln (s + R0)
                 <= INR (length l) * (ln m + ln (4 + R0)))
    by (apply Rmult_le_compat_l; assumption).
  assert (Hbre : Re bb * s <= 2 * Rabs (Re bb) * m + 2 * Rabs (Re bb)).
  { pose proof (Rle_abs (Re bb)) as Hab.
    pose proof (Rabs_pos (Re bb)) as Hap. nra. }
  pose proof (Hdom M HMN0) as Hd. fold m in Hd.
  (* both sides are the same linear combination of monomials *)
  assert (Hsame :
    m - 1 + (m + 1) * ln PI + INR (length l) * ln m
      + INR (length l) * ln (4 + R0) + ln (Cmod A)
      + 2 * Rabs (Re bb) * m + 2 * Rabs (Re bb)
    = (1 + ln PI + 2 * Rabs (Re bb)) * m + INR (length l) * ln m
      + (ln PI + INR (length l) * ln (4 + R0) + ln (Cmod A)
         + 2 * Rabs (Re bb) - 1)) by ring.
  assert (HLU : m * ln m
                <= m - 1 + (m + 1) * ln PI + INR (length l) * ln m
                   + INR (length l) * ln (4 + R0) + ln (Cmod A)
                   + 2 * Rabs (Re bb) * m + 2 * Rabs (Re bb)) by lra.
  lra.
Qed.

Print Assumptions xi_zeros_unbounded_modulus.

(* ----------------------------------------------------------------- *)
(*  Part D -- a zero outside any finite list.                          *)
(* ----------------------------------------------------------------- *)

Lemma maxmod_nonneg : forall l : list C, 0 <= maxmod l.
Proof.
  induction l as [| a l IH]; cbn [maxmod]; [ lra | ].
  apply Rle_trans with (maxmod l); [ exact IH | apply Rmax_r ].
Qed.

Theorem xi_zero_outside : forall s : list C,
  exists z, XiC z = C0 /\ ~ In z s.
Proof.
  intro s.
  destruct (xi_zeros_unbounded_modulus (maxmod s + 1)
              ltac:(pose proof (maxmod_nonneg s); lra)) as [z [Hz Hm]].
  exists z. split; [ exact Hz | ].
  intro Hin. pose proof (maxmod_ub s z Hin). lra.
Qed.

Print Assumptions xi_zero_outside.

(* ================================================================= *)
(*  END XiInfinitelyManyZeros.v                                       *)
(* ================================================================= *)

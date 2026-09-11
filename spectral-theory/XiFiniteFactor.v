(* ================================================================= *)
(*  XiFiniteFactor.v  --  if every zero of xi lies in one disk, the    *)
(*  cofactor is ENTIRE and ZERO-FREE on all of C.                      *)
(*                                                                    *)
(*    xi_finite_factor : (forall z, XiC z = C0 -> Cmod z < R0) ->      *)
(*      exists l G, (forall z, XiC z = prodfac l z * G z)              *)
(*                  /\ G entire /\ ptcont G /\ (forall z, G z <> C0)   *)
(*                                                                    *)
(*  This is the shape CBorelBound.order_one_step_uncond consumes, and  *)
(*  it is the step I previously recorded as blocked.                   *)
(*                                                                    *)
(*  CORRECTION TO XiPeelComplete.v:32-40 AND docs/zero_enumeration_    *)
(*  gap.md.  Those say that upgrading the disk-local cofactor of       *)
(*  CZeroFree.cofactor_zero_free to an entire one "needs a             *)
(*  DIRECTEDNESS lemma -- that the peel lists at nested radii are      *)
(*  nested -- and no such lemma exists anywhere".  That is too strong. *)
(*  Look at what cofactor_zero_free actually returns:                  *)
(*                                                                    *)
(*     (forall z, F z = Cmul (prodfac l z) (G z))   <-- GLOBAL         *)
(*     /\ disk_holo G R2 /\ ptcont G                <-- ptcont GLOBAL  *)
(*     /\ ...                                                         *)
(*                                                                    *)
(*  The FACTORISATION IDENTITY is already `forall z`.  Only holomorphy *)
(*  is disk-local.  And outside the disk there is nothing to prove:    *)
(*  every element of l has modulus < R0, so on the ball of radius      *)
(*  |z| - R0 about a far-away z the polynomial prodfac l never         *)
(*  vanishes, and there G is literally the quotient XiC / prodfac l,   *)
(*  holomorphic by the quotient rule.  The two regions overlap, so G   *)
(*  is entire.  No directedness, no glue lemma, no second radius.      *)
(*                                                                    *)
(*  Zero-freeness is even easier: G z = 0 forces XiC z = 0 by the      *)
(*  identity, hence |z| < R0 by hypothesis, where the peel already     *)
(*  guarantees G z <> 0.                                              *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List.
Require Import ComplexField Cmodulus Holomorphic CDeriv CHoloCalculus CCutoff
        JensenMultiZero CZeroListFactor
        RiemannXiEntire XiZeroCount XiZeroDensity XiPeelComplete.
Import ListNotations.
Open Scope R_scope.

Section Finite.

Variable R0 : R.
Hypothesis HR0 : 0 < R0.
Hypothesis Hall : forall z, XiC z = C0 -> Cmod z < R0.

Theorem xi_finite_factor :
  exists (l : list C) (G : C -> C),
    (forall z, XiC z = Cmul (prodfac l z) (G z))
    /\ (forall z, exists d, is_Cderiv G z d)
    /\ ptcont G
    /\ (forall z, G z <> C0)
    /\ (forall w, In w l -> Cmod w < R0).
Proof.
  destruct (xi_peel_complete R0 HR0)
    as [l [G [Hid [Hhol [Hptc [Hsm Hne0]]]]]].
  exists l, G.
  (* ---- zero-free everywhere ---- *)
  assert (Hfree : forall z, G z <> C0).
  { intros z Hc.
    assert (HX : XiC z = C0) by (rewrite (Hid z), Hc; ring).
    exact (Hne0 z (Hall z HX) Hc). }
  (* ---- entire ---- *)
  assert (Hent : forall z, exists d, is_Cderiv G z d).
  { intro z. destruct (Rlt_le_dec (Cmod z) (4 * R0 + 2)) as [Hin | Hout].
    - exact (Hhol z Hin).
    - (* far out: prodfac l is nonvanishing on a whole ball about z *)
      assert (Hr : 0 < Cmod z - R0) by lra.
      assert (Hball : forall w, Cmod (Cminus w z) < Cmod z - R0 -> ~ In w l).
      { intros w Hw Hinl.
        pose proof (Hsm w Hinl) as Hwm.
        assert (Ht : Cmod (Cadd (Cminus z w) w) <= Cmod (Cminus z w) + Cmod w)
          by apply Cmod_triangle.
        assert (Heq : Cadd (Cminus z w) w = z) by ring.
        rewrite Heq in Ht.
        assert (Hsym : Cmod (Cminus z w) = Cmod (Cminus w z))
          by (rewrite <- Cmod_opp; f_equal; ring).
        lra. }
      assert (Hpz : prodfac l z <> C0).
      { apply prodfac_ne0_notin. apply Hball.
        assert (Hzz : Cminus z z = C0) by ring.
        rewrite Hzz, (proj2 (Cmod0 C0) eq_refl). lra. }
      destruct (XiC_holo z) as [dX HdX].
      destruct (prodfac_holo l z) as [dP HdP].
      eexists.
      apply (is_Cderiv_ext_local G
               (fun w => Cmul (XiC w) (Cinv (prodfac l w))) z _ (Cmod z - R0) Hr).
      + intros w Hw.
        assert (Hpw : prodfac l w <> C0)
          by (apply prodfac_ne0_notin; apply Hball; exact Hw).
        rewrite (Hid w). field. exact Hpw.
      + exact (Cderiv_div XiC (prodfac l) z dX dP HdX HdP Hpz). }
  repeat split; assumption.
Qed.

End Finite.

Print Assumptions xi_finite_factor.

(* ================================================================= *)
(*  END XiFiniteFactor.v                                              *)
(* ================================================================= *)

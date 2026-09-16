(* ================================================================= *)
(*  XiHadamardUncond.v  --  the Hadamard factorisation of Xi, with    *)
(*                          NO hypotheses left.                       *)
(*                                                                    *)
(*    xi_hadamard_unconditional :                                      *)
(*      exists rho Gseq (HZ : ZeroEnumG rho Gseq)                      *)
(*             (Hl : forall n, 1 <= Cmod (rho n)) (A b : C),           *)
(*        A <> C0 /\                                                   *)
(*        forall z, XiC z = A . exp (b z) . Pinf rho Gseq HZ Hl z      *)
(*                                                                    *)
(*  XiSubQuadLog.xi_hadamard_final proved the identity under two       *)
(*  hypotheses, and both are now theorems:                             *)
(*                                                                    *)
(*    ZeroEnumG rho Gseq  --  XiGreedyEnum.xi_zero_enumG_exists        *)
(*                           (Gap A, closed by constructing the        *)
(*                           enumeration; the obstruction was          *)
(*                           description, not choice)                  *)
(*    Hlow                --  XiHlow.xi_zero_mod_ge1, via              *)
(*                           XiZeroModulus.enum_term_is_zero           *)
(*                                                                    *)
(*  Both existentials are genuine data, not choice: the enumeration is *)
(*  built greedily and Hlow is a modulus bound.                        *)
(*                                                                    *)
(*  Pinf takes HZ and Hlow as arguments -- it is proof-relevant, since *)
(*  the limit is extracted from R_complete -- so the statement has to  *)
(*  bind them existentially.  That is bookkeeping, not a caveat: the   *)
(*  identity holds for the witnesses produced here.                    *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List.
Require Import ComplexField Cmodulus RiemannXiEntire CexpFull
        XiZeroEnum XiZeroModulus XiHcof XiHadamardProd XiHadamardLocal
        XiGreedyEnum XiSubQuadLog XiHlow.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Hlow for an enumeration, in the two shapes the chain uses.         *)
(* ----------------------------------------------------------------- *)

Corollary enum_Hlow : forall rho, ZeroEnum rho -> forall n, 1 <= Cmod (rho n).
Proof.
  intros rho He n.
  exact (xi_zero_mod_ge1 (rho n) (enum_term_is_zero rho He n)).
Qed.

Corollary enumG_Hlow : forall rho Gseq, ZeroEnumG rho Gseq ->
  forall n, 1 <= Cmod (rho n).
Proof.
  intros rho Gseq HG.
  exact (enum_Hlow rho (ZeroEnumG_ZeroEnum rho Gseq HG)).
Qed.

(* ----------------------------------------------------------------- *)
(*  The factorisation, unconditionally.                                *)
(* ----------------------------------------------------------------- *)

Theorem xi_hadamard_unconditional :
  exists (rho : nat -> C) (Gseq : nat -> C -> C) (HZ : ZeroEnumG rho Gseq)
         (Hl : forall n, 1 <= Cmod (rho n)) (A b : C),
    A <> C0 /\
    forall z, XiC z = Cmul (Cmul A (Cexpf (Cmul b z))) (Pinf rho Gseq HZ Hl z).
Proof.
  destruct xi_zero_enumG_exists as [rho [Gseq HZ]].
  exists rho, Gseq, HZ, (enumG_Hlow rho Gseq HZ).
  destruct (xi_hadamard_final rho Gseq HZ (enumG_Hlow rho Gseq HZ))
    as [A [b [HA Hid]]].
  exists A, b; split; [ exact HA | exact Hid ].
Qed.

Print Assumptions enum_Hlow.
Print Assumptions xi_hadamard_unconditional.

(* ================================================================= *)
(*  END XiHadamardUncond.v                                            *)
(* ================================================================= *)

(* ================================================================= *)
(*  XiLogDerivUncond.v  --  Xi'/Xi as a sum over the zeros, with NO   *)
(*                          hypotheses left.                          *)
(*                                                                    *)
(*    xi_logderiv_uncond :                                             *)
(*      exists rho Gseq HZ Hl,                                         *)
(*        forall n, XiC (rho n) = C0                                   *)
(*        /\ (forall z, XiC z = C0 -> exists n, z = rho n)             *)
(*        /\ forall z, (forall n, z <> rho n) ->                       *)
(*             exists dxi, is_Cderiv XiC z dxi                         *)
(*               /\ CUn_cv (Cpsum (lterm rho z)) (Xi'/Xi - Hg'/Hg)     *)
(*                                                                    *)
(*  XiLogDerivZeros.xi_logderiv_zeros is the analytic engine of the   *)
(*  explicit formula: it resolves the log-derivative of Xi into a     *)
(*  convergent sum of simple poles, one per zero, plus the cofactor   *)
(*  term.  It sat inside a section with exactly two hypotheses --     *)
(*                                                                    *)
(*     HZ   : ZeroEnumG rho Gseq                                       *)
(*     Hlow : forall n, 1 <= Cmod (rho n)                              *)
(*                                                                    *)
(*  -- and both are now theorems: XiGreedyEnum.xi_zero_enumG_exists   *)
(*  (the greedy construction, Gap A) and XiHadamardUncond.enumG_Hlow  *)
(*  (via XiHlow.xi_zero_mod_ge1).  So the resolution is unconditional.*)
(*                                                                    *)
(*  The enumeration is also carried through ONTO (XiEnumOnto), which  *)
(*  matters here: a sum over an enumeration that missed zeros would   *)
(*  still converge, and would still be called Xi'/Xi, while silently  *)
(*  resolving the wrong function.  Bundling onto-ness with the sum is *)
(*  what makes the statement mean what it looks like it means.        *)
(*                                                                    *)
(*  Hglob and Pinf are proof-relevant -- their limits come out of     *)
(*  R_complete -- so HZ and Hl are bound existentially, exactly as in *)
(*  XiHadamardUncond.xi_hadamard_unconditional.                       *)
(*                                                                    *)
(*  SCOPE.  This is the zero side only.  The explicit formula also    *)
(*  needs the prime side and a test-function transform, neither of    *)
(*  which exists in the repo.  Nothing here is a step toward RH; it   *)
(*  removes hypotheses from an identity that is true either way.      *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List.
Require Import ComplexField Cmodulus Holomorphic RiemannXiEntire
        CSeries CSpecDet CDerivGlobal
        XiZeroEnum XiHcof XiHadamardGlue XiGreedyEnum XiGseqSkolem
        XiLogDerivZeros XiHadamardUncond XiEnumOnto.
Open Scope R_scope.

Theorem xi_logderiv_uncond :
  exists (rho : nat -> C) (Gseq : nat -> C -> C) (HZ : ZeroEnumG rho Gseq)
         (Hl : forall n, 1 <= Cmod (rho n)),
    (* the enumeration really is the zero set, both ways *)
    (forall n, XiC (rho n) = C0)
    /\ (forall z, XiC z = C0 -> exists n, z = rho n)
    (* and off the zeros, Xi'/Xi resolves into one simple pole per zero *)
    /\ (forall z, (forall n, z <> rho n) ->
          exists dxi, is_Cderiv XiC z dxi
            /\ CUn_cv (Cpsum (lterm rho z))
                 (Cminus (Cmul dxi (Cinv (XiC z)))
                         (Cmul (Fderiv (Hglob rho Gseq HZ Hl)
                                  (Hg_ptc rho Gseq HZ Hl) z)
                               (Cinv (Hglob rho Gseq HZ Hl z))))).
Proof.
  (* name the witness: xi_zero_enumG_exists hides it behind an exists,
     but it IS grho, and onto-ness is a property of that construction *)
  destruct (ZeroEnum_to_ZeroEnumG grho xi_zero_enum) as [Gseq HZ].
  exists grho, Gseq, HZ, (enumG_Hlow grho Gseq HZ).
  split; [ exact grho_zero | ].
  split; [ exact grho_onto | ].
  exact (xi_logderiv_zeros grho Gseq HZ (enumG_Hlow grho Gseq HZ)).
Qed.

Print Assumptions xi_logderiv_uncond.

(* ================================================================= *)
(*  END XiLogDerivUncond.v                                            *)
(* ================================================================= *)

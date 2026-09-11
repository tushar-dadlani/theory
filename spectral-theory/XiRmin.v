(* ================================================================= *)
(*  XiRmin.v  --  the least modulus of a zero of xi, as a CONSTANT.    *)
(*                                                                    *)
(*    rmin : R                                                        *)
(*    rmin_pos : 0 < rmin                                             *)
(*    rmin_le  : forall z, XiC z = C0 -> rmin <= Cmod z               *)
(*                                                                    *)
(*  WHY A CONSTANT AND NOT A SECTION VARIABLE.  Relaxing the Hadamard  *)
(*  chain's                                                           *)
(*      Hypothesis Hlow : forall n, 1 <= Cmod (rho n)                 *)
(*  to an arbitrary r0 would mean adding r0 (and its positivity) as    *)
(*  section variables in twelve files, which changes the ARITY of      *)
(*  every generalised definition -- and not uniformly, since a         *)
(*  definition picks up only the section variables it actually uses.   *)
(*  About 190 call sites would each need to be checked by hand.        *)
(*                                                                    *)
(*  A closed constant avoids all of it.  XiZeroModulus.                *)
(*  xi_zero_modulus_lower gives, unconditionally, SOME positive lower  *)
(*  bound on zero moduli, but as a Prop-level existential it is not a  *)
(*  term.  The infimum of the zero moduli, however, is unique, and     *)
(*  Raxioms.completeness names unique reals without choosing --        *)
(*  the same move as CDescription.  So rmin is data, `Hlow` becomes    *)
(*      forall n, rmin <= Cmod (rho n)                                *)
(*  with rmin a closed term, and no argument list anywhere changes.    *)
(*                                                                    *)
(*  Defined as the supremum of the LOWER bounds, which for a set of    *)
(*  reals bounded below is itself a lower bound: if some zero had      *)
(*  modulus below it, that modulus would be an upper bound for the     *)
(*  lower bounds, contradicting leastness.                             *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List.
Require Import ComplexField Cmodulus RiemannXiEntire
        XiZeroModulus XiInfinitelyManyZeros.
Import ListNotations.
Open Scope R_scope.

(* the set of lower bounds for the moduli of zeros *)
Definition LowSet (x : R) : Prop :=
  0 <= x /\ forall z, XiC z = C0 -> x <= Cmod z.

Lemma LowSet_ne : exists x, LowSet x.
Proof.
  destruct xi_zero_modulus_lower as [r0 [Hr0 Hall]].
  exists r0. split; [ lra | exact Hall ].
Qed.

Lemma LowSet_bound : bound LowSet.
Proof.
  destruct (xi_zero_outside nil) as [z0 [Hz0 _]].
  exists (Cmod z0). intros x [_ Hx]. apply Hx. exact Hz0.
Qed.

Definition rmin : R := proj1_sig (completeness LowSet LowSet_bound LowSet_ne).

Lemma rmin_lub : is_lub LowSet rmin.
Proof.
  unfold rmin. exact (proj2_sig (completeness LowSet LowSet_bound LowSet_ne)).
Qed.

Theorem rmin_pos : 0 < rmin.
Proof.
  destruct xi_zero_modulus_lower as [r0 [Hr0 Hall]].
  destruct rmin_lub as [Hub _].
  assert (HE : LowSet r0) by (split; [ lra | exact Hall ]).
  pose proof (Hub r0 HE). lra.
Qed.

Theorem rmin_le : forall z, XiC z = C0 -> rmin <= Cmod z.
Proof.
  intros z Hz. destruct rmin_lub as [_ Hleast].
  apply Hleast. intros x [_ Hx]. apply Hx. exact Hz.
Qed.

Print Assumptions rmin_pos.
Print Assumptions rmin_le.

(* the form the chain wants: every term of an enumeration clears rmin *)
Corollary rmin_le_enum : forall (rho : nat -> C),
  (forall n, XiC (rho n) = C0) -> forall n, rmin <= Cmod (rho n).
Proof. intros rho Hz n. apply rmin_le. apply Hz. Qed.

Print Assumptions rmin_le_enum.

(* ================================================================= *)
(*  END XiRmin.v                                                      *)
(* ================================================================= *)

(* ================================================================= *)
(*  XiEnumOnto.v  --  the greedy enumeration is ONTO the zero set.    *)
(*                                                                    *)
(*    grho_onto : forall z, XiC z = C0 -> exists n, z = grho n        *)
(*                                                                    *)
(*  WeilPositivityReduction.v isolates three assumptions, and calls   *)
(*  this one the HADAMARD keystone, missing in the repo, needing      *)
(*  Jensen/zero-count.  That is STALE.  XiGreedyEnum.cond_iv is       *)
(*  already surjectivity WITH MULTIPLICITY --                          *)
(*                                                                    *)
(*    forall R, 0 < R -> exists N, forall z, Cmod z < R ->            *)
(*      XiC z = C0 -> count_occ Ceq_dec (takeN grho N) z = Mult z     *)
(*                                                                    *)
(*  -- so a zero is not merely listed, it is listed exactly as often  *)
(*  as its order of vanishing.  All that is missing is the step from  *)
(*  occurs-Mult-z-times to occurs, which is Mult z >= 1, i.e.         *)
(*  XiMultiplicity.Mult_pos_iff.                                      *)
(*                                                                    *)
(*  Instantiating at R := Cmod z + 1 rather than at some fixed radius *)
(*  is what makes this unconditional: every zero is inside SOME disk, *)
(*  and cond_iv is uniform in the radius.                             *)
(*                                                                    *)
(*  With rho_zero (= cond_i) this leaves WeilPositivityReduction      *)
(*  resting only on Wform and its two explicit-formula properties.    *)
(*                                                                    *)
(*  HONESTY.  Those two remaining hypotheses say RH -> W >= 0 and     *)
(*  ~RH -> ~(W >= 0); together they ARE the conclusion.  So           *)
(*  RH_iff_WeilPositive is a routing theorem, and this file makes its *)
(*  assumption set minimal and honest -- it does not make it          *)
(*  substantive.  The content is a concrete Wform, which needs the    *)
(*  explicit formula and is not attempted anywhere yet.               *)
(* ================================================================= *)

From Stdlib Require Import Reals Lra Lia List.
Require Import ComplexField Cmodulus RiemannXiEntire CRemovableExt
        XiZeroEnum XiMultiplicity XiGreedyEnum WeilPositivityReduction
        CoherenceSingularity BerryKeatingDilation NineZeros.
Import ListNotations.
Open Scope R_scope.

(* ----------------------------------------------------------------- *)
(*  Part A -- onto.                                                    *)
(* ----------------------------------------------------------------- *)

Theorem grho_onto : forall z, XiC z = C0 -> exists n, z = grho n.
Proof.
  intros z Hz.
  (* every zero sits strictly inside SOME disk; cond_iv is uniform in R *)
  assert (HR : 0 < Cmod z + 1) by (pose proof (Cmod_nonneg z); lra).
  destruct (cond_iv (Cmod z + 1) HR) as [N HN].
  specialize (HN z ltac:(lra) Hz).
  (* a zero is listed Mult z times, and Mult z >= 1 *)
  assert (Hm : (1 <= Mult z)%nat) by (apply Mult_pos_iff; exact Hz).
  assert (Hin : In z (takeN grho N)).
  { apply (count_occ_In CRemovableExt.Ceq_dec); lia. }
  rewrite takeN_L in Hin.
  destruct (L_in_index N z Hin) as [k [_ Hk]].
  exists k; exact Hk.
Qed.

(* the companion hypothesis is already a lemma *)
Corollary grho_zero : forall n, XiC (grho n) = C0.
Proof. exact cond_i. Qed.

(* ----------------------------------------------------------------- *)
(*  Part B -- Weil's criterion, with the enumeration discharged.       *)
(* ----------------------------------------------------------------- *)

Theorem RH_iff_WeilPositive_enum :
  forall (Wform : (nat -> R) -> R),
  ((forall n, Re (grho n) = / 2) -> forall f, 0 <= Wform f) ->
  ((exists n, Re (grho n) <> / 2) -> exists f, Wform f < 0) ->
  ((forall z, XiC z = C0 -> Re z = / 2) <-> (forall f, 0 <= Wform f)).
Proof.
  intros Wform Hsos Hneg.
  exact (RH_iff_WeilPositive grho grho_zero grho_onto Wform Hsos Hneg).
Qed.

(* and the bridge to the proven one-sided reduction, likewise *)
Theorem WeilPositive_iff_no_left_enum :
  forall (Wform : (nat -> R) -> R),
  ((forall n, Re (grho n) = / 2) -> forall f, 0 <= Wform f) ->
  ((exists n, Re (grho n) <> / 2) -> exists f, Wform f < 0) ->
  ((forall f, 0 <= Wform f) <-> (forall z, XiC z = C0 -> / 2 <= Re z)).
Proof.
  intros Wform Hsos Hneg.
  exact (weil_positive_iff_no_left grho grho_zero grho_onto Wform Hsos Hneg).
Qed.

(* ----------------------------------------------------------------- *)
(*  Part C -- non-vacuity.                                             *)
(*                                                                    *)
(*  grho_onto would be worthless if the zero set were empty, so pin    *)
(*  it against a CERTIFIED zero: NineZeros puts one strictly between   *)
(*  heights 10 and 16, and grho_onto must therefore list it.           *)
(* ----------------------------------------------------------------- *)

Example grho_lists_a_certified_zero :
  exists (t : R) (n : nat), 10 < t < 16 /\ crit t = grho n.
Proof.
  destruct ninth_zero_in_10_16 as [t [Ht Hs]].
  destruct (grho_onto (crit t) (proj1 (spec_Bxi_zero t) Hs)) as [n Hn].
  exists t, n; split; [ exact Ht | exact Hn ].
Qed.

Print Assumptions grho_onto.
Print Assumptions RH_iff_WeilPositive_enum.
Print Assumptions grho_lists_a_certified_zero.

(* ================================================================= *)
(*  END XiEnumOnto.v                                                  *)
(* ================================================================= *)

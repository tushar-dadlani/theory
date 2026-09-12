(* ================================================================= *)
(*  CArgPathInt.v  --  the log-derivative integral, UNCONDITIONALLY   *)
(*                     a log-modulus change plus a phase change.      *)
(*                                                                    *)
(*  CPolarPath.pathint_logderiv_phase already said                     *)
(*                                                                    *)
(*      int_gam Fd/F  =  (Lg b - Lg a) + i (ph b - ph a)               *)
(*                                                                    *)
(*  but it took the polar pair (Lg, ph) as a HYPOTHESIS -- it said     *)
(*  "if a continuous argument exists, the integral is its increment",  *)
(*  with no argument in hand.  CArgPath now builds that pair.  This    *)
(*  file plugs one into the other, so the statement becomes            *)
(*                                                                    *)
(*      Re (int_gam Fd/F)  =  ln |F(gam b)| - ln |F(gam a)|            *)
(*      Im (int_gam Fd/F)  =  phfun b - argseed (F (gam a))            *)
(*                                                                    *)
(*  with NOTHING assumed about a logarithm: phfun is defined, and the  *)
(*  only arbitrary choice in sight is argseed's branch at the single   *)
(*  point gam a.                                                       *)
(*                                                                    *)
(*  The real part is the payoff that costs nothing: it is proved, not  *)
(*  assumed, which is why the log-moduli telescoping round a closed    *)
(*  loop becomes a consequence -- gam b = gam a forces Re = 0, and     *)
(*  the whole integral is i times a real turning.                      *)
(*                                                                    *)
(*  Hypotheses are exactly CArgPath's, plus the Ccont that pathint     *)
(*  itself demands.                                                    *)
(* ================================================================= *)

From Stdlib Require Import Reals Ranalysis Lra Lia.
Require Import ComplexField Cmodulus Holomorphic CIntegral2 CSegInt
        CPathIntegral CPathFTC CArgSeed CPathLift CArgPath CPolarPath.
Open Scope R_scope.

(* |c| = e whenever (Re c, Im c) = e (cos t, sin t) and e > 0 -- the
   modulus half of the polar form, which path_arg does not state *)
Lemma Cmod_of_polar : forall (c : C) (e t : R),
  0 < e -> Re c = e * cos t -> Im c = e * sin t -> Cmod c = e.
Proof.
  intros c e t He HR HI; unfold Cmod, Cnorm2; rewrite HR, HI.
  replace (e * cos t * (e * cos t) + e * sin t * (e * sin t)) with (e * e)
    by (pose proof (sin2_cos2 t); unfold Rsqr in *; nra).
  rewrite sqrt_square by lra; reflexivity.
Qed.

Section ArgPathInt.

Variables (F Fd : C -> C) (gam gam' : R -> C) (a b : R).

Hypothesis Hab : a <= b.
Hypothesis HgR : forall u, a <= u <= b ->
  derivable_pt_lim (fun s => Re (gam s)) u (Re (gam' u)).
Hypothesis HgI : forall u, a <= u <= b ->
  derivable_pt_lim (fun s => Im (gam s)) u (Im (gam' u)).
Hypothesis HF  : forall u, a <= u <= b -> is_Cderiv F (gam u) (Fd (gam u)).
Hypothesis Hne : forall u, a <= u <= b -> F (gam u) <> C0.
Hypothesis Hq1 : forall u, a <= u <= b -> continuity_pt (q1 F Fd gam gam') u.
Hypothesis Hq2 : forall u, a <= u <= b -> continuity_pt (q2 F Fd gam gam') u.

Let Lg := Lgfun F Fd gam gam' a b Hab Hq1.
Let ph := phfun F Fd gam gam' a b Hab Hq2.

(* CPolarPath's integrand hypothesis, which for this pair is definitional:
   q1 and q2 ARE the components of the integrand *)
Lemma Hintq : forall u, a <= u <= b ->
  Cmul (Cmul (Fd (gam u)) (Cinv (F (gam u)))) (gam' u)
  = mkC (q1 F Fd gam gam' u) (q2 F Fd gam gam' u).
Proof.
  intros u _; unfold q1, q2, Qlog; apply Ceq; cbn [Re Im]; reflexivity.
Qed.

Theorem path_logderiv_int : forall
  (Hf : Ccont (fun u => Cmul (Cmul (Fd (gam u)) (Cinv (F (gam u)))) (gam' u))),
  pathint gam gam' (fun z => Cmul (Fd z) (Cinv (F z))) Hf a b
  = mkC (Lg b - Lg a) (ph b - ph a).
Proof.
  exact (pathint_phase_loc F Fd gam gam' Lg ph
           (q1 F Fd gam gam') (q2 F Fd gam gam') a b Hab
           (HLd F Fd gam gam' a b Hab Hq1)
           (Hpd F Fd gam gam' a b Hab Hq2) Hintq).
Qed.

(* ---- the two components, in terms the caller already understands ---- *)

Lemma Cmod_along : forall u, a <= u <= b -> Cmod (F (gam u)) = exp (Lg u).
Proof.
  intros u Hu.
  destruct (path_arg F Fd gam gam' a b Hab HgR HgI HF Hne Hq1 Hq2 u Hu)
    as [HR HI].
  exact (Cmod_of_polar _ _ (ph u) (exp_pos (Lg u)) HR HI).
Qed.

Theorem path_logderiv_mod : forall
  (Hf : Ccont (fun u => Cmul (Cmul (Fd (gam u)) (Cinv (F (gam u)))) (gam' u))),
  Re (pathint gam gam' (fun z => Cmul (Fd z) (Cinv (F z))) Hf a b)
  = ln (Cmod (F (gam b))) - ln (Cmod (F (gam a))).
Proof.
  intro Hf; rewrite (path_logderiv_int Hf); cbn [Re].
  rewrite (Cmod_along b (conj Hab (Rle_refl b))),
          (Cmod_along a (conj (Rle_refl a) Hab)), !ln_exp; reflexivity.
Qed.

Theorem path_logderiv_phase : forall
  (Hf : Ccont (fun u => Cmul (Cmul (Fd (gam u)) (Cinv (F (gam u)))) (gam' u))),
  Im (pathint gam gam' (fun z => Cmul (Fd z) (Cinv (F z))) Hf a b)
  = ph b - argseed (F (gam a)).
Proof.
  intro Hf; rewrite (path_logderiv_int Hf); cbn [Im]; unfold ph.
  rewrite (phfun_a F Fd gam gam' a b Hab Hq2); reflexivity.
Qed.

(* ---- a closed path: the modulus part cancels, PROVED ---- *)

Theorem path_logderiv_closed : forall
  (Hf : Ccont (fun u => Cmul (Cmul (Fd (gam u)) (Cinv (F (gam u)))) (gam' u))),
  gam b = gam a ->
  pathint gam gam' (fun z => Cmul (Fd z) (Cinv (F z))) Hf a b
  = mkC 0 (ph b - argseed (F (gam a))).
Proof.
  intros Hf Hcl; apply Ceq; cbn [Re Im].
  - rewrite (path_logderiv_mod Hf), Hcl; cbn [Re]; ring.
  - rewrite (path_logderiv_phase Hf); reflexivity.
Qed.

End ArgPathInt.

Print Assumptions path_logderiv_int.
Print Assumptions path_logderiv_mod.
Print Assumptions path_logderiv_phase.
Print Assumptions path_logderiv_closed.

(* ================================================================= *)
(*  END CArgPathInt.v -- int Fd/F over a closed path is i times a      *)
(*  real turning, with the turning function constructed.               *)
(* ================================================================= *)

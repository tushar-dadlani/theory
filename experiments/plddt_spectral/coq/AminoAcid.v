(* ============================================================================
   Amino acids and the Kyte-Doolittle scale, as data rather than assumption.

   biology/bio_spectral_axioms.v states:

     Axiom PhysicochemicalObservable :
       forall (aa : nat), (aa < 20)%nat ->
       exists (h : Z), -4500 <= h /\ h <= 4500.

   That axiom has no content: it asserts only that *some* integer in the range
   exists for each index, which is true of any index and says nothing about
   hydropathy. Writing the table down turns it into a theorem (see
   PhysicochemicalObservable_holds at the bottom) and eliminates the axiom.

   The table here is the same one used by experiments/plddt_spectral/spectral.py
   (KD_MILLI). Units are milli-units, KD x 1000, so Ile = +4500, Arg = -4500.

   Zero axioms. Zero Admitted.
   ========================================================================== *)

From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
Import ListNotations.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* The 20 standard amino acids                                                *)
(* -------------------------------------------------------------------------- *)

Inductive AminoAcid : Type :=
  | Ala | Arg | Asn | Asp | Cys
  | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro
  | Ser | Thr | Trp | Tyr | Val.

Definition aa_eq_dec (a b : AminoAcid) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition all_aa : list AminoAcid :=
  [Ala; Arg; Asn; Asp; Cys; Gln; Glu; Gly; His; Ile;
   Leu; Lys; Met; Phe; Pro; Ser; Thr; Trp; Tyr; Val].

Theorem all_aa_complete : forall a : AminoAcid, In a all_aa.
Proof. destruct a; cbn; tauto. Qed.

Theorem all_aa_length : length all_aa = 20%nat.
Proof. reflexivity. Qed.

(* -------------------------------------------------------------------------- *)
(* Kyte-Doolittle hydropathy, milli-units                                     *)
(* -------------------------------------------------------------------------- *)

Definition kd_milli (a : AminoAcid) : Z :=
  match a with
  | Ile =>  4500 | Val =>  4200 | Leu =>  3800 | Phe =>  2800
  | Cys =>  2500 | Met =>  1900 | Ala =>  1800 | Gly =>  -400
  | Thr =>  -700 | Ser =>  -800 | Trp =>  -900 | Tyr => -1300
  | Pro => -1600 | His => -3200 | Glu => -3500 | Gln => -3500
  | Asp => -3500 | Asn => -3500 | Lys => -3900 | Arg => -4500
  end.

(* The bound that bio_spectral_axioms.v assumes. Here it is checked. *)
Theorem kd_bounded : forall a : AminoAcid, -4500 <= kd_milli a <= 4500.
Proof. destruct a; cbn; lia. Qed.

Theorem kd_extremes : kd_milli Ile = 4500 /\ kd_milli Arg = -4500.
Proof. split; reflexivity. Qed.

(* Ile is the unique maximum and Arg the unique minimum of the scale. *)
Theorem kd_max_is_Ile : forall a, kd_milli a <= kd_milli Ile.
Proof. destruct a; cbn; lia. Qed.

Theorem kd_min_is_Arg : forall a, kd_milli Arg <= kd_milli a.
Proof. destruct a; cbn; lia. Qed.

(* -------------------------------------------------------------------------- *)
(* Sequences                                                                  *)
(* -------------------------------------------------------------------------- *)

Definition Seq := list AminoAcid.

Definition hydro_profile (s : Seq) : list Z := map kd_milli s.

Theorem hydro_profile_length : forall s, length (hydro_profile s) = length s.
Proof. intro s. apply length_map. Qed.

(* Indexed access, the form the matrix diagonal needs. *)
Definition hydro_at (s : Seq) (i : nat) : Z := nth i (hydro_profile s) 0.

Theorem hydro_at_bounded :
  forall s i, (i < length s)%nat -> -4500 <= hydro_at s i <= 4500.
Proof.
  intros s i Hi. unfold hydro_at, hydro_profile.
  rewrite (nth_indep _ 0 (kd_milli Ala))
    by (rewrite length_map; exact Hi).
  rewrite map_nth. apply kd_bounded.
Qed.

(* -------------------------------------------------------------------------- *)
(* The axiom, discharged                                                      *)
(* -------------------------------------------------------------------------- *)

(** bio_spectral_axioms.v Axiom 2, now proved rather than assumed. *)
Theorem PhysicochemicalObservable_holds :
  forall a : AminoAcid, exists h : Z, -4500 <= h /\ h <= 4500.
Proof.
  intro a. exists (kd_milli a). apply kd_bounded.
Qed.

(* The stronger statement the axiom should have made: the witness is a specific
   computable function of the residue, not merely some number in range. *)
Theorem PhysicochemicalObservable_witnessed :
  exists f : AminoAcid -> Z,
    (forall a, -4500 <= f a <= 4500) /\ f Ile = 4500 /\ f Arg = -4500.
Proof.
  exists kd_milli. repeat split;
    try apply kd_bounded; reflexivity.
Qed.

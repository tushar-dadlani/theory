(* ============================================================================
   Assumption audit.

   GROUP 1 (AminoAcid, Spectral) must each print

     Closed under the global context

   GROUP 2 (Gershgorin) is over R and therefore inherits Stdlib's axiomatisation
   of the reals. Each must print EXACTLY these two and nothing else:

     ClassicalDedekindReals.sig_forall_dec
     FunctionalExtensionality.functional_extensionality_dep

   Anything else in either group means an axiom or an admitted proof has crept
   in. `make audit` checks this mechanically.

   Run: coqc -Q . ProteinSpectral Audit.v
   ========================================================================== *)

From ProteinSpectral Require Import AminoAcid Spectral Gershgorin.

(* ==== GROUP 1: expect "Closed under the global context" ==================== *)

(* AminoAcid — the eliminated axiom *)
Print Assumptions kd_bounded.
Print Assumptions PhysicochemicalObservable_holds.
Print Assumptions PhysicochemicalObservable_witnessed.
Print Assumptions hydro_at_bounded.

(* Spectral — the model and its two structural defects *)
Print Assumptions Spec_length.
Print Assumptions tridiag_radius_interior.
Print Assumptions tridiag_stability_interior.
Print Assumptions rank_invariance.
Print Assumptions rank_invariance_strict.
Print Assumptions tridiag_is_hydropathy_threshold.
Print Assumptions threshold_shift_is_bounded.
Print Assumptions stability_antitone_in_coupling.
Print Assumptions more_contacts_lowers_stability.
Print Assumptions PredictsOrder_is_not_vacuous.

(* ==== GROUP 2: expect exactly the two Stdlib real-number axioms =========== *)

Print Assumptions gershgorin.
Print Assumptions outside_all_discs_not_eigenvalue.
Print Assumptions all_stable_implies_positive_spectrum.

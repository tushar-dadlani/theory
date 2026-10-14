(* ============================================================================
   Assumption audit. Every line must print

     Closed under the global context

   Anything else means an axiom or admitted proof has entered the development.
   `make audit` checks this mechanically and fails the build if it changes.
   ========================================================================== *)

From Cascade Require Import Tower Cascade Observable.

(* --- Tower: the lattice and confinement --------------------------------- *)
Print Assumptions vmeet_glb.
Print Assumptions vjoin_lub.
Print Assumptions vmeet_vjoin_vadd.
Print Assumptions support_confinement.
Print Assumptions orphan_blocks_reach.
Print Assumptions reach_complete.
Print Assumptions reach_iff.

(* --- Cascade: the theory's central claim -------------------------------- *)
Print Assumptions coherent_descends.
Print Assumptions cascade_upward.
Print Assumptions cascade_root.
Print Assumptions broken_iff_orphan.
Print Assumptions cascade_computable.
Print Assumptions orphan_confines.

(* --- Observable: what a normalised assay can see ------------------------- *)
Print Assumptions scale_invisible.
Print Assumptions P2_not_observable.
Print Assumptions depletion_not_obs_invariant.
Print Assumptions absence_observable.
Print Assumptions support_is_observable.
Print Assumptions order_observable.
Print Assumptions confinement_observable.
Print Assumptions broken_generator_absent_observably.

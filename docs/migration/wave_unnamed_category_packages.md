# Unnamed-results wave: `category-topos/` and `packages/`

Phase 2 of the Coq migration (every Coq Theorem/Lemma/Corollary/Proposition/Fact/Remark not
named by a Lean `ORACLE:` line gets a checked or recorded outcome). This write-up covers
`category-topos/` (359 results) and `packages/` (163 results). Material for one summary
section of `lean/LEDGER.md`.

* Modules: `lean/TDLean/Category/CoqCover{1-4,20-26}.lean`,
  `lean/TDLean/Packages/CoqCover{1-4}.lean` (namespaces `TDLean.<Area>.CoqCover<N>`).
* Guards: `lean/TDLean/Audit/CategoryCover{1-4,20-26}.lean`,
  `lean/TDLean/Audit/PackagesCover{1-4}.lean`; modules and guards registered in
  `lean/TDLean.lean`. Every new theorem has a `#print axioms` guard; tier L1 (`propext`,
  `Classical.choice`, `Quot.sound` or fewer; many are choice-free). No `sorry`, `axiom`,
  `opaque`, `unsafe` or `native_decide`.
* Records: `docs/migration/dispositions/{category-topos,packages}.tsv`, one row per result.
  Every (file, line, name) row of the unnamed list appears exactly once (checked at merge;
  no mismatches; `packages/` has two `addr_injective` rows, lines 56 and 76).
* Build: one `lake build` of all 15 guard modules, success; a joint import of all guards plus
  `TDLean.Audit.CategoryWave1` and `TDLean.Audit.PackagesWave1` has no name clashes.

## Verdict counts

| directory | COVERED | TABLE | PORTED | FALSE | DUPLICATE | NOT-PORTED | total |
|---|---|---|---|---|---|---|---|
| category-topos | 39 | 104 | 174 | 3 | 1 | 38 | 359 |
| packages/DIM | 0 | 0 | 74 | 2 | 2 | 23 | 101 |
| packages/GHS | 12 | 17 | 10 | 1 | 0 | 4 | 44 |
| packages/Stratum | 8 | 0 | 8 | 0 | 0 | 2 | 18 |
| packages (total) | 20 | 17 | 92 | 3 | 2 | 29 | 163 |
| **total** | 59 | 121 | 266 | 6 | 3 | 67 | 522 |

## Findings: `category-topos/` (SelfReferentialTopos, ToposProver, triadic_predicate_algebra, Limit, Limit2)

* `Limit2.v`: the two towers meet at three points, {(0, point), (1, T_C), (2, S¹)}, not two
  (`CoqCover4.L2.touch_points`, `limit2_facts`).
* `SelfReferentialTopos.v`: the operation named `heyting` is not a Heyting algebra
  (`heyting TV_not TV_not = TV_top`; it is no lattice operation for any lattice,
  `CoqCover1.heyting_not_lattice_op`). It is `tri` transported along a bijection
  (`CoqCover1.heyting_eq_tri`), and `tri`/`heyting` is ≅ ({1, −1, 0}, ×).
* FALSE: `SELF_REFERENTIAL_TOPOS_ALGEBRA` (Admitted; conjunct `map_is_endo` fails at `Map`,
  `CoqCover1.SELF_REFERENTIAL_TOPOS_ALGEBRA_false`); `meet_join_absorption`
  (`triadic_predicate_algebra.v`, Admitted; fails at (I, N),
  `CoqCover3.meet_join_absorption_false`).
* `ToposProver.v`: `goldbach_chi_consistent` and `rh_topos_proved` conclude their own hypothesis
  (uninterpreted section variables; nothing about Goldbach or RH; NOT-PORTED as vacuous).
  `pneqnp_topos` says only that predicates differing at a point are unequal
  (`CoqCover2.preds_ne_of_witness`; nothing about P vs NP); `hardness_is_classifier_gap`
  duplicates it. The "pullback" is the identity.
* `Limit.v`: results resting on the `G_const` axioms (`G_in_01`, `G_is_limit`, `G_not_formal`,
  `G_unreachable`) are NOT-PORTED; that axiom set is inconsistent
  (`Category.FormalTower.limit_axioms_inconsistent`).

## Findings: `category-topos/` (FormalCategory, SOL, ComputationCategory, NIF, Cylindric, ...)

* FALSE: `FORMAL_CATEGORY_IS_FORMAL_SYSTEM`: its 8th conjunct fails (GodelianOne;
  `CoqCover20.formal_category_false`).
* `coq_is_incomplete` is true, but trivially (domain = kernel = everything;
  `CoqCover20.coq_is_incomplete_holds`).
* Every formal system there halts at depth 1, so four meta lemmas hold without their
  hypotheses (`CoqCover20.meta_facts`).
* `SOL.v`: the Admitted `sol_check_total` is proved and the `Axiom kernel_monotone` is
  provable (`CoqCover21.sol_facts`).
* `pullback_nat_iso` (Admitted) is true but vacuous: `NatTransform` is inhabited by constants
  (`CoqCover23.natTransform_inhabited`).
* `NIF_UniversalFunctor.v`: the table is ≅ ({0, −1, 1}, ·) (`CoqCover26.toInt_mul`) and
  commutative (`CoqCover26.fieldOp_comm`), despite the lemma name `table_not_commutative`
  (its statement is true; the name overclaims).
* The cylindric-algebra laws (`CylindricAlgebra.v`, 23 results) are ported.

## Findings: `packages/` (GHS, DIM, Stratum)

* FALSE: `no_off_axis_zeros` (`GHS/RiemannHypothesis.v`, Aborted in Rocq): N_in, N_out and Map
  are all "zeros" (`CoqCover1.no_off_axis_zeros_false`).
* FALSE: `snark_hides_signers` and `snark_stronger_anonymity` (`DIM/dim_snark_threshold.v`)
  restate the inconsistent `Axiom snark_signer_anonymity`, which fails at policy (0, [])
  (`CoqCover2.snark_hides_signers_false`).
* A model `sigModel` (`CoqCover2`) satisfies all four crypto axioms, which shows eight
  Admitted binding/signature lemmas are UNDERIVABLE from them (recorded NOT-PORTED;
  `CoqCover2.sig_lemmas_underivable`, `CoqCover3.cas_sig_underivable`,
  `Packages.DIM.binding_not_derivable`).
* `float32_eq_float64` (`CoqCover3`): the bridge axiom forces Float32 = Float64.
* CPU determinism and single-GPU determinism are the same definition (`CoqCover3.CpuDet`,
  `SingleGpuDet`).
* `Stratum`: `lift_is_unique_bridge` is just the typing rule TyLift; the real unique-bridge
  result is the inversion lemma `CoqCover4.lift_inversion`.
* Ported: quorum overlap (`CoqCover2.quorum_threshold_bound`,
  `qc_conflict_implies_equivocation`), receipt chains, ATTEST validity, replay determinism
  (`training_chain_replay`, `arith_chain_replay`, `prob_chain_matches_replay`).

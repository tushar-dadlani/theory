# Unnamed-results wave: `geometry-metric/`, `complexity-sat/`, `millennium-problems/`

Phase 2 of the Coq migration (brief: every Coq Theorem/Lemma/Corollary/Proposition/Fact/Remark
not named by a Lean `ORACLE:` line gets a checked or recorded outcome). This write-up covers
three directories, 679 results (tag `agGM`). Material for one summary section of
`lean/LEDGER.md`.

* Modules: `lean/TDLean/Millennium/CoqCover{1-3}.lean`, `lean/TDLean/Complexity/CoqCover{1-4}.lean`,
  `lean/TDLean/Geometry/CoqCover{1-11}.lean` (namespaces `TDLean.<Area>.CoqCover<N>`).
* Guards: `lean/TDLean/Audit/{MillenniumCover1-3,ComplexityCover1-4,GeometryCover1-11}.lean`,
  292 `#print axioms` guards (Millennium 32, Complexity 57, Geometry 203). All are at tier L1
  (`propext`, `Classical.choice`, `Quot.sound` or fewer); 91 guards are axiom-free. This
  matches the existing area guards (`Audit/GeometryWave1`, `ComplexityWave1`,
  `MillenniumWave11` also use L1). No `sorry`, `axiom`, `opaque`, `unsafe` or `native_decide`.
  All 34 modules (17 cover modules + 17 guard modules) are registered in `lean/TDLean.lean`.
* Records: `docs/migration/dispositions/{millennium-problems,complexity-sat,geometry-metric}.tsv`,
  one row per result (`file, line, coq_name, VERDICT, lean_decl_or_reason`). Each
  (file, line, name) row of the unnamed list appears exactly once (checked at merge time;
  no missing, extra or duplicated rows).
* Checks: one `lake build` of the 17 guard modules (succeeded); a joint-import check of
  all 34 modules together with `TDLean.Audit.{GeometryWave1,ComplexityWave1,MillenniumWave11}`
  (`lake env lean` on a scratch file): no name clashes.

## Verdict counts

| directory | files | COVERED | TABLE | PORTED | FALSE | DUPLICATE | NOT-PORTED | total |
|---|---|---|---|---|---|---|---|---|
| millennium-problems | 18 | 4 | 51 | 100 | 1 | 0 | 23 | 179 |
| complexity-sat | 14 | 19 | 41 | 119 | 3 | 0 | 2 | 184 |
| geometry-metric | 24 | 9 | 117 | 171 | 4 | 0 | 15 | 316 |
| **total** | 56 | 32 | 209 | 390 | 8 | 0 | 40 | 679 |

PORTED here mostly means "ported verbatim, true, but the content is definitional": the
headline results of these directories carry names of famous problems, but none of them
proves anything about those problems. Every row's reason column says what the statement
actually is. Coq `Parameter`s become arguments and Coq `Axiom`s become hypotheses
throughout.

## millennium-problems (179 results)

* **FALSE:** `NavierStokes.v : NS_no_blowup_from_sobolev` (Admitted in Rocq) is false:
  its hypotheses never mention `NSTrajectory`, so the constant trajectory `1` is a
  countermodel (`Millennium.CoqCover2.NS_no_blowup_from_sobolev_false`).
* `Riemann.v : RH_in_framework` and `YangMills_MassGap` only restate the file's axioms
  (`RH_from_kappa`, `YangMills_quantum_bridge`) about uninterpreted Parameters. NOT-PORTED, and
  their independence from the rest of the interface is proved
  (`CoqCover2.rh_in_framework_independent`, `CoqCover2.ym_massgap_independent`).
* `RiemannHypothesisSpectral.v`: the spectral "RH" (`RH_from_spectral_convergence`,
  `spectral_master_theorem`) is ported with its circular axiom `spectral_flow_converges` as a
  hypothesis. That axiom restates the conclusion, and the "RH" is about the zeros in [0,1] of
  an arbitrary real function (`CoqCover2.spectralRH_facts`, `spectralRH_independent`).
* The "BSD" results in `BirchSD.v` are `A ↔ A` (`L_nonvanishing := rank_zero`,
  `L_vanishes := rank_positive`). `HodgeConjecture.v : HODGE_CONJECTURE` and
  `Poincare.v : POINCARE_CONJECTURE` are definitional (the definition of the tower-limit domain
  read both ways; kernel ⊆ domain). `EulerZeta.v : RIEMANN_HYPOTHESIS_EULER` contains no ζ:
  it is an empty kernel plus `s = 1 - s → s = 1/2` over ℚ (`CoqCover1.*_facts`).
* `SevenMillennium.v` and `OctonionMillennium.v` are lookup tables (TABLE:
  `CoqCover3.seven_table`, `CoqCover3.octonion_table`). The "octonion" table
  (`OctonionTable.octMulRocq`) is not the octonion product.
* `ObstructionAudit.v`: the P≠NP chain (`pvsnp_full_chain`, `pvsnp_axiom_chain`,
  `pvsnp_uniquely_infinite`) rests on `CrossVerify.v : Axiom P_ne_NP : Prop`, an asserted,
  uninterpreted Prop. `pvsnp_full_chain` is modus ponens for an arbitrary Prop.
* NOT-PORTED (23): `6 = 6` and `0 = 0` on defined constants, `True` placeholders
  (`zeta_analytic`), restated axioms about uninterpreted Parameters, and results in
  `PoincareGodel`, whose axiom set is already refuted in Lean
  (`TDLean.Millennium.PoincareGodel.perelman_and_unprovability_inconsistent`).

## complexity-sat (184 results)

No result in this directory is about P vs NP:

* `PvsNP_BothAxes.v`: the "P≠NP" results (`classical_PvsNP_is_45deg`,
  `gaussian_hardness_implies_P_neq_NP`) are `False = False`, because `P_eq_NP Axis45` is
  defined as `False`. The "P=NP" results are `n = n`, because both cost functions are the
  identity (`CoqCover3.bothAxes_all`).
* `PaperProof_PNP.v : P_equals_NP_paper_proof` is `n = n` (`CoqCover3.paperProof_all`).
* `PNPBoundary.v`: the file's own `P_equals_NP` is provable (`CoqCover3.pnpBoundary_all`).
* `TriadicComplexity.v : gaussian_factoring_is_constant` ("factoring is O(1)") holds by
  definition (`factor_cost := fun _ => 1`).
* **FALSE (3), `ThreeSAT_InverseConstruction.v`:** `construct_satisfies_clause`,
  `kernel_in_domain` and the master theorem `PvsNP_3SAT_construct_closed` are refuted with
  `inst6` (`x₀ ∧ ¬x₀`, which is conflict-free, in range and unsatisfiable):
  `Complexity.CoqCover1.{construct_satisfies_clause,kernel_in_domain,PvsNP_3SAT_construct_closed}_false`.
  The true version is `ThreeSAT.construct_pure`.
* `PvsNP_Sieve.v`: the Merkle-DAG "soundness" results (`merkle_dag_sat_soundness`,
  `full_merkle_dag_proof`, …) are all `rfl`. `apply_iso_to_morph` ignores the iso, and the SAT
  hypotheses are unused (`CoqCover2.sieve_dag_facts`).
* NOT-PORTED (2): `sat_kernel_absorbed` (its `FormalSystem` has the false
  `kernel_in_domain` as a field, so it cannot be built) and `compose_id_right` (about the
  axiom `compose_morph`, already refuted: `Complexity.ThreeSAT.compose_morph_inconsistent`).

## geometry-metric (316 results)

* **FALSE (4):**
  * `triadic_geometry.v : all_axioms` contains the false A1 (`op Inverse Inverse = Identity`):
    `Geometry.CoqCover8.all_axioms_false`. The true version is
    `Geometry.SymbolTables.A1_self_identity_iff`.
  * `metricpole.v : tensor_determines_attractor`, `complete_sphere_structure` and
    `MetricPoleAttractorTheorem` (all Admitted in Rocq) are false: `tensor_step I = N`, not `I`
    (`CoqCover8.*_false`). The true table is `CoqCover8.tensor_step_true`.
* `triadic_euclidean_geometry.v : tdist_sym` (Admitted in Rocq) is independent of the file's
  six axioms. The countermodel is ℤ with `Ropp := 0` (`CoqCover4.tdist_sym_independent`).
  It holds for every commutative ring (`CoqCover4.tdist_sym`).
* `SDF.v : different_content_different_hash` (Admitted in Rocq) is independent as stated,
  because the children may differ (`CoqCover1.different_content_different_hash_independent`).
  It is ported with the missing hypothesis. The file's injectivity axioms
  (`hash_content_sensitive`, `hash_children_sensitive`), which it says "model real SHA-256", are
  false for every fixed-width hash (`Geometry.CoqCover11`, added 2026-12-13): for any
  `H : ℕ → List ℕ → List ℕ → Fin (2^w)` (or `BitVec w`), and for `hash_fn` truncated to `w` bits
  (the file's "SHA-256 truncated to 96 bits"), two different contents (resp. child lists) collide
  (`hash_content_sensitive_false`, `hash_children_sensitive_false`,
  `hash_sensitive_bitVec_false`, `truncated_hash_sensitive_false`); for 256-bit values a
  collision already occurs among 33-byte contents (`content_collision_bytes`). In the `CoqCover1`
  ports they stay hypotheses on a `nat`-valued `hash_fn`, where they have a model (any injective
  coding), so the ported theorems are true but do not apply to a real hash.
* `TowerGrid.v : tower_strictly_ascending` (Admitted in Rocq): the first two conjuncts are
  proved (`CoqCover5.tower_L1_not_L0`, `CoqCover5.tower_L2_not_L1`, the latter with a new
  witness). Rocq's own witness fails when `extract_components = []`. The remaining conjunct
  depends on uninterpreted Parameters, so the result is NOT-PORTED.
* Overclaims, ported as what they actually state:
  * `InverseDistance.v : INVERSE_DISTANCE_CLOSES_PVSNP` is `(2i+1) − 2i = 1`.
  * `hilbert_space_filling.v : ML_IS_HILBERT_COMPLETION`: "Hilbert complete" means "empty
    kernel", and no Hilbert space occurs.
  * `EquatorGeometry.v`: "Semiprime" is any pair p, q ≥ 2, with no primality.
  * `PythagoreanTriangle.v : six_is_perfect` is `1+2+3 = 6 = 1·2·3`, which says nothing about
    divisors.
* NOT-PORTED (15): tautologies (`P → P`, `∃ n, x = n`, `∃ c, op a b = c`), `True`, restated
  definitions (`inv s := s`, `lim s := s`) and reflexivity on record literals.

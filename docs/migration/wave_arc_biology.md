# Migration wave: `arc-agi/` and `biology/`

Write-up in the format of `lean/LEDGER.md` §3.4, to be folded into the LEDGER.

Modules:
- `lean/TDLean/ARC/{Grid, Geometry, GeometryBench, Fiber, Homomorphism, Gauge, Sphere, Grammar, Derivation, Components, ComponentRules, Categorical, TaskCategory, TwoCategory, Kleisli, Bench, BenchCompositional, Soundness, Lifting, Integrated, Reader, Landscape, GHSBridge, Semiprime, AIMO, Period6, Fredholm}` (27 modules, 6 851 lines)
- `lean/TDLean/Biology/{Helix, HelixArith, Protein, Drug, GeneticCode, BioCategory, Spectral, Dirac}` (8 modules, 2 609 lines)

Guards are in `lean/TDLean/Audit/{ARCWave1, ARCWave2, BiologyWave1}.lean`. There are 454 headlines:

| Axioms | ARC | Biology | Total |
|---|---:|---:|---:|
| none | 47 | 15 | 62 |
| `[Quot.sound]` | 1 | 0 | 1 |
| `[propext]` | 101 | 38 | 139 |
| `[propext, Quot.sound]` | 102 | 22 | 124 |
| L1 `[propext, Classical.choice, Quot.sound]` | 80 | 48 | 128 |

Each area has an overview README (`TDLean/ARC/README.md`, `TDLean/Biology/README.md`).

All 55 `.v` files (41 in `arc-agi/`, 14 in `biology/`) were surveyed by reading the Rocq source. Every finding below was re-checked against the source. Each false or inconsistent statement is refuted by a named Lean theorem, so the computation is done by the kernel. Claims about specific grids and tasks were checked by evaluation (`decide`, `decide +kernel`, `rfl`; never `native_decide`).

No Rocq `Axiom`, `Parameter` or `Admitted` became a Lean `axiom` or `sorry`. Each one is handled in one of three ways:
- proved;
- refuted;
- or carried as an explicit hypothesis: a structure field (`Biology.Drug.Chem`, `ARC.Fredholm.Engine`/`Classifier`, `ARC.Period6.PhaseRules`) or an unasserted `Prop` (`ARC.Gauge.AxiomGaugeEquivariance`).

Every declaration of the 35 modules carries an `ORACLE:` line. Supporting lemmas with no single Coq counterpart say so: `ORACLE: <file>.v -- auxiliary to this port`.

**Executable code.** The 29 `ARC2_*.v` files are self-contained and re-declare the same primitives (`Grid` 26 times, `grid_eqb` 22, `flip_h` 16, `transpose` 15, the `Color10` serialisation 14). `TDLean.ARC.Grid` is the one Lean copy. Every solver, detector, parser, grammar and BFS is computable Lean.

## Headline findings

**1. No ARC file proves anything about a test grid that is not a demo input.**
- Every solver first looks the test up among the demo inputs. On a demo input the fallback is never consulted (`ARC.Bench.lookupThen_bind`). Every "solver recovers the demo" theorem in the 29 files is an instance of this, so it is circular.
- The banner's "SOUNDNESS THEOREM … solver agrees with `eval t` on every grid" (`ARC2_SolverSoundness.v`) is never proved, and it is false: a palindromic demo is consistent with two transforms (`ARC.Soundness.ground_truth_generalization_false`). The true version needs identifiability, i.e. the 8 candidate images of the demo input are distinct (`identifiable_generalizes`).
- The multi-demo solvers *compose* the transforms detected from each demo. Two flip demos therefore cancel, and a new test comes back unflipped. The answer depends on the parity of the number of demos (`ARC.Homomorphism.two_flip_demos_cancel`, `ARC.Integrated.composition_generalization_false`, `ARC.BenchCompositional.replicate_involution_even`). Rocq's showcase `color_homomorphism_flip_h_double` is exactly this case.
- The benchmark "expected outputs" of the compositional and mixed benchmarks were written as the solver's own composite. The composite fails its own demos in 7 of 7 compositional tasks and 4 of 6 mixed tasks. `ARC2_CorpusBenchmark.v` silently replaces a task its solver gets wrong (`corpus_taskC_raw_wrong`).
- The geometric benchmark is the honest exception: in 7 of its 8 tasks the test differs from every demo input, and detection is sound and complete for its 7 transforms.

**2. None of the named structures is the structure its name claims.**
- Both context-free grammars accept every terminal string, and the task encoding is not injective (`ARC.Grammar.language_start_iff`, `encode_task_not_injective`). "Every ARC task is a CFG derivation" therefore carries no information.
- "Transpose = multiplication by (1+i)/√2" is false. Multiplying by a square root of `i` is never an involution; the transpose is the reflection `z ↦ i z̄`. D₄ is not ℤ[i]ˣ (non-abelian versus abelian of order 4).
- The task "category" is not closed under composition. The strict 2-category is discrete. Pointwise 2-cells are not a congruence. "bind is a functor" is false without the hypothesis the banner drops.
- No biology file constructs a functor, spectral triple, Dirac operator, limit or topos. The genetic code never appears in Rocq: `codon_sign` is written by hand.

**3. 27 false or inconsistent axioms and closed admits, in 8 files.** Each one alone proves `False` in its Rocq file: 7 in `double_helix.v`, 6 in `bio_dirac_proofs.v`, 5 in `HelixArithClosed.v`, 2 each in `DrugDiscovery.v`, `ARC_AGI_GHS.v`, `fredholm_arc.v` and `ColorGauge.v`, 1 in `bio_spectral_axioms.v`. They are listed below, with the refuting Lean theorems.

**4. The honest mathematics, much of it absent in Rocq:**
- The fuel-driven `transpose` is the matrix transpose on rectangular grids. It is an involution iff the grid is empty or has a column (false at `[[]]`), so `rotate_90` has order 4 and the 8 transforms realise D₄ faithfully.
- The standard 64-codon table, from which Rocq's hand-written `codon_sign` is derived (`sign ∘ KD ∘ translate`), with the 58/64 and 60/64 counts.
- The CRT isomorphism ℤ/2 × ℤ/3 ≅ ℤ/6 that `double_helix.v` intended.
- Binary GCD = `Nat.gcd`; a correct long-division loop.
- The lawful reader monad behind the "triadic Kleisli category"; the anti-homomorphism `nAxis (A ++ B) = nAxis A ∘ nAxis B`.
- A genuine Gershgorin certificate.

## Verdict table — `biology/`

| Lean | Coq oracle | Verdict | Note |
|---|---|---|---|
| `Biology.Helix.nand_universal`, `helix_gates`, `helixFullAdder_correct`, `strand_parity`, `encodeHelix_facts` | `NANDDoubleHelix.v` gate lemmas, `helix_full_adder_correct`, `master_helix_theorem` | **confirmed-but-trivial** | Boolean case checks; "NAND is the OR of the complement strands" is De Morgan. |
| `Helix.law2_eq_nor`, `law2_assoc_false`, `law2_identity_false`, `law2_self_inverse_false`, `operator_strand_period2_false` | `double_helix.v:73, :80, :86, :279` (Admitted) | **corrected** (inconsistent) | `the_law2` is NOR, not ℤ/2, and has no identity. |
| `Helix.law3_hom`, `law3_C_identity`, `law3_identity_false` | `double_helix.v:116` (Admitted), `law3_comm`, `law3_assoc` | **corrected** | `the_law3` is ℤ/3, but its identity is `C`, not `A`. |
| `Helix.helix_op_assoc_false`, `helix_identity_left_false` | `double_helix.v:236, :259` (Qed over the false admits) | **corrected** | |
| `Helix.helix_pos_mod6_false`, `crt_operator_recovery_false`, `operator_recovery` | `double_helix.v:316, :336` (Admitted) | **corrected** | `3·bit + trit` is mixed radix, not CRT; the operator is `pos / 3`. |
| `Helix.helixPos_bij`, `generator_order6` | `helix_positions_distinct`, `helix_pos_bounded`, `generator_order6` | **confirmed** | |
| `Helix.crtPos_hom`, `crtPos_bij` | `double_helix.v` header "Z/2 × Z/3 ≅ Z/6 by CRT" | **absent-in-Coq** | With XOR and `(3b + 4t) mod 6` it is a group isomorphism. |
| `Biology.HelixArith.addBitsHelix_correct`, `addCarryBits_correct`, `allOnes_value`, `complement_sum`, `complement_gates` | `HelixArithClosed.v : add_bits_helix_correct`, `bits_plus_complement_is_all_ones`, … | **confirmed** | |
| `HelixArith.twos_comp_self_is_zero_false`, `twos_comp_self` | `HelixArithClosed.v:307` (Admitted) | **corrected** | False at `n = 0`. |
| `HelixArith.helix_geq_carry_correct_false`, `carry_decides_ge` | `HelixArithClosed.v:364` (Admitted) | **corrected** | The overflow test is reversed (`a = 1, b = 0, n = 1`). |
| `HelixArith.helix_full_subtractor_correct_false`, `helixFullSubtractor_correct` | `HelixArithClosed.v:416` (Admitted) | **corrected** | False at `(1, 0, 0)`; true form `a + 2·borrow = b + bin + diff`. |
| `HelixArith.borrow_is_negb_carry_false` | `HelixArithClosed.v:426` (Admitted) | **corrected** | Says `x = ¬x`: false at every input. |
| `HelixArith.div_loop_correct_false`, `divLoop_correct`, `divLoop_div_mod` | `HelixArithClosed.v:583` (Admitted) | **corrected** | Quotient bits come out in the wrong order; the repaired loop returns `(v / b, v % b)`. |
| `HelixArith.remLoop_lt` | `div_step_preserves_invariant`, `remainder_lt_divisor` | **confirmed** | |
| `HelixArith.binGcd_eq_gcd` | `HelixHigherOrder.v : bin_gcd_fuel` | **absent-in-Coq** | Equals `Nat.gcd` when the fuel exceeds `a + b`. |
| `HelixArith.horner_mod3` | `HelixHigherOrder.v:272` (Admitted) | **strengthened** | Proved, for any starting index. |
| `HelixArith.filter_mod_six` | `HelixHigherOrder.v:439` (Admitted) | **strengthened** | Proved without `n > 3`. |
| `HelixArith.mod4_two_reads`, `polyHorner_two` | `mod4_from_two_strand_reads`, `poly_at_2_is_bits_to_nat` | **confirmed-but-trivial** | |
| `Biology.Protein.toInt_op`, `op_assoc`, `left_right_fold`, `reduce_facts` | `ProteinPrime.v : level3_flat`, `left_right_fold_equiv`, … | **confirmed** | Multiplication on {1, −1, 0}. |
| `Protein.stable_iff` | `is_stable_fold` | **absent-in-Coq** | Stable iff no `F` and an even number of `N`. |
| `Protein.crt_fold_condition_not_stable`, `crt_condition_implies_stable` | `ProteinPrime.v:289` (Admitted) | **corrected** | True but vacuous (ignores `seq`); the named condition does not imply stability. |
| `Protein.protein_prime_iff` | `is_protein_prime`, `NN_is_prime` | **absent-in-Coq** | The protein primes are exactly `N Iᵏ N`. |
| `Biology.Drug.storeBindingSite_length`, `store_binding_site_sound_false` | `DrugDiscovery.v:200` (Admitted) | **corrected** | False for a residue with no properties. |
| `Drug.locate_pharmacophore` | `DrugDiscovery.v:220` Axiom | **strengthened** | Proved. |
| `Drug.derive_molecule_correct_inconsistent` | `DrugDiscovery.v:231` Axiom, `:228` Parameter | **corrected** (inconsistent) | No `derive_molecule` satisfies it. |
| `Drug.checkAdmet_passes_iff`, `hitDiscovery_isSome_iff` | `check_admet`, `hit_discovery` | **absent-in-Coq** | The placeholder assignment is constant `true`, so ADMET reduces to Lipinski. |
| `Drug.pipeline_no_hallucination`, `pipeline_honest_routing` | same names | **confirmed** | The five Parameters are fields of `Chem`. |
| `Drug.severity_monotone` | `dsm5.v : severity_monotone_2` | **strengthened** | All four domains. |
| `Drug.validateTurn_eq_none_iff` | `validate_turn`, `guard_completeness` | **strengthened** | Exact characterisation. |
| `Drug.contraindication_facts`, `l5_dominance_preserved` | `return_always_safe`, `l5_dominance_preserved`, … | **confirmed-but-trivial** | |
| `Biology.GeneticCode.codonSign_eq_kd`, `translate`, `kd`, `ordered_iff` | `bio_genetic_code_functor.v : codon_sign` | **strengthened** | The standard code as an explicit 64-codon table; `codon_sign = sign ∘ KD ∘ translate` on all 64. |
| `GeneticCode.middle_weak`, `middle_strong_exceptions`, `purine_pair`, `wobble_preserves_sign` | `MiddleT_Ordered`, `MiddleA_Transition`, `PurinePair*`, `Wobble_preserves_sign`, … | **confirmed-but-trivial** | The exceptions are exactly Ala and Cys. |
| `GeneticCode.middle_rule_count`, `wobble_safe_count`, `stop_codons` | comment counts "58/64", "60/64" | **confirmed** | By `decide` on the table. |
| `GeneticCode.wobble_sign_false`, `wobble_synonymous_false` | summary T6 | **corrected** | TGT (Cys) vs TGA (Stop); TTT (Phe) vs TTA (Leu). |
| `GeneticCode.generation`, `spectralWeight_eq`, `spectralWeight_injective` | `bio_nucleotide_spectral.v : NucleotideGeneration`, `InjectiveGeneration`, … | **strengthened** | `Nucleotide ≃ RingClass × BondStrength`; the "spectral weight" is a chosen encoding. |
| `GeneticCode.complement_facts`, `base_editors` | `complement_*`, `CBE_*`, `ABE_*` | **confirmed-but-trivial** | |
| `GeneticCode.kd_range` | `bio_spectral_axioms.v:56` (range) | **confirmed** | |
| `Biology.BioCategory.bioproto_is_category`, `iso_equivalence` | `bio_bioproto_category.v : bioproto_is_category`, `iso_*`, `Spec_functorial` | **confirmed** | Kleisli composition for `Option`. |
| `BioCategory.flipAt_changes_sign`, `signFlip_breaks_selfMap` | `:302`, `:328` (Admitted) | **strengthened** | Proved. |
| `BioCategory.isoInvariant`, `signFlip_not_iso`, `iso_swap` | header "sign flip ⇒ NON-isomorphic" | **absent-in-Coq** | Isomorphism keeps only the count of ordered positions. |
| `BioCategory.selfReferential_trivial` | `is_self_referential` | **corrected** (vacuous) | Every object satisfies "G = Hom(G,G)". |
| `BioCategory.residues_preserved` | `TransitionResidues_are_FixedPoint`, … | **confirmed-but-trivial** | |
| `BioCategory.signEquivBool_ops` | `bio_category_limits.v` T1–T6 | **confirmed-but-trivial** | `SignClass ≃ Bool`. |
| `BioCategory.vec_ops`, `shared_interface_correct`, `morphism_into_meet`, `mutate_facts`, `agreement_facts` | same / `naturality_away_from_site` | **confirmed** | |
| `BioCategory.double_mutation_involution` | `bio_category_limits.v:412` (Admitted) | **strengthened** | Proved, without the length hypothesis. |
| `BioCategory.neg_core_ne_interface` | summary "neg(core) = interface" | **corrected** | `[O]`, `[O]`. |
| `BioCategory.morphismStability_cases` | `bio_dirac_tower.v` (12 theorems) | **confirmed-but-trivial** | The three-case definition of `morphism_stability`. |
| `BioCategory.tower_converges` | `TowerConvergence`, `TowerLevel3Convergence` | **strengthened** | Every depth; Rocq has 2 and 3. |
| `BioCategory.category_self_application` | `CategorySelfApplication` | **confirmed-but-trivial** | |
| `Biology.Spectral.sequenceSpace`, `physicochemicalObservable`, `diracOperator`, `spectralTripleWellFormed` | `bio_spectral_axioms.v:47, :56, :64, :84` (Axioms) | **strengthened** | All provable. |
| `Spectral.selfReferentiality_false`, `selfReferentiality_bounded` | `:76 Axiom SelfReferentiality` | **corrected** (inconsistent) | Needs a finite list of all of ℕ; the bounded version holds. |
| `Spectral.stability_calculus` | T1–T4 (15 theorems) | **confirmed-but-trivial** | Linear facts about `h − R`. |
| `Spectral.gershgorin_certificate` | `GershgorinCertificate` (the name) | **absent-in-Coq** | Strict diagonal dominance with positive diagonal ⇒ positive real eigenvalues. |
| `Biology.Dirac.rat_laws`, `commutator_facts`, `larger_gap_harder_to_perturb` | `bio_dirac_proofs.v` §1, §4.1–4.3, §5.2 | **confirmed** | The "commutator" is a difference of two weights. |
| `Dirac.commutator_jacobi_false` | `:358` (Admitted) | **corrected** | Reduces to `2([a,b] − [a,c])`. |
| `Dirac.spectral_gap_nonneg_false` | `:384` (Admitted) | **corrected** | `eff = −1`. |
| `Dirac.risk_eq_norm`, `risk_le_one_false` | `risk_rational`; `:459` (Admitted) | **corrected** | The gap cancels: risk = norm. |
| `Dirac.connes_bound_exists_false` | `:781` (Admitted) | **corrected** | Folding score 0. |
| `Dirac.connes_bound_monotone_in_score` | `:798` (Admitted) | **strengthened** | Proved. |
| `Dirac.discSep_symm` | `:968` (Admitted, "anti-symmetric") | **strengthened** | Proved; it is a symmetry. |
| `Dirac.dominant_row_positive_center` | `:996` (Admitted) | **strengthened** | Proved. |
| `Dirac.high_hydrophobicity_implies_ordered_false` | `:1046` (Admitted) | **corrected** | n = 3, i = 1, c = −1, h₁ = 5/2. |
| `Dirac.gap_monotone_in_hydrophobicity_false` | `:1062` (Admitted) | **corrected** | The perturbed entry is off-diagonal. |

## Verdict table — `arc-agi/`

| Lean | Coq oracle | Verdict | Note |
|---|---|---|---|
| `ARC.flipH_flipH`, `flipV_flipV`, `flipH_flipV`, `rotate180_rotate180`, `rows_preserved` | `ARC2_GeometricTransforms.v:194, :204, :211, :220, :259–279, :627–663` | **confirmed** | |
| `ARC.transpose_eq_cols`, `transpose_transpose`, `transpose_transpose_false` | `ARC2_GeometricTransforms.v:245 transpose_nil` (the only transpose fact) | **strengthened** | The matrix transpose on rectangular grids; an involution iff empty or with a column; fails at `[[]]`. |
| `ARC.rotate90_four`, `rotate270_eq`, `rotate90_rotate90` | header "Rotate270 = Rotate90 three times" | **absent-in-Coq** | Comments only in Rocq. |
| `ARC.d4_faithful`, `Fiber.d4_faithful` | `:579 D4_order_is_8` (a literal) | **strengthened** | |
| `ARC.gridEqb_iff` | `nat_list_eqb_refl`, `grid_eqb_refl` | **strengthened** | |
| `ARC.deserialize_serialize`, `serialize_deserialize_iff` | `ARC2_FullHomomorphism.v` Part 10 | **confirmed** | |
| `Geometry.detectGeometric_sound`, `detectGeometric_unknown_iff` | `:389 detect_geometric_total` | **strengthened** | |
| `Geometry.deriveFunction_flipH`, `deriveFunction_rotate180` | `:497`, `:511` | **confirmed** | |
| `Geometry.deriveFunction_demo` | `:489 derive_function_recovers_demo` | **confirmed-but-trivial** | Circular (lookup). |
| `Geometry.antiTranspose_involutive`, `d4_involutions` | `:617 five_involutions`, Part 10 | **corrected** | The anti-diagonal swap is an involution. |
| `Geometry.mul_sqrt_i_not_involutive`, `swap_eq_I_mul_conj`, `I_mul_conj_involutive` | header, Part 9 "Transpose = (1+i)/√2" | **corrected** | Transpose is `z ↦ i z̄`. |
| `Geometry.d4_not_comm`, `gaussian_units_comm` | Part 9 `GUnit`; GeometricBenchmark "unit group of Z[i]" | **corrected** | |
| `GeometryBench.tasks_correct`, `detects`, `kleisliFull_demo` | `ARC2_GeometricBenchmark.v GEOMETRIC_BENCHMARK_OK`, `taskG1..G8_*` | **confirmed** | By `decide`; G1–G7 by detection, G8 by lookup. |
| `GeometryBench.demoToTransform_spec` | `demo_to_transform` | **strengthened** | Sound and complete for 7 transforms. |
| `GeometryBench.parseGrid_serialize`, `parseGrid_ten` | `parse_grid`, `all_parse` | **strengthened** | |
| `GeometryBench.first_demo_only` | G5 "consensus on 2 demos" | **corrected** | |
| `GeometryBench.antiTranspose_not_detected` | header "8 elements; all detected" | **corrected** | |
| `GeometryBench.seven_not_closed` | trailer "7 elements … form a subgroup" | **corrected** | |
| `GeometryBench.detection_ambiguous` | `demo_to_transform` | **absent-in-Coq** | |
| `Fiber.fiberOfPerm_compose`, `fiberId_laws` | `ARC2_FiberMorphisms.v fiber_compose`, `fiber_id_*` | **strengthened** | All maps. |
| `Fiber.d4_relations` | `flip_h_squared`, …, `transpose_flip_h_non_commute` | **confirmed** | |
| `Fiber.d4_closed`, `d4_inverses` | `*_in_d4` (5 of 64) | **strengthened** | All 64 products. |
| `Fiber.rowCount_fiberOfPerm`, `d4_colCount`, `d4_total`, `colCount_const` | `fiber_*_row_count`, `_col_count`, `_total` | **strengthened** | |
| `Fiber.realizes`, `realizes_cells` | `apply_fiber_of_perm`, `fiber_*_acts` | **strengthened** | All 3×3 grids. |
| `Homomorphism.nAxis_append`, `full_homomorphism`, `kleisliFull_factors`, `taskMorphism_id`, `demoLookup_misses_iff`, `demoLookup_append_none`, `eval_composeList_append` | `ARC2_FullHomomorphism.v FULL_HOMOMORPHISM_OK` 1–10, 13 | **confirmed** | |
| `Homomorphism.two_flip_demos_cancel`, `color_flipH_double_is_identity` | `color_homomorphism_flip_h_double`, `multi_demo_to_transform` | **corrected** | Two flip demos give the identity. |
| `Homomorphism.transpose_not_injective` | "group homomorphism into Aut(Grid)" | **corrected** | |
| `Gauge.gauge_action_compose_false`, `gauge_action_compose` | `ColorGauge.v:166` (Admitted) | **corrected** | False for maps longer than 10. |
| `Gauge.gauge_unit_unique_false`, `gauge_unit_unique` | `ColorGauge.v:233` (Admitted) | **corrected** | True on colours occurring in an output. |
| `Gauge.idMap_isPerm`, `applyColor_idMap` | `id_map_length`, `gauge_id_cell` | **strengthened** | |
| `Gauge.transpose_colorBlind`, `d4_colorBlind` | `color_blind`, `axiom_gauge_equivariance` | **absent-in-Coq** | |
| `Gauge.colorOrder_three_cycle` | `color_order_aux` comment | **corrected** | |
| `Gauge.gauge_preserves_dimension` | same | **confirmed-but-trivial** | |
| `Sphere.phaseOp_eq_mul`, `phaseOp_comm`, `self_compose` | `ArcSphereProjection.v N_N_is_I`, `phase_op_comm`, … | **confirmed-but-trivial** | The sign table. |
| `Sphere.phaseOp_assoc` | `phase_op` | **absent-in-Coq** | |
| `Sphere.antipodal_ne_square`, `antipodal_not_hom` | Part 5 vs `output_is_diagonal_or_plane` | **corrected** | The two "outputs" disagree at `I`. |
| `Sphere.antipodal_facts`, `involutory_closure`, `rank_map_exists` | same names | **confirmed-but-trivial** | |
| `Sphere.counts` | `counts_sum`, `solved_sum`, `sound`, `coverage_14pct` | **confirmed-but-trivial** | Literal tables. |
| `Grammar.row_derives`, `grid_derives`, `task_derives`, `steps_trans` | `ARC2_Grammar.v` same | **confirmed** | |
| `Grammar.language_start_iff` | `ARC2_Grammar.v : language`; "A FAITHFUL CFG ENCODING" | **corrected** | L(Start) is every word. |
| `Grammar.encode_task_in_language_any` | `task_derives` | **strengthened** | No marker hypothesis. |
| `Grammar.encode_task_not_injective` | `encode_task` | **corrected** | |
| `Grammar.nonterminal_count`, `axis_counts` | `seven_nonterminals`, `axis_count_sum` | **confirmed-but-trivial** | |
| `Grammar.cgrid_derives` | `ARC2_ColorGrammar.v` `grid_derives`, … | **confirmed** | |
| `Grammar.color_language_iff` | `COLOR_GRAMMAR_OK` | **absent-in-Coq** | Accepts every colour string. |
| `Grammar.recolor_grid_still_derives` | same, `swap_C1_C5_grid_derives` | **confirmed-but-trivial** | Holds for every σ. |
| `Grammar.phase_partition`, `allColors_spec`, `row_phase_partition`, `swapC1C5_spec` | `ARC2_ColorGrammar.v` same | **confirmed-but-trivial** | |
| `Grammar.eval_functor`, `normalize_preserves`, `rebuild_apply_correspondence`, `all_bracketings_n3` | `ARC2_ComposeGrammar.v` same | **confirmed** | |
| `Grammar.normalize_normalize` | `normalize` | **absent-in-Coq** | |
| `Grammar.placeholders_collapse` | `eval_atomic_classification` | **corrected** | 5 of the 12 are `id`. |
| `Grammar.count_to_color_counts_rows` | `count_to_color` | **corrected** | It counts rows. |
| `Derivation.deriveFunction_recovers_demo`, `deriveFunctionN_recovers_demo` | `derive_function_recovers_demo` (both files) | **confirmed-but-trivial** | Circular. |
| `Derivation.deriveFunction_recolor` | `ARC2_FunctionDerivation.v : derive_F_rule` | **absent-in-Coq** | Generalises any recolouring. |
| `Derivation.flip_not_generalised` | header | **corrected** | |
| `Derivation.deriveMulti_recovers` | `derive_multi_recovers_first_demo` | **strengthened** | Every demo. |
| `Derivation.deriveMulti_recovers_first` | same | **confirmed** | |
| `Derivation.detectFamily_self`, `applyNRule_self`, `apply_recolor_only_self`, `self_demo_applies`, `recolorGrid_self` | `ARC2_NAxisFunctionDerivation.v` same | **confirmed** | |
| `Derivation.nrule_fires_same_shape` | `test_recolor_only`, `derived_f` | **absent-in-Coq** | The F-rule is dead code. |
| `Derivation.naxis_loses_recolor` | NAxis header | **corrected** | |
| `Derivation.size_filter_is_crop` | `NR_SizeFilter` | **corrected** | A top-left crop. |
| `Components.cellNeighbors_length`, `validNeighbors_le_four`, `seed_in_component`, `bfs_preserves`, `allPositions_length`, `components_count_bounded`, `nVerdict_self` | `ARC2_NAxisComponents.v` same | **confirmed** | |
| `Components.componentAt_sound`, `componentAt_inBounds` | `component_at` | **absent-in-Coq** | |
| `Components.components_examples` | banner "Gaussian … iff" | **corrected** | |
| `Components.ragged_cell_missed` | banner "partition the grid" | **corrected** | |
| `ComponentRules.largest_in_components`, `countToColor_dims`, `fillBackground_zero`, `derive_count_to_color_applies` | `ARC2_ComponentRules.v` same | **confirmed** | |
| `ComponentRules.deriveFunction_recovers_demo` | same | **confirmed-but-trivial** | Circular. |
| `ComponentRules.largestComponent_max`, `smallestComponent_min` | `largest_component`, `smallest_component` | **strengthened** | |
| `ComponentRules.keepLargest_shape`, `recolorBySize_shape`, `setCell_shape` | the rules | **absent-in-Coq** | |
| `ComponentRules.rule_examples` | the rules | **absent-in-Coq** | Evaluated. |
| `ComponentRules.count_to_color_not_color` | `count_to_color`, `recolor_by_size` | **corrected** | Outputs 10. |
| `Categorical.bind_id` | `ARC2_CategoricalStructure.v : bind_preserves_identity` | **confirmed** | |
| `Categorical.bind_comp`, `bindHom` | `bind_preserves_composition_conditional`, `CATEGORICAL_STRUCTURE_OK` | **strengthened** | A monoid hom on the image-preserving submonoid. |
| `Categorical.bind_comp_false` | banner "BOTH HOLD" | **corrected** | |
| `Categorical.bind_not_injective`, `bind_surjective` | "inner automorphism" | **corrected** | |
| `Categorical.inImage_iff` | `in_image_of_sigma`, `serialize_deserialize_on_image` | **strengthened** | |
| `Categorical.transpose_preservesImage` | `flip_h_preserves_image` | **absent-in-Coq** | |
| `Categorical.flipH_preservesImage`, `flipV_preservesImage` | same | **confirmed** | |
| `TaskCategory.nAxis_append` | `ARC2_TaskConcat.v : n_axis_*_factors` | **strengthened** | For all tasks and grids. |
| `TaskCategory.concat_order_false` | `ARC2_TaskConcat.v` closing summary | **corrected** | |
| `TaskCategory.taskMorphism_append_false` | `ARC2_TaskConcat.v` banner (b) | **corrected** | |
| `TaskCategory.taskMorphism_append_of_no_lookup` | `full_solver_agrees_n_axis_*` | **strengthened** | |
| `TaskCategory.nAxis_not_injective` | "group homomorphism into Aut(CGrid)" | **corrected** | |
| `TaskCategory.taskMorphism_nil`, `nAxis_nil` | `ARC2_TaskCategory.v : task_morphism_id`; `n_axis_morphism_id` | **confirmed** | |
| `TaskCategory.concat_monoid` | `task_concat_*_identity`, `task_concat_associativity` | **confirmed-but-trivial** | `List` append. |
| `TaskCategory.taskCategory_concrete`, `taskConcat_concrete` | `TASK_CATEGORY_OK`, `TASK_CONCAT_OK` | **confirmed** | By `decide`. |
| `TwoCategory.strict_iff_eq` | `ARC2_TwoCategory.v : strict_*` | **corrected** | Discrete. |
| `TwoCategory.whisker_false` | banner "quotient monoid" | **corrected** | |
| `TwoCategory.taskEquiv_equivalence`, `taskEquiv_iff`, `two_cell_unit_assoc`, `strict_implies_equiv` | `eq2_*`, `two_cell_*` | **confirmed-but-trivial** | |
| `Kleisli.diag_bind_eq`, `instLawfulMonadDiag` | `ARC2_TriadicCategory.v : bind_I_*`, `Monad_I` | **strengthened** | Reader monad on `Bool`. |
| `Kleisli.list_option_laws` | `bind_F_*`, `bind_N_*` | **confirmed-but-trivial** | |
| `Kleisli.carriers_distinct` | `TI_unit_singleton`, … | **confirmed-but-trivial** | |
| `Kleisli.fStage_length` | `F_stage_empty` | **absent-in-Coq** | |
| `Kleisli.lawSolvesB_iff` | `ARC2_KleisliSearch.v : law_solves_b` | **absent-in-Coq** | |
| `Kleisli.kleisliSolver_eq` | `kleisli_solver` | **corrected** | The N-axis check is dead code. |
| `Kleisli.kleisliSolver_demos`, `kleisliSolver_first` | `solver_recovers_demos`, `solver_correct_on_first_demo` | **strengthened** | Memorisation. |
| `Kleisli.kleisliSolver_flip_false` | `KLEISLI_SEARCH_OK` | **corrected** | |
| `Kleisli.fLaw_cell_local` | `F_search_one`, `zip_grids_diag` | **absent-in-Coq** | |
| `Kleisli.dedupAssoc_keeps_last` | `dedup_assoc` comment | **corrected** | |
| `Kleisli.kleisliSolver_nil`, `nApply_first`, `lookupSteps_le` | `solver_empty_demos_is_identity`, … | **confirmed-but-trivial** | |
| `Bench.parseGrid_eq` | `ARC2_Benchmark.v : parse_grid`; NegativeBenchmark parse lemmas | **strengthened** | |
| `Bench.lookupThen_bind`, `lookupThen_demo_input` | `task1..4_solver_correct`; `taskN6_correct`; `taskF_correct` | **absent-in-Coq** | The general lookup fact; those tasks are instances. |
| `Bench.benchmark_ok` | `ARC_BENCHMARK_OK`, `solve_raw_task1..5` | **confirmed-but-trivial** | |
| `Bench.demoLookupSolver_miss` | `task5_solver_correct` | **strengthened** | |
| `Bench.component_benchmark_ok` | `ARC2_ComponentBenchmark.v : COMPONENT_BENCHMARK_OK` | **confirmed** | |
| `Bench.countToColor_not_components` | banner "BFS-based scalar reduction" | **corrected** | Counts nonzero cells. |
| `Bench.component_count_overflow` | `count_to_color`, `kleisli_color_full` | **corrected** | ≥ 10 serialises to C0. |
| `Bench.fill_idempotent`, `component_dims` | `fill_idempotent`, `fill_preserves_rows`, `count_to_color_dims` | **confirmed** | |
| `Bench.negative_benchmark_ok` | `ARC2_NegativeBenchmark.v : NEGATIVE_BENCHMARK_OK` | **confirmed-but-trivial** | |
| `Bench.no_demos` | `bind_no_demos_returns_test` | **strengthened** | |
| `Bench.taskN7_demos_consistent` | `taskN7_correct` ("inconsistent demos") | **corrected** | Both demos are `rotate_180`. |
| `Bench.shifted_transpose_transpose` | `ARC2_PerformanceBenchmark.v : t5/t10/t30/t50_*` | **strengthened** | All sizes. |
| `Bench.cascade_out_eq` | `cascade_30_unknown` | **corrected** | The output equals the input. |
| `Bench.cascade_flipH` | `cascade_30_flip_h` | **confirmed** | |
| `BenchCompositional.compose_laws` | `compose_associativity`, `compose_id_*`, `eval_compose` | **confirmed-but-trivial** | |
| `BenchCompositional.eval_composeList`, `replicate_involution_even`, `replicate_involution_odd` | `compose_list_two/three`, `flip_h_squared_id`, `taskC3_correct` | **absent-in-Coq** | Parity of the demo count decides the answer. |
| `BenchCompositional.compositional_benchmark_ok` | `COMPOSITIONAL_BENCHMARK_OK` | **confirmed** | As stated; circular. |
| `BenchCompositional.compositional_plans_fail_demos` | `multi_demo_to_transform`, `kleisli_full` | **corrected** | 7 of 7. |
| `BenchCompositional.consensus_parity` | `taskC1/C3/C4/C6_correct` | **corrected** | One transform fits all demos in each. |
| `BenchCompositional.no_single_fit` | `taskC2/C5/C7_raw` | **absent-in-Coq** | |
| `BenchCompositional.corpus_benchmark_ok` | `ARC2_CorpusBenchmark.v : CORPUS_BENCHMARK_OK` | **confirmed** | |
| `BenchCompositional.corpus_taskC_raw_wrong` | `taskC_raw`, `taskC_expected` | **corrected** | |
| `BenchCompositional.mixed_benchmark_ok` | `ARC2_MixedBenchmark.v : MIXED_BENCHMARK_OK` | **confirmed** | As stated; circular. |
| `BenchCompositional.mixed_plans_fit` | `multi_demo_to_transform` | **corrected** | Only M2, M6 fit. |
| `BenchCompositional.geometric_fixes_singleton` | `geometric_absorbs_after_count`, … | **strengthened** | |
| `BenchCompositional.count_flip_invariant` | `count_invariant_under_flip_h/flip_v/rotate_180` | **strengthened** | All grids. |
| `BenchCompositional.count_transpose_demo` | `count_transpose_invariant_demo` | **confirmed-but-trivial** | Literal only. |
| `Soundness.detection_is_sound`, `detect_never`, `two_demos_consensus_sound`, `self_and_flipH` | `ARC2_SolverSoundness.v` same / `detect_correct_*` | **confirmed** | |
| `Soundness.ground_truth_generalization_false` | banner "SOUNDNESS THEOREM", `consensus_generalizes` | **corrected** | |
| `Soundness.identifiable_recovers`, `identifiable_generalizes`, `identifiable_example` | `SOUNDNESS_OK` | **absent-in-Coq** | |
| `Soundness.stubs_are_identity` | `keep_largest_op` … | **confirmed-but-trivial** | |
| `Lifting.soundness_lifts_general`, `color_consistent_iff_nat_consistent`, `involutions_lift`, `concrete_checks` | `ARC2_SoundnessLifting.v` same; `ARC2_TaskRunner.v : bind_solver_commutes_on_color_image` | **confirmed** | |
| `Lifting.bind_transform_exact`, `eval_entries` | `bind_transform_solver_round_trip`, … | **strengthened** | Exact conjugation. |
| `Lifting.kleisliColor_eq` | `demo_recovery_soundness`; `kleisli_color_solver_recovers_first_demo` | **strengthened** | Closed form. |
| `Lifting.ith_demo_recovery_false` | `ARC2_TaskRunner.v` banner | **corrected** | |
| `Lifting.bind_converse_false` | `bind_solver_inverts` comment | **corrected** | |
| `Lifting.natSoundFor_vacuous` | `nat_sound_for` | **confirmed-but-trivial** | `∨ True`. |
| `Lifting.bind_identity`, `runTask_length`, `runTask_recovers_demo_test` | `ARC2_TaskRunner.v` same | **confirmed** | |
| `Integrated.solver_first_demo_recovery`, `solver_empty_demos`, `demo_composition`, `solver_AST_size_bound`, `demoToTransform_self`, `demoToTransform_flipH` | `ARC2_IntegratedSolver.v` same | **confirmed** | |
| `Integrated.demoToTransform_sound` | `demo_to_transform` | **absent-in-Coq** | |
| `Integrated.composition_generalization_false` | `multi_demo_to_transform`, "bracket-independent" | **corrected** | |
| `Integrated.stubs_never_detected` | `demo_to_transform` | **corrected** | Dead branches. |
| `Integrated.output_out_of_range` | `ARC2_TaskRunner.v` "KEY OBSERVATION" | **corrected** | |
| `Integrated.example_task_solved` | `ARC2_TaskReader.v : example_raw_task` | **absent-in-Coq** | |
| `Reader.parseGrid_eq_some_iff`, `parseRow_eq_some_iff`, `natToColor_eq_some` | `ARC2_TaskReader.v : serialize_parse_grid`, `parse_serialize_grid`, … (8 lemmas) | **strengthened** | |
| `Reader.parseGrid_isSome_iff`, `parseTask_isSome_iff`, `parse_then_run`, `example_run` | `parse_grid_all_valid`, `valid_task_parses`, `parse_then_run_total` | **strengthened** | Iff. |
| `Reader.parse_accepts_ragged` | `parse_grid`, `raw_grid_valid` | **absent-in-Coq** | |
| `Landscape.absorb_spec`, `absorb_keeps`, `absorb_two` | `ARCLandscape.v`, `OrderTrick.v` absorption lemmas | **confirmed-but-trivial** | |
| `Landscape.kernel_mono`, `mutual_visibility_solves` | `scale_does_not_resolve_kernel`, `mutual_visibility_solves_arc` | **confirmed-but-trivial** | |
| `Landscape.absorb_comm` | `OrderTrick.v : ORDER_TRICK`, `order_dominates` | **corrected** | Order is irrelevant. |
| `Landscape.task_depth_not_unique` | `OrderTrick.v : task_depth` | **corrected** | |
| `Landscape.depth_zero_kernel`, `depth_kernel` | `depth_zero_directly_kernel` | **confirmed** | |
| `Landscape.coords_sorted` | `solution_order_with_arc` | **confirmed-but-trivial** | |
| `GHSBridge.not_unique_rule`, `arc_has_unique_rule_false` | `ARC_AGI_GHS.v:67 Axiom arc_has_unique_rule` | **corrected** (inconsistent) | |
| `GHSBridge.feedback_converges_false` | `ARC_AGI_GHS.v:214 Axiom feedback_converges` | **corrected** (inconsistent) | |
| `GHSBridge.GHS_solves_ARC_false` | `GHS_solves_ARC` | **corrected** | |
| `GHSBridge.exists_fit_iff` | — | **absent-in-Coq** | A fitting rule exists iff the examples are functional. |
| `GHSBridge.GNat.isEmpty`, `zero_witness_false`, `GInt.isEmpty` | `agi_bench.v:21`, `:158` Axioms | **corrected** (false in the set model) | |
| `Semiprime.factor_theorem`, `consistent_predicts_correctly`, `examples` | `ARC_SemiprimeFactorization.v` same | **confirmed-but-trivial** | `(A·B)/A = B`. |
| `Semiprime.not_semiprime`, `semiprime_21` | title, banner | **corrected** | 36, 130, 6156 are not semiprimes. |
| `AIMO.encode_injective`, `decode_encode`, `encode_decode` | `aimo3_roundtrip.v` same, `perfect_roundtrip` | **confirmed** | |
| `AIMO.roundtrip`, `gap_eq_dist`, `gap_zero_iff`, `gap_comm` | `aimo3_roundtrip.v`, `aimo3_symbol_geometry.v` | **confirmed** | |
| `AIMO.gap_parity`, `even_gap_iff`, `posAxis_I_iff` | `cert_captures_parity`, `halfstep_match_iff_even_gap`, … | **confirmed** | |
| `AIMO.bitLength_eq_log`, `bitLength_comment_wrong` | `bit_length` + "Expected outputs" | **corrected** | Off by one. |
| `AIMO.reference_certs` | `make_cert`; `alice_bob_on_gaussian` | **corrected** | Tournament sign is `true`. |
| `AIMO.encodePair_not_injective`, `encodePair_of_gap` | `cert_determined_by_pair` comment | **corrected** | |
| `Period6.order_separates_phases_by_f2`, `assignRole_even`, `assignRole_odd` | `arc_6period.v` same | **confirmed** | |
| `Period6.embed_preserves_seeds` | same | **confirmed** | |
| `Period6.order_step_perm` | `order_step` | **absent-in-Coq** | |
| `Period6.phi_one_cell` | `phi_6period` | **absent-in-Coq** | |
| `Fredholm.predicateEqb_iff` | `fredholm_arc.v:785–786` Axioms | **strengthened** | |
| `Fredholm.taskEqb_iff` | `:150–151` Axioms | **strengthened** | |
| `Fredholm.process_terminates`, `process_own_remaining` | `:541 Axiom process_own_remaining` | **strengthened** | The "key axiom" is proved. |
| `Fredholm.classifier_exists` | `:312–327` (5 Axioms) | **strengthened** | Satisfiable for every engine. |
| `Fredholm.composeNoncomm_holds` | `:104 Axiom compose_noncommutative` | **confirmed** | Holds in a model. |
| `Fredholm.synthesize_sound_inconsistent` | `:676 Axiom synthesize_sound` | **corrected** (inconsistent) | |
| `Fredholm.predicate_minimality_inconsistent` | `:792 Axiom predicate_minimality` | **corrected** (inconsistent) | |
| `Fredholm.and_commutes`, `covers_mono` | `and_commutes`, `covers_monotone` | **confirmed** | |
| `Fredholm.removeTask_length`, `mem_removeTask`, `transition_decreases_remaining`, `partition_preserved` | same | **confirmed** | |
| `Fredholm.index_changes_by_one` | same | **confirmed-but-trivial** | Counters; no operator. |
| `Fredholm.lift_preserves_coverage`, `godel_sequence_covers` | `lift_is_lossless` (part 1), `godel_sequence_covers` | **confirmed** | |

## Verdict counts

| Verdict | `biology/` | `arc-agi/` | Total |
|---|---:|---:|---:|
| confirmed | 10 | 37 | 47 |
| confirmed-but-trivial | 10 | 26 | 36 |
| strengthened | 14 | 34 | 48 |
| corrected | 22 | 58 | 80 |
| absent-in-Coq | 7 | 25 | 32 |
| **rows** | 63 | 180 | 243 |

## Inconsistent axiom sets found (each proves `False` in its Rocq file)

Counting a false closed `Admitted` statement as an axiom:

1. `biology/double_helix.v:73, :80, :86, :116, :279` (each alone; also `:316`, `:336` false). Refuted by `Biology.Helix.double_helix_inconsistent` and the `_false` theorems.
2. `biology/HelixArithClosed.v:307, :364, :416, :426, :583`. Refuted by the five `HelixArith.*_false`.
3. `biology/DrugDiscovery.v:231 Axiom derive_molecule_correct` (for every choice of the `:228` Parameter) and `:200` (Admitted). `Drug.derive_molecule_correct_inconsistent`, `store_binding_site_sound_false`.
4. `biology/bio_spectral_axioms.v:76 Axiom SelfReferentiality`. `Spectral.selfReferentiality_false`. No other file imports it.
5. `biology/bio_dirac_proofs.v:358, :384, :459, :781, :1046, :1062` (Admitted). The six `Dirac.*_false`.
6. `arc-agi/ARC_AGI_GHS.v:67 Axiom arc_has_unique_rule`. `ARC.GHSBridge.arc_has_unique_rule_false` (it fails for every task).
7. `arc-agi/ARC_AGI_GHS.v:214 Axiom feedback_converges`. `GHSBridge.feedback_converges_false`.
8. `arc-agi/fredholm_arc.v:676 Axiom synthesize_sound`. `ARC.Fredholm.synthesize_sound_inconsistent`.
9. `arc-agi/fredholm_arc.v:792 Axiom predicate_minimality`. `Fredholm.predicate_minimality_inconsistent`.
10. `arc-agi/ColorGauge.v:166, :233` (Admitted). `ARC.Gauge.gauge_action_compose_false`, `gauge_unit_unique_false`.

That is 27 statements in 8 files.

**False in the set model, consistency in Rocq not settled:** `arc-agi/agi_bench.v:21 Axiom zero_witness : MapOperator Nat` and `:158 int_witness`. With streams read as functions `ℕ → A` the types are empty (`GHSBridge.GNat.isEmpty`, `zero_witness_false`, `GInt.isEmpty`). This is the same `zero_witness` pattern as LEDGER §3.5 (`nat_as_gen_obj.v`).

**Degenerate but consistent:**
- `ProteinPrime.v:289` (true but vacuous); `DrugDiscovery.v : optimization_minimal` (`n ≤ n`).
- `bio_bioproto_category.v : is_self_referential` holds for every object; `risk_rational` ignores the gap.
- `SoundnessLifting.v : nat_sound_for` ends in `∨ True`; `TaskReader.v : grid_derives_check := true`.
- 4–5 "atomic" transforms are `id` in `SolverSoundness.v`, `IntegratedSolver.v`, `ComposeGrammar.v`.
- `ColorGauge.v : color_blind` is witnessed by constant maps.

**Consistent interface hypotheses (carried as structure fields, never asserted):** `fredholm_arc.v` `eval_pred`, `eval_and/or/not`, `eval_rule`, `rule_from(_monotone)`, `classify_*` (models given); `arc_6period.v` `hull_positions`, `shadow_positions`; `DrugDiscovery.v` `SMILES`, `molecule_to_smiles`, `smiles_to_molecule`, `derive_optimization`; `bio_dirac_proofs.v` Section variables `coupling_negative`, `plddt_bounded`, `gap_nonneg`.

**Provable axioms:** `bio_spectral_axioms.v:47, :56, :64, :84`; `DrugDiscovery.v:220 locate_pharmacophore`; `fredholm_arc.v` `task_eqb(_iff)`, `predicate_eqb(_iff)`, `process_own_remaining`, `compose_noncommutative` (in a model); `ARC_AGI_GHS.v:116, :126` (conclude `True`).

## Not ported, with reasons (re-checked by hand or by computation)

**Vacuous, circular or definitional**
- `∃ y, f x = y` "totality" theorems: NegativeBenchmark (`detector_total`, `multi_demo_total`, `eval_total`, `kleisli_full_total`, `solve_raw_task_total`, `kleisli_color_full_total`), SolverSoundness/SoundnessLifting/TaskRunner (`solver_total`, `bind_solver_total`, …), the component and grammar files (`*_total`, `is_context_free`, `ast_to_morphism`), KleisliSearch (`solve_task_total`), TriadicCategory (`pipeline_total`), fredholm (`process_*_terminates`), aimo3 (`or_closed`, `and_closed`).
- `x = x` / `P → P`: `consensus_generalizes`, `task_associativity_pointwise`, `OrderTrick.ordered_by_depth_is_minimal`, `order_dominates`, `ARCLandscape.is_frozen := True`, `arc_6period.phi_6period_natural` (concludes `True`), `HelixHigherOrder` reflexivity lemmas, `ProteinPrime.fold_is_unique`, `DrugDiscovery.successful_drug_above_threshold` (concludes `True`), `agi_bench.generative_self_grounds` and siblings, `ARC_AGI_GHS.v` `transformer_fails_ARC2`, `ARC2_tests_observer_zone`, `ARC_AGI_GHS_is_well_defined`, `arc_zones_orthogonal`.
- Tag tables with case checks: `family_phase`, `transform_phase`, `Sym3` tags, `color_phase`, `nt_axis_total`, `family_phase_is_triadic`, `GUnit` enumeration, the hand-written `is_involution` table (superseded by `Geometry.d4_involutions`).
- `TwoCategory.v`: the `eq2_vcomp` laws hold by proof irrelevance; `strict_interchange`.
- `TriadicCategory.v`: the "KEY THEOREM" (unique factorisation through three monads) is never stated; `arc_pipeline` ignores `N_stage`.
- `TaskCategory.v`: `(A ;; B) ;; C` is ill-typed, so the banner's associativity is never stated.
- `FunctionDerivation.v`: the `SevenSymbol` record slots that `derived_f` never reads, their swap involutions and Gaussian conjugations.
- `bio_dirac_proofs.v` §2–3, §7–8, §10, §12–14.2, §16 (complement duplicates, a literal interaction table, list membership, the evolutionary order `Primitive = 0 … CancerState = 7`, the `SpectralTripleWF` record of proved lemmas, AlphaFold theorems that return their hypotheses).
- `bio_category_limits.v` "products/coproducts": pointwise meet/join, no universal property stated.

**Literal checks and data**
- Counts and numerology: `seven_count`, `three_one_three`, `num_productions := 22`, `axes_sum_to_nine`, `seven_symbol_arity`, `ProteinPrime` `2^k − 1`, `4^3 = 64`, `64/20 = 3`, `ARC2_coordinate_gap` (`1 > 0.38`).
- Benchmark statistics (`task*_train_count`, `_test_count`, `_stats`), concrete literal instances subsumed by general theorems, the PerformanceBenchmark timing table and `transpose_squared_cost_*` (a definition equal to `n·m·n·m`, not a runtime bound), `empirical_speedup_at_300x300 := 20`.
- `ArcSphereProjection.v` "verified on 846 training pairs": external data, only the literal sums ported.
- `dsm5.v` zone and world-state tables; `DrugDiscovery.v` `string_of_nat`, `drug_coordinate`.
- `aimo3_symbol_geometry.v : text_hash`, `Compute` lines.

**Beyond what the tables support (biology)**
- `dsm5.v`: traits mapped to "world states", LPFS to a "Cause zone" that is "true but unprovable". The file's own GAP 1–3 comments say so.
- `ProteinPrime.v : aa_classify` and the Gly/Leu/Ala lemmas: an atom-count tag with no biological support; "spectral zero / critical line" vocabulary.
- `bio_nucleotide_spectral.v`: "nucleotides are GENERATED as eigenvalues" — there is no operator; the weights are chosen.
- `bio_spectral_axioms.v` "EMPIRICAL CLAIMS A–E": comments pointing to Rust benchmarks; no statements.

## Wrong banners

| File | Claim | Fact |
|---|---|---|
| `HelixArithClosed.v` | "ALL PROOFS ZERO Admitted" | 6 Admitted, 5 false |
| `HelixHigherOrder.v` | "ALL PROOFS ZERO Admitted" | 2 Admitted (both true) |
| `ProteinPrime.v` | "ZERO Admitted" | 1 Admitted |
| `double_helix.v` | "both groups proven", "Sym2 is Z/2Z", "Helix6 is an abelian group" | NOR; 7 admits; `helix_op` not associative |
| `bio_dirac_proofs.v` | "Jacobi holds", "gap non-negative", "risk ∈ [0,1]", "eigenvalues in discs" | 9 Admitted, 6 false; no eigenvalues appear |
| `bio_dirac_proofs.v:968` | "anti-symmetric" | A symmetry |
| `bio_genetic_code_functor.v` | "Position 3 NEVER changes the sign class"; "GenCode … is a FUNCTOR" | False; a function on 64 codons, the code table absent |
| `bio_dirac_tower.v` | cites T9 `MorphismStabilityInvolution`; "step 1" vs "step 0" | Does not exist; contradictory |
| `bio_bioproto_category.v` | "Orthologous proteins are ISOMORPHIC" | Isomorphism keeps only a count |
| `bio_category_limits.v` | "neg(core) = interface" | False |
| `fredholm_arc.v` | "FULLY PROVED — zero admits, zero sorry" | 21 axioms, 2 inconsistent, 3 provable |
| `ARC_AGI_GHS.v` | "GHS solves ARC" | Rests on an inconsistent axiom; false |
| `ARC_SemiprimeFactorization.v` | "Each ARC task is a semiprime factorization" | 36, 130, 6156 are not semiprimes |
| `arc_6period.v` | "the composition theorem is proved" | `phi_6period` is defined as the composite |
| `OrderTrick.v` | "Random order is exponentially slower" | Absorption commutes |
| `aimo3_roundtrip.v` | expected bits 5, 15, 15, 15, 8, 9, 8, 8; tournament `sign = false` | 4, 14, 14, 14, 7, 8, 7, 7; `true` |
| `aimo3_symbol_geometry.v` | certificate "uniquely characterizes" the pair | A function of the gap |
| `ArcSphereProjection.v` | "ARC tasks are projections of curvature sections of the unit sphere"; "Solver is sound" | No sphere is defined; compares two literal lists |
| `ColorGauge.v` | "Axiom 8" | A `Definition`, never asserted; 2 Admitted, both false |
| `ARC2_GeometricTransforms.v` | "Transpose = (1+i)/√2"; "8 elements of D₄ = {±1, ±i} ∪ conjugates"; anti-diagonal "not" an involution | All false |
| `ARC2_GeometricBenchmark.v` | "8 elements; all detected"; "7 elements form a subgroup"; G5 "consensus"; "D₄ = unit group of Z[i]" | 7 constructors; not closed; first demo only; ℤ[i]ˣ is abelian of order 4 |
| `ARC2_FullHomomorphism.v` | "clean group homomorphism into Aut(Grid)" | Transpose not injective; two flip demos cancel |
| `ARC2_Grammar.v` | "A FAITHFUL CFG ENCODING"; "derivation tree IS a Gaussian factorization tree" | Accepts every word; encoding not injective; no such map |
| `ARC2_ColorGrammar.v` | closure under phase-preserving recolours | Holds for every map |
| `ARC2_ComposeGrammar.v` | 12-way classification | 5 of 12 are `id` |
| `ARC2_FunctionDerivation.v` | "f IS the seven-symbol decomposition" | Lookup plus a colour map; fails on a flip |
| `ARC2_NAxisFunctionDerivation.v` | SIZE_FILTER keeps components by size | A top-left crop |
| `ARC2_NAxisComponents.v` | "partition"; Gaussian "iff"; "proven terminating" | Fails on ragged grids; false; fuel only |
| `ARC2_CategoricalStructure.v` | "BOTH HOLD"; "inner automorphism" | Composition fails without the hypothesis; not injective |
| `ARC2_TaskCategory.v` | "TASKS themselves form a category" | Composition not closed on tasks |
| `ARC2_TaskConcat.v` | summary order; "GROUP HOMOMORPHISM into Aut(CGrid)" | Wrong order; an anti-homomorphism, not injective |
| `ARC2_TwoCategory.v` | "STRICT 2-CATEGORY"; "quotient monoid" | Discrete; not a congruence |
| `ARC2_TriadicCategory.v` | "Every ARC2 task factors uniquely through the three monads" | Never stated |
| `ARC2_KleisliSearch.v` | "sound, total, polynomial procedure"; `dedup_assoc` "keeping first" | Lookup; fails on a flip; keeps last |
| `ARC2_SolverSoundness.v` | "SOUNDNESS THEOREM"; "GENERALIZATION"; "consensus path" | Never proved and false; reads only the first demo |
| `ARC2_IntegratedSolver.v` | "multiplication in the unit group … bracket-independent"; "O(d × g²)" | Composition is wrong; only an AST size bound |
| `ARC2_TaskReader.v` | "VALIDATES the parsed grid against the 10-color CFG" | `grid_derives_check := true` |
| `ARC2_TaskRunner.v` | "KEY OBSERVATION … in 0..9"; "i-th demo recovery" | The integrated solver outputs 10; first demo wins |
| `ARC2_SoundnessLifting.v` | "ANY nat-sound solver becomes color-sound"; "bidirectional" | `nat_sound_for` vacuous; converse false |
| `ARC2_ComponentBenchmark.v` | `count_to_color` is "the BFS-based scalar reduction" | Counts nonzero cells |
| `ARC2_NegativeBenchmark.v` | taskN7 has "inconsistent demos" | Both are `rotate_180` |
| `ARC2_PerformanceBenchmark.v` | `cascade_30_unknown` is "the worst-case" | An identity demo |
| `ARC2_CompositionalBenchmark.v` | C6 "consensus"; C3 "involution = identity" | Two `flip_v` demos give the identity |
| `ARC2_CorpusBenchmark.v` | task C rotate_180, "ALL … BY reflexivity" | The stated task is solved wrongly; replaced by `taskC_clean_raw` |

## Duplicates

| File(s) | Duplicate of |
|---|---|
| `arc-agi/ARC_LANDSCAPE.v` | `arc-agi/ARCLandscape.v`: identical except an 11-line comment (diffed) |
| Primitives of all 29 `ARC2_*.v` files (`Grid`, `grid_eqb`, flips, `transpose`, `Color10`, serialisation, `demo_lookup`, `bind_solver`, `run_task`) | `TDLean.ARC.Grid` |
| `ARC2_ComponentRules.v` Part 0 BFS | `ARC2_NAxisComponents.v` (verbatim) |
| `ARC2_TaskRunner.v` binding | `ARC2_SoundnessLifting.v` |
| Transform AST, `kleisli_full`, `task_morphism` in `TaskCategory`/`TaskConcat`/`TwoCategory` | each other (`ARC.TaskCategory`) |
| D₄ detector in Compositional/Corpus/Negative/Performance benchmarks | `ARC.Bench.detectGeo` |
| `KleisliSearch.v` `TF`, `TN`, `TI` | `ARC2_TriadicCategory.v` |
| `ARCLandscape.v inference_step` | `OrderTrick.v absorb` |
| `aimo3_symbol_geometry.v` `gap`, `pos_axis`, `bit_length` | `aimo3_roundtrip.v` |
| `HelixArithClosed.v` Part 0 | `NANDDoubleHelix.v` |
| `SignClass`, `SignVec`, `BioMorphism` in `bio_category_limits.v`, `bio_dirac_tower.v` | `bio_bioproto_category.v` |
| `Nucleotide`, `complement` in `bio_dirac_proofs.v`, `bio_genetic_code_functor.v` | `bio_nucleotide_spectral.v` |
| `ProteinPrime.v triadic_op`, `ArcSphereProjection.v phase_op`, `TriadicCategory.v tri_op` | `Symbols.Triangle.Sym3` |
| `HelixHigherOrder.v` prime filter | `Symbols.Primes.prime_mod_six` |

## Coverage table (all 55 files)

| File | Disposition |
|---|---|
| `biology/DrugDiscovery.v` | ported: `Biology.Drug` (Parameters as `Chem` fields; `derive_molecule_correct` inconsistent; `locate_pharmacophore` proved) |
| `biology/HelixArithClosed.v` | ported: `Biology.HelixArith` (5 false admits refuted, true versions) |
| `biology/HelixHigherOrder.v` | ported: `Biology.HelixArith` (2 admits proved; reflexivity lemmas not ported) |
| `biology/NANDDoubleHelix.v` | ported: `Biology.Helix` (trivial) |
| `biology/double_helix.v` | ported: `Biology.Helix` (inconsistent; repaired CRT form added) |
| `biology/ProteinPrime.v` | ported: `Biology.Protein` (numerology not ported) |
| `biology/dsm5.v` | ported: `Biology.Drug` (dsm5 section; clinical tables not ported) |
| `biology/bio_bioproto_category.v` | ported: `Biology.BioCategory` (2 admits proved; isomorphism invariant added) |
| `biology/bio_category_limits.v` | ported: `Biology.BioCategory` (admit proved; "neg(core) = interface" refuted) |
| `biology/bio_dirac_tower.v` | ported: `Biology.BioCategory` (`morphismStability_cases`, `tower_converges`) |
| `biology/bio_genetic_code_functor.v` | ported: `Biology.GeneticCode` (explicit codon table; wobble claims refuted) |
| `biology/bio_nucleotide_spectral.v` | ported: `Biology.GeneticCode` |
| `biology/bio_spectral_axioms.v` | ported: `Biology.Spectral` (4 axioms proved, 1 refuted: inconsistent) |
| `biology/bio_dirac_proofs.v` | ported: `Biology.Dirac` (9 admits: 3 proved, 6 refuted) |
| `arc-agi/ARC2_GeometricTransforms.v` | ported: `ARC.Grid` + `ARC.Geometry` |
| `arc-agi/ARC2_GeometricBenchmark.v` | ported: `ARC.GeometryBench` |
| `arc-agi/ARC2_FiberMorphisms.v` | ported: `ARC.Fiber` |
| `arc-agi/ARC2_FullHomomorphism.v` | ported: `ARC.Homomorphism` |
| `arc-agi/ColorGauge.v` | ported: `ARC.Gauge` (2 false admits refuted) |
| `arc-agi/ArcSphereProjection.v` | ported: `ARC.Sphere` (sign table; literal data) |
| `arc-agi/ARC2_Grammar.v` | ported: `ARC.Grammar` |
| `arc-agi/ARC2_ColorGrammar.v` | ported: `ARC.Grammar` |
| `arc-agi/ARC2_ComposeGrammar.v` | ported: `ARC.Grammar` |
| `arc-agi/ARC2_FunctionDerivation.v` | ported: `ARC.Derivation` (unread `SevenSymbol` slots not ported) |
| `arc-agi/ARC2_NAxisFunctionDerivation.v` | ported: `ARC.Derivation` |
| `arc-agi/ARC2_NAxisComponents.v` | ported: `ARC.Components` |
| `arc-agi/ARC2_ComponentRules.v` | ported: `ARC.ComponentRules` (BFS duplicate of NAxisComponents) |
| `arc-agi/ARC2_CategoricalStructure.v` | ported: `ARC.Categorical` |
| `arc-agi/ARC2_TaskCategory.v` | ported: `ARC.TaskCategory` |
| `arc-agi/ARC2_TaskConcat.v` | ported: `ARC.TaskCategory` |
| `arc-agi/ARC2_TwoCategory.v` | ported: `ARC.TwoCategory` |
| `arc-agi/ARC2_TriadicCategory.v` | ported: `ARC.Kleisli` |
| `arc-agi/ARC2_KleisliSearch.v` | ported: `ARC.Kleisli` |
| `arc-agi/ARC2_Benchmark.v` | ported: `ARC.Bench` (statistics literals not ported) |
| `arc-agi/ARC2_ComponentBenchmark.v` | ported: `ARC.Bench` |
| `arc-agi/ARC2_CompositionalBenchmark.v` | ported: `ARC.BenchCompositional` |
| `arc-agi/ARC2_CorpusBenchmark.v` | ported: `ARC.BenchCompositional` (shape-count literals not ported) |
| `arc-agi/ARC2_MixedBenchmark.v` | ported: `ARC.BenchCompositional` |
| `arc-agi/ARC2_NegativeBenchmark.v` | ported: `ARC.Bench` (totality theorems vacuous) |
| `arc-agi/ARC2_PerformanceBenchmark.v` | ported: `ARC.Bench` (timing table and cost definitions: data, not ported) |
| `arc-agi/ARC2_SolverSoundness.v` | ported: `ARC.Soundness` |
| `arc-agi/ARC2_SoundnessLifting.v` | ported: `ARC.Lifting` |
| `arc-agi/ARC2_IntegratedSolver.v` | ported: `ARC.Integrated` |
| `arc-agi/ARC2_TaskReader.v` | ported: `ARC.Reader` |
| `arc-agi/ARC2_TaskRunner.v` | ported: `ARC.Lifting` + `ARC.Integrated.output_out_of_range` |
| `arc-agi/ARCLandscape.v` | ported: `ARC.Landscape` (trivial) |
| `arc-agi/ARC_LANDSCAPE.v` | duplicate of `ARCLandscape.v` |
| `arc-agi/ARC_AGI_GHS.v` | ported: `ARC.GHSBridge` (2 inconsistent axioms refuted) |
| `arc-agi/ARC_SemiprimeFactorization.v` | ported: `ARC.Semiprime` |
| `arc-agi/OrderTrick.v` | ported: `ARC.Landscape` |
| `arc-agi/agi_bench.v` | ported: `ARC.GHSBridge` (witness axioms false in the set model) |
| `arc-agi/aimo3_roundtrip.v` | ported: `ARC.AIMO` |
| `arc-agi/aimo3_symbol_geometry.v` | ported: `ARC.AIMO` |
| `arc-agi/arc_6period.v` | ported: `ARC.Period6` (Parameters as `PhaseRules`) |
| `arc-agi/fredholm_arc.v` | ported: `ARC.Fredholm` (21 axioms dispositioned) |

**Totals:** 54 files have ported content and 1 is a duplicate (`ARC_LANDSCAPE.v`). No file is left unported.

## Open, worth doing later

- `count_to_color` invariance under `transpose` for all grids (only the literal is proved; flips and `rotate_180` are general).
- Coinductive `MapOperator`: whether `zero_witness` is consistent in Rocq with genuine coinductives (it is false in the set model).
- A BFS sufficiency theorem: with enough fuel `component_at` returns the whole connected component (only soundness is proved).
- The provenance of the "real ARC data" grid `007bbfb7` was not re-fetched.

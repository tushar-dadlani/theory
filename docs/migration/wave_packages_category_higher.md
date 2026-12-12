# Migration wave: `packages/`, `category-topos/`, `05-higher-symbols/`

Write-up in the format of `lean/LEDGER.md` §3.4, to be folded into the LEDGER.

Modules:
- `lean/TDLean/Packages/{GHS,DIM,Stratum}`
- `lean/TDLean/Category/{Lawvere,Cylindric,FormalTower}`
- `lean/TDLean/Symbols/{HigherTables,HigherCounts,TheoryTower}`

Guards are in `lean/TDLean/Audit/{PackagesWave1,CategoryWave1,SymbolsWave3}.lean`. There are 97 headlines:

| Axioms | Count |
|---|---:|
| none | 23 |
| `[Quot.sound]` | 1 |
| `[propext]` | 21 |
| `[propext, Quot.sound]` | 14 |
| L1 `[propext, Classical.choice, Quot.sound]` | 38 |

Each area has an overview README (`TDLean/{Packages,Category}/README.md`, `TDLean/Symbols/README.md` §Wave 2).

All 60 `.v` files were surveyed by reading the Rocq source. Every finding below was re-checked against the source. Each false or inconsistent statement is refuted by a named Lean theorem, so the computation is done by the kernel.

No Rocq `Axiom`, `Parameter` or `Admitted` became a Lean `axiom` or `sorry`. Each one is handled in one of three ways:
- proved;
- refuted;
- or carried as an explicit hypothesis of the theorem that uses it.

The DIM crypto interface is the main example of the third case.

## Headline findings

**1. None of the three directories contains the mathematics its names cite.**
- `category-topos/` never instantiates a category, functor, limit or topos.
  - The `Category` record in `CategoryInterval.v` is never inhabited.
  - The "categories" of `FormalCategory.v` and `ComputationCategory.v` are the monoid of functions on one type.
  - "Ω" is always `Prop` plus funext and propext.
  - No pullback square is ever stated.
- `packages/GHS/RiemannHypothesis.v` counts the fibres of a seven-letter squaring table.
- `packages/GHS/Core.v`'s `Axiom GHS_MetaTheorem` is called "the central conjecture of GHS … [which] implies all millennium problems". It is a **theorem**: the trivial triple (identity bridge, constant geodesic) witnesses it, so it implies nothing (`GHS.ghs_metaTheorem`).
- `05-higher-symbols/` is composition tables on 5 and 7 letters, plus arithmetic checked by `reflexivity`. There is no 9-symbol type: "9" is a sum of literals.

**2. Eleven inconsistent contexts.** Each one proves `False` in Rocq. Seven are axiom sets and four are false `Admitted` closed statements:
- `FormalCategory.v:239` `godel_sentence`
- the `G` axioms at `Limit.v:306–315`
- `dim_snark_threshold.v:68`
- `dim_hash_safety.v:58` together with `collision_resistant` (under choice)
- `L6_InitVerification.v:266`
- `RecursiveResolutionTower.v:254` (`0 = 1` in ℕ)
- `Layers.v:159`
- `TheoryTower.v:412` (with the file's own `ClassicalDescription` import)
- `triadic_predicate_algebra.v:84/89`
- `SelfReferentialTopos.v:350/496`
- `SOL.v:101`

**3. The honest mathematics, much of it absent in Rocq:**
- Lawvere's fixed-point theorem.
- The two-dimensional cylindric algebra `Set (U × U)`.
- No element of a nontrivial Heyting algebra is its own negation. Hence none of the three-valued "Ω"s is a truth-value object.
- BFT quorum intersection, strengthened to `> |V|/3`.
- The closed form of `SelfSimilarRays`' iteration.
- Pell's identity for the √2 convergents.
- The three monoids with zero on three elements, which is the content of "L3 is forced".

## Verdict table

| Lean | Coq oracle | Verdict | Note |
|---|---|---|---|
| `Packages.GHS.ghs_metaTheorem` | `packages/GHS/Core.v:277 Axiom GHS_MetaTheorem` | **strengthened** | The axiom is provable: `F(N+1) := F(N)`, identity bridge, constant geodesic. Since the records constrain nothing, it is vacuous. |
| `GHS.unitPerturbation_false` | `Core.v:145 UnitPerturbation` (Admitted) | **corrected** | The obligation `t ∈ [0,1] → t + ε ∈ [0,1]` fails at `t = 1`. |
| `GHS.affine_conj` | `InvolutionEquivalence.v:301 affine_isomorphic_to_canonical` | **absent-in-Coq** | Rocq's `affine_inv_space c` is *defined* as the canonical space, so its isomorphism is the identity. Here `t ↦ ct` conjugates `1 − t` to `c − x` and maps `[0,1]` onto `[0,c]`. |
| `GHS.selfDual_*`, `lens_conj`, `fixed_point_preserved` | `InvolutionEquivalence.v` T1–T4, T7, master theorem | **confirmed** | `fixed_point_preserved` is mathlib's `Function.Semiconj.mapsTo_fixedPoints`. `all_problems_isomorphic` is not ported: `problem_involution _ := canonical_inv`. |
| `GHS.inverseZero_iff`, `fibre_cards` | `RiemannHypothesis.v:454 RH_symbolic`, `:472 RIEMANN_HYPOTHESIS_SYMBOLIC` | **confirmed-but-trivial** | The fibre count of `s ↦ s∘s`; no relation to ζ. `:342 no_off_axis_zeros` was `Abort`ed because it is false. |
| `GHS.gForward_eq_mul` | `RiemannHypothesis.v` capstone item 8 | **confirmed** | The table `({0,±1}, ×)`. |
| `GHS.compose7_not_assoc` | `RiemannHypothesis.v : sym7_compose` | **absent-in-Coq** | 44 non-associative triples; `I_in` is not an identity. |
| `GHS.zone_partition`, `shared_observer_shared_cause` | `Triple.v:111, :121, :171` | **confirmed-but-trivial** | Trichotomy on ℚ. |
| `Packages.DIM.snark_signer_anonymity_false` | `dim_snark_threshold.v:68` | **corrected** (inconsistent) | At policy `(0, [])`, `fun _ => []` satisfies the body. |
| `DIM.snark_no_keypair` | `dim_snark_threshold.v:57, :80` | **corrected** (degenerate) | Soundness + completeness ⊢ no key pair exists. |
| `DIM.preimage_hard_inconsistent` | `dim_hash_safety.v:58, :98`; `dim_crypto.v:41` | **corrected** (inconsistent) | An injection from an inhabited type has a left inverse. |
| `DIM.signature_axioms_degenerate` | `dim_crypto.v:30–48` | **corrected** (degenerate) | `sign_unforgeable` says "fails unless EVERY key matches", so there is at most one private key. |
| `DIM.binding_not_derivable` | 7 Admitted (see the list below) | **corrected** (underivable) | Counter-model: `Verify ≡ true`, one key. |
| `DIM.quorum_intersection`, `quorum_honest_overlap` | `dim_consensus.v:168 quorum_overlap`, `bft_safety` | **strengthened** | `3|s∩t| > |V|`; an honest validator is shared when `3|F| ≤ |V|`. No crypto axioms are used. |
| `DIM.finite_key_choice` | `dim_consensus.v:369 Axiom` | **strengthened** | Proved by induction. |
| `DIM.cas_has_preimage` | `dim_cas_compute.v:105 Axiom` | **strengthened** | Follows from `cas_retrieve_correct`. |
| `DIM.caps_never_grow`, `chain_length_bounded` | `dim_complexity.v:189, :140`; `dim_theorems.v:206` | **confirmed** | Stated over `List.IsChain`. |
| `Packages.Stratum.stratum_basics` | `StratumTypes.v` (10 lemmas) | **confirmed-but-trivial** | |
| `Stratum.complete_system` | `StratumTypes.v:200 has_godel_sentence` | **absent-in-Coq** | Independent of the record: a complete, consistent system exists. The package has no incompleteness theorem. |
| `Stratum.preservation_false` | `StratumCore.v` banner "type soundness"; `Reduces`, `HasType` | **corrected** | `RedBeta` has no substitution: `(λx:ℕ. x) 5 ↦ x`, which is untypeable. |
| `Category.Lawvere.lawvere_fixed_point`, `lawvere_no_surjection`, `cantor`, `not_ne_self`, `no_equiv_pred` | `CategoryInterval.v:144, :160, :183, :200, :230`; `SelfReferentialTopos.v:290, :303, :320` | **confirmed** | In general form. The pinned mathlib has no Lawvere theorem. |
| `Lawvere.compl_ne_self`, `om_not_not_heyting` | `TriadicToposArithmetic.v:123` "IS a topos subobject classifier" | **corrected** | `om_not` fixes a point, so it is the negation of no nontrivial Heyting algebra. |
| `Lawvere.absorption_false` | `triadic_predicate_algebra.v:84, :89` (Admitted) | **corrected** | Fails at `(N, I)` and at `(I, N)`. |
| `Lawvere.meet_join_are_max`, `bihom_count` | `triadic_predicate_algebra.v` lattice laws; header "exactly 3 endomorphisms" | **corrected** | `meet` and `join` are `max` on two different chains. There are 6 bi-homomorphisms, not 3. |
| `Lawvere.map_is_endo_false`, `fwd_bwd_cancel_false` | `SelfReferentialTopos.v:350, :496, :581` (Admitted, and the capstone) | **corrected** | Both fail at `s = Map`. `comp7` is not associative. |
| `Lawvere.wheel_thirty` | `TriadicToposArithmetic.v : euler_phi_30` | **absent-in-Coq** | `φ(30) = 8`; the units mod 30 are the wheel; every prime `> 5` lies on it. Rocq checks only a literal list. |
| `Lawvere.ratPhase_seven` | `TriadicToposArithmetic.v : rat_phase` | **corrected** | `1/7` repeats yet gets the "exact" phase. |
| `Category.Cylindric.cylindric_axioms` | `CylindricAlgebra.v` C1–C4, C7, `build_witness` | **strengthened** | `Set (U × U)` is a CA₂ for any `U`. Rocq has only the bounded fragment. |
| `Cylindric.bounded_C2_false` | `CylindricAlgebra.v:15` header "C0–C7 hold" | **corrected** | `C2` fails off the grid: `C = 1`, `P = (c = 1)`, cell `(0,1)`. |
| `Cylindric.d4_compose_not_assoc`, `rot90_moves_diagonal` | `CategoryExtension.v:177 d4_compose`; header "group structure", "D₄ acts by automorphisms" | **corrected** | |
| `Cylindric.transpose_swaps` | `CategoryExtension.v : reflD_involution` | **absent-in-Coq** | The transpose fixes `d01` and swaps `c0` and `c1`. |
| `Cylindric.pullback_c1_naturality` | `CategoryExtension.v:127` (Admitted) | **strengthened** | Proved (pigeonhole on `[0, C)`). |
| `Cylindric.bridge_completeness` | `SecondOrderExtension.v:308` (Admitted) | **strengthened** | Proved without the distinctness and length hypotheses. |
| `Category.FormalTower.godel_sentence_inconsistent` | `FormalCategory.v:239 Axiom godel_sentence` | **corrected** (inconsistent) | Take `S' := S`. `GodelianOne` is self-referential. |
| `FormalTower.finite_kernel_halts`, `coq_is_self_referential` | `FormalCategory.v:312, :285` (Axioms) | **strengthened** | The tower step empties the kernel. |
| `FormalTower.limit_axioms_inconsistent` | `Limit.v:306–315` | **corrected** (inconsistent) | A non-term `G < 1` is not a cluster value of `n/(n+1)`. |
| `FormalTower.F_level_facts` | `Limit2.v:363 layers_to_infinity` | **confirmed-but-trivial** | |
| `FormalTower.diff_laws_derivable`, `tower_monotone` | `DiffFunctor.v:73, :80, :86, :117` (Axioms) | **strengthened** | Derivable from `:63`, `:67` (and `And.left`). |
| `FormalTower.sound_diffs_trivial` | `DiffFunctor.v:160 sound_diff_preserves_layer` | **corrected** (degenerate) | Every in-span diff acts as the identity. |
| `FormalTower.confirmed_iff_explains_false` | `SOL.v:101` (Admitted) | **corrected** | `test_hypothesis` is the constant `Confirmed`. |
| `FormalTower.unanimous_agreement` | `CapsuleCorrespondence.v:149` (Admitted) | **strengthened** | Proved. |
| `Symbols.HigherTables.compose5_facts` | `SelfSimilarTower.v:74, :200, :208` and "at every level" | **confirmed-but-trivial** | The levels are the same table (`Sym5_L1 := Sym5`). |
| `HigherTables.L5_missing_F_out_false`, `two_sided_zero_unique` | `full_9sym_invariant.v:61` (Admitted) | **corrected** | False at `s = Y`. The true statement is that a two-sided zero is unique. |
| `HigherTables.three_element_monoids`, `gForward_eq_tbl` | `Sym9_*.v:78 L3_flat`, `ODD_TOWER_FORCED` | **absent-in-Coq** | There are exactly three tables with 0 absorbing and 1 neutral (`a² ∈ {0, 1, a}`), all of them commutative monoids. |
| `HigherTables.embed5to7_not_hom`, `l5_to_l7_not_hom` | `SevenSymbolBridge.v` Part 4; `full_9sym_invariant.v` title | **corrected** | Neither "embedding" is a homomorphism. |
| `HigherTables.sum_image_involution`, `energy_balanced` | `top_down_tower.v:86 L9_constrains_L8`, `L9_total` | **absent-in-Coq** (general form) | |
| `HigherTables.diag7_not_equivariant` | `top_down_tower.v : diag7, phi` | **absent-in-Coq** | |
| `HigherTables.pyramid_lines_not_fano` | `PyramidFanoFixed.v` banner and conclusion | **corrected** | One pair of points lies on two lines and another pair on none. |
| `HigherTables.faceMap_involution` | `PyramidFanoFixed.v:118, :125` | **confirmed-but-trivial** | |
| `HigherTables.gaussian_swap` | `SevenSymbolInvariant.v:200, :655 gi_conj` | **corrected** | Conjugation does not swap Re and Im, and `gi_conj` is the identity. The swap is `z ↦ i·z̄`. |
| `Symbols.HigherCounts.simStep_iterate` | `SelfSimilarRays.v` (`master_equation`, recurrences) | **absent-in-Coq** | The iteration is never connected to its formulas in Rocq. |
| `HigherCounts.banner_live_false` | `SelfSimilarRays.v:36` banner | **corrected** | |
| `HigherCounts.base_dist_fibres` | `SelfSimilarRays.v : base_dist` | **absent-in-Coq** | `(1,2,2,2)` is the fibre count of `F₂³∖0 → F₂²`. |
| `HigherCounts.sqrt2_convergent_3_false` | `RecursiveResolutionTower.v:254` (Admitted) | **corrected** (inconsistent) | The statement is `0 = 1` in ℕ. |
| `HigherCounts.sqrt2_pell` | `RecursiveResolutionTower.v : convergent`, `sqrt2_convergent_*` | **absent-in-Coq** | `pₙ² − 2qₙ² = (−1)ⁿ⁺¹`. Rocq's `convergent` is wrong. |
| `HigherCounts.euclidGcd_eq_gcd` | `RecursiveResolutionTower.v:177 euclid_gcd_correct` | **confirmed** | |
| `HigherCounts.hopf_uniqueness_false`, `uniqueness_of_hopf_coord_false` | `Layers.v:159` (Admitted) | **corrected** (inconsistent) | Still false with continuity, strict monotonicity, `f 0 = 0` and `f 1 = 1`. |
| `HigherCounts.founding_axioms_inconsistent` | `L6_InitVerification.v:266 Axiom` | **corrected** (inconsistent) | `well_formed_decidable` (`:204`) is a decidable conjunction and needs no admit. |
| `HigherCounts.axis_equiv` | `AxisSymbolCounts.v:251–290` | **absent-in-Coq** | `Sym90 ⊕ Sym45 ≃ Sym0`. |
| `HigherCounts.div45_identity` | `AxisSymbolCounts.v:153 diagonal_mutual_inverse` | **confirmed-but-trivial** | Misnamed: `fwd` is the identity. |
| `HigherCounts.leafSum_four`, `leafSum_mod_three` | `n_to_m_symbols.v:163` "KEY THEOREM" (comment) | **corrected** | False at `N = 4`; true mod 3. |
| `HigherCounts.rot_id_not_unit` | `ExtraTurnLevel.v : rot_id, compose_rot` | **corrected** | |
| `HigherCounts.second_difference` | `PredicateExtractTower.v:348 curvature_positive`, `:293 tangent_negative` | **confirmed** | |
| `Symbols.TheoryTower.extension_extends`, `depthLt_strict_total` | `TheoryTower.v:388, :398`, depth order lemmas | **confirmed** | |
| `TheoryTower.still_incomplete_false`, `extension_complete` | `TheoryTower.v:412` (Admitted) | **corrected** (inconsistent with `ClassicalDescription`) | The Gödel extension is complete. |
| `TheoryTower.embedding_respects_depth_false` | `TheoryTower.v:348` ("Theorem 3: Full", a Definition) | **corrected** | |
| `TheoryTower.functor_faithful_vacuous` | `TheoryTower.v:331 functor_faithful` | **confirmed-but-trivial** (vacuous) | One hypothesis is `False`. |
| `TheoryTower.substrate_capacity_empty` | `TheoryTower.v:95 SubstrateCapacity` | **corrected** | Uninhabited at every depth past 0. |

**Verdict counts (68 rows):**

| Verdict | Count |
|---|---:|
| confirmed | 9 |
| confirmed-but-trivial | 9 |
| strengthened | 13 |
| corrected | 29 |
| absent-in-Coq | 13 |

Of the 29 corrected rows, 13 record an inconsistent or degenerate axiom set, or an Admitted lemma that is false.

The 7 signature-binding Admitted lemmas covered by `DIM.binding_not_derivable` are:
- `dim_consensus.v:196, :228`
- `dim_cas_compute.v:150, :302`
- `dim_reproducibility.v:152`
- `dim_arith.v:168`
- `dim_training.v:259`

## Inconsistent axiom sets found (each proves `False` in its Rocq file)

1. `category-topos/FormalCategory.v:239 Axiom godel_sentence`. Refuted with `S' := S` at `GodelianOne`.
2. `category-topos/Limit.v:307, :311, :315`: `G_in_01`, `G_is_limit` and `G_not_formal`, for `F_level n = 1 − 1/(n+1)`.
3. `packages/DIM/dim_snark_threshold.v:68 snark_signer_anonymity`. It refutes itself at policy `(0, [])`.
4. `packages/DIM/dim_hash_safety.v:58 hash_preimage_hard` (and `:98`), together with `dim_crypto.v:41 collision_resistant` and `Parameter default_data`. Inconsistent under choice; `dim_consensus.v` imports it.
5. `05-higher-symbols/L6_InitVerification.v:266 founding_axioms_unprovable`.
6. False closed `Admitted` statements:
   - `RecursiveResolutionTower.v:254` (`0 = 1`)
   - `Layers.v:159`
   - `TheoryTower.v:412` (with the imported `ClassicalDescription`)
   - `triadic_predicate_algebra.v:84, :89`
   - `SelfReferentialTopos.v:350, :496`
   - `SOL.v:101`
   - `full_9sym_invariant.v:61`

Degenerate but consistent:
- `dim_crypto.v` signature axioms: at most one private key.
- `dim_snark_threshold.v` soundness + completeness: no key pair at all.
- `DiffFunctor.v:160`: sound diffs are identities.
- `dim_hash_safety.v:119 sign_quantum_warning`: derives `¬ quantum_capable`.

## Not ported, with reasons (re-checked by hand or by computation)

**Vacuous or definitional**
- GHS `all_problems_isomorphic` and `affine_isomorphic_to_canonical`: identity isomorphisms by definition.
- `SelfSimilarTower.v`: the "at every level n" theorems, `tower_step_map := id`, `tower_is_self_similar` (`x = x`).
- `SevenSymbolInvariant.v`: `gi_conj`, `map_dim` and `tower7_step` are all `id`.
- `SevenSymbolBridge.v:164 F_absorbs_in`: its disjunction lists every constructor.
- `Sym9_*.v`: `L1_forces_question`, `L5_domain_codomain_collapse`.
- `full_9sym_invariant.v`: `Map_is_symbol`, `L5F_count` (`7 = 7`).
- `UniversalSearch_L10.v`: `RH_in_closed_system`, a case check of a 3-valued tag map.
- `PredicateExtractTower.v`: the tower part. Its kernel is `fun _ => False` (`RiemannContradictions.v:126`).
- `L6_InitVerification.v`: `axiom_inheritance_sound` (`x ≥ x`), `init_idempotent` (`P ↔ P`).
- `ToposProver.v`: `pullback := id`, and every RH/Goldbach/P≠NP item is hypothesis → hypothesis.
- `NIF_UniversalFunctor.v`: `F_is_terminal` (a constant witness), and `table_not_commutative`, which is misnamed because the table is commutative.
- `UnifiedMonad.v`: the reader monad at one type with laws by `rfl`; mathlib's reader monad covers it. Its "join = And" is not the monad join.
- `ComputationCategory.v`: the End monoid. `verification_is_polynomial` concludes `True`.
- `SOL.v:158`, `:298`, `:314`: provable or concluding `True`; there is no mathematics.
- DIM: `verification_terminates` (T5: `VCB_base` relates arbitrary pairs), `tok_structural_anonymity` (`∃ c, x = c`), `training_cross_operator_reproducible` (`x = x`), and the foldl replay lemmas (T25/T29/T30/T34/T37; congruence of a Coq function). Most other DIM theorems are a projection or an axiom instance.

**Literal checks**
- `AxisSymbolCounts.v`: counts 3, 2, 5 and the primorial checks (already LEDGER §3.4).
- `OddTower` / `Sym9` numerology: `6 < 7`, `9 > 8`, energies summing to 9.
- `TriadicToposArithmetic.master_235_topos`.
- `SelfReferentialTopos`: `3 + 1 + 3 = 7`, `28·3 = 84`.
- `minimal_perturbation`, `triadic_minimum_is_3` (`3 = 3`).
- DIM cost lemmas (every cost is the literal 1).

**Consistent but vacuous Parameters and axioms**
- `Layers.v` / `Layers2.v` `poincare_perelman` over opaque `Manifold3` predicates.
- `Layers2.v:457 completeness_bounds`, `:460 godel_barrier` (redundant) and `:524 deeper_stronger` (provable from `:457`).
- The remaining DIM interface axioms (encoder injectivity, `cas_soundness`, `compute_is_default_mode`, the divergence axioms). They are honest interface hypotheses about opaque parameters, with no theorem worth stating beyond the ones above.
- `dim_training.v`: `Float32` and `Float64` both map to `GP_FP32`, so `compute_arith Float32 = compute_arith Float64` is derivable. This is a modelling bug, not an inconsistency.

**Unprovable, not refutable**
- `dim_consensus.v:405 quorum_cert_is_threshold` (Admitted): `VerifyThreshold` is an uninterpreted `Parameter`, and the proof sketch cites `threshold_liveness`, which exists nowhere.

**Physics and Millennium vocabulary, misnamed**
- `Layers.v` / `Layers2.v` RH, BSD and YM layers: two definitions that are both `1 − s`, `2π/2 = π`, `(1 − c) + (c − ½) = ½`.
- The golden-ratio facts are in mathlib (`goldenRatio`).
- `ExtraTurnLevel.v` "Spin(2)": `S¹ × ℤ/2` is disconnected.

## Wrong banners

| File | Claim | Fact |
|---|---|---|
| `SelfReferentialTopos.v` | "ZERO Admitted" | 3 Admitted |
| `full_9sym_invariant.v` | "Zero Admitted" | 1 Admitted |
| `TheoryTower.v:18` | "0 Admitted" | Contradicts its own `:24` |
| `RecursiveResolutionTower.v` | "ALL THEOREMS CLOSED" | `:254` is Admitted |
| `CapsuleCorrespondence.v` | "0 axioms beyond Stdlib" | 1 Admitted |
| `FormalCategory.v` | "the only axiom" | 3 axioms |
| `StratumCore.v` | "Parameters: 0" and "type soundness" | `#[local] Parameter G`; preservation is false |
| `dim_cas_compute.v` | `operation_sign_valid` is "provable, no axiom needed" | It is unprovable |
| `dim_training.v` | "7 axioms" | 8 axioms |
| `Layers.v:560` | Inventory lists a nonexistent admit | — |
| `SelfSimilarTower.v` | "Algebra type = 𝕆" | 5 idempotents; the octonions have 2 |

## Duplicates

| File(s) | Duplicate of |
|---|---|
| `Sym9_derived_invariant.v`, `Sym9_global_invariant.v` | Each other: byte-identical, both in `_CoqProject` |
| `OddTower.v` | Existing Lean `TDLean/Spectral/OddTower.lean` |
| `packages/Stratum/TowerConstruction.v` | Existing Lean `TDLean/Spectral/TowerConstruction.lean` |
| `ComputationCategory.v` | Re-inlines `TowerConstruction.v` |
| `Limit2.v` | `Limit.v` without the inconsistent axioms |
| `Layers.v` | Near-duplicate of `Layers2.v` |
| `compose5` | Copied 3 times |
| `sym7_compose` | Copied 3 times; conflicts with `full_9sym`'s `compose7` in 23 of 49 entries |
| The sign monoid (`dim_compose`, `field_op`, `tri`, `heyting`, NIF `field_op`) | `Symbols.Triangle.Sym3` |
| `field_full`, `sym3_of_color` | `Symbols.Triangle.Sym3.classify` |
| `caps_never_grow` | `delegation_safety` |
| `SK1` | `SK4` |
| `hash_quantum_preimage_hard` | `hash_preimage_hard` |

## Coverage table (all 60 files)

| File | Disposition |
|---|---|
| `packages/GHS/Core.v` | ported: `Packages.GHS` (meta-theorem proved, UnitPerturbation refuted) |
| `packages/GHS/InvolutionEquivalence.v` | ported: `Packages.GHS` |
| `packages/GHS/RiemannHypothesis.v` | ported: `Packages.GHS` |
| `packages/GHS/Triple.v` | ported: `Packages.GHS` (trivial) |
| `packages/DIM/dim_types.v` | not ported: Parameters only; the types are the hypotheses' binders in `Packages.DIM` |
| `packages/DIM/dim_crypto.v` | ported: `Packages.DIM` (degenerate signature axioms; `collision_resistant` as a hypothesis) |
| `packages/DIM/dim_capability.v` | ported: `Packages.DIM.caps_never_grow` (the rest are definitions) |
| `packages/DIM/dim_complexity.v` | ported: `Packages.DIM` (chains); cost literals not ported |
| `packages/DIM/dim_theorems.v` | ported: `Packages.DIM` (T3); T1/T2/T4 restate axioms; T5 vacuous |
| `packages/DIM/dim_anon_counter.v` | not ported: projections, `∃ c, x = c`. `anon_chain_bound` is the `List.IsChain` pattern of `chain_length_bounded` |
| `packages/DIM/dim_cas_abstract.v` | not ported: Module Type with one injectivity axiom; trivial instances |
| `packages/DIM/dim_hash_safety.v` | ported: `Packages.DIM.preimage_hard_inconsistent` |
| `packages/DIM/dim_consensus.v` | ported: `Packages.DIM` (quorum intersection, `finite_key_choice`, binding admits) |
| `packages/DIM/dim_snark_threshold.v` | ported: `Packages.DIM` (two refutations) |
| `packages/DIM/dim_cas_compute.v` | ported: `Packages.DIM.cas_has_preimage`, binding admits |
| `packages/DIM/dim_reproducibility.v` | ported: binding admit only; foldl replay is congruence |
| `packages/DIM/dim_arith.v` | ported: binding admit only; the rest restates axioms or is foldl |
| `packages/DIM/dim_training.v` | ported: binding admit only; modelling bug recorded above |
| `packages/Stratum/StratumTypes.v` | ported: `Packages.Stratum` |
| `packages/Stratum/StratumCore.v` | ported: `Packages.Stratum.preservation_false` |
| `packages/Stratum/TowerConstruction.v` | duplicate: already `TDLean/Spectral/TowerConstruction.lean` |
| `category-topos/CapsuleCorrespondence.v` | ported: `Category.FormalTower.unanimous_agreement`; the CRT is never stated and is already in Lean |
| `category-topos/CategoryExtension.v` | ported: `Category.Cylindric` |
| `category-topos/CategoryInterval.v` | ported: `Category.Lawvere` |
| `category-topos/ComputationCategory.v` | not ported: End monoid; re-inlines TowerConstruction; P/NP vocabulary only |
| `category-topos/CylindricAlgebra.v` | ported: `Category.Cylindric` |
| `category-topos/DiffFunctor.v` | ported: `Category.FormalTower` |
| `category-topos/FormalCategory.v` | ported: `Category.FormalTower` |
| `category-topos/Limit.v` | ported: `Category.FormalTower.limit_axioms_inconsistent` |
| `category-topos/Limit2.v` | ported: `Category.FormalTower.F_level_facts` (near-duplicate of Limit.v) |
| `category-topos/NIF_UniversalFunctor.v` | not ported: the sign table again (`Symbols.Triangle`); role tags; vacuous `F_is_terminal` |
| `category-topos/ParallelTypeDeriver.v` | not ported: `Nat.div_add_mod` and the sign table |
| `category-topos/PredicateAlgebra.v` | not ported: the Boolean algebra `Set ℝ` (mathlib); re-declares `classic` |
| `category-topos/SOL.v` | ported: `Category.FormalTower.confirmed_iff_explains_false`; the rest is not mathematics |
| `category-topos/SecondOrderExtension.v` | ported: `Category.Cylindric.bridge_completeness` (the rest is definitional: `Comprehension := id`) |
| `category-topos/SelfReferentialTopos.v` | ported: `Category.Lawvere` |
| `category-topos/ToposProver.v` | not ported: `pullback := id`; hypothesis restatements over Section variables |
| `category-topos/TriadicToposArithmetic.v` | ported: `Category.Lawvere` (Ω refutation, wheel, `rat_phase`) |
| `category-topos/UnifiedMonad.v` | not ported: reader monad at one type (mathlib); "join = And" false as a claim |
| `category-topos/triadic_predicate_algebra.v` | ported: `Category.Lawvere` |
| `05-higher-symbols/AxisSymbolCounts.v` | ported: `Symbols.HigherCounts` (`axis_equiv`, `div45_identity`); literals not ported |
| `05-higher-symbols/ExtraTurnLevel.v` | ported: `Symbols.HigherCounts.rot_id_not_unit` (the rest is constructor discrimination) |
| `05-higher-symbols/L6_InitVerification.v` | ported: `Symbols.HigherCounts.founding_axioms_inconsistent` (otherwise no mathematics) |
| `05-higher-symbols/Layers.v` | ported: `Symbols.HigherCounts.hopf_uniqueness_false`; RH/BSD layers definitional |
| `05-higher-symbols/Layers2.v` | not ported: near-duplicate of Layers.v without the false admit; vacuous Parameters; golden ratio in mathlib |
| `05-higher-symbols/OddTower.v` | duplicate: already `TDLean/Spectral/OddTower.lean` |
| `05-higher-symbols/PredicateExtractTower.v` | ported: `Symbols.HigherCounts.second_difference`; tower part vacuous |
| `05-higher-symbols/PyramidFanoFixed.v` | ported: `Symbols.HigherTables` |
| `05-higher-symbols/RecursiveResolutionTower.v` | ported: `Symbols.HigherCounts` |
| `05-higher-symbols/SelfSimilarRays.v` | ported: `Symbols.HigherCounts` |
| `05-higher-symbols/SelfSimilarTower.v` | ported: `Symbols.HigherTables.compose5_facts` |
| `05-higher-symbols/SevenSymbolBridge.v` | ported: `Symbols.HigherTables.embed5to7_not_hom` |
| `05-higher-symbols/SevenSymbolInvariant.v` | ported: `Symbols.HigherTables.gaussian_swap`; sign table duplicate |
| `05-higher-symbols/Sym9_derived_invariant.v` | ported: `Symbols.HigherTables.three_element_monoids` |
| `05-higher-symbols/Sym9_global_invariant.v` | duplicate: byte-identical to `Sym9_derived_invariant.v` |
| `05-higher-symbols/TheoryTower.v` | ported: `Symbols.TheoryTower` |
| `05-higher-symbols/UniversalSearch_L10.v` | not ported: duplicates of `Symbols.Triangle` (`classify`, period 6, sign table) plus literals |
| `05-higher-symbols/full_9sym_invariant.v` | ported: `Symbols.HigherTables` (`L5_missing_F_out_false`, `l5_to_l7_not_hom`) |
| `05-higher-symbols/n_to_m_symbols.v` | ported: `Symbols.HigherCounts` (halving tree); list lemmas are `List.sum_append`, `Nat.div_add_mod` |
| `05-higher-symbols/top_down_tower.v` | ported: `Symbols.HigherTables` |

**Totals:** 45 files have ported content, 12 are not ported with a reason, and 3 are duplicates (`TowerConstruction.v`, `OddTower.v`, `Sym9_global_invariant.v`).

## Open, worth doing later

- A `HasClassifier (Type u)` instance with `Ω = ULift Prop`. This would be the honest version of every "Ω = Prop" claim; the pinned mathlib has none.
- The structural form of the PyramidFano correction. Every involutory collineation of PG(2,2) fixes 3 points, so no Fano plane on those labels has `face_map` as a collineation. This is checked by computation (all 30 labelled planes) but not yet proved in Lean.
- The Lamé bound for `euclid_gcd`.

# Migration wave: `ai-ml/`, `physics/`, `cascade/`, `experiments/plddt_spectral/coq/`

Write-up in the format of `lean/LEDGER.md` §3.4, to be folded into the LEDGER.

**Modules** (22, 4887 lines before the guards):
- `lean/TDLean/AIML/{Transformer,TransformerTemporal,Codec,Language,SAT3,SAT3Operations,SAT3English,ComputerIso,ComputerBalanced,ComputerCodeGen,Agents,AgentsProofLimits,Memory,Learning,LearningDiamond}`
- `lean/TDLean/Physics/{Tables,Resonance,ThreeBody}`
- `lean/TDLean/Cascade/{Tower,Observable}`
- `lean/TDLean/Experiments/{PLDDT,Gershgorin}`

Each area has an overview README (`TDLean/{AIML,Physics,Cascade,Experiments}/README.md`).

**Guards** are in `lean/TDLean/Audit/{AIMLWave1,PhysicsWave1,CascadeWave1,ExperimentsWave1}.lean`. There are 243 headlines, all at L1 or better:

| Axioms | Count |
|---|---:|
| none | 39 |
| `[propext]` | 39 |
| `[propext, Quot.sound]` | 55 |
| `[Classical.choice]` | 1 |
| L1 `[propext, Classical.choice, Quot.sound]` | 109 |

The four guard files import together with `Audit.{FoundationsWave1,CategoryWave1,SynthesisWave1,PackagesWave1}` without a name clash (checked with a scratch file and `lake env lean`). `scripts/check_sorry.sh` is clean.

All 42 `.v` files were surveyed by reading the Rocq source. Every finding below was re-checked against the source, and each false or inconsistent statement is refuted by a named Lean theorem, so the kernel does the computation.

No Rocq `Axiom`, `Parameter` or `Admitted` became a Lean `axiom` or `sorry`. Each one is handled in one of these ways:
- proved;
- refuted;
- carried as an explicit hypothesis of the theorem that uses it (for example the two `SpectralAlgebra` axioms of `AgentInvariant.v`, and IEEE-754 non-associativity in `llm_temporal_inversion.v`);
- or, when it concerns an unspecified operation with no definition to check against, recorded as consistent (with a model) and not ported.

The one honest complexity statement, `AIML.SAT3.SAT3PolyTimeConjecture : Prop` (3-SAT is decided in polynomial time by a mathlib `TM2` machine on a binary encoding), is defined and never asserted.

## Headline findings

**1. Two of the four directories are honest, and two are not.**
- `cascade/` and `experiments/plddt_spectral/coq/` are sound as written: zero axioms, zero admits, accurate banners, mechanical audits, and negative results stated as theorems.
  - Every result is confirmed.
  - Several are strengthened over mathlib: reachability is `AddSubmonoid.closure` with no boundedness hypothesis, and Gershgorin is mathlib's `eigenvalue_mem_ball`.
  - One link is absent: integer `stability > 0` at every residue implies a positive real spectrum (`Experiments.Gershgorin.stability_pos_spectrum`). It joins `Spectral.v` to `Gershgorin.v`, which Rocq never does.
- `ai-ml/` and `physics/` do not contain the mathematics their names cite:
  - no attention matrix, no softmax, no gradient;
  - no running time in any complexity claim;
  - no position, mass or force in the three-body file;
  - no Lie group in the SU(3) file.

**2. The honest cores, mostly absent in Coq, are now proved:**
- Softmax rows are probability vectors, and scaled dot-product attention `softmax(QKᵀ/√d)V` is row-stochastic. Its outputs lie in the coordinatewise hull of the values, it is invariant under permuting key/value pairs, and it is equivariant under permuting queries (`AIML.Transformer`).
- Gradient descent on a quadratic: closed form, contraction of the loss by `(1−ηa)²`, and convergence when `|1−ηa| < 1`. It reaches loss 0 in finitely many steps iff `w₀ = w*` or `ηa = 1` (`AIML.Learning`).
- 3-SAT is decidable by finite search, and no procedure that reads a bounded prefix of the clause list decides it. This is the honest refutation of "O(1) LOCATE" (`AIML.SAT3`).
- Newton's third law for `n` bodies: the total internal force vanishes, i.e. momentum is conserved (`Physics.ThreeBody.total_force_zero`).
- The joint phase of two orbits has least period `lcm(T₁, T₂)`, which equals `p·T₁` under a coprime `p : q` resonance. It fills the phase torus iff `gcd(T₁, T₂) = 1` (`Physics.Resonance`).
- `SU(3)` is infinite, while the Fano plane's automorphism group sits inside `S₇` and `|GL(3, 𝔽₂)| = 168` (`Physics.Tables`).

**3. Inconsistent axiom sets and false admits, each refuted by a named Lean theorem.** Nine `Axiom` sets are inconsistent, and 29 closed `Admitted` statements are false (each of which is an inconsistent assumption in Rocq); the full list is below.
- `SAT3Computer.v:277 d_bounded` says `∀ d : nat, d ≤ 7`.
- `SAT3Computer.v:166 locate_deterministic`.
- `SAT3Operations.v:94 locate_is_minimum`, `:168 detect_cause_zone_linear`, `:193 merkle_root_injective`.
- `iso_computer.v:515 rank_difference_decreases`, `:568 np_encode`, `:660 bootstrap_spans_gl`.
- `AIProofLimits.v:132 godel_ceiling`: the classical truth oracle is a trusted system. This needs informative excluded middle, which Rocq's `Classical_Prop` alone does not give, but the axiom fails in every set-theoretic model.
- `llm_temporal_inversion.v`: its `Axiom`s are consistent, but its Admitted "results" are not. `transformer_identity_preservation_fails` negates an `rfl`.
- `TriadicThreeBody.v:289 stable_cells_count` and the capstone `:463`. The table has four `I_in` cells, not two.

**4. Wrong banners.**
- "ZERO Admitted" in `TriadicThreeBody.v` (2 admits).
- "0 axioms beyond Stdlib" in `OrbitalResonanceStructure.v` (2 Parameters, 2 Axioms, 1 Admitted).
- "Direct transcription from `sym7_compose`" in `TriadicThreeBody.v`: it differs at `(Map, F_in)` and `(Map, F_out)`.
- `LanguageFunctor.v` claims `ker(F_SQL)` has size 3; its own theorem gives 2.

**5. "P = NP" appears three times; each is vacuous.**
- `iso_computer.v:603 P_equals_NP`: the solver is `P` itself and the bound is a constant.
- `AIProofLimits.v`: P = NP is a theorem of the file's definitions.
- `BalancedComputer.v`: `RH_map`, `PNP_map` and `Poincare_map` are all `1 − t`.

## Verdict counts

| Verdict | ai-ml | physics, cascade, experiments | total |
|---|---:|---:|---:|
| confirmed | 42 | 28 | 70 |
| confirmed-but-trivial | 20 | 5 | 25 |
| strengthened | 25 | 6 | 31 |
| corrected | 58 | 5 | 63 |
| absent-in-Coq | 32 | 8 | 40 |
| **total rows** | 177 | 52 | 229 |


The corrected rows refute an inconsistent axiom, a false `Admitted` lemma, a false banner or a false comment claim; each is paired with the true statement where one exists.

**Consistent but wrong under the intended reading.** `AgentInvariant.v` and `MemoryTriple.v` are consistent (models are given in the module headers), but `MemoryTriple.v:130 cosine_sim_well_defined` (cosine in `[0, 1]`) is false for the real cosine, and `:401 label_is_stable_section` at threshold 1 forces a constant label in dimension ≥ 2 (`AIML.Memory`).

## Verdict table: `ai-ml/`

Lean names are relative to `TDLean`.

| Lean | Coq oracle | Verdict | Note |
|---|---|---|---|
| `AIML.Transformer.uniform_no_unique_min` | `Transformer.v:102 T2_uniform_kills_observer` | **confirmed** | uniform `Fin n` (`n≥2`) has no unique minimizer |
| `AIML.Transformer.unique_min_not_uniform` | `Transformer.v:233 T5_wall_theorem` | **confirmed** | sound direction of the wall `iff` |
| `AIML.Transformer.wall_iff_false` | `Transformer.v:233 T5_wall_theorem, transformer_other_side` | **corrected** | reverse `¬uniform→unique` false at `![1,1,2]` |
| `AIML.Transformer.graph_unique_min_degree` | `Transformer.v:178 T4_graph_observer_unique` | **confirmed** | `1/(deg+1)` antitone; unique min deg ↦ unique max weight |
| `AIML.Transformer.softmax_pos` | `Transformer.v:41 AttentionDist (weight_pos placeholder)` | **absent-in-Coq** | softmax weights strictly positive |
| `AIML.Transformer.softmax_sum_one` | `Transformer.v:43 AttentionDist (weight_sum placeholder)` | **absent-in-Coq** | softmax row sums to 1 |
| `AIML.Transformer.attention_le` / `attention_ge` | `Transformer.v (no def)` | **absent-in-Coq** | attention output ∈ `[min v, max v]` (convex comb.) |
| `AIML.TransformerTemporal.arithmetic_residue` | `llm_temporal_inversion.v:43 arithmetic_residue` | **confirmed** | ordering ≠ single-step counting |
| `AIML.TransformerTemporal.proposition_temporal_inversion` | `llm_temporal_inversion.v:76 proposition_temporal_inversion` | **confirmed** | total loss order can't give `W_CO` (`k>0`) at equal points |
| `AIML.TransformerTemporal.identity_preservation` | `llm_temporal_inversion.v:124 transformer_identity_preservation_fails` | **corrected** | identity preservation holds (`rfl`) |
| `AIML.TransformerTemporal.coq_identity_claim_false` | `llm_temporal_inversion.v:124 transformer_identity_preservation_fails` | **corrected** | the Coq negation is false |
| `AIML.TransformerTemporal.llm_admits_inconsistent` | `llm_temporal_inversion.v:124 …_identity_…_fails, :194 proposition_endomorphism_failure, :514 fixed_point_refutation` | **corrected** | claimed-results set inconsistent (⊢ `False`) |
| `AIML.TransformerTemporal.coq_embedding_not_provable_refuted` | `llm_temporal_inversion.v:216 transformer_embedding_not_provable_type` | **corrected** | `EmbeddingSpace` inhabited |
| `AIML.TransformerTemporal.attractors_grounding_vacuous` | `llm_temporal_inversion.v:234 transformer_attractors_not_valid_fixed_points` | **strengthened** | true (`¬∃Q,cs=Q` is false); Coq admitted |
| `AIML.TransformerTemporal.lawvere_not_instantiated` | `llm_temporal_inversion.v:258 transformer_lawvere_not_instantiated` | **strengthened** | no surjection `Emb→(Emb→Emb)` (Cantor); Coq admitted |
| `AIML.TransformerTemporal.coq_stereographic_degeneracy_refuted` | `llm_temporal_inversion.v:325 transformer_stereographic_degeneracy` | **corrected** | existential it negates is witnessed |
| `AIML.TransformerTemporal.coq_global_invalidity_refuted` | `llm_temporal_inversion.v:348 transformer_global_categorical_invalidity` | **corrected** | body satisfiable (`P:=True`) |
| `AIML.TransformerTemporal.coq_path_destruction_refuted` | `llm_temporal_inversion.v:384 proposition_path_destruction` | **corrected** | false at `T=0` (vacuous inner implication) |
| `AIML.TransformerTemporal.phantom_chaining_grounding_vacuous` | `llm_temporal_inversion.v:443 transformer_phantom_chaining` | **strengthened** | true (`¬∃Q,P=Q` false); Coq admitted |
| `AIML.TransformerTemporal.ieee754_breaks_composition` | `llm_temporal_inversion.v:402 float_add_not_assoc, :408 ieee754_…, :419 gradient_path_dependent` | **confirmed** | non-associativity made an explicit hypothesis |
| `AIML.Codec.halfstep_lossless` | `encoder.v:55 halfstep_lossless` | **confirmed** | `(n*2)/2 = n` |
| `AIML.Codec.disc_is_gap_sq` | `decoder.v:110 traversal1_x_is_gap` | **confirmed** | `(p+q)²−4pq = (q−p)²` |
| `AIML.Codec.traversal_p_exact` | `decoder.v:170 traversal2_p_exact` | **confirmed** | `(s−x)/2 = p` |
| `AIML.Codec.decode_roundtrip` | `decoder.v:191,…,216 roundtrip_15..143, traversal2_q_exact` | **strengthened** | general `0<p≤q` round-trip (Coq: 5 examples) |
| `AIML.Codec.coq_h_encodes_sum_false` | `encoder.v:140 h_encodes_sum` | **corrected** | `(p+q)/2 = p+q` false |
| `AIML.Codec.encode_mod2` / `encode_div2` | `encoding_decoding_learning.v:45,57 encode_mod2, encode_div2` | **confirmed** | half-step address algebra |
| `AIML.Codec.T_involution_and_fixed` | `encoding_decoding_learning.v:246,255,260,273 T_involution, T_fixed_point, T_no_other_fixed_points, T_bijective` | **confirmed** | `T` involution, unique fixed point, injective |
| `AIML.Codec.T_surjective` | `encoding_decoding_learning.v:281 T_surjective` | **confirmed** | — |
| `AIML.Codec.master_encoding_pipeline` | `encoding_decoding_learning.v:452 MASTER_ENCODING_PIPELINE` | **confirmed** | inj/disjoint + both round-trips |
| `AIML.Codec.learned_same_is_halfstep` | `learning_symbol_mapping.v:103 learned_same_is_halfstep, :225 master_learning_theorem` | **confirmed** | same ⇒ odd position |
| `AIML.Codec.learned_diff_is_integer` | `learning_symbol_mapping.v:123 learned_diff_is_integer` | **confirmed** | different ⇒ even position |
| `AIML.Codec.context_determines_position` | `learning_symbol_mapping.v:140 same_symbol_context_determines_position` | **confirmed** | positional relativity |
| `AIML.Codec.relabel_invariant` | `learning_symbol_mapping.v:160 learned_encoding_relabel_invariant` | **confirmed** | relabel-invariance |
| `AIML.Codec.coq_learned_consistent_false` | `learning_symbol_mapping.v:189 learned_consistent_with_sym2` | **corrected** | `the_law ≠` sameness at `(One,One)` |
| `AIML.Language.kernels` | `LanguageFunctor.v:198,226,249,288 kernel_Rust, kernel_Python, kernel_Coq, kernel_SQL` | **confirmed** | kernels computed |
| `AIML.Language.kernel_size_order` | `LanguageFunctor.v:415,…,452 *_kernel_size, language_incompleteness_order` | **confirmed** | Rust=Coq(1)<SQL(2)<Py(3) |
| `AIML.Language.rust_plus_empty_kernel` | `LanguageFunctor.v:334 rust_plus_smaller_kernel, :476 rust_plus_reduces_kernel` | **confirmed** | adjustment closes kernel |
| `AIML.Language.trust_min_meet` | `Language.v:103,108,608,614 trust_min_le_left, trust_min_le_right, trust_min_commutative, trust_min_idempotent` | **confirmed** | meet-semilattice |
| `AIML.Language.zone_preservation` | `Language.v:538 zone_preservation` | **confirmed-but-trivial** | inversion of `T_Effect` |
| `AIML.Language.consume_invalidates` | `Language.v:554 consume_invalidates` | **confirmed-but-trivial** | inversion of `T_Consume` |
| `AIML.Language.classify_exhaustive` | `Language.v:624 classify_exhaustive` | **confirmed-but-trivial** | inversion of `T_Classify` |
| `AIML.Language.io_outward_requires_located` | `Language.v:647 io_outward_requires_located` | **confirmed-but-trivial** | inversion of `T_CrossOut` |
| `AIML.Language.type_zone_partition_false` | `Language.v:665 type_zone_partition` | **corrected** | free var in empty ctx is untypable |
| `AIML.Transformer.softmaxRows_stochastic` | `Transformer.v:38 AttentionDist` | **absent-in-Coq** | the attention matrix `softmax(QKᵀ/√d)` is row-stochastic |
| `AIML.Transformer.attn_mem_hull` | `Transformer.v:38 AttentionDist` | **absent-in-Coq** | each output coordinate lies between the least and greatest value in that coordinate |
| `AIML.Transformer.attn_perm_invariant` | `Transformer.v:38 AttentionDist` | **absent-in-Coq** | invariant under jointly permuting key/value rows |
| `AIML.Transformer.attn_query_equivariant` | `Transformer.v:38 AttentionDist` | **absent-in-Coq** | equivariant under permuting queries |
| `AIML.SAT3.satisfiable_iff_fin` | `SAT3Computer.v:107 satisfies` | **absent-in-Coq** | satisfiability depends only on variables `< bound ns` |
| `AIML.SAT3.instDecidableSatisfiable` | `SAT3Computer.v:107 satisfies` | **absent-in-Coq** | 3-SAT is decidable by search over `2^bound` assignments |
| `AIML.SAT3.no_bounded_prefix_decides` | `SAT3Computer.v:299 NP_complete_in_constant_time` | **absent-in-Coq** | no bounded prefix of the clause list decides satisfiability; honest refutation of "O(1) LOCATE" |
| `AIML.SAT3.SAT3PolyTimeConjecture` | `SAT3Computer.v:299 NP_complete_in_constant_time`, `:280 complexity_is_constant` | **absent-in-Coq** | `Prop` (3-SAT ∈ P via Mathlib `TM2ComputableInPolyTime`), never asserted |
| `AIML.SAT3.d_bounded_false` | `SAT3Computer.v:277 d_bounded` | **corrected** | Axiom `∀ d : nat, d ≤ 7` is false (inconsistent); `complexity_is_constant` rests on it |
| `AIML.SAT3.locate_deterministic_false` | `SAT3Computer.v:166 locate_deterministic` | **corrected** | Axiom false at `ns = []` (two invariants) |
| `AIML.SAT3.trivial_axioms_hold` | `SAT3Computer.v:116 invariant_exists, :160 locate_one_step, :179 derive_one_transformation, :334 von_neumann_is_d_positive, :137 store_preserves_structure, :184 derive_correct` | **strengthened** | the axioms with content are provable (literal step counts, `congrArg`, choice) |
| `AIML.SAT3.feedback_monotone` | `SAT3Computer.v:507 feedback_monotone` | **confirmed-but-trivial** |  |
| `AIML.SAT3.feedback_converges_false` | `SAT3Computer.v:524 feedback_converges` | **corrected** | Admitted, false at `⟨[], 0, false⟩` |
| `AIML.SAT3.feedback_converges_succ` | `SAT3Computer.v:524 feedback_converges` | **corrected** | true version: converges within `dist + 1` steps |
| `AIML.SAT3.d_zero_permanent_false` | `SAT3Computer.v:537 d_zero_permanent` | **corrected** | Admitted, false at `⟨[], 5, true⟩` |
| `AIML.SAT3.d_zero_permanent_step` | `SAT3Computer.v:537 d_zero_permanent` | **corrected** | true version: permanent once a step sets the flag |
| `AIML.SAT3Operations.locate_is_minimum_inconsistent` | `SAT3Operations.v:94 locate_is_minimum` | **corrected** | inconsistent with every `locate_invariant`; witness `x0 ∨ x1 ∨ x1` |
| `AIML.SAT3Operations.hasEmptyClause_never` | `SAT3Operations.v:149 HasEmptyClause` | **absent-in-Coq** | no 3-clause is unsatisfiable |
| `AIML.SAT3Operations.detect_cause_zone_linear_false` | `SAT3Operations.v:168 detect_cause_zone_linear` | **corrected** | Axiom false: `[x0, ¬x0]` is unsatisfiable without an empty clause |
| `AIML.SAT3Operations.merkle_root_injective_false` | `SAT3Operations.v:193 merkle_root_injective` | **corrected** | Axiom false: `[x0]` and `[¬x0]` hash alike |
| `AIML.SAT3Operations.boundary_exists_false` | `SAT3Operations.v:134 boundary_exists` | **corrected** | Admitted, false at `[]` |
| `AIML.SAT3Operations.at_boundary_of_mem` | `SAT3Operations.v:134 boundary_exists` | **corrected** | true version: every clause of `ns` is at the boundary |
| `AIML.SAT3Operations.unsatisfiable_is_cause_zone` | `SAT3Operations.v:154 unsatisfiable_is_cause_zone` | **confirmed-but-trivial** |  |
| `AIML.SAT3Operations.add_clause_monotone` | `SAT3Operations.v:212 add_clause_monotone` | **confirmed** |  |
| `AIML.SAT3Operations.add_clause_preserves_invariant` | `SAT3Operations.v:223 add_clause_preserves_invariant` | **confirmed** | for any choice function |
| `AIML.SAT3Operations.remove_clause_monotone` | `SAT3Operations.v:253 remove_clause_monotone` | **confirmed** |  |
| `AIML.SAT3Operations.add_remove_identity` | `SAT3Operations.v:566 add_remove_identity` | **confirmed** |  |
| `AIML.SAT3Operations.substitute_homomorphism` | `SAT3Operations.v:311 substitute_homomorphism` | **confirmed** | includes `subst_literal_eval`, `subst_clause_eval` |
| `AIML.SAT3Operations.forced_literal_in_invariant_false` | `SAT3Operations.v:344 forced_literal_in_invariant` | **corrected** | Admitted, false for every choice function (at `[]`) |
| `AIML.SAT3Operations.forced_literal_satisfiable` | `SAT3Operations.v:344 forced_literal_in_invariant` | **corrected** | true version: a forced literal makes `ns` satisfiable |
| `AIML.SAT3Operations.resolution_sound_false` | `SAT3Operations.v:393 resolution_sound` | **corrected** | Admitted, false: the resolvent drops `x4` |
| `AIML.SAT3Operations.resolution_reduces_false` | `SAT3Operations.v:616 resolution_reduces` | **corrected** | Admitted, false: the pivot survives |
| `AIML.SAT3Operations.resolution_sound_general` | `SAT3Operations.v:393 resolution_sound` | **corrected** | true resolution rule on list clauses |
| `AIML.SAT3Operations.satisfies_append` | `SAT3Operations.v:421 intersect_satisfiable, :434 intersect_invariant` | **confirmed** |  |
| `AIML.SAT3Operations.intersect_comm_assoc` | `SAT3Operations.v:580 intersect_commutative, :598 intersect_associative` | **confirmed** |  |
| `AIML.SAT3Operations.union_satisfiable_false` | `SAT3Operations.v:469 union_satisfiable` | **corrected** | Admitted, false (polarity-blind matching) |
| `AIML.SAT3Operations.union_satisfiable_left` | `SAT3Operations.v:469 union_satisfiable` | **corrected** | true version (left operand) |
| `AIML.SAT3Operations.cook_reduction` | `SAT3Operations.v:495 cook_reduction` | **strengthened** | Axiom provable with the identity reduction; says nothing about NP |
| `AIML.SAT3Operations.feedback_converges` | `SAT3Operations.v:546 feedback_converges, :516 feedback_monotone` | **confirmed-but-trivial** |  |
| `AIML.SAT3Operations.store_english_satisfiable` | `SAT3Operations.v:656 store_english, :660 store_complete, :722 english_interface_correct` | **absent-in-Coq** | every English node set is satisfiable; the "Cause zone" branch is vacuous |
| `AIML.SAT3Operations.cause_zone_detection_correct_false` | `SAT3Operations.v:691 cause_zone_detection_correct` | **corrected** | Admitted, false: `¬x0` is flagged |
| `AIML.SAT3English.pos_neg_inconsistent` | `SAT3English.v:114 pos_neg_inconsistent` | **confirmed** |  |
| `AIML.SAT3English.dimensions` | `SAT3English.v:249-315 entity_relation_disjoint … aux_var_injective` | **confirmed-but-trivial** | 10 `lia` facts grouped |
| `AIML.SAT3English.entity_relation_overlap` | `SAT3English.v:249 entity_relation_disjoint` | **absent-in-Coq** | without the side bound the dimensions collide |
| `AIML.SAT3English.satisfies_true_of_allPos` | `SAT3English.v:857 atomic_wf_satisfiable` | **absent-in-Coq** | all-positive sets are satisfied by all-true |
| `AIML.SAT3English.atomic_satisfiable` | `SAT3English.v:857 atomic_wf_satisfiable, :870 atomic_transitive_satisfiable, :883 passive_preserves_satisfiability` | **confirmed** |  |
| `AIML.SAT3English.modal_preserves_satisfiability` | `SAT3English.v:927 modal_preserves_satisfiability` | **strengthened** | Admitted; proved without its hypothesis, at every fuel |
| `AIML.SAT3English.anaphora_resolved` | `SAT3English.v:762 anaphora_resolved` | **strengthened** | no membership hypothesis |
| `AIML.SAT3English.passive_role_swap` | `SAT3English.v:895 passive_role_swap` | **confirmed** |  |
| `AIML.SAT3English.violation_produces_encoding` | `SAT3English.v:910 violation_produces_encoding` | **confirmed-but-trivial** |  |
| `AIML.SAT3English.quantifier_consistency` | `SAT3English.v:814 quantifier_consistency` | **confirmed** |  |
| `AIML.SAT3English.conditional_satisfiable_false` | `SAT3English.v:947 conditional_satisfiable` | **corrected** | Admitted, false ("0 sleeps" ⇒ "0 does not sleep") |
| `AIML.SAT3English.wf_complex_satisfiable_false` | `SAT3English.v:966 wf_complex_satisfiable` | **corrected** | Admitted, false (the file itself calls it a placeholder) |
| `AIML.SAT3English.negation_collision_unsat` | `SAT3English.v:249 entity_relation_disjoint` | **absent-in-Coq** | variable collision makes a well-formed negation unsatisfiable |
| `AIML.SAT3English.negation_satisfiable` | `SAT3English.v:249 entity_relation_disjoint` | **absent-in-Coq** | the control case (entity 1) is satisfiable |
| `AIML.SAT3English.add_sentence_satisfies` | `SAT3English.v:1016 add_preserves_satisfiability, :1026 discourse_monotone` | **confirmed** |  |
| `AIML.SAT3English.correction_well_formed` | `SAT3English.v:1049 correction_well_formed` | **confirmed** |  |
| `AIML.SAT3English.extract_triples_nonempty` | `SAT3English.v:1093 extract_triples_nonempty` | **confirmed** |  |
| `AIML.ComputerIso.gf2_laws` | `iso_computer.v:37-67 gf2_add_comm, gf2_add_assoc, gf2_add_self, gf2_add_zero, word_xor_self` | **confirmed-but-trivial** |  |
| `AIML.ComputerIso.isoSolve_none` | `iso_computer.v:435 iso_solve` | **absent-in-Coq** | the solver returns `None` for every input |
| `AIML.ComputerIso.np_encode_inconsistent` | `iso_computer.v:568 np_encode` | **corrected** | Axiom inconsistent |
| `AIML.ComputerIso.turing_complete_false` | `iso_computer.v:482 iso_computer_turing_complete` | **corrected** | Admitted, false |
| `AIML.ComputerIso.rank_difference_decreases_inconsistent` | `iso_computer.v:515 rank_difference_decreases` | **corrected** | Axiom inconsistent for every rank function |
| `AIML.ComputerIso.bootstrap_spans_gl_inconsistent` | `iso_computer.v:660 bootstrap_spans_gl` | **corrected** | Axiom inconsistent for every predicate list |
| `AIML.ComputerIso.total_complexity_value` | `iso_computer.v:597 total_complexity_polynomial, :205 size_check, :581 iso_solve_complexity_value` | **corrected** | Admitted `= 8704` false; value 8192 |
| `AIML.ComputerIso.in_NP_all` | `iso_computer.v:559 in_NP` | **absent-in-Coq** | every problem is "in NP" as defined |
| `AIML.ComputerIso.P_equals_NP_vacuous` | `iso_computer.v:603 P_equals_NP, :766 iso_computer_complete` | **strengthened** | Admitted; provable with no axiom; vacuous (no time model) |
| `AIML.ComputerBalanced.self_dual_involution` | `BalancedComputer.v:41 self_dual_involution` | **confirmed-but-trivial** |  |
| `AIML.ComputerBalanced.self_dual_in_01` | `BalancedComputer.v:47 self_dual_in_01, :130 space_fraction_in_01` | **confirmed-but-trivial** |  |
| `AIML.ComputerBalanced.self_dual_unique_fixed_point` | `BalancedComputer.v:53 self_dual_unique_fixed_point, :81 three_problems_same_fixed_point, :173 balanced_unique, :208 PNP_fixed_point_is_half` | **confirmed** |  |
| `AIML.ComputerBalanced.boundary_dual` | `BalancedComputer.v:180 boundary_computers_are_dual, :214 PNP_not_at_boundary` | **confirmed-but-trivial** |  |
| `AIML.ComputerBalanced.resource_duality` | `BalancedComputer.v:137 resource_duality` | **confirmed-but-trivial** |  |
| `AIML.ComputerBalanced.total_cost_is_linear` | `BalancedComputer.v:286 total_cost_is_linear, :315 find_cost_equals_total` | **confirmed-but-trivial** |  |
| `AIML.ComputerCodeGen.godelSystem_nonempty` | `CodeGen.v:38 GodelSystem` | **absent-in-Coq** | the record is inhabited |
| `AIML.ComputerCodeGen.reduce_to_four_surjective` | `CodeGen.v:213 four_constructs_all_reachable` | **strengthened** | surjective on all values |
| `AIML.ComputerCodeGen.reduction_not_injective` | `CodeGen.v:230 reduction_not_injective` | **confirmed** |  |
| `AIML.Agents.tower_domain_iff` | `AgentInvariant.v:75 domain_monotone`, `:176 base_domain_in_tower` | **strengthened** | every tower level has the domain of F0 (Coq: monotone only) |
| `AIML.Agents.tower_kernel_succ_empty` | `AgentInvariant.v:83 vanishing_unit`, `:258 advance_expands_with_kernel` | **absent-in-Coq** | kernel empty from level 1; tower is stationary |
| `AIML.Agents.tower_domain_in_span` | `AgentInvariant.v:275 tower_domain_in_span` (Axiom) | **strengthened** | axiom proved |
| `AIML.Agents.advance_transforms_iff` | `AgentInvariant.v:247 advance_preserves_transforms` | **strengthened** | advanced agent = residual-in-span set, level irrelevant |
| `AIML.Agents.tower_preservation` | `AgentInvariant.v:186 tower_preservation`, `:167 in_span_implies_domain` | **confirmed** |  |
| `AIML.Agents.advance_is_sound` | `AgentInvariant.v:280 advance_is_sound` | **strengthened** | no axiom needed |
| `AIML.Agents.agent_invariant` | `AgentInvariant.v:314 AGENT_INVARIANT`, `:211 composition_safety`, `:50 span_closed_under_addition`, `:54 compose_residual_additive` | **confirmed** | the two SpectralAlgebra axioms are explicit hypotheses |
| `AIML.Agents.return_function_violated` | `explorer.v:480 return_function_honored` (stated, never proved) | **corrected** | I5 fails: Hunger ↦ Crystallize regardless of entity |
| `AIML.Agents.buddhahood_unit_perturbation` | `explorer.v:592 buddhahood_unit_perturbation` | **confirmed-but-trivial** | table lookup |
| `AIML.AgentsProofLimits.godel_ceiling_inconsistent` | `AIProofLimits.v:132 godel_ceiling` (Axiom) | **corrected (inconsistent)** | refuted by the truth oracle |
| `AIML.AgentsProofLimits.lemma1_godel_ceiling_false` | `AIProofLimits.v:142 lemma1_godel_ceiling` | **corrected** | false: the oracle rejects no true statement; no true version (Gödel needs computability) |
| `AIML.AgentsProofLimits.self_reference_collapse_iff` | `AIProofLimits.v:204 self_reference_collapse` (Axiom) | **corrected** | equivalent to "some statement is not true" |
| `AIML.AgentsProofLimits.rice_theorem_for_trust_iff` | `AIProofLimits.v:191 rice_theorem_for_trust` (Axiom) | **corrected** | first disjunct dead (every system trusted by record field) |
| `AIML.AgentsProofLimits.lemma2_trust_wall_false` | `AIProofLimits.v:213 lemma2_trust_wall` (Admitted) | **corrected** | false for any system whose decide takes both values |
| `AIML.AgentsProofLimits.lemma2_trust_wall_counterexample` | `AIProofLimits.v:213 lemma2_trust_wall` (Admitted) | **corrected** | concrete model Statement := Bool |
| `AIML.AgentsProofLimits.in_P_all` | `AIProofLimits.v in_P` | **absent-in-Coq** | every statement is "in P" (cost is a free field) |
| `AIML.AgentsProofLimits.P_equals_NP_holds` | `AIProofLimits.v P_equals_NP` | **absent-in-Coq** | the file's P = NP is a theorem |
| `AIML.AgentsProofLimits.p_eq_np_is_collapse` | `AIProofLimits.v:283 p_eq_np_is_collapse` (Admitted) | **strengthened** | proved: both sides hold |
| `AIML.AgentsProofLimits.not_P_ne_NP` | `AIProofLimits.v:293 lemma3_pvsnp_boundary` (Admitted), `:487 collapse_fails_at_boundary` | **strengthened** | hypothesis ¬P=NP refutable; both vacuous |
| `AIML.AgentsProofLimits.trusted_computing_ceiling_iff` | `AIProofLimits.v:365 trusted_computing_ceiling` | **corrected** | holds iff no statement is true |
| `AIML.Memory.cosine_sim_well_defined_false` | `MemoryTriple.v:130 cosine_sim_well_defined` (Axiom) | **corrected** | false for real cosine: cos(v,−v) = −1 |
| `AIML.Memory.cosine_mem_Icc` | `MemoryTriple.v:130 cosine_sim_well_defined` | **corrected** | true version −1 ≤ cos ≤ 1 |
| `AIML.Memory.dirac_nonneg` | `MemoryTriple.v:137 dirac_nonneg` (Axiom) | **strengthened** | proved, plus D ≤ 2 |
| `AIML.Memory.dirac_self` | `MemoryTriple.v:142 dirac_vanishes_at_fixed` (Axiom) | **strengthened** | proved |
| `AIML.Memory.label_stable_forces_constant` | `MemoryTriple.v:401 label_is_stable_section`, `:408 summary_is_stable_section`, `:415 auto_label_is_section`, `:428 auto_summary_is_section` | **corrected** | axiom (threshold 1) forces a constant label in dim ≥ 2 |
| `AIML.Memory.generators_bounded` | `MemoryTriple.v:257 generators_bounded` (Admitted), `:208 read_commutator_bounded`, `:202 commutator_bound_nonneg` | **strengthened** | trivially true for every bound function |
| `AIML.Memory.memory_algebra_closed` | `MemoryTriple.v:169 memory_algebra_closed` | **confirmed-but-trivial** | by construction |
| `AIML.Memory.running_average_converges` | `MemoryTriple.v:627 running_average_converges` (Axiom), `:575 mem_vanishing_unit`, `:613 graph_is_tower` | **strengthened** | axiom proved with N = 1 |
| `AIML.Memory.override_reconverges` | `MemoryTriple.v:493 override_reconverges` (Axiom), `:584 mem_limit_subsumes`, `:566 mem_domain_monotone` | **strengthened** | axiom proved (definitional) |
| `AIML.Learning.gd_iter_sub` | `gradient_descent_loss0.v weight_after` | **absent-in-Coq** | closed form of GD on a quadratic over any field |
| `AIML.Learning.gd_loss_step` | `gradient_descent_loss0.v:44 loss_zero_at_convergence` | **absent-in-Coq** | loss contracts by (1−ηa)² |
| `AIML.Learning.gd_exact_iff` | `gradient_descent_loss0.v:44 loss_zero_at_convergence` | **corrected** | Coq proof is k = 0 under hypothesis w_k = w*; true: exact hit iff w₀ = w* or ηa = 1 |
| `AIML.Learning.gd_tendsto` | `gradient_descent_loss0.v:44 loss_zero_at_convergence` | **absent-in-Coq** | convergence over ℝ when | 1−ηa | < 1 |
| `AIML.Learning.grid_closed_under_update_false` | `gradient_descent_loss0.v:37 grid_closed_under_update` (Admitted) | **corrected** | refutation |
| `AIML.Learning.grid_update_fine` | `gradient_descent_loss0.v:37 grid_closed_under_update` | **corrected** | true version on grid 10^(−2d) |
| `AIML.Learning.fill_does_not_increase_gaps_false` | `MachineLearning.v:212 fill_does_not_increase_gaps` (Admitted) | **corrected** | refutation 0,4 → 0,2,4 |
| `AIML.Learning.missing_fillAllGaps` | `MachineLearning.v:212 fill_does_not_increase_gaps` | **corrected** | true version: missing positions drop by count_gaps |
| `AIML.Learning.length_fillAllGaps` | `MachineLearning.v:234 filling_increases_density`, `ml_gap_filling.v:103 filling_increases_density` | **strengthened** | equality: length grows by exactly count_gaps |
| `AIML.Learning.train_converges` | `MachineLearning.v fully_learned / model_converged` (claimed, never proved) | **absent-in-Coq** | zero gaps after `missing l` passes |
| `AIML.Learning.train_monotone` | `MachineLearning.v:248 train_monotone`, `:302 training_never_regresses`, `:461 backfill_after_extension`, `:473 daily_cycle_grows_model`, `:497 gap_fill_dominates_memorization` | **confirmed** | grouped |
| `AIML.Learning.fillGap_between` | `ml_gap_filling.v fill_gap / is_gap` | **absent-in-Coq** | the midpoint is strictly inside the gap |
| `AIML.Learning.gap_midpoint_never_unique` | `ml_gap_filling.v:47 gap_has_unique_midpoint` (Admitted) | **corrected** | false for every gap (half bit free) |
| `AIML.Learning.reflect_fixed_point` | `MachineLearning.v:139 reflect_involution`, `:149 fixed_point_unique`, `:165 fixed_point_is_unique_pos`, `ml_gap_filling.v:62 ml_fixed_point_unique` | **confirmed-but-trivial** | omega |
| `AIML.Learning.q_converged_ne` | `topos_learn.v:62 q_converged_implies_same_length` (comment claim v = w), `:54 q_converged_reflexive` | **corrected** | refutation by decide |
| `AIML.Learning.eq_of_inner_eq` | `topos_learn.v:62 q_converged_implies_same_length` | **corrected** | true version for real inner-product spaces |
| `AIML.Learning.observer_approaches_vanishing` | `topos_learn.v:90 observer_approaches_vanishing_Q` | **confirmed** | Archimedean property in ℚ |
| `AIML.LearningDiamond.toInt_field3` | `DiamondLearning.v:111 field3_I_left`, `:114 field3_I_right`, `:117 field3_NN`, `:120 field3_F_left`, `:123 field3_F_right` | **strengthened** | field3 = multiplication in {1,−1,0} |
| `AIML.LearningDiamond.field3_comm` | `DiamondLearning.v field3`, `FieldDerivedClassifier.v triadic_op` | **absent-in-Coq** |  |
| `AIML.LearningDiamond.field3_assoc` | `DiamondLearning.v field3 / T_compose` | **absent-in-Coq** |  |
| `AIML.LearningDiamond.isFixedPoint_iff` | `DiamondLearning.v is_fixed_point` | **absent-in-Coq** | fixed points = F wherever D ≠ I |
| `AIML.LearningDiamond.learnIter_periodic` | `DiamondLearning.v:276 learn_step_endo`, `learn_iter` | **absent-in-Coq** | 2-periodic after one step |
| `AIML.LearningDiamond.training_never_converges` | `DiamondLearning.v:400 DIAMOND_LEARNING` (claim "TRAINING = iterating until fixed point"), `:307 diamond_self_compose_cross_NN`, `:317 diamond_self_compose_on_axis_I` | **corrected** | training from T_id never reaches a fixed point |
| `AIML.LearningDiamond.diamond_table` | `DiamondLearning.v:138 T_compose_id_left`, `:144 T_compose_id_right`, `:151 T_compose_null_left`, `:255 diamond_phase_slot_is_F`, `:327 phase_slot_absorbs` | **confirmed-but-trivial** | grouped table facts |
| `AIML.LearningDiamond.field_period_6` | `FieldDerivedClassifier.v:477 field_period_6`, `:390 field_eq_F`, `:397 field_eq_I`, `:406 field_eq_N`, `:418 field_total`, `:427 field_partition`, `:493–498 cycle_0..cycle_5`, `:550 FIELD_DERIVED_CLASSIFIER` | **confirmed-but-trivial** |  |
| `AIML.LearningDiamond.field_balanced` | `FieldDerivedClassifier.v:473` (comment "EQUAL DISTRIBUTION") | **confirmed** | 2 residues per symbol |
| `AIML.LearningDiamond.crt_six` | `FieldDerivedClassifier.v:220 crt_reconstruction`, `:115 residue_bounded` | **strengthened** | actual CRT bijection on [0,6) |
| `AIML.LearningDiamond.fieldFold_eq_F_iff` | `FieldDerivedClassifier.v:246 any_F_absorbs`, `:238 fold_from_F` | **strengthened** | iff (converse added) |
| `AIML.LearningDiamond.double_odd_is_N` | `FieldDerivedClassifier.v:157 double_odd_is_I` (proves `True`), `:136 F_detection`, `:145 multiples_of_6_are_F` | **corrected** | odd vowel count gives N, never I |

## Verdict table: `physics/`, `cascade/`, `experiments/plddt_spectral/coq/`

| Lean | Coq oracle | Verdict | Note |
|---|---|---|---|
| `Physics.Tables.three_particle_types_annihilation` | `three_types_particle.v:8 three_particle_types`, `:20 annihilation` | **confirmed-but-trivial** | six lookups in `sym7_compose` (= `GHS.compose7`) |
| `Physics.Tables.iin_not_identity` | `three_types_particle.v:8 three_particle_types` | **absent-in-Coq** | `I_in` is not an identity, so "`Map∘Map = I_in`" is not an involution in the group sense |
| `Physics.Tables.field3_eq_mul`, `level3_assoc` | `four_fundamental_forces.v:13 level3_no_force` | **strengthened** | `field3` is multiplication on `{1, −1, 0}`; associativity follows |
| `Physics.Tables.metric5_facts` | `four_fundamental_forces.v:19 force_is_curvature`, `:24 gravity_absorbs` | **confirmed-but-trivial** | lookups |
| `Physics.Tables.su3_infinite`, `su3_not_finite_perm` | `su3_gauge_field.v:1` header, `:22 su3_color_is_fano_axis` | **corrected** | "SU(3) = Aut(Fano)" is false: SU(3) is infinite, Aut(Fano) ⊆ S₇ |
| `Physics.Tables.gl3_f2_card` | `su3_gauge_field.v:22 su3_color_is_fano_axis` | **absent-in-Coq** | the honest group: ` | GL(3, 𝔽₂) | = 168` |
| `Physics.Resonance.joint_period_under_resonance` | `OrbitalResonanceStructure.v:87 joint_period_under_resonance` | **confirmed** | without the positivity axioms |
| `Physics.Resonance.period_iff_lcm_dvd`, `lcm_eq_of_resonance`, `joint_period_exact` | `OrbitalResonanceStructure.v:87`, `:85` comment "the smallest time" | **strengthened** | periods are the multiples of `lcm(T₁,T₂) = p·T₁`; `p·T₁` is the least period |
| `Physics.Resonance.jointPhase_surjective_iff` | `OrbitalResonanceStructure.v:81 crt_resonance` | **absent-in-Coq** | the joint phase fills `ℤ/T₁ × ℤ/T₂` iff `gcd(T₁,T₂) = 1` |
| `Physics.Resonance.fills_false` | `OrbitalResonanceStructure.v:72` comment "fills all pq cells" | **corrected** | coprime `1 : 1` resonance at `T₁ = T₂ = 2` misses `(0, 1)` |
| `Physics.Resonance.separatrix_times_exist_false`, `separatrix_times` | `OrbitalResonanceStructure.v:127 separatrix_times_exist` (Admitted) | **corrected** | false at `p = q = 1`; true for `p, q ≥ 2` (CRT) |
| `Physics.Resonance.godel_point_facts` | `OrbitalResonanceStructure.v:165 godel_point_in_range`, `:172 godel_point_unique_unit`, `:189 ORBITAL_RESONANCE_STRUCTURE` | **confirmed-but-trivial** | facts about the literal `1` |
| `Physics.ThreeBody.stable_cells_count_false`, `stable_cells_count` | `TriadicThreeBody.v:289 stable_cells_count`, `:463 TRIADIC_THREE_BODY_MASTER` (both Admitted) | **corrected** | four `I_in` cells, not two (4/9, not 2/9) |
| `Physics.ThreeBody.compose_ne_compose7`, `compose_eq_compose7_off` | `TriadicThreeBody.v:67 compose`, `:62` ("direct transcription ... zero approximations") | **corrected** | differs from `sym7_compose` at `(Map, F_in)`, `(Map, F_out)`, nowhere else |
| `Physics.ThreeBody.compose_not_assoc` | `TriadicThreeBody.v:370 resonance_period_is_2` | **absent-in-Coq** | 24 of 343 triples fail |
| `Physics.ThreeBody.system_stability_ne_resonant` | `TriadicThreeBody.v:272 system_stability`, `:429 gauge_invariant_stability` | **absent-in-Coq** | `Resonant` is never returned: dead branches |
| `Physics.ThreeBody.classify_total` | `TriadicThreeBody.v:207 classify_total`, `:218 classify_deterministic`, `:331 not_all_times_equal`, `:405 all_identity_is_closed`, `:413 all_absorbing_is_closed` | **confirmed-but-trivial** |  |
| `Physics.ThreeBody.total_force_zero` | `TriadicThreeBody.v:463 TRIADIC_THREE_BODY_MASTER` | **absent-in-Coq** | Newtonian `n`-body: total internal force `0` (momentum conservation) |
| `Cascade.vmeet_vjoin_vadd` | `Tower.v:64–98` lattice laws, `vmeet_vjoin_vadd` | **confirmed** | `ℕ → ℕ` is a lattice; `min + max = sum` |
| `Cascade.orphan_broken`, `coh_zero` | `Tower.v:169 orphan_broken`, `:174 coh_zero`, `coh_dec`, `not_coh_broken` | **confirmed** |  |
| `Cascade.mem_reach_iff` | `Tower.v:199 support_confinement`, `:243 reach_complete`, `:266 reach_iff`, `reach_scaled` | **strengthened** | `Reach` = `AddSubmonoid.closure` of coherent unit vectors; no bound hypothesis |
| `Cascade.orphan_blocks_reach` | `Tower.v:215 orphan_blocks_reach` | **confirmed** |  |
| `Cascade.Descends.trans` | `Cascade.v:108 descends_trans` | **confirmed** |  |
| `Cascade.coherent_descends` | `Cascade.v:126 coherent_descends` | **confirmed** |  |
| `Cascade.cascade_upward` | `Cascade.v:141 cascade_upward` | **confirmed** |  |
| `Cascade.cascade_root` | `Cascade.v:158 cascade_root` | **confirmed** | `WF` not needed for this direction |
| `Cascade.broken_iff_orphan` | `Cascade.v:182 broken_iff_orphan`, `cascade_computable` | **confirmed** |  |
| `Cascade.orphan_confines` | `Cascade.v:200 orphan_confines` | **confirmed** |  |
| `Cascade.scale_invisible`, `obsEq_equivalence` | `Observable.v:69 scale_invisible`, `obs_eq_refl`, `obs_eq_sym` | **confirmed** |  |
| `Cascade.obsEq_trans` | `Observable.v:53 obs_eq` | **absent-in-Coq** | `obs_eq` is transitive, hence an equivalence |
| `Cascade.P2_not_observable` | `Observable.v:115 P2_not_observable`, `n_lower_all`, `n_lower_none` | **confirmed** |  |
| `Cascade.depletion_not_obs_invariant` | `Observable.v:131 depletion_not_obs_invariant` | **confirmed** |  |
| `Cascade.scaling_preserves` | `Observable.v:144 absence_observable`, `:151 support_is_observable`, `:159 order_observable` | **confirmed** |  |
| `Cascade.confinement_observable` | `Observable.v:179 confinement_observable` | **strengthened** | no `bounded` hypotheses |
| `Cascade.broken_generator_absent_observably` | `Observable.v:194 broken_generator_absent_observably` | **confirmed** |  |
| `Cascade.Example.example_decided`, `wf_healthy`, `wf_cancer` | `Example.v` `healthy_*`, `cancer_*`, `wf_healthy`, `wf_cancer` | **confirmed** | by computation, as in Rocq |
| `Cascade.Example.cancer_TCA` | `Example.v cancer_TCA_via_cascade`, `cancer_cannot_reach_TCA`, `cancer_TCA_absent_observably` | **confirmed** |  |
| `Experiments.PLDDT.kd_facts` | `AminoAcid.v` `all_aa_complete`, `all_aa_length`, `kd_bounded`, `kd_extremes`, `kd_max_is_Ile`, `kd_min_is_Arg` | **confirmed** |  |
| `Experiments.PLDDT.kd_extremes_unique` | `AminoAcid.v` `kd_max_is_Ile`, `kd_min_is_Arg` (comment "unique") | **strengthened** | uniqueness proved |
| `Experiments.PLDDT.hydroAt_bounded` | `AminoAcid.v hydro_at_bounded`, `PhysicochemicalObservable_holds`, `PhysicochemicalObservable_witnessed` | **strengthened** | no `i < length s` hypothesis |
| `Experiments.PLDDT.spec_length_radius_nonneg` | `Spectral.v` `Spec_length`, `radius_nonneg` | **confirmed** |  |
| `Experiments.PLDDT.tridiag_radius_interior` | `Spectral.v tridiag_radius_interior` | **confirmed** |  |
| `Experiments.PLDDT.tridiag_stability_interior` | `Spectral.v tridiag_stability_interior` | **confirmed** |  |
| `Experiments.PLDDT.rank_invariance` | `Spectral.v` `rank_invariance`, `rank_invariance_strict`, `tridiag_is_hydropathy_threshold` | **confirmed** | the model is a hydropathy threshold |
| `Experiments.PLDDT.threshold_shift` | `Spectral.v threshold_shift_is_bounded` | **confirmed-but-trivial** | hypothesis unused, second conjunct redundant |
| `Experiments.PLDDT.stability_antitone` | `Spectral.v stability_antitone_in_coupling` | **confirmed** | the sign problem |
| `Experiments.PLDDT.more_contacts_lowers_stability` | `Spectral.v more_contacts_lowers_stability` | **confirmed** |  |
| `Experiments.PLDDT.predictsOrder_not_vacuous`, `demo` | `Spectral.v PredictsOrder_is_not_vacuous`, `demo_radius`, `demo_stability`, `demo_spec` | **confirmed** |  |
| `Experiments.Gershgorin.gershgorin` | `Gershgorin.v gershgorin` | **confirmed** | = mathlib `eigenvalue_mem_ball` |
| `Experiments.Gershgorin.outside_all_discs` | `Gershgorin.v outside_all_discs_not_eigenvalue` | **confirmed** |  |
| `Experiments.Gershgorin.all_stable_positive` | `Gershgorin.v all_stable_implies_positive_spectrum` | **confirmed** |  |
| `Experiments.Gershgorin.stability_pos_spectrum` | `Gershgorin.v` + `Spectral.v stability` | **absent-in-Coq** | integer stability > 0 everywhere ⇒ every real eigenvalue > 0 |

## Inconsistent axiom sets and false closed `Admitted` statements

### Transformer and language files

- **`llm_temporal_inversion.v` — claimed-results (Admitted) set is inconsistent.**
  file:line `llm_temporal_inversion.v:124` (and the master `:514 fixed_point_refutation`).
  Lean refutation: `TransformerTemporal.llm_admits_inconsistent`
  (`(¬ ∀ t, phi (idTok t) = idEmb (phi t)) → False`). Reason: that `Admitted` lemma negates a
  `rfl`-true statement, so asserting the file's "results" is contradictory. (The two genuine
  axioms — `W_CO_at_north_pole`, `float_add_not_assoc` — are mutually consistent and are
  consistent with the Parameters; `float_add_not_assoc` is a real hypothesis, not asserted.)
- **`Transformer.v` — `transformer_other_side` is a false closed `Admitted` statement**
  (`Transformer.v:339`): its final `iff` conjunct is refuted by `Transformer.wall_iff_false`.
  Not a Parameter/Axiom inconsistency, but a false asserted theorem.

### SAT and computer files

- `SAT3Computer.v:277 Axiom d_bounded`: refuted by `SAT3.d_bounded_false`. It states `∀ d : nat, d ≤ 7`, and `d = 8` is a counterexample.
- `SAT3Computer.v:166 Axiom locate_deterministic`: refuted by `SAT3.locate_deterministic_false`. `[]` has the two invariants all-true and all-false.
- `SAT3Operations.v:82 locate_invariant` + `:94 locate_is_minimum`: refuted by `SAT3Operations.locate_is_minimum_inconsistent`. This holds for every choice function: `x0 ∨ x1 ∨ x1` has satisfying assignments that are true on disjoint variable sets.
- `SAT3Operations.v:168 Axiom detect_cause_zone_linear`: refuted by `SAT3Operations.detect_cause_zone_linear_false`. No 3-clause is unsatisfiable, but `[x0, ¬x0]` is.
- `SAT3Operations.v:193 Axiom merkle_root_injective`: refuted by `SAT3Operations.merkle_root_injective_false`. The hash ignores polarity.
- `iso_computer.v:515 Axiom rank_difference_decreases` (with `matrix_rank` arbitrary): refuted by `ComputerIso.rank_difference_decreases_inconsistent`. Among `a, b, a⊕b`, the one of maximal rank contradicts the axiom.
- `iso_computer.v:568 Axiom np_encode`: refuted by `ComputerIso.np_encode_inconsistent`. `iso_solve ≡ None`, and `P := fun _ => true` then demands a successful solve.
- `iso_computer.v:660 Axiom bootstrap_spans_gl`: refuted by `ComputerIso.bootstrap_spans_gl_inconsistent`. All bootstrap maps are the identity, and the zero map is linear.
- False closed `Admitted` statements: SAT3Computer.v:524 and :537, SAT3Operations.v:134, :344, :393, :469, :616 and :691, SAT3English.v:947 and :966, iso_computer.v:482 and :597. Each is refuted by its `_false` theorem in the rows above.

### Learning, agent and memory files

- `ai-ml/AIProofLimits.v:132 Axiom godel_ceiling` (alone, hence the whole set of 7 Parameters + 3 Axioms) → `AgentsProofLimits.godel_ceiling_inconsistent`. Every system is trusted by a record field, and the classical truth oracle is a system that accepts its true Gödel sentence, which the axiom forbids. This needs informative excluded middle (Lean's `Classical.choice`), and the axiom is false in every set-theoretic model.
- Checked and consistent:
  - `AgentInvariant.v`: model `in_span := True`.
  - `MemoryTriple.v`, all 24 Parameters + 17 Axioms + 2 Admitted: model `RVec := Unit`, `rv_norm_sq := 0`, `cosine_sim := 0`, `commutator_bound := 0`, all ops identity, `in_span := True`, `mem_label_override := fun _ => mem_label`. Every norm-guarded axiom holds vacuously, and the rest hold or are theorems.
  - The `MemoryTriple.v` axioms are false or degenerate for the real cosine (see the rows above).
  - No other assigned file has axioms.

### physics, cascade, experiments

- `physics/TriadicThreeBody.v:289 stable_cells_count` and `:463 TRIADIC_THREE_BODY_MASTER`: false closed Admitted statements (each proves `False` in Rocq), refuted by `Physics.ThreeBody.stable_cells_count_false`.
- `physics/OrbitalResonanceStructure.v:127 separatrix_times_exist`: a false closed Admitted statement, refuted by `Physics.Resonance.separatrix_times_exist_false`. The file's `Parameter T_1 T_2` with `Axiom T_1_pos, T_2_pos` is consistent (`T_1 = T_2 = 1`).
- `cascade/` and `experiments/plddt_spectral/coq/`: no axioms, no admits (re-checked; every `Admitted` match in these directories is a banner or comment).

## Not ported (each reason re-checked against the source)

### Transformer and language files

- `Transformer.v:91 T1_discrete_observer_stable`, `:144 T3_no_observer_no_upward_chain`,
  `:156 T2_T3_uniform_breaks_chain` — definitional identities (`exact H` / direct composition
  of T2/T3); no content. Covered by `uniform_no_unique_min`.
- `transformer_attention_hidden_witness.v` (all) — narrative coinductive `MapOperator`
  stream; the theorems (`attention_has_four_witnesses:120`, `generative_attention_self_grounds:173`,
  `residual_preserves_witness:200`) are `∃ … rfl` projections of record fields; `Axiom
  zero_witness:24` merely asserts a coinductive type is inhabited (genuinely inhabited by a
  constant stream — not an inconsistency). No mathematical content.
- `gen_lang_model.v` (all) — `meaning_is_witness:186`, `generative_lm_closes_gap:210`,
  `generative_exceeds_standard:280` are structure-field projections; `standard_lm_cannot_close_gap:160`
  (`Admitted`) asserts inequality of two coinductive streams, independent of the abstract
  fields (neither provable nor refutable). No mathematical content.
- `llm_temporal_inversion.v:139 transformer_composition_preservation_fails`,
  `:164 transformer_type_coherence_fails`, `:443 transformer_does_not_learn` — statements over
  the abstract Parameters `phi`/`token_compose`/`embedding_compose` (and `Token`/`EmbeddingSpace`
  cardinalities), independent of those parameters; asserting either polarity needs an axiom.
- `Language.v:704 descent_is_tower_limit`, `:713 descent_idempotent` — `exact` of lemmas from
  the unavailable `FixedPoint.v`/`TowerConstruction.v`; external dependency, not self-contained.
- `Language.v:751 mapping_injective` — conclusion is literally `True`; vacuous.
- `LanguageFunctor.v:278 coq_lift_exists_but_unsound` — `Some Coq_Admit = Some Coq_Admit`
  (`reflexivity`); no content (the "unsoundness" is a narrative remark, not a `None`).
  Banner discrepancy: header claims `ker(F_SQL)` size 3, proved `sql_kernel_size = 2`.

### SAT and computer files

- `SAT3Computer.v:54-63 canonical_computation, canonical_is_valid`, `:224 memory_equals_compute`, `:236 no_von_neumann_bottleneck`, `:341 sat3_computer_is_d_zero`, `:352 von_neumann_contained`, `:396 sat3_computes_same_functions`, `:409 different_primitive`, `:423 sat3_not_turing`, `:458 sat3_deterministic`, `:471 sat3_not_quantum`, `:586 SAT3Computer_satisfies_properties`, `:603 SAT3Computer_unique`, `:644 SAT3_contains_all`, `:659 SAT3_not_search`, `:672 SAT3_implicit_in_Cook`: vacuous. They are `x = x`, `∃ n, n = 1`, `∃ C, True` with `C` built on `[]`, `STORE ≠ LOCATE`, or a definitional unfolding (re-checked: each Coq proof is `reflexivity`/`exists`/`discriminate`).
- `SAT3Computer.v:280 complexity_is_constant`: uses the false `d_bounded` (above). `:291 complexity_independent_of_n`: `total_complexity` ignores `n` by definition. `:299 NP_complete_in_constant_time`: `exists 8` plus `locate` (choice), with no time content. All three are replaced by `SAT3.no_bounded_prefix_decides` and `SAT3.SAT3PolyTimeConjecture`.
- `SAT3Computer.v:389 church_turing`, `:450 quantum_probabilistic`: their bodies are `∃ TM, True` and `True` in both branches. They have no content.
- `SAT3Computer.v:137,142 store_preserves_structure, store_injective` over `Parameter DataDomain, store_map`: consistent. `DataDomain` can be empty or countable, because `NodeSet` is countable. `store_preserves_structure` is `congrArg`, covered in `SAT3.trivial_axioms_hold`. `store_injective` would only be a hypothesis, and nothing in the file uses it.
- `SAT3Operations.v:114 read_coordinate_in_range`: `read_coordinate` is the constant `1` (a placeholder).
- `SAT3Operations.v:88 locate_one_reading`, `:670 locate_english_one_reading`, `:609 locate_idempotent`: `∃ s, s = 1` and `x = x`.
- `SAT3Operations.v:709 move_is_minimal`: its body is `True`. `:636-705` Parameters `EnglishSentence, english_to_triples, MinimumMove, move_to_english, derive_minimum_move` are arbitrary. In `SAT3Operations.store_english_satisfiable` they become a function argument. `:722 english_interface_correct`: its second conjunct is `b = true ∨ b = false`, and the first is `∃ I, ∃ steps, steps = 1 ∧ ∃ M, M = …`. It is superseded by `store_english_satisfiable`.
- `SAT3English.v:69 Axiom locate_invariant`: unused in the file, and definable by choice (`SAT3Operations.locateInvariant`). `:1103 english_3sat_master`: a conjunction of ported rows. `:1035,1042 Forall_firstn_local/skipn_local`: list helpers, absorbed into `correction_well_formed`.
- `iso_computer.v:521 tower_terminates`: its proof is `exists K; right; reflexivity`, so it is vacuous. `:716 recursive_solver_terminates`: `∃ r, f x = r`. `:758 k_cubed_ceiling`: `x = x`. `:135 bootstrap_count`, `:650 bootstrap_isos_count`, `:270 order3_is_fixedpoint`: literal list lengths and constants. `:501-510 matrix_rank, rank_bounded, rank_zero_kernel, rank_xor_bound`: consistent on their own (`rank ≡ 1` satisfies all three, since `mat_vec_mul M v := v` forces rank ≠ 0). They are only refuted together with `rank_difference_decreases`, which is inconsistent alone.
- `BalancedComputer.v:75 three_problems_same_map`, `:201 balanced_at_PNP`, `:233 balanced_at_RH`, `:240 balanced_on_clifford_torus`, `:247 RH_PNP_same_condition`, `:254 all_three_coincide`, `:323 balanced_finds_RH_linearly`, `:354 master_theorem`: `RH_map`, `PNP_map` and `Poincare_map` are all *defined* as `1 - t`. These "theorems" are either `rfl` or the fixed-point arithmetic already ported. They carry no information about RH, P vs NP or Poincaré.
- `CodeGen.v:110 codegen_total`, `:149 universal_realization`, `:174 every_target_language_is_universal`, `:254 codegen_soundness`, `:265 codegen_deterministic`, `:306 codegen_natural`, `:327 compiler_is_universal`: each is `∃ c, c = CodeGen L f` or `congrArg`. They hold for any function, so they are vacuous (re-checked: each proof is `exists (CodeGen L f); reflexivity`).

### Learning, agent and memory files

- `VoiceStabilization.v` (all 11 theorems, `:154`–`:364`): no mathematical content. `stabilized S` unfolds to the record field `source_holds`, which the theorems set to `True` or `False` by hand, and `text_apparatus_trigger` is defined as `False`. The file's own banner says "the axioms directly encode the conclusions". Its claim that AI voice has "the same form" is also false as defined: the `form` fields differ.
- `agent_pipeline.v` (`:34`–`:142`, 9 lemmas): generated literal rational comparisons (`9/10 ≥ 1/128`, `1 ≥ 1/3`, `1/3 ≤ 1`, `7/10 ≥ 0`) and `branch_a = pipeline` by `rfl`. No content.
- `explorer.v:546 l1_only_at_extremes`, `:563 retirement_sound`, `:581 build_turn_zone_discipline`, `:600 l5_always_dominates`, `:608 kernel_retirement_sound`, `l5_dominance`, `perturbation_complete`, `invitation_complete`: case analysis of a chatbot lookup table, or totality of a function (`∃ p, f x = p`). Re-checked: each is `rfl`, a match, or an unfolding.
- `MemoryTriple.v:309 memory_lefschetz_nonzero` (`1 ≠ 0`), `:344 mem_limit_is_fixed_point`, `:353 memory_fixed_point_exists`, `:502 override_then_converge` (limit kernel is `False` by definition), `:541 memory_kernel_in_domain`, `:554 memory_is_formal_system`: definitional and vacuous. `:647 MEMORY_SPECTRAL_TRIPLE`: the conjunction of the rows above; its conjunct 4 is the degenerate label axiom.
- `MemoryTriple.v:467 override_label_in_algebra` (Admitted): independent of the axioms. In a model where every generator has tag `MRead` and the override has tag `MLabel`, the override is not in the algebra, because `compose_memop` keeps the left tag. Not a theorem, and not refuted absolutely.
- `MemoryTriple.v:216 write_lipschitz`, `:226 write_commutator_bounded`, `:234 label_commutator_zero`, `:242 summary_commutator_zero`, `:250 commutator_subadditive`, `:477 override_moves_centroid`, `:486 override_lipschitz`: claims about unspecified Rust operations, with no definition to check against. They are consistent (see the model above). `:66 span_closed_under_addition` appears as a hypothesis only in `Agents.agent_invariant`.
- `MachineLearning.v:318 epoch_advances`, `:357 convergence_is_identity`, `:369 fixed_point_collapse`, `:405`–`:430 observer_*`, `critical_below_observer`, `tower_never_reaches_zero`, `:450 extend_increases_length`, `:517 training_is_deterministic` (`x = x`), `:540 MACHINE_LEARNING_IS_GAP_FILLING` (a conjunction of the above), and `ml_gap_filling.v:122 convergence_is_identity` (`P → P`): trivial `n + 1 ≥ 1` or `P → P`, re-checked by `lia`/`rfl` in the source.
- `topos_learn.v:100 observer_always_positive`, `:109 observer_strictly_decreasing`, `:148 zero_is_always_vanishing`, `:158 classifier_agrees_on_interior`, `:203 NQ_LEARNING_MODEL_IS_COMPLETE`: literal nat inequalities and table lookups. `nqm_gap_count ≤ N` holds only by truncated subtraction, and it is not a gap count when `filled` has duplicates.
- `gradient_descent_loss0.v:44 loss_zero_at_convergence`: vacuous as stated (k = 0 under the hypothesis `w_k = w*`). The honest version is in the rows (`gd_exact_iff`).
- `DiamondLearning.v:167 four_vertices`, `:242 tensor_from_diamond_total`, `:358 explanation_total`, `:369 explanation_matches_F_absorb`, `:391`–`:394 axis_count`/`op_count`/`inv_count`/`cell_count` (`3*4*7 = 84`), `:184 reflect_involutive`, `:187 reflect_no_fixed_vertex`: enumeration facts about finite inductives, true by `destruct; reflexivity`, with no mathematical content beyond the table.
- `FieldDerivedClassifier.v:125 classify_valid`, `:212 position_is_chars` (`2(n/2) + n%2 = n`), `:343`–`:364 verify_*` (8 literal evaluations), `:531 pipeline_nonempty`, `:539 pipeline_bounded`: literal or table facts.

### physics, cascade, experiments

- `physics/four_fundamental_forces.v:29 force_quantum` and `su3_gauge_field.v:33 su3_gauge_invariant`: both prove `has_mass_gap (fun _ => 1) 1`, a closed statement about the constant spectrum `1`; the gauge transformation and formal system in scope are unused. Vacuous.
- `physics/su3_gauge_field.v:22 su3_color_is_fano_axis` as stated: `∃ r g b : Sym3, r = I_s ∧ … ∧ r ≠ g ∧ …`, three distinct constructors; no content beyond the refuted identification (covered by the corrected row).
- `physics/TriadicThreeBody.v:429 gauge_invariant_stability`, `:438 gauge_invariant_table`: hold because no function reads the `gauge` field (definitional). `:357 two_N_bodies_resonate`, `:370 resonance_period_is_2`: lookups.
- `physics/OrbitalResonanceStructure.v` Kirkwood-gap claim (Part 4, "0.3% error"): empirical, in a Python script; no Rocq statement.
- `cascade/Audit.v`, `experiments/plddt_spectral/coq/Audit.v`: `Print Assumptions` lists, no results. Their role is taken by `Audit/CascadeWave1.lean`, `Audit/ExperimentsWave1.lean`.
- `cascade/Tower.v` `delta_self`, `delta_other`, `vadd`/`veq` helpers; `cascade/Cascade.v` `chk_aux_true`/`chk_aux_false`, `wf_supp_lt` (ported as unguarded helpers); `experiments/.../Spectral.v` and `Gershgorin.v` `gsum_*`/`rsum_*` and `exists_argmax` (replaced by `Finset.sum` lemmas and mathlib's proof).

## File dispositions (42 of 42)

- `ai-ml/Transformer.v` — ported (module `Transformer`; 4 rows + 4 absent-in-Coq rows).
  Axiom/Parameter: 0. Admitted: 2 (`T5_wall_theorem`, `transformer_other_side`) — both
  **refuted** (false; `wall_iff_false`).
- `ai-ml/transformer_attention_hidden_witness.v` — not ported (no mathematical content;
  narrative coinductive witnesses). Axiom: 1 (`zero_witness`) — handled: noted as a genuinely
  inhabited coinductive type (not asserted, not an inconsistency). Admitted: 0.
- `ai-ml/llm_temporal_inversion.v` — ported (module `TransformerTemporal`; 12 rows). 12 Parameter + 2 Axiom: consistent (`W_CO_at_north_pole` is satisfiable; `float_add_not_assoc` is a genuine hypothesis, carried explicitly in `ieee754_breaks_composition`, since real `+` is not a model). 12 Admitted: 5 **refuted** (`transformer_identity_preservation_fails`, `transformer_embedding_not_provable_type`, `transformer_stereographic_degeneracy`, `transformer_global_categorical_invalidity`, `proposition_path_destruction`); 3 **proved** (`transformer_attractors_not_valid_fixed_points`, `transformer_lawvere_not_instantiated`, `transformer_phantom_chaining`); 1 proved from the explicit hypothesis (`gradient_path_dependent`); 3 **independent** of the abstract Parameters, not ported (`transformer_composition_preservation_fails`, `transformer_type_coherence_fails`, `transformer_does_not_learn`).
- `ai-ml/encoder.v` — ported (module `Codec`; 1 row + part of `decode_roundtrip`).
  Axiom/Parameter: 0. Admitted: 1 (`h_encodes_sum`) — **refuted** (`coq_h_encodes_sum_false`).
- `ai-ml/decoder.v` — ported (module `Codec`; 3 rows, round-trip strengthened). Axiom/Parameter/Admitted: 0.
- `ai-ml/encoding_decoding_learning.v` — ported (module `Codec`; 4 rows). Axiom/Parameter/Admitted: 0.
- `ai-ml/learning_symbol_mapping.v` — ported (module `Codec`; 4 rows + 1 refutation).
  Axiom/Parameter: 0. Admitted: 1 (`learned_consistent_with_sym2`) — **refuted**
  (`coq_learned_consistent_false`).
- `ai-ml/gen_lang_model.v` — not ported (no mathematical content). Axiom: 2 (`zero_witness`,
  `base_token_witness`) — inhabitance assertions, noted. Admitted: 1
  (`standard_lm_cannot_close_gap`) — **independent** of abstract fields (not ported, reason given).
- `ai-ml/Language.v` — ported (module `Language`; trust lattice + 4 soundness inversions +
  1 refutation; faithful typing fragment). Axiom/Parameter: 0 (uses external `Triple.v`/
  `TowerConstruction.v` defs, abstracted via `iez`). Admitted: 1 (`type_zone_partition`) —
  **refuted** (`type_zone_partition_false`); `descent_is_tower_limit`/`descent_idempotent`/
  `mapping_injective` not ported (external dep / vacuous).
- `ai-ml/LanguageFunctor.v` — ported (module `Language`; 4 rows). Axiom: Classical_Prop
  (`classic`/`NNPP`) imported but the ported theorems need only `decide`. Parameters/Admitted: 0.

- `ai-ml/SAT3Computer.v`: ported (module `SAT3`; 12 rows). 4 Parameter + 11 Axiom + 2 Admitted:
  - Refuted: `d_bounded`, `locate_deterministic`, and both Admitted (`feedback_converges`, `d_zero_permanent`), each with a true version.
  - Proved: `invariant_exists`, `locate_one_step`, `derive_one_transformation`, `von_neumann_is_d_positive`, `store_preserves_structure`, `derive_correct`.
  - Not ported, vacuous: `church_turing`, `quantum_probabilistic`.
  - Consistent, unused: `store_injective` and the 4 Parameters (`DataDomain`, `store_map`, `TargetSubstrate`, `derive_map`).
- `ai-ml/SAT3Operations.v`: ported (module `SAT3Operations`; 25 rows). 8 Axiom + 5 Parameter + 6 Admitted:
  - Refuted: `locate_is_minimum` (with `locate_invariant`), `detect_cause_zone_linear`, `merkle_root_injective`, and all 6 Admitted, each with a true version except `resolution_reduces` and `cause_zone_detection_correct`.
  - Proved / defined: `locate_invariant` (by choice), `cook_reduction`, `locate_one_reading`.
  - Vacuous: `move_is_minimal` (`True`).
  - Hypotheses / function arguments: `store_complete`, consistent and subsumed by `store_english_satisfiable`, and the 5 Parameters.
- `ai-ml/SAT3English.v`: ported (module `SAT3English`; 17 rows). 1 Axiom + 3 Admitted:
  - `locate_invariant`: definable, unused.
  - `modal_preserves_satisfiability`: proved, strengthened.
  - `conditional_satisfiable` and `wf_complex_satisfiable`: refuted.
- `ai-ml/iso_computer.v`: ported (module `ComputerIso`; 9 rows). 7 Axiom + 3 Admitted:
  - Refuted: `rank_difference_decreases`, `np_encode`, `bootstrap_spans_gl`.
  - Consistent, not needed: `matrix_rank`, `rank_bounded`, `rank_zero_kernel`, `rank_xor_bound`.
  - Admitted: `iso_computer_turing_complete` and `total_complexity_polynomial` refuted, `P_equals_NP` proved vacuously.
- `ai-ml/BalancedComputer.v`: ported (module `ComputerBalanced`; 6 rows). 0 Axiom/Parameter/Admitted.
- `ai-ml/CodeGen.v`: ported (module `ComputerCodeGen`; 3 rows). 0 Axiom/Parameter/Admitted. The universality theorems are vacuous and not ported.

- `ai-ml/AIProofLimits.v`: ported (module `AgentsProofLimits`; 11 rows).
  - 7 Parameters and 3 Axioms (10 assumptions; 12 counting the 2 classical imports): `godel_ceiling` was refuted (inconsistent); `self_reference_collapse` and `rice_theorem_for_trust` were reduced to equivalent plain statements (corrected).
  - 3 Admitted: `lemma2_trust_wall` was refuted; `p_eq_np_is_collapse` and `lemma3_pvsnp_boundary` were proved.
- `ai-ml/AgentInvariant.v`: ported (module `Agents`; 7 rows).
  - 10 Parameters: these became type variables or functions in the structure.
  - 3 Axioms: `tower_domain_in_span` was proved; `span_closed_under_addition` and `compose_residual_additive` became hypotheses of `agent_invariant`. 0 Admitted.
- `ai-ml/MemoryTriple.v`: ported (module `Memory`; 9 rows).
  - 24 Parameters: these became the abstract operations, replaced by a real inner-product space for the cosine.
  - 17 Axioms:
    - Proved: `dirac_nonneg`, `dirac_vanishes_at_fixed` (for the real cosine), `read_commutator_bounded` (trivial), `running_average_converges`, `override_reconverges`.
    - Refuted for the real cosine: `cosine_sim_well_defined`.
    - Shown degenerate: `label_is_stable_section`, `summary_is_stable_section`.
    - Not ported (consistent, no definitions to check against): the other 9 (`span_closed_under_addition`, `commutator_bound_nonneg`, `write_lipschitz`, `write_commutator_bounded`, `label_commutator_zero`, `summary_commutator_zero`, `commutator_subadditive`, `override_moves_centroid`, `override_lipschitz`; `commutator_bound_nonneg` is unneeded since `generators_bounded` holds without it).
  - 2 Admitted: `generators_bounded` was proved; `override_label_in_algebra` is independent (not ported).
- `ai-ml/VoiceStabilization.v`: not ported (definitional `True`/`False`, no math). 0 Axioms, 0 Parameters, 0 Admitted.
- `ai-ml/DiamondLearning.v`: ported (module `LearningDiamond`; 7 rows). 0 Axioms, 0 Parameters, 0 Admitted.
- `ai-ml/FieldDerivedClassifier.v`: ported (module `LearningDiamond`; 6 rows, sharing `field3_comm` with DiamondLearning). 0 Axioms, 0 Parameters, 0 Admitted.
- `ai-ml/MachineLearning.v`: ported (module `Learning`; 6 rows). 0 Axioms, 0 Parameters. 1 Admitted (`fill_does_not_increase_gaps`): refuted, and the true version proved.
- `ai-ml/explorer.v`: ported (module `Agents`; 2 rows, the I5 counterexample and the unit perturbation). The rest is not ported (chatbot lookup table). 0 Axioms, 0 Parameters, 0 Admitted.
- `ai-ml/topos_learn.v`: ported (module `Learning`; 3 rows). 0 Axioms, 0 Parameters, 0 Admitted.
- `ai-ml/agent_pipeline.v`: not ported (generated literal rational comparisons and `rfl` string identities). 0 Axioms, 0 Parameters, 0 Admitted.
- `ai-ml/ml_gap_filling.v`: ported (module `Learning`; 4 rows, shared with MachineLearning). 0 Axioms, 0 Parameters. 1 Admitted (`gap_has_unique_midpoint`): refuted for every gap.
- `ai-ml/gradient_descent_loss0.v`: ported (module `Learning`; 6 rows). 0 Axioms, 0 Parameters. 1 Admitted (`grid_closed_under_update`): refuted, and the true version (grid 2d) proved.

- `physics/three_types_particle.v` — ported (`Physics.Tables`; 2 rows). No axioms/admits.
- `physics/four_fundamental_forces.v` — ported (`Physics.Tables`; 2 rows); `force_quantum` vacuous. No axioms/admits.
- `physics/su3_gauge_field.v` — ported (`Physics.Tables`; 2 rows, the header claim corrected). No axioms/admits.
- `physics/OrbitalResonanceStructure.v` — ported (`Physics.Resonance`; 6 rows). 2 Parameter + 2 Axiom (consistent; hypotheses where used, unnecessary for the confirmed result) + 1 Admitted (refuted, true version proved). Banner "0 axioms beyond Stdlib" is wrong.
- `physics/TriadicThreeBody.v` — ported (`Physics.ThreeBody`; 6 rows). 0 Axiom/Parameter; 2 Admitted (both false, refuted). Banner "ZERO Admitted" is wrong.
- `cascade/Tower.v` — ported (`Cascade.Tower`; 4 rows). Sound as written; 0 axioms/admits.
- `cascade/Cascade.v` — ported (`Cascade.Tower`; 6 rows). 0 axioms/admits.
- `cascade/Observable.v` — ported (`Cascade.Observable`; 7 rows). 0 axioms/admits.
- `cascade/Example.v` — ported (`Cascade.Observable`, namespace `Example`; 2 rows). 0 axioms/admits.
- `cascade/Audit.v` — not ported (assumption audit; superseded by `Audit/CascadeWave1.lean`).
- `experiments/plddt_spectral/coq/AminoAcid.v` — ported (`Experiments.PLDDT`; 3 rows). 0 axioms/admits.
- `experiments/plddt_spectral/coq/Spectral.v` — ported (`Experiments.PLDDT`; 8 rows). 0 axioms/admits.
- `experiments/plddt_spectral/coq/Gershgorin.v` — ported (`Experiments.Gershgorin`; 4 rows). 0 axioms/admits (Rocq's two Stdlib real axioms correspond to L1 here).
- `experiments/plddt_spectral/coq/Audit.v` — not ported (assumption audit; superseded by `Audit/ExperimentsWave1.lean`).


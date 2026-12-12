# TDLean.AIML — what `ai-ml/` actually contains

A port of the content of `ai-ml/` (28 Rocq files). Every headline is axiom-guarded in
`TDLean/Audit/AIMLWave1.lean` (179 guards, tier L1 or better). The verdict for every result and
the disposition of every file are in `docs/migration/wave_aiml_physics_cascade.md`.

**What this is not.** No Rocq file in the directory defines softmax, an attention matrix, a
gradient, a loss surface, or a running time. `Transformer.v`'s `AttentionDist.weight_sum` is a
`True` placeholder; every complexity claim is a literal (`∃ steps, steps = 1`) or follows from a
false axiom; the three "P = NP" theorems are vacuous. What there is: the honest cores below,
mostly absent in Rocq, and a long list of inconsistent axioms and false admitted lemmas.

| Module | Rocq | Content |
|---|---|---|
| `Transformer` | `Transformer.v`, `transformer_attention_hidden_witness.v` | unique-minimum "Observer" model; **the wall `iff` (Admitted) is false** (`![1,1,2]`); softmax is a positive probability vector; scaled dot-product attention `softmax(QKᵀ/√d)V` is row-stochastic, lands in the hull of the values, is invariant under permuting key/value pairs and equivariant under permuting queries |
| `TransformerTemporal` | `llm_temporal_inversion.v` | counting vs ordering; **the admitted "results" are inconsistent** (identity preservation is `rfl`); three admits proved (incl. a Cantor/Lawvere diagonal); IEEE-754 non-associativity as an explicit hypothesis |
| `Codec` | `encoder.v`, `decoder.v`, `encoding_decoding_learning.v`, `learning_symbol_mapping.v` | general factor-recovery round-trip (Rocq: 5 examples); Fano involution pipeline; two false admits refuted |
| `Language` | `Language.v`, `LanguageFunctor.v`, `gen_lang_model.v` | collapse-functor kernels and their order; trust meet-semilattice; typing fragment with soundness inversions; `type_zone_partition` (Admitted) false |
| `SAT3` | `SAT3Computer.v` | 3-CNF over Bool; 3-SAT decidable by finite search; no bounded-prefix procedure decides it; `SAT3PolyTimeConjecture : Prop` (never asserted); **`d_bounded`, `locate_deterministic` inconsistent** |
| `SAT3Operations` | `SAT3Operations.v` | clause-set operations; **three inconsistent axioms**; six false admits, each with its true version (e.g. the actual resolution rule) |
| `SAT3English` | `SAT3English.v` | English → 3-CNF encoding verbatim; the "disjoint dimensions" collide, making a well-formed negation unsatisfiable |
| `ComputerIso` | `iso_computer.v` | the solver always returns `None`; **`rank_difference_decreases`, `np_encode`, `bootstrap_spans_gl` inconsistent**; `P_equals_NP` vacuous |
| `ComputerBalanced`, `ComputerCodeGen` | `BalancedComputer.v`, `CodeGen.v` | `t ↦ 1 − t` and its fixed point `1/2`; the 7 → 4 construct collapse |
| `Agents`, `AgentsProofLimits` | `AgentInvariant.v`, `explorer.v`, `agent_pipeline.v`, `AIProofLimits.v` | the formal-system tower is stationary (three axioms become theorems); explorer invariant I5 false; **`godel_ceiling` inconsistent**; the ceiling theorem holds iff nothing is true |
| `Memory` | `MemoryTriple.v` | against the real cosine: range corrected, `D ∈ [0, 2]`, stable-section axioms force a constant label |
| `Learning`, `LearningDiamond` | `gradient_descent_loss0.v`, `MachineLearning.v`, `ml_gap_filling.v`, `topos_learn.v`, `DiamondLearning.v`, `FieldDerivedClassifier.v` | gradient descent on a quadratic (closed form, contraction, convergence, exact hit iff `ηa = 1`); gap-filling training converges; four false admits refuted; `{I,N,F} ≅ ({1,−1,0}, ×)` and diamond training never converges |

Not ported as files: `transformer_attention_hidden_witness.v`, `gen_lang_model.v` (record-field
projections over coinductive streams), `VoiceStabilization.v` (conclusions set to `True`/`False`
by hand), `agent_pipeline.v` (literal rational comparisons).

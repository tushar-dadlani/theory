# Unnamed-results wave: ai-ml, biology, and the rest (agAB, group `aiml_bio_rest`)

This wave gives a disposition to every Coq result in the current unnamed lists
(`/var/tmp/unnamed_now/`) for six directories. Those lists hold the results that no Lean
`ORACLE:` line named yet. Each result gets one verdict, with a Lean declaration or a reason. The
rows are in `docs/migration/dispositions/<dir>.tsv`.

## Counts

| Directory | Rows | PORTED | TABLE | COVERED | DUPLICATE | FALSE | NOT-PORTED |
|---|---:|---:|---:|---:|---:|---:|---:|
| ai-ml | 156 | 32 | 37 | 16 | 4 | 0 | 67 |
| biology | 84 | 28 | 33 | 6 | 4 | 0 | 13 |
| spectral-theory | 42 | 13 | 0 | 0 | 1 | 0 | 28 |
| experiments | 9 | 9 | 0 | 0 | 0 | 0 | 0 |
| cascade | 8 | 3 | 0 | 5 | 0 | 0 | 0 |
| physics | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| **total** | **300** | **85** | **70** | **27** | **9** | **0** | **109** |

Every row of each unnamed list appears exactly once. The tool checked for missing and unused
keys before writing each file.

## New Lean files

| Module | Theorems | Guard |
|---|---:|---|
| `TDLean.AIML.CoqCover1` | 27 | `TDLean.Audit.AIMLCover1` |
| `TDLean.AIML.CoqCover2` | 18 | `TDLean.Audit.AIMLCover2` |
| `TDLean.Biology.CoqCover1` | 36 | `TDLean.Audit.BiologyCover1` |
| `TDLean.Spectral.CoqCover1` | 13 | `TDLean.Audit.SpectralCover1` |
| `TDLean.Experiments.CoqCover1` | 9 | `TDLean.Audit.ExperimentsCover1` |
| `TDLean.Cascade.CoqCover1` | 3 | `TDLean.Audit.CascadeCover1` |

All twelve modules are registered in `lean/TDLean.lean`, after the NumberTheory covers.

Every theorem has a `#guard_msgs (whitespace := lax) in #print axioms` guard: 106 in all.

**Tier.** The highest tier is **L1** (`propext`, `Classical.choice`, `Quot.sound`). The 106
guards break down as follows:

| Axioms | Guards |
|---|---:|
| full L1 set | 42 |
| `[propext, Quot.sound]` | 7 |
| `[Quot.sound]` | 1 |
| `[propext]` | 15 |
| none | 41 |

The Spectral and Experiments covers are L1 throughout, from real analysis and `Finset` sums.
None of the six modules uses `sorry`, `axiom`, `opaque`, `unsafe` or `native_decide`.

## Notable findings

### ai-ml

1. **`FieldDerivedClassifier.v` now has real verdicts.** It is byte-identical to
   `number-systems/FieldInverse.v`, whose rows were recorded as DUPLICATE of the ai-ml names.
   - `position_is_chars`, `pipeline_nonempty` and `pipeline_bounded` are PORTED.
   - The eight `verify_*` rows are TABLE, on `LearningDiamond.fieldFull`.
2. **The file's comment table disagrees with its own theorems.** The comment classifies
   "true" (4 letters) as `N` and "false" (5 letters) as `I`. The proved values are the reverse:
   `field_full 4 = I` and `field_full 5 = N` (`verify_true`, `verify_false`).
3. **Most ai-ml rows are vacuous.** The 67 NOT-PORTED rows are mostly of three kinds:
   - record-field projections, with the field set by hand;
   - definitions unfolded to `True`/`False`, or to `P -> P`;
   - witnesses equal to the value itself.

   The reasons recorded by the earlier ai-ml wave were re-checked against the statements.
4. **Six rows rest on `Admitted` statements over uninterpreted `Parameter`s:**
   - in `gen_lang_model.v`: `standard_lm_cannot_close_gap`;
   - in `llm_temporal_inversion.v`: `transformer_composition_preservation_fails`,
     `transformer_type_coherence_fails` and `transformer_does_not_learn`;
   - in `MemoryTriple.v`: `override_label_in_algebra` and `MEMORY_SPECTRAL_TRIPLE`.

   Each such statement is independent of the file's axioms: it is neither provable nor
   refutable until the parameters are fixed. These rows are NOT-PORTED, not FALSE.

### biology

5. **`bio_dirac_proofs.v` has one genuine port, a Gershgorin-style lemma.**
   `gershgorin_gap_lower_bound` states that disjoint Gershgorin discs have nonnegative
   separation. It is ported on `Biology.Dirac.discSep` and `rowRadius`.
6. **The rest of that file is mostly labels.**
   - The evolutionary order is the literal numbering `Primitive = 0 < … < CancerState = 7`
     (TABLE).
   - `zero_gap_implies_connes_collapse` is just `x = 0 → ¬ 0 < x`.
   - `positive_gap_implies_connes_separation` takes the separation itself as its witness.
   - `spectral_gap_is_plddt_lower_bound` returns its own hypotheses.
7. **`double_helix.v` mixes true results with false admits.** `helix_op_comm` is true, and
   its Coq proof uses only `law2_comm` and `law3_comm`, not the file's false admits. It is
   ported.
8. **`ProteinPrime.v` repeats a statement.** `level5_prime_count` is the same statement as
   `secondary_structure_count` (`2^5 − 1 = 31`): DUPLICATE. The amino-acid classifier is an
   atom-count tag with no biological support, as `wave_arc_biology.md` already found.

### spectral-theory

9. **Coq's Newman cut-off layer is now partly ported.** `wave_spectral_newman.md` (finding 3)
   left this layer out as an artefact, and it stays outside the Lean proof of the prime number
   theorem. Its elementary facts are now ported on `Spectral.CCutoff.psi`, so that these rows
   point at checked statements:
   - `tcut`: bounds, Lipschitz constant `1 + 2/del`, continuity, and equal to 1 near the disc;
   - `chir`: bounds, the values 0 and 1, and continuity;
   - `Kcut = newmanKernel` off the inner disc, and holomorphic there;
   - `LeftDisk`: convex and open;
   - `d ≤ R` for the chord.
10. **The other 28 spectral-theory rows stay NOT-PORTED**, for the reasons that wave already
    gave:
    - global-continuity cut-offs (`gtrunc`, `Gdt`, `Kcut` continuity);
    - scaffolding for the primitive-based deformation;
    - `pathint` continuity witnesses and positivity one-liners in E6.

    `dl_le_Rc` (E6) is the same statement as `d_le_Rr` (Deform): DUPLICATE.
11. **`XiCountData.Ncount_50_ge_9`** was left unported by this wave (it needed the nine-zero
    certificate). It has since been ported (`Spectral/XiCountData50.lean`, from
    `ZeroCountSandwich.zero_count_sandwich`; guard in `Audit/SpectralZerosWave2`), and its row
    in `spectral-theory.tsv` is now PORTED. The table above records this wave's verdicts.

### experiments, cascade, physics

12. **experiments.** `rsum` and `gsum` are `Finset.range` sums. All nine lemmas, including
    `gsum_split` and `gsum_two_points`, are ported as restatements of mathlib lemmas.
13. **cascade.** Five rows already existed in Lean under the same names but without an `ORACLE`
    tag:
    - `chkAux_true`, `chkAux_false` and `wf_supp_lt` in `Cascade/Tower.lean`;
    - `Example.wf_healthy` and `Example.wf_cancer` in `Cascade/Observable.lean`.

    They are COVERED. The tags were not added to those files.
14. **physics.** `gauge_invariant_table` is vacuous: `make_TTB` never reads the gauge argument
    when it builds the `table` field.

## LEDGER-worthy items (`lean/LEDGER.md` was not edited)

- 300 unnamed results were dispositioned:
  - ai-ml 156, biology 84, spectral-theory 42;
  - experiments 9, cascade 8, physics 1.
- Verdicts: 85 PORTED, 70 TABLE, 27 COVERED, 9 DUPLICATE, 109 NOT-PORTED, and 0 FALSE.
- The highest tier is L1.
- Six new modules (`<Area>/CoqCover<N>`), with six guard files (`Audit/<Area>Cover<N>`).
- The `FieldDerivedClassifier` comment-versus-theorem mismatch (finding 2).
- The `Cascade` results that exist in Lean without `ORACLE` tags (finding 13).

## Checks

- **One build of all six guard modules** (`lake build TDLean.Audit.AIMLCover1 … TDLean.Audit.CascadeCover1`):
  it exits with 0. It ran in a capped `systemd-run`
  unit under the build lock.
- **Joint-import clash check:** a scratch file imports all twelve new modules and is run with
  `lake env lean`. It exits with 0.
- **`scripts/check_sorry.sh`:** OK, 9360 files clean (no sorry, axiom, native_decide, opaque or unsafe; no banned imports outside `TDLean/Audit/`).

# Unnamed-results wave: the symbol ladder (`01-symbol-point/` – `05-higher-symbols/`)

Phase 2 of the Coq migration (brief: every Coq Theorem/Lemma/Corollary/Proposition/Fact/Remark
not named by a Lean `ORACLE:` line gets a checked or recorded outcome). This write-up covers the
five symbol directories, 1,299 results. Material for one summary section of `lean/LEDGER.md`.

* Modules: `lean/TDLean/Symbols/CoqCover{1,2,10,11,12,20-24,30-37,40-45,50-52,60-62}.lean`
  (namespaces `TDLean.Symbols.CoqCover<N>`).
* Guards: `lean/TDLean/Audit/SymbolsCover<N>.lean`, same `N`, all registered in
  `lean/TDLean.lean`. Every new theorem has a `#print axioms` guard; all are at tier L1
  (`propext`, `Classical.choice`, `Quot.sound` or fewer). No `sorry`, `axiom`, `opaque`,
  `unsafe` or `native_decide`.
* Records: `docs/migration/dispositions/{01-symbol-point,02-symbol-line,03-symbol-triangle,
  04-symbol-square,05-higher-symbols}.tsv`, one row per result
  (`file, line, coq_name, VERDICT, lean_decl_or_reason`). Each (file, name) row of the
  unnamed list appears exactly once (checked at merge time; no mismatches).

## Verdict counts

| directory | COVERED | TABLE | PORTED | FALSE | DUPLICATE | NOT-PORTED | total |
|---|---|---|---|---|---|---|---|
| 01-symbol-point | 19 | 17 | 71 | 0 | 0 | 1 | 108 |
| 02-symbol-line | 9 | 33 | 28 | 0 | 3 | 12 | 85 |
| 03-symbol-triangle | 25 | 304 | 196 | 9 | 26 | 28 | 588 |
| 04-symbol-square | 0 | 78 | 24 | 6 | 0 | 2 | 110 |
| 05-higher-symbols | 24 | 213 | 127 | 0 | 0 | 44 | 408 |
| **total** | 77 | 645 | 446 | 15 | 29 | 87 | 1299 |

Most of the ladder is finite tables (TABLE: one `decide` batch per file section, definitions
transcribed verbatim). NOT-PORTED rows are literal arithmetic on defined constants
(`6 + 1 = 7`, `angle_I := 45`), `x = x`, `∃ t, e = t`, or results resting on an axiom set
already refuted in Lean; each row gives the reason.

## New false results (15 FALSE rows, plus refuted axioms)

* `03-symbol-triangle/DualPrism.v`: the Admitted capstone `other_side_of_prism` and the lemmas
  `map_fixed_only_Map`, `dual_reads_codomain` are FALSE (`CoqCover20.DualPrism.*_false`;
  counterexamples `I_in`, `(0,0,0)`, `F_out = (1,0,1)`, `N_in`). The true relation between the
  two projections is a cyclic rotation of coordinates, not the Fano map:
  `CoqCover20.pDual_eq_pFwd_rot : P_dual v = P_fwd ⟨v.b2, v.b3, v.b1⟩`.
* `03-symbol-triangle/HumanTriple.v`: `BIOLOGY_EXPLAINS_BODY`, `BIOLOGY_CANNOT_EXPLAIN_MIND`,
  `HARD_PROBLEM_IS_STRUCTURAL`, `HUMAN_TRIPLE` are FALSE, and all six of the file's axioms
  (which "directly encode the conclusions") are refuted from the record definitions alone
  (`CoqCover44.*_false`, `CoqCover44.axioms_refuted`).
* `03-symbol-triangle/triadic_rational_numbers.v`: `triadic_has_omega_divisors` (Admitted) is
  FALSE: no product of two non-`F` numbers has phase `F`
  (`CoqCover41.Rat3.triadic_has_omega_divisors_false`).
* `03-symbol-triangle/triadic_real_numbers.v`: `i_to_n_through_omega` is FALSE
  (`CoqCover37.i_to_n_through_omega_false`; it restates the inconsistent
  `Axiom phase_mixing_limit`).
* `03-symbol-triangle/triadic_type_theory.v`: `Axiom triadic_univalence` is inconsistent
  (`TId x y` forces `x = y`, hence `PhI = PhN`): `CoqCover33.triadic_univalence_false`.
  Results resting on it are NOT-PORTED with that reason.
* `04-symbol-square/InfinityThroughApex.v`: `holographic_invariant` (proved in Rocq from the
  Admitted, false `combined_always_xor_diag`) and the master `infinity_through_apex` are FALSE
  at `d = (2,0,0)` (`CoqCover11.holographic_invariant_false`,
  `CoqCover11.infinity_through_apex_false`); true over 𝔽₂ (`Refutations.apex_mod_two`).
* `04-symbol-square/diagonal_comparator.v`: `fixed_iff_diag` is FALSE (the "swap" `T` is the
  identity; fails at `(0,1)`): `CoqCover11.fixed_iff_diag_false`; the true statement for the
  real swap is `Refutations.swap_fixed_iff_diag`.
* `04-symbol-square/zero_degenerate.v`: `zero_is_bottom` (Aborted in Rocq) is FALSE at
  `P = True, x = 0` (`CoqCover11.zero_is_bottom_false`).
* `04-symbol-square/triadic_complex_numbers.v`: two Admitted results are **independent** of the
  file's four axioms. `tc_conj_dual_involutive` fails in `ℤ` with `Ropp := 0` and holds when
  `Ropp` is an involution; `classical_plane_imaginary` fails in `ℤ` with `R0 := 2` and holds in
  `ℝ` with the intended constants (`CoqCover12.*_false`, `CoqCover12.*_of`, `*_real`).
* `03-symbol-triangle/FanoGeneratingFunction.v`: the literal list `GF_coeffs` is wrong in its
  last two entries: `W 4 = 4676` (not 4900), `W 5 = 29008` (not 32116)
  (`CoqCover23.GF_coeffs_wrong`); `GF_all_mult_7` checks the literals, not `W`.

## Vacuity and overclaims

* `01-symbol-point/vanishing_point.v`: `at_fixed_point F` (truth = provability) can never hold,
  since every such system carries a true, unprovable Gödel sentence
  (`CoqCover1.GSystem.at_fixed_point_false`). Every result assuming it is vacuous, and
  `unity_of_one_infinity_zero`, `vanishing_point_characterization` are `False ↔ False`.
* `01-symbol-point/UnitProperties.v`: unit property A is excluded middle, so it holds for every
  system (`CoqCover2.unitA_every_system`); the "Millennium problems have unit property A"
  results say nothing about those problems.
* `05-higher-symbols/Sym9_derived_invariant.v` is byte-identical to `Sym9_global_invariant.v`
  (both named on the same `CoqCover60` theorems); likewise `three_proofs_1.v` = `three_proofs.v`
  (26 DUPLICATE) and `encoding_any_symbol_variant.v` = `encoding_any_symbol.v` (3 DUPLICATE).
* `05-higher-symbols/full_9sym_invariant.v`: its `compose7` on `L5F` is a different table from
  the GHS `compose7` (e.g. `F_in` does not absorb `I_out`); transcribed verbatim
  (`CoqCover62`). The "homomorphic invariant" of the title is refuted in
  `HigherTables.l5_to_l7_not_hom`. The Sym9 files' `apply_map` and `SevenSymbolBridge.v`'s
  `sym7_compose` are verbatim the GHS table (`CoqCover60.applyMap_eq_compose7`).
* `02-symbol-line/HalfRayCone.v`: the half-ray counts are literals in Rocq; here they are
  derived as Fano fibre sizes (`CoqCover10.fiber_counts`, `CoqCover10.half_ray_counts`).
* `03-symbol-triangle/TriadicMeasure.v`: `measure_phase` reads two sample points; it is not a
  measure. `three_proofs.v`: `false_is_provable` is "`Unit` is inhabited";
  `TOWER_VALIDATED_BY_PERELMAN` and `every_fs_simply_connected` restate the kernel ⊆ domain field.
* `03-symbol-triangle/triadic_set_theory.v`: 22 results rest on the inconsistent `TSet`
  interface (`Foundations.Diagonal.tset_interface_false`): NOT-PORTED.
* `05-higher-symbols/Layers.v`: `uniqueness_of_hopf_coord` (Admitted) is already refuted
  (`HigherCounts.hopf_uniqueness_false`); the "crossing coefficients" are definitions.

## Real mathematics newly ported

* `03-symbol-triangle/unit_triangle.v` (Admitted in Rocq, now proved, `CoqCover36`):
  `heptagon_not_constructible`, `heptadecagon_constructible`, and the Fermat-polygon perimeter
  results `fermat_perimeter_increasing` (new lemma `perimeter_lt_perimeter`: `2n·sin(π/n)` is
  strictly increasing), `fermat_gap_decreasing`, `fermat_perimeter_cauchy`,
  `fermat_sequence_limit_is_2pi`. Still not ported (recorded NOT-PORTED): `cos_2pi_17_in_tower`,
  `cos_2pi_7_not_in_tower`, `no_finite_tower_for_pi` (need field-degree theory / Lindemann);
  `fermat_polygon_cos_in_tower` and `fermat_perimeter_in_tower` are false at `k = 5` as stated
  (no primality hypothesis; Gauss–Wantzel is not in mathlib).
* `05-higher-symbols/Layers.v`, `PredicateExtractTower.v` (`CoqCover61`): elementary real
  analysis on `S³ ⊂ ℂ²` (Hopf coordinate in `[0,1]`, swap fixed level `½`), `1/n → 0`, the
  differences of `1/(n+1)`.
* `01-symbol-point/OriginPassage.v` (`CoqCover2.originPassage`): all 14 results for any
  realisation of the file's four `tower_coord` axioms (realisable: `TowerCoord.trivial`).

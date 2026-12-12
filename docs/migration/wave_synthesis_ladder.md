# Wave: `06-synthesis/` and the completion of the symbol ladder (`00-foundations/` – `04-symbol-square/`)

Write-up in the format of `lean/LEDGER.md` §3.4, to be folded into the ledger. Modules:
`lean/TDLean/Foundations/{Diagonal,AxiomSets,Tables}`, `lean/TDLean/Synthesis/{Tower,Cores}`,
`lean/TDLean/Symbols/{Polygon,Refutations,Square}`. Guards: `lean/TDLean/Audit/{FoundationsWave1,
SynthesisWave1,SymbolsWave2}.lean` (125 headlines, all at tier L1 or below; 48 are axiom-free).
Overviews: `lean/TDLean/{Foundations,Synthesis}/README.md`, `lean/TDLean/Symbols/README.md`.

All 28 files of `06-synthesis/` and all 98 files of steps 0–4 (`00-foundations/` 48,
`01-symbol-point/` 8, `02-symbol-line/` 9, `03-symbol-triangle/` 26, `04-symbol-square/` 7) were
read in full. Every finding below was re-checked by hand, by a Lean proof, or by computation
(python; for real-valued claims a dense numerical scan) before being recorded.

## Headline findings

1. **The conceptual foundation postulates everything it is about.** No file of `00-foundations/`
   derives a diagonal, fixed-point, incompleteness or "collapse" fact: `G ↔ ¬Prov G`,
   "`T ≃ (T → T)`", "the Gödel sentence is unprovable", "the observer is unstable" are all
   `Axiom`, `Parameter`, `Variable` or record fields. The mathematics they gesture at is short and
   classical, and is now proved (`Foundations.Diagonal`): **Lawvere's fixed-point theorem** (not in
   mathlib), from which a reflexive type is at most a point (so `holonomy_axiom_reduction.v:110
   Axiom ReflexiveType`, "unprovable in CIC", is `Unit` and nothing else), naive comprehension is
   Russell's paradox, and the diagonal sentence of a sound predicate is true and unprovable.
2. **Most of the Gödelian / observer / collapse axiom sets are inconsistent or vacuous**
   (`Foundations.AxiomSets`, list below). `godelian_space.v`'s axioms make *every* formal system
   inconsistent; `CollapseStability.v`'s `F_C` proves every proposition, so all its "stability"
   theorems assume something false; in `collapse_axiom.v` a collapse-founded system proves
   nothing; `ObserverInstability.v` has three axioms that each prove `False`.
3. **The capstone tower never moves** (`Synthesis.Tower`). The `FormalSystem`/`InfoSystem` used by
   `Capstone.v`, `GHS.v`, `Final.v`, `FixedPoint.v`, `VanishingUnit.v`, `HalfBakedKernel.v`,
   `closed_info_system.v` carries `kernel ⊆ domain` as a field, so the step
   `(D, K) ↦ (D ∪ K, K \ D)` returns `(D, ∅)`: the tower is constant from stage 1
   (`tower_succ_eq`), and every "convergence", "kernel vanishes at the limit", "one step closes the
   gap" is this. `Capstone.v:77 PERELMAN` is `is_sphere (tower_step F) ↔ closed_manifold F`
   (`perelman_iff`); the only non-literal field of `CAPSTONE` (`:141`) is
   `[0,1] \ (0,1] = {0}`.
4. **No Millennium problem is stated faithfully anywhere in `06-synthesis/`.** `CrossVerify.v`
   asserts them as file-local axioms (Poincaré, Navier–Stokes, P ≠ NP are opaque
   `Axiom X : Prop` with `Axiom x : X`; BSD and RH are about uninterpreted `Parameter`s; Hodge's
   definition reduces to `∃ cycles coeffs, True` and is provable); `UniversalTheorem.v` re-exports
   them under a banner "PROVABLE … introduces no new axioms". `Unified.v` defines "solved" as "a
   free real `Parameter` equals 0" and reaches its theorems through a false Admitted lemma.
   `HardProblems.v`/`HardScienceProblems.v` only name them.
5. **Twenty-three more files prove `False`** beyond those in §3.4 (an Admitted lemma is an axiom;
   each has a false closed instance or an inconsistent axiom), and four existing §3.4 entries are
   sharpened (`set_witnessing.v` is inconsistent, not just false at `n = 0`; `InfinityThroughApex.v`
   has 2 admits, not 4; `tLe` is the total lexicographic order; `diagonal_comparator.v:23` is also
   false).

## Verdict table

| Lean | Coq oracle | Verdict | Note |
|---|---|---|---|
| `Foundations.Diagonal.lawvere`, `not_surjective_prop` | `VanishingPoint.v:51 diagonal_is_disagreement`; `cascade_conservation.v:32` | **absent-in-Coq** | Lawvere: `e : A → (A → B)` surjective ⇒ every `f : B → B` has a fixed point. The files name "the diagonal" and "Lawvere" but never use surjectivity. Cantor is the case `B = Prop`. |
| `fixedPoint_of_reflexive`, `subsingleton_of_reflexive` | `cascade_conservation.v:28-32 Hom_iso, Hom_iso_inv, A3_apply` | **absent-in-Coq** | A3 is Lawvere's hypothesis: every `f : G → G` has a fixed point, so `G` has at most one element. |
| `subsingleton_of_diagonal`, `unique_of_diagonal`, `reflexiveType_unit` | `holonomy_axiom_reduction.v:110 Axiom ReflexiveType`; `holonomy_conjecture.v:93,100` | **strengthened** | The axiom "cannot be proved in CIC" (banners `:106`, `:336`): `Unit` proves it, and it has no other model. `:212 S1_exists` is likewise `Unit`. |
| `naive_comprehension_false`, `tset_interface_false` | `triadic_set_theory.v:52-56 mkTSet, smembers_mkTSet` | **corrected** | The axiomatised `TSet` interface is naive comprehension: Russell, `False`. |
| `godel_of_sound`, `godel_of_explosive` | `CollapseStability.v:80 G_fixed_point` | **absent-in-Coq** | Sound `Prov` and `G ↔ ¬Prov G` ⇒ `G ∧ ¬Prov G`; explosive `Prov` ⇒ `¬G` (the file's "collapse: G is FALSE"). |
| `retraction_iff_surjective`, `retraction_of_injective` | `GodelianSpace.v:141 Collapse`, `:400 Axiom permanent_wall` | **corrected** | A retraction exists iff a surjection does; any injection from a nonempty type has one. So "no collapse NP → P, P nonempty" is false once P ⊆ NP. Consistent only as a statement about opaque types. |
| `range_eq_fixedPoints_of_idempotent` | `ParadoxResolver.v:350 master_paradox_resolver` | **absent-in-Coq** | The only real content of the file (idempotence of its two endomorphisms). Mathlib has `⊆` only. |
| `iff_of_gap_dual` | `BoundaryTheorem.v` (`bt_gap`, `bt_dual`) | **absent-in-Coq** | `B → P` and `¬B → ¬P` give `B ↔ P`: every boundary theorem has width 0. |
| `unique_fun_iff` | `holonomy_conjecture.v:59-68, :74 witness_unique` | **absent-in-Coq** | `A → B` is contractible iff `A` is empty or `B` a point. |
| `not_surjective_to_prod_self` | `generative_law.v:135 kron_type_strictly_larger` | **strengthened** | No map `X → X × X` is onto when `2 ≤ |X|`. |
| `AxiomSets.DeclaredContradiction.false`, `declaredContradiction_minus_godel_second` | `declared_contradiction.v:40,43,69,71` | **confirmed** (§3.4) | Intuitionistic derivation; all four axioms are needed. |
| `cascade_A1_false` | `cascade_conservation.v:17 A1` | **confirmed** (§3.4) | |
| `GodelianSpaceAxioms.not_consistent` | `godelian_space.v:112, :117, :158, :491` | **corrected** | `augment_stronger` raises the position, `flow_decreases_entropy` at the P-vs-NP position `0` forbids it: **every system is inconsistent**, so all `consistent F → …` theorems are vacuous and every "millennium problem" is refutable. |
| `CollapseStabilityAxioms.not_consistent_F_C` | `CollapseStability.v:76, :88 F_C_collapses` | **corrected** | `F_C_collapses`'s premise ignores `P`: `F_C` proves `False`. `perturbation_{1,2,3}_stable`, `collapse_fixed_point_is_stable` assume `consistent F_C`: vacuous. Banner `:21` says they are proved consistent. |
| `CollapseAxioms.proves_nothing`, `not_contains` | `collapse_axiom.v:248, :310, :332, :347` | **corrected** | A collapse-founded system proves nothing; with the Admitted `:347`, none exists, so `:347, :426, :524, :631` are vacuous. |
| `cause_perturbation_false`, `effect_perturbation_false`, `self_observation_false` | `ObserverInstability.v:159, :165, :174` | **corrected** | `FormalSystem` is a concrete record, so the axioms are refutable; each proves `False`. True version: `kernel_erase_empty_iff`. |
| `godel_gap_approached_false` | `PhilosopherGap.v:322` | **corrected** | `1/(n+1)`, `n ≥ 3`, stays `1/20` from `3/10`: the axiom proves `False`. |
| `Tables.law3_eq_add`, `law3_identity_C`, `gap_close_step_false`, `law2_not_assoc` | `foldcollapse.v:54 the_law3`, `:133 gap_close_step` | **corrected** | `the_law3` is `ℤ/3` with identity **C**; `the_law2` (NOR) is not associative, so `helix_op` is not a monoid and all seven Admitted lemmas (`:133, :139, :186, :201, :231, :292, :337`, and `:391`) are false. `biology/double_helix.v:128` has the same error. |
| `law2_self`, `collapse_breaks_oscillation_false`, `_true` | `collapse.v:69, :113` | **corrected** | False at `seed = One`. `NOR(c, c) = ¬c` (only a comment in Rocq). |
| `kernel_is_generated_false` | `closed_info_system.v:61` | **corrected** | False at `e = []` (`Final.v:57` has the fixed form). |
| `dr_plus_M5`, `mod_shift_delta` | `WitnessLemma.v:450, :461`; `:484 shift_delta_uniform` | **strengthened** | Both admits are true (`omega`). |
| `bridge_hom` | `WitnessLemma.v:327` | **confirmed** | |
| `gdIterate_eq`, `gdIterate_tendsto` | `PoleCollapse.v:157, :172 POLE_COLLAPSE` | **strengthened** | Closed form `(1−2η)ⁿ r`; convergence for `0 < η < 1` (Rocq: monotonicity for `η < 1/2`). |
| `phi_self_similar`, `phi_times_phi_conj` | `GodelianSpace.v:231, :239` | **confirmed** | |
| `hodge_coord_is_fixed` | `UnitProperties.v:328 Axiom hodge_coord_is_fixed` | **strengthened** | An axiom there; `φ − 1 = 1/φ`. |
| `phi_exponent_lt_one` | `active_region_polynomial.v:63` (Admitted) | **strengthened** | `log₂ φ < 1`. |
| `hopf_map_mem_sphere` | `GodelianSpace2.v:62` | **absent-in-Coq** | The file names the Hopf fibration but defines only `2s − 1`. |
| `not_injective_of_finite_hash`, `identity_binding` | `cas_core.v:59 Axiom collision_resistant`, `:132` | **corrected** / **strengthened** | The axiom asserts an injective hash (consistent only because `Hash := ℕ`); `identity_binding` needs no axiom. |
| `Synthesis.Tower.KSystem.step_domain`, `step_kernel`, `tower_domain`, `tower_kernel_succ`, `tower_succ_eq`, `limit_domain` | `Capstone.v:35-59`; `GHS.v:113, :119, :130`; `FixedPoint.v:55, :104`; `VanishingUnit.v:127, :137`; `HalfBakedKernel.v:149` | **absent-in-Coq** (headline) / **strengthened** | The tower is stationary. `FixedPoint.v`'s `fixed_point_stable`, `fixed_point_domain_stable` need no fixed-point hypothesis. |
| `perelman_iff` | `Capstone.v:77 PERELMAN` | **strengthened** | An `↔`, with no topology in it. |
| `Icc_diff_Ioc_zero`, `vanishing_point_unique` | `Capstone.v:101 geo_fixed`, `:131 iso_geo_unique`, `:141 CAPSTONE`; `VanishingPoint.v:280, :308` | **confirmed-but-trivial** | |
| `insert_Ioc_eq_Icc_iff` | `VanishingFixedIso.v:154 both_unique_completion` | **confirmed** | |
| `observer_exists_unique` | `GHS.v:17`, `CoreTheory.v:65`, `GapsClosing.v:56` | **strengthened** | Rocq assumes the minimum exists; only `∃ n, S n` is needed. |
| `cannot_self_observe_kernel_false` | `MutualStabilization.v:129` (Admitted) | **corrected** | False (empty-kernel system); the file proves `False`. Banner `:15` "Zero Admitted". |
| `solved_iff_identity_false` | `Unified.v:103` (Admitted) | **corrected** | `hom_entropy` is a free field: identity map with entropy 1. `Millennium_Problems_Unified` (`:259`) and `Millennium_Self_Proves` (`:377`) are "proved" only through it. |
| `Cores.separates_iff_not_divides`, `separates_of_lt` | `GapSynthesis.v:115, :167` | **confirmed** | `q > 1` and primality are not needed. |
| `exists_prime_separating` | `GapSynthesis.v:285 GAP_SYNTHESIS_IS_CRT` (Part 3 prose) | **absent-in-Coq** | A fresh prime separating every pair always exists. The "IS_CRT" theorem contains no CRT. |
| `fGap_pos`, `fGap_strictAnti`, `fGap_tendsto` | `CoreTheory.v:270, :319`; `HardProblems.v:126, :133`; `MathAsEffect.v:250`; `SelfCollapse.v:282` | **confirmed-but-trivial** | |
| `fGap_lt_third_iff` | `PairInvariant.v:170, :186` | **confirmed** | |
| `walk_eq`, `attractor_walk_N_resolves_false`, `attractor_walk_I_stable_false` | `GeneratorAttractor.v:92, :98, :132` (Admitted) | **corrected** | All three false (`walk N 2 = N`; `walk I 1 = N`); the walk is `s·(−1)ⁿ`. Banner `:143` "ZERO Admitted". |
| `swap_preserves_law_false`, `swap_nor`, `theLaw_self` | `samesamebutdifferent.v:33` (Admitted), `:38` | **corrected** | False at `(Zero, One)`; the file proves `False`. True law: De Morgan. |
| `metric_triangle_false`, `metric_eq_zero_iff` | `tautology.v:117 metric`, `:128, :138` | **corrected** | `d(t₂, t₃) = 8 > 3 + 4`: not a metric. Zero distance ⇔ equality (comment `:145`, never proved). |
| `sOR_eq_sXOR`, `sOR_I_I`, `tintAdd_not_assoc`, `tZero_absorbing` | `SymbolicUniverse.v:336, :345, :348, :234` | **corrected** | "OR" = "XOR" and `OR(I, I) = N`; `TInt` addition is not associative and its "zero" absorbs. |
| `Interp.map_op`, `intInterp` | `InterpretationTheorem.v:93, :450` | **absent-in-Coq** | The transfer theorem the file announces but never states; `Interp` is never instantiated in Rocq (its "Boolean interpretation" is not one). |
| `affine_involutive`, `affine_fixed_iff`, `affine_semiconj` | `HardScienceProblems.v:120, :127, :135`; `HardProblems.v:114`; `ProofOrder.v:120` | **confirmed-but-trivial** | |
| `reflect_re_eq_iff` | `millennium_status.v:32` | **confirmed-but-trivial** | |
| `correction_decreases_error_false`, `strict_descent_reaches_zero` | `Evolution.v:97 Axiom`, `:131 convergence` | **corrected** / **absent-in-Coq** | At `pairs = []` the axiom says `n < n`: `Evolution.v` and `Bridge.v` (which imports it) prove `False`. |
| `Symbols.Polygon.perimeter_lt_two_pi` | `unit_triangle.v:314` | **confirmed** | For every `n ≥ 1`. |
| `two_pi_sub_perimeter_lt`, `fermat_gap_bound_false` | `unit_triangle.v:354` (Admitted) | **corrected** | The bound `π²/(3n²)` is false (`k = 0`: 1.087 vs 0.366); true: `π³/(2n²)` for `n ≥ 4`. |
| `ngon_limit` | `projective_genesis.v:521, :742` (Admitted) | **strengthened** | `n sin(π/n) → π`, ε–N form verbatim. Banners `:988, :990, :1030` say no axioms remain. |
| `fermat_five_not_prime`, `fermat_prime_of_le_four` | `unit_triangle.v:257, :298` (Admitted), `:104, :107` | **corrected** / **confirmed** | `:257`, `:298` carry no primality hypothesis and fail at `k = 5` (Gauss–Wantzel side not ported). |
| `Symbols.Refutations.encodeRel_same`, `swap_preserves_encoding_iff`, `different_encodes_to_integer` | `encoding_any_sym_same_same.v:58, :94` (Admitted), `:64` | **corrected** | True versions of the §3.4 false lemmas. |
| `off_diag_moves_false`, `swap_fixed_iff_diag` | `diagonal_comparator.v:23`; `set4sym.v:54`; `GeneratorAttractor.v:54`; `rays_make_measurement.v:158`; `three_proofs.v:353` | **corrected** / **confirmed** | `:23` is also false (`T` is the identity). |
| `apex_transform_involution_false`, `combined_always_xor_diag_false`, `apex_mod_two` | `InfinityThroughApex.v:240, :422` (Admitted); `set4sym.v:267` | **corrected** | False over `ℕ` at `(2,0,0)`; true over `𝔽₂`. Both files prove `False`. |
| `omega_is_universal_root_false` | `triadic_complex_numbers.v:471` (Admitted) | **corrected** | False for every carrier `R`; the file proves `False`. |
| `fano_map_involution_false`, `map_unique_agreement_false`, `map_unique_agreement_bits` | `DualPrism.v:192, :264` (Admitted) | **corrected** | False at `(2,0,0)` and `(0,0,0)`. (`:198, :207, :572` also false, by evaluation; not ported.) |
| `phase_mul_not_assoc` | `TriadicInteraction.v:78` | **corrected** | `(N·N)·F = I ≠ F = N·(N·F)`: not the "phase monoid" of `:225`. |
| `three_must_coexist_false`, `certCompose_not_assoc` | `triadic_third_certificate.v:236` (Admitted), `:79` | **corrected** | No `N`-certificate satisfies A1 (`N∘N = I`). |
| `triadic_modus_ponens_false`, `triadic_modus_ponens_iff` | `triadic_predicate_logic.v:271` (Admitted) | **corrected** | |
| `F_is_top_false`, `tLe_total` | `triadic_natural_numbers.v:234, :246` (Admitted) | **corrected** | §3.4 listed these; now proved: `tLe` is the total lex order `N < I < F`. |
| `Symbols.Square.cell_add_self`, `cells_not_zmod4` | `set4sym.v:249 cell_xor`, `:154` | **absent-in-Coq** | Klein four-group, not `ℤ/4`. |
| `rot_eq_swap_mod_two`, `two_eq_neg_I_mul_sq` | `set4sym.v:46, :154` | **absent-in-Coq** | "swap = ×i" (prose `:141, :368`) holds only in `ℤ[i]/(2)`; `2` ramifies. |
| `affine_part_bijective`, `line_at_infinity`, `prism_fiber_card` | `DegenerateFace.v:92`; `FanoRayBundle.v:92`; `set4sym.v:288`; `HalfRayCone.v:200-209` | **absent-in-Coq** / **strengthened** | The "square base" is PG(2,2) minus a line; the fibre sizes `1, 2, 2, 2` that Rocq writes as literals are computed. |

**Counts** (63 rows, a row with two verdicts counted under the first): corrected 29,
absent-in-Coq 13, strengthened 9, confirmed 8, confirmed-but-trivial 4. 125 guarded Lean
theorems.

## Inconsistent axiom sets (prove `False`) — new in this wave

Each was re-checked; the Lean refutation is named where one exists.

- `00-foundations/ObserverInstability.v:159, :165, :174` — each axiom alone (`AxiomSets`).
- `00-foundations/PhilosopherGap.v:322` (`godel_gap_approached_false`).
- `00-foundations/foldcollapse.v:133` (and six more false admits) (`gap_close_step_false`).
- `00-foundations/mul_as_wit_comp.v:30 Axiom zero_witness` + `:79` (Admitted): forces
  `Zero (gw zero) = Zero (gw one)`, then `zero = one`, `discriminate`. Not ported (needs a
  stream-nested inductive; the derivation is three lines in Rocq).
- `00-foundations/set_witnessing.v:195` (Admitted): a false *closed* instance at `n = 0`
  (§3.4 recorded the lemma as false, not that the file is inconsistent).
- `00-foundations/active_region_polynomial.v:123 kappa_k_spec` (module-level `Hypothesis`, a
  global axiom): `bf₅(κ) = 1/2` has no solution, since `sup_{α>0} bf₀ ≈ 0.91612` (at `α ≈ 3.566`)
  `< 2^{-1/φ⁵} ≈ 0.93941`, and `bf₅ = 1` for `α ≤ 0` (Rocq's `ln x = 0` for `x ≤ 0`). Checked
  numerically; not ported (needs real-analysis bounds on `bf₀`). Also `:207 base_factor_at_log_n`
  (Admitted) is false at `n = 7, α = 4.5`.
- `00-foundations/closed_info_system.v:61` (`kernel_is_generated_false`).
- `00-foundations/collapse.v:113` (`collapse_breaks_oscillation_false`).
- `02-symbol-line/encoding_any_sym_same_same.v:58` (§3.4: false; closed instance `rank = 0, s = One`
  gives `0 = 1`).
- `03-symbol-triangle/triadic_set_theory.v:52-56` (`naive_comprehension_false`); also
  `:206 i_foundation` and `:570 ac_i` independently.
- `03-symbol-triangle/triadic_type_theory.v:556 Axiom triadic_univalence`: `TId` has only
  reflexivity constructors, so an inhabitant across phases forces `PhI = PhN`. Not ported.
- `03-symbol-triangle/HumanTriple.v:165-193`: each of the six axioms alone (e.g. `body_has_kernel`
  on a body with empty kernel). Not ported (no mathematical content).
- `03-symbol-triangle/FanoGeneratingFunction.v:245 W_div_7`: closed instance `n = 6` (§3.4 recorded
  it as false; it is also an inconsistency).
- `03-symbol-triangle/triadic_third_certificate.v:236`, `unit_triangle.v:354`,
  `DualPrism.v:192, :198, :207, :264, :572`, `triadic_predicate_logic.v:271`,
  `triadic_rational_numbers.v:334`, `triadic_set_theory.v:115, :325` — false Admitted lemmas with
  closed counterexamples.
- `03-symbol-triangle/triadic_real_numbers.v:406 i_complete`, `:414 n_complete`: force the carrier
  `R` to be a subsingleton (the `ε` binder is unused); with `:246 phase_mixing_limit` (§3.4) they
  prove `False`.
- `04-symbol-square/triadic_complex_numbers.v:471`, `InfinityThroughApex.v:240, :422`,
  `diagonal_comparator.v:18, :23` (Lean refutations in `Refutations`).
- `06-synthesis/Evolution.v:97` (and `Bridge.v` through its import),
  `Unified.v:103`, `samesamebutdifferent.v:33`, `MutualStabilization.v:129`,
  `GeneratorAttractor.v:92, :98, :132` (Lean refutations in `Synthesis`).

**Consistent but vacuous** (the key hypothesis is refutable): `godelian_space.v` (every system
inconsistent), `CollapseStability.v` (`consistent F_C` false), `collapse_axiom.v` (no
collapse-founded system proves anything), `SyntaxEmergence.v` (`no_bridge`, `complete_system`,
`zones_overlap` always false, so `:293, :319, :337` are vacuous), `vanishing_point.v` (§3.4),
`Bridge.v` (`ARCBridge r c` is empty for `r, c ≥ 1`: `obj_uniform` quantifies over every grid),
`witness_transp_eval.v` (record types with no closed inhabitant).

**Axioms that are provable:** `holonomy_axiom_reduction.v:110, :212`; `projective_genesis.v:40,
:41, :121, :216`; `godelian_space.v:62` (from `:73`); `GodelianSpace.v:84, :98`;
`SpaceAsHom.v:139, :245`; `UnitProperties.v` (all seven, classically; `:328` in Lean);
`FixedPoint.v:234`; `CrossVerify.v:64` (Hodge, `True`-shaped); `millennium_status.v:192, :200`;
`ClosedSystems.v:77` (§3.4); `collapse_axiom.v:398`; `cascade_conservation.v:20 A2`;
`zero_degenerate.v:54` (Admitted, true classically).

## Not ported (re-checked by hand)

- **No mathematical content** (enumerations evaluated by `reflexivity`, `P → P`, excluded middle,
  conjunctions of literals, record fields re-projected): `06-synthesis/{Bridge, Complete,
  CompleteMathProof, CrossVerify, Final, LotusEquivalence, MathAsEffect, SearchVerify, SharingGHS,
  SymbolicReasoningTheory, Teaching, UniversalTheorem}` (beyond the rows above);
  `00-foundations/{AxiomToProof, BoundaryAudit, BoundaryAxiom, ClosedNQ01, InvariantHierarchy,
  ObserverPosition, SpaceAsHom, SpaceFromLight, StructuralAssumption, SyntaxEmergence,
  consistency_check, core_axiom, first_observation, hidden_witness_type, mul_id_absorb_witness,
  rays_make_measurement, coinductive_hidden_witness}`; most of `03-symbol-triangle/` (see the
  per-file table). `Teaching.v` (1755 lines) is the specification of a web app's onboarding state
  machine. `BoundaryAxiom.v`'s `d² = 0` field is `d(dx) = d(dx)`. `consistency_check.v` never
  imports `collapse_axiom.v`.
- **Millennium problems as axioms**: `CrossVerify.v:54-64`, `UniversalTheorem.v:83`,
  `Unified.v:259, :377`, `millennium_status.v:183 relativization_barrier` (an uninterpreted
  predicate, not Baker–Gill–Solovay). Stating them as `…Conjecture : Prop` would be faithful only
  with real definitions, which these files do not have; nothing to transfer.
- **Duplicates**: `06-synthesis/CompleteMathProof.v` ≡ `Complete.v` (code identical; whitespace and
  one comment differ); `GapsClosing.v` ≈ `CoreTheory.v` Parts I, IV, V; `Final.v` Part 1 ≈
  `closed_info_system.v`; `GodelianSpace2.v:551-645` ≈ `GodelianSpace.v`; `PhilosopherGap.v` §§I–IV
  ≈ `PairInvariant.v`; `samesamebutdifferent.v` ≈ `encoding_any_sym_same_same.v:23-36`;
  `core_axiom.v` ≈ `SymbolicUniverse.v:131`; the `{I, N, F}` table of `first_observation`,
  `twodiagonalwitnesses`, `AxiomToProof`, `InterpretationTheorem`, `SymbolicReasoningTheory`,
  `SymbolicUniverse`, `GeneratorAttractor`, `HalfStepImplications`, `DegenerateFace` is
  `Triangle.Sym3` (§3.4); `encoding_any_symbol_variant.v`, `three_proofs_1.v` (§3.4).
- **Layering inversions**: `03-symbol-triangle/GHS_self_triple.v:79` imports `06-synthesis/GHS.v`;
  `TripleConnection.v` imports `packages/GHS` and `number-systems/`; `06-synthesis/UniversalTheorem.v`
  and `CrossVerify.v` inherit §3.4's `BoundaryTheorem` ↔ `millennium-problems` cycle.
- **True but not ported** (real analysis or Galois theory beyond this wave's scope):
  `unit_triangle.v:155, :170, :241, :264, :303, :382, :421, :463` (Gauss–Wantzel, `π`
  transcendental, monotonicity of the perimeter); `projective_genesis.v:713, :929` (`x − x³/6 < sin x`);
  Euler's `R ≥ 2r`.
- **Wrong banners** (new): `foldcollapse.v:154, :378`; `projective_genesis.v:5, :613, :820, :827,
  :846, :988, :990, :1030`; `holonomy_axiom_reduction.v:106, :328, :336, :342`;
  `active_region_polynomial.v:206, :216, :682, :712`; `CollapseStability.v:21`; `GodelianSpace.v:7`;
  `GodelianSpace2.v:21, :26, :106, :272, :475`; `ObserverInstability.v:57` ("Parameters: 7": 7
  axioms); `PhilosopherGap.v:23`; `OriginPassage.v:29`; `UnitProperties.v:29, :31`;
  `PoleCollapse.v:16-20, :41` (the distance is `π/4`); `SpaceFromLight.v:228, :244`;
  `cascade_conservation.v:184`; `consistency_check.v:12, :431, :544`; `GeneratorAttractor.v:143`;
  `MutualStabilization.v:15, :23`; `CoreTheory.v:20, :45` (uses `classic`); `UniversalTheorem.v:8-24,
  :71-76`; `SymbolicUniverse.v:21, :24-29, :317`; `SymbolicReasoningTheory.v:6`;
  `InterpretationTheorem.v:26-31`; `LotusEquivalence.v:5, :237`; `HardProblems.v:30`;
  `FanoGeneratingFunction.v:111, :576`; `HumanTriple.v:48-50`; `unit_triangle.v:485-496`;
  `InfinityThroughApex.v:86, :564` (2 admits, not 4 as §3.4 says).

## Per-file dispositions (126 files)

`P` = ported (Lean names), `W1` = covered by Symbols wave 1 (§3.4), `R` = refuted/corrected in Lean,
`N` = not ported (reason).

### `00-foundations/` (48)

| File | Disposition |
|---|---|
| `AxiomToProof.v` | N: table lookups; `triadic_op` = `Triangle.Sym3`; its computed shapes contradict its own examples |
| `BoundaryAudit.v` | N: projections of `CrossVerify.bt_diag` (gap = id); widths are literals; layering (§3.4) |
| `BoundaryAxiom.v` | N: "`d² = 0`" field is `d(dx) = d(dx)` |
| `BoundaryTheorem.v` | P: `Diagonal.iff_of_gap_dual`; category laws by proof irrelevance (trivial) |
| `ClosedNQ01.v` | N: definitional unfolding |
| `ClosedSystems.v` | N: §3.4 (`terminal_universal` provable) |
| `CollapseStability.v` | R: `AxiomSets.CollapseStabilityAxioms.not_consistent_F_C`; P: `Diagonal.godel_of_sound`, `godel_of_explosive` |
| `GodelianSpace.v` | P/R: `Diagonal.retraction_*` (refutes `permanent_wall`), `Tables.phi_*`; rest numerology |
| `GodelianSpace2.v` | P: `Tables.hopf_map_mem_sphere` (absent); rest numerology / near-duplicate |
| `InvariantHierarchy.v` | N: software specification (memory server) |
| `ObserverInstability.v` | R: `AxiomSets.{cause_perturbation,effect_perturbation,self_observation}_false` |
| `ObserverPosition.v` | N: `compose` with fallback, non-associative table; trivial |
| `PairInvariant.v` | P: `Cores.fGap_lt_third_iff`, `fGap_*` |
| `ParadoxResolver.v` | P: `Diagonal.range_eq_fixedPoints_of_idempotent`; `gaussian_product` uses truncated subtraction |
| `PhilosopherGap.v` | R: `AxiomSets.godel_gap_approached_false` |
| `PoleCollapse.v` | P: `Tables.gdIterate_eq`, `gdIterate_tendsto` |
| `ProofOrder.v` | P: `Cores.affine_fixed_iff` (= `Line.half_step_uniquely_determined`); `P_neq_NP` is `true ≠ false` |
| `SelfCollapse.v` | P: `Cores.fGap_*`; 4-element case checks trivial |
| `SpaceAsHom.v` | N: physics `Parameter`s/`Axiom`s, consistent; `:247` circular |
| `SpaceFromLight.v` | N: trivial real arithmetic; signature by definition |
| `StreamReduction.v` | W1: `Line.halfstep_encoding_perfect`, `encode_decode_with_fuel`; `compose5` non-associative (trivial) |
| `StructuralAssumption.v` | N: duplicate of `ProofOrder.v:100`; definitional |
| `SyntaxEmergence.v` | N: vacuous (three always-false hypotheses) |
| `WitnessLemma.v` | P: `Tables.dr_plus_M5`, `mod_shift_delta`, `bridge_hom` (admits proved) |
| `active_region_polynomial.v` | P: `Tables.phi_exponent_lt_one`; N: inconsistent `:123` (numerical), false `:207`, theorems `= True` |
| `cas_core.v` | P/R: `Tables.not_injective_of_finite_hash`, `identity_binding` |
| `cascade_conservation.v` | R: `AxiomSets.cascade_A1_false`; P: `Diagonal.fixedPoint_of_reflexive`, `subsingleton_of_reflexive` |
| `closed_info_system.v` | R: `Tables.kernel_is_generated_false`; tower: `Tower.KSystem.*` |
| `coinductive_hidden_witness.v` | N: `Stream'.const_eq` in mathlib |
| `collapse.v` | R: `Tables.collapse_breaks_oscillation_false`, `_true`, `law2_self` |
| `collapse_axiom.v` | R: `AxiomSets.CollapseAxioms.proves_nothing`, `not_contains` |
| `consistency_check.v` | N: `∃ x, True`; never imports `collapse_axiom.v` |
| `core_axiom.v` | N: three `reflexivity` facts; no axiom despite banner |
| `declared_contradiction.v` | R: `AxiomSets.DeclaredContradiction.false` (§3.4) |
| `first_observation.v` | N: constructor facts; table = `Triangle.Sym3` |
| `foldcollapse.v` | R: `Tables.gap_close_step_false`, `law3_eq_add`, `law3_identity_C`, `law2_not_assoc` |
| `generative_law.v` | P: `Diagonal.not_surjective_to_prod_self`; `closure_unique`, `generative_law` circular |
| `godelian_space.v` | R: `AxiomSets.GodelianSpaceAxioms.not_consistent` |
| `hidden_witness_type.v` | N: `id` |
| `holonomy_axiom_reduction.v` | P: `Diagonal.reflexiveType_unit`, `unique_of_diagonal` (axioms provable) |
| `holonomy_conjecture.v` | P: `Diagonal.unique_fun_iff`, `subsingleton_of_diagonal`; `main_conjecture` circular |
| `mul_as_wit_comp.v` | N: inconsistent (`zero_witness` + `:79`), derivation above |
| `mul_id_absorb_witness.v` | N: `id`; prelude duplicate |
| `projective_genesis.v` | P: `Polygon.ngon_limit` (admits proved); constructor "axioms" provable |
| `rays_make_measurement.v` | P: `Refutations.swap_fixed_iff_diag`; rest true by definition |
| `set_witnessing.v` | W1: `Primes.*` (§3.4); now noted inconsistent |
| `twodiagonalwitnesses.v` | W1: `Triangle.Sym3.compose3_eq` (idempotents `I`, `F`) |
| `witness_transp_eval.v` | N: uninhabited record types; `goodharts_law` is a field |

### `01-symbol-point/` (8)

| File | Disposition |
|---|---|
| `set1sym.v` | W1: `Point.*` (complete) |
| `FixedPoint.v` | P: `Tower.KSystem.step_kernel`, `step_domain` (strengthened); Lefschetz number is the literal `1` |
| `OriginPassage.v` | N: theorems about a free `Parameter` (axioms realizable); trivial |
| `UnitProperties.v` | P: `Tables.hodge_coord_is_fixed`; all seven axioms provable; "unit property A" holds for every system |
| `VanishingFixedIso.v` | P: `Tower.insert_Ioc_eq_Icc_iff`; no isomorphism constructed |
| `VanishingPoint.v` | P: `Tower.Icc_diff_Ioc_zero`, `Diagonal.lawvere` (absent) |
| `VanishingUnit.v` | P: `Tower.KSystem.tower_domain` (strengthens `vanishing_unit`); §3.4 |
| `vanishing_point.v` | N: §3.4 (vacuous) |

### `02-symbol-line/` (9)

| File | Disposition |
|---|---|
| `set2sym.v` | W1: `Line.Sym2.*` |
| `HalfBakedKernel.v` | W1: `Line.half_step_*`; P: `Tower.KSystem.step_kernel` (§3.4) |
| `HalfRayCone.v` | P: `Square.prism_fiber_card` (its count literals, derived); rest numerology |
| `HalfStepImplications.v` | W1: `Line.IN.mulEquiv`, `Triangle.Sym3` |
| `HalfStepRecovery.v` | W1: `Line.half_step_uniquely_determined`, `half_step_in_R` |
| `VariableEncodingPerStep.v` | W1: `Line.encodeWithFuel`, `encode_decode_with_fuel` |
| `encoding_any_sym_same_same.v` | R: `Refutations.encodeRel_same`, `swap_preserves_encoding_iff`, `different_encodes_to_integer` |
| `encoding_any_symbol.v` | W1: `Line.encode*` |
| `encoding_any_symbol_variant.v` | N: byte-identical duplicate (§3.4) |

### `03-symbol-triangle/` (26)

| File | Disposition |
|---|---|
| `CompositionIsCRT.v` | W1: `Triangle.Composition.*` |
| `DualPrism.v` | R: `Refutations.fano_map_involution_false`, `map_unique_agreement_false`; other admits false (evaluation) |
| `FanoGeneratingFunction.v` | W1: `Primes.W_div_seven_iff`; `GF_coeffs` literals wrong (`W₄ = 4676`, `W₅ = 29008`) |
| `FanoRayBundle.v` | W1: `Fano.collinear_iff_mem_lines`; P: `Square.line_at_infinity` |
| `GHS_self_triple.v` | N: trivial; layering inversion |
| `HumanTriple.v` | N: six axioms each prove `False`; theorems restate them |
| `PrismFocus.v` | N: `live_kN` defined as `(7−k)ⁿ`, results circular; `SpectralPrism` covers the projection |
| `ThreeSymbolAlgebra.v` | N: textbook `Nat` laws (`Nat.div_add_mod`, `Nat.mod_lt`) |
| `TriadicInteraction.v` | R: `Refutations.phase_mul_not_assoc` |
| `TriadicMeasure.v` | N: `Event = ℕ → Bool`, no measure theory; K3 at `:337` false by evaluation |
| `TriadicThreeNumberLines.v` | N: two theorems prove `ab − ab = 0`; three copies of ℕ/ℤ |
| `TripleConnection.v` | N: `exists_nat_one_div_lt`; vacuous zone lemmas |
| `TripleInvariant.v` | N: circular (`rfl` on equal definitions) |
| `TwoThreeBundle_CRT.v` | W1: `Triangle.CRT6.*` |
| `fanoplanetriadic.v` | W1: `Fano.*`, `fano_line_Map_I_out_N_in_false` |
| `set3sym.v` | W1: `Triangle.Sym3.*` |
| `three_proofs.v` | W1: `Line.encode*`, `half_step_*`; P: `Refutations.swap_fixed_iff_diag`; PERELMAN section is propositional |
| `three_proofs_1.v` | N: byte-identical duplicate (§3.4) |
| `triadic_natural_numbers.v` | R: `Refutations.F_is_top_false`, `tLe_total` |
| `triadic_predicate_logic.v` | R: `Refutations.triadic_modus_ponens_false`, `_iff` |
| `triadic_rational_numbers.v` | N: `rat_equiv` not transitive (`(I,1)/(I,1) ~ (N,0)/(N,0) ~ (I,2)/(I,1)`); `:334` false |
| `triadic_real_numbers.v` | N: inconsistent (§3.4) plus `:406, :414` force a subsingleton carrier |
| `triadic_set_theory.v` | R: `Diagonal.naive_comprehension_false`, `tset_interface_false` |
| `triadic_third_certificate.v` | R: `Refutations.three_must_coexist_false`, `certCompose_not_assoc` |
| `triadic_type_theory.v` | N: `:556 triadic_univalence` inconsistent (derivation above) |
| `unit_triangle.v` | P/R: `Polygon.*` |

### `04-symbol-square/` (7)

| File | Disposition |
|---|---|
| `set4sym.v` | P: `Square.*`, `Refutations.swap_fixed_iff_diag`, `apex_mod_two` |
| `triadic_complex_numbers.v` | R: `Refutations.omega_is_universal_root_false`; `:374, :479` independent of the axioms |
| `DegenerateFace.v` | P: `Square.affine_part_bijective` (absent); rest definitional |
| `InfinityThroughApex.v` | R: `Refutations.apex_transform_involution_false`, `combined_always_xor_diag_false`, `apex_mod_two` |
| `CircleToSquare_3to7_Morphism.v` | N: `sym7_compose` non-associative (87/343 triples); its "unfolding triples" are not Fano lines under `Fano.toVec`; no functor stated |
| `diagonal_comparator.v` | R: `Refutations.off_diag_moves_false` (§3.4 `fixed_iff_diag`) |
| `zero_degenerate.v` | N: `:54` Admitted but true classically; `:38` Aborted (false) |

### `06-synthesis/` (28)

| File | Disposition |
|---|---|
| `Bridge.v` | N: `ARCBridge` empty; imports inconsistent `Evolution.v` |
| `Capstone.v` | P: `Tower.KSystem.*`, `perelman_iff`, `vanishing_point_unique` |
| `Complete.v` | N: numerology on `{0, 1/2, 1/3, 1}`; `1/(n+1)` facts in `Cores.fGap_*` |
| `CompleteMathProof.v` | N: duplicate of `Complete.v` |
| `CoreTheory.v` | P: `Tower.observer_exists_unique`, `Cores.fGap_*`; "Gödel" lemmas circular |
| `CrossVerify.v` | N: Millennium problems asserted as axioms; `cv_*_bt` are `P → P` |
| `Evolution.v` | R: `Cores.correction_decreases_error_false`; P: `strict_descent_reaches_zero` |
| `Final.v` | P: `Tower.KSystem.*` (its `IS_step`); rest literals |
| `GHS.v` | P: `Tower.observer_exists_unique`, `Tower.KSystem.*` |
| `GapSynthesis.v` | P: `Cores.separates_iff_not_divides`, `separates_of_lt`, `exists_prime_separating` |
| `GapsClosing.v` | P: `Tower.observer_exists_unique`; rest near-duplicate of `CoreTheory.v` |
| `GeneratorAttractor.v` | R: `Cores.walk_eq`, `attractor_walk_*_false`; P: `Refutations.swap_fixed_iff_diag` |
| `HardProblems.v` | P: `Cores.affine_fixed_iff`, `fGap_*`; problems are numerals |
| `HardScienceProblems.v` | P: `Cores.affine_involutive`, `affine_fixed_iff`, `affine_semiconj` |
| `InterpretationTheorem.v` | P: `Cores.Interp.map_op`, `intInterp` (absent) |
| `LotusEquivalence.v` | N: excluded middle and `n < n + 1`; no functor |
| `MathAsEffect.v` | P: `Cores.fGap_tendsto`; rest numerology |
| `MutualStabilization.v` | R: `Tower.cannot_self_observe_kernel_false` |
| `SearchVerify.v` | N: record field re-projected; `IsLeast.unique` |
| `SharingGHS.v` | N: `True ∧ True ∧ …` |
| `SymbolicReasoningTheory.v` | N: seven independent tables; covered by W1 (`Sym3`, `encode`, swap) |
| `SymbolicUniverse.v` | R: `Cores.sOR_eq_sXOR`, `tintAdd_not_assoc`, `tZero_absorbing` |
| `Teaching.v` | N: web-app state machine specification |
| `Unified.v` | R: `Tower.solved_iff_identity_false` |
| `UniversalTheorem.v` | N: re-exports `CrossVerify.v` axioms |
| `millennium_status.v` | P: `Cores.reflect_re_eq_iff`; barriers are axioms |
| `samesamebutdifferent.v` | R: `Cores.swap_preserves_law_false`, `swap_nor`, `theLaw_self` |
| `tautology.v` | R: `Cores.metric_triangle_false`; P: `metric_eq_zero_iff` |

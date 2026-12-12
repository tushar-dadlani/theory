# `geometry-metric/`, `complexity-sat/`, `millennium-problems/` — Geometry, complexity and millennium wave 1

Format of `lean/LEDGER.md` §3.4–3.5 (this file is not part of the ledger; other agents edit it in
parallel). Modules `TDLean/Geometry/{SymbolTables,SetMetric,Euclid,Flow}`,
`TDLean/Complexity/{ThreeSAT,ConcreteTM,TriadicCost,Liftoff}`,
`TDLean/Millennium/{OctonionTable,TriadicMetric,PoincareGodel,TowerCollapse,Bogomolny,CriticalLine,CoqHyps}`;
guards in `TDLean/Audit/{GeometryWave1,ComplexityWave1,MillenniumWave11}.lean` (132 headlines, all tier
L1 or below, 58 of them below L1: `[propext]`, `[propext, Quot.sound]` or no axioms); overviews in
`TDLean/{Geometry,Complexity}/README.md` and the last section of `TDLean/Millennium/README.md`.

All 57 files were read in full (24 + 15 + 18; 20,166 lines). Each finding below was re-checked
against the source; every falsity claim has a counterexample that is either a Lean theorem or was
checked by a Python transliteration of the Rocq definitions (noted "by computation"). No `coqc` is
installed on the build host, so Rocq-side claims ("the file proves `False`") are derivations from the
source, made formal in Lean by refuting the offending statement over a faithful transliteration.

**Headline finding: none of the 57 files proves anything about P vs NP, RH, BSD, Hodge,
Navier–Stokes, Yang–Mills or Poincaré, and seven of them are inconsistent.** What the Rocq actually
proves, file by file, is one of:

* a definitional tautology (`PvsNP_BothAxes.v`: `P_eq_NP Axis45 := False`, so "P ≠ NP" is
  `False = False`; `BirchSD.v`: `L_nonvanishing := rank_zero`, so "BSD" is `A ↔ A`);
* a statement about hand-picked numbers (`PaperProof_PNP.v`: "P = NP" is `solve_0deg n := n`;
  `TriadicComplexity.v`: "Gaussian factoring is O(1)" is `tc_F := fun _ => 1`);
* an axiom that is the conjecture about an uninterpreted `Parameter` (`Riemann.v : RH_from_kappa`,
  whose premise is arithmetic, so it *is* RH for an arbitrary `zeta : C_type → C_type`;
  `RiemannHypothesisSpectral.v : spectral_flow_converges`; `YangMills.v : YangMills_quantum_bridge`);
* a placeholder whose body is `True` (`Hodge.v : HodgeConjecture` ends in `∃ cycles coeffs, True`
  and is provable);
* the `FormalSystem` tower of `packages/Stratum/TowerConstruction.v`, which is constant after one
  step (`TowerCollapse`), so its "positive rank", "cohomology classes" and "finite-level kernels" are
  empty, and the limit's empty kernel (called RH, Hilbert completeness, Gödel completeness) is a
  definition;
* or a false Admitted lemma, which makes the file's context inconsistent.

The one claimed polynomial-time 3-SAT procedure that is actually *defined* in Rocq
(`ThreeSAT_InverseConstruction.v : construct_asgn`, "P = NP_construct") is refuted here, as the
MSW algorithm already was (`Millennium/PvsNPMSW`): it is correct exactly on pure formulas
(`construct_pure`). `PvsNP_Concrete.v`'s "concrete" P and NP both contain every language. The
faithful statements remain `TDLean.Millennium.{PvsNP, RH, BSD, Hodge, NavierStokes, YangMills,
Poincare}`; nothing in this wave touches them. In geometry, no file uses a point of ℝ², an inner
product or an angle; the four "metric" files share one 3×3 table, which is `SignType` under
multiplication.

## Results

| Lean | Coq oracle | Verdict | Note |
|---|---|---|---|
| `Complexity.ThreeSAT.construct_satisfies_first_lit_false`, `inverse_construction_false`, `conflictFree_sat_false`, `construct_incomplete` | `ThreeSAT_InverseConstruction.v:273` (Admitted), `:297`, `:447 PvsNP_3SAT_construct_closed` | **corrected** | "Every formula with variables in range is satisfiable" (item 3 of the "P = NP_construct" theorem), refuted by `x₀ ∧ ¬x₀` (`inst6`), which is conflict-free, so the file's proposed repair fails too. With `ThreeSAT_Instances.v : inst6_UNSAT` the file proves `False`. `construct_asgn` also fails on satisfiable input (2,104 of the satisfiable formulas with ≤ 3 clauses at `n = 2`, by computation). Banner: "ZERO Admitted". |
| `Complexity.ThreeSAT.construct_pure` | — | **absent-in-Coq** | The true core: on a pure formula (each variable with one polarity), first-occurrence assignment satisfies it (pure-literal rule). |
| `Complexity.ThreeSAT.score_permutation_same_false`, `score_perm` | `ThreeSAT_InverseConstruction.v:362` (Admitted) | **corrected** | Same members + same length ≠ same multiset: `[A,A,B]`, `[A,B,B]`. True for `List.Perm`. |
| `Complexity.ThreeSAT.formula_with_distinct_vars_is_sat_false` | `ThreeSAT_Polynomial.v:266` (Admitted) | **corrected** | The 8 sign patterns on `x₀, x₁, x₂` have distinct variables per clause and no model. The file's "3SAT IS POLYNOMIAL" banner rests on no defined algorithm. |
| `Complexity.ThreeSAT.clauseSatisfiable_wrong`, `clause_sat` | `ThreeSAT_Polynomial.v:194 clause_satisfiable` | **corrected** | Rejects the tautology `x₀ ∨ ¬x₀ ∨ x₀`; every clause is satisfiable. |
| `Complexity.ThreeSAT.inst6_UNSAT` | `ThreeSAT_Instances.v:306` | **strengthened** | Rocq assumes `length asgn ≥ 1`; unsatisfiable under every assignment. |
| `Complexity.ThreeSAT.compose_morph_inconsistent` | `ThreeSAT_complete.v:282 Axiom compose_morph` | **corrected** (inconsistent) | Composition of `CombMorph l l` and `CombMorph (combine l l) l` would inhabit an empty index. Banner: "No external axioms". |
| `Complexity.ThreeSAT.xor_self_inverse_false`, `residual_recovers_output_false`, `xor_self_inverse` | `ThreeSAT_complete.v:352, :359` (Admitted); `PvsNP_Sieve.v : xor_self_inverse` | **corrected** / **confirmed** | False at unequal length (`[] , [true]`); the equal-length version is `PvsNP_Sieve.v`'s. |
| `Complexity.ThreeSAT.clause_card_seven` | `FanoBinary3SAT.v:461 BINARY_FANO_3SAT` | **confirmed-but-trivial** | A 3-clause on distinct variables has 7 of 8 models. |
| `Complexity.ThreeSAT.fano_not_two_colourable` | — | **absent-in-Coq** | The Fano plane as NAE-3SAT is unsatisfiable (PG(2,2) has no property B). |
| `Complexity.ConcreteTM.cin_P_all`, `cin_NP_all`, `cP_ne_NP_false` | `PvsNP_Concrete.v:169 Axiom concrete_P_ne_NP_from_sha` | **corrected** | `cin_P` allows `accept = reject`; `cin_NP` has no soundness clause: every language is in both, so the axiom's conclusion is false (its premise is also refutable from `ObstructionGroup.v`, since `kappa concrete_np_cs = 1`: the axiom is vacuous). |
| `Complexity.ConcreteTM.cin_P_all_honest` | `PvsNP_Concrete.v : CTM` | **absent-in-Coq** | Even with `accept ≠ reject`, the arbitrary `ctm_step` decides every `L` in `n + 1` steps: the "concrete TM" is an oracle machine. |
| `Complexity.TriadicComplexity.op_native_cost_is_constant_false`, `op_native_cost` | `TriadicComplexity.v:199` (Admitted) | **corrected** | `field3 F F = F`, so the rotation's native cost is `n`. |
| `Complexity.TriadicComplexity.algo_A_is_I_phase_false`, `algo_B_is_N_phase_false`, `dominantPhase_A/B` | `TriadicComplexity.v:235, :241` (Admitted) | **corrected** | Both are `F` at every `n ≥ 1`. Banner: "ZERO Admitted". |
| `Complexity.Liftoff.base_factor_large_lt_half`, `liftoff_constant_exists`, `geom_decay`, `geometric_complexity_constant` | `geometric_complexity.v:484, :490, :559, :622` | **strengthened** | All three Admitted proved (the build-repair comment's missing bound is unnecessary; the crossing lies in `(2, 25)`, giving part D). Footer lists them as PROVEN. No random-SAT model exists in the file. |
| `Complexity.Liftoff.baseFactor_zero`, `baseFactor_continuous` | `geometric_complexity.v:131, :143` | **confirmed** | |
| `Geometry.SymbolTables.sym3MulEquiv`, `toSign_mul`, `fieldOp_assoc` | `metricpole.v : field_op`, `triadic_geometry.v : op`, `metricwalk.v`, `AffineTransformBetweenSpaces.v : compose_phase` | **absent-in-Coq** | The one table of four files is `SignType`; Rocq never proves associativity. |
| `Geometry.SymbolTables.equator_is_attractor_false`, `tensor_step_fixed_iff` | `metricpole.v:111` (+ `:127`, `:213`, `:226`, all Admitted) | **corrected** (inconsistent) | `tensor_step I = N`. Fixed points of `tensor_step`: `{F}`. Banner: "ZERO Admitted". |
| `Geometry.SymbolTables.A1_self_identity_false`, `A1_self_identity_iff` | `triadic_geometry.v:56` (Admitted) | **corrected** (inconsistent) | `op Inverse Inverse = Identity`; idempotent iff `≠ Inverse`. |
| `Geometry.SymbolTables.metricwalk_unique` | `metricwalk.v : walk_is_the_metric` | **confirmed-but-trivial** | |
| `Geometry.SymbolTables.compose_affine_not_composition`, `apply_compose` | `AffineTransformBetweenSpaces.v : compose_affine` | **corrected** | Never claimed as a theorem, implied by the header: not composition at `(N, F)`, composition elsewhere. |
| `Geometry.SymbolTables.tower_covers`, `towerChart_disjoint` | `Manifold.v:195 Axiom tower_covers` | **strengthened** | The axiom is provable; the four "charts" partition `(0, 1]` (no overlaps: not an atlas). |
| `Geometry.SetMetric.field_metric_sym`, `field_metric_self`, `field_metric_triangle` | `set_metric.v:69, :77, :86` | **confirmed** | |
| `Geometry.SetMetric.fieldMetric_not_metric`, `eq_of_fieldMetric_eq_zero`, `fieldMetric_eq_dist` | `set_metric.v : field_metric` | **corrected** | `d(1, 0) = 0` on ℝ; a metric on `(0, ∞)`, isometric to ℝ via `logb (3/2)`. |
| `Geometry.SetMetric.fermat_distance_unbounded`, `pythagorean_comma_log` | `set_metric.v:232, :259` (Admitted) | **strengthened** | Both proved (the summary lists the comma as PROVEN). |
| `Geometry.Euclid.three_rays_gram`, `three_rays_dependent` | `three_rays_unit_metric.v : g, gaussian_ray_necessary` | **corrected** | The table puts the orthogonal pair at "degenerate" and the 45° pairs at "zero": the Gram matrix is the opposite. The three rays are dependent; the axis pair is orthonormal. |
| `Geometry.Euclid.bisector_angle` | `ForcedGeometryAtEachLevel.v:135` | **absent-in-Coq** | Rocq: `x = x`. Here `∠(e₀, e₀ + e₁) = π/4`. |
| `Geometry.Euclid.right_angle_345` | `PythagorasOnSymbolLengths.v:349` | **strengthened** | Converse of Pythagoras in every Euclidean affine space. |
| `Geometry.Euclid.no_smaller_pythagorean_triple` | `PythagoreanTriangle.v:200, :220` | **confirmed** | |
| `Geometry.Euclid.euclid_parametrisation`, `pythagorean_classification` | `PythagorasOnSymbolLengths.v:291` | **strengthened** | All `m, n ∈ ℤ`; the converse (comments only in Rocq) from mathlib. |
| `Geometry.Euclid.gap_sq_not_metric` | `InverseDistance.v:71` (comment) | **corrected** | `(a − b)²` fails the triangle inequality. |
| `Geometry.Euclid.square_four_mul_add_one_iff` | `InverseDistance.v:211` (comment) | **absent-in-Coq** | `4i + 1` is a square iff `i = m(m+1)`. |
| `Geometry.Euclid.div_mod_unique` | `QuotientRemainderGeometry.v:169` | **strengthened** | Uniqueness of quotient and remainder. |
| `Geometry.Euclid.line_through`, `playfair` | `triadic_euclidean_geometry.v:482` (Admitted), `:376 Axiom i_plane_parallel_postulate` | **strengthened** | Euclid I and Playfair in every affine space. (The Rocq Admitted is independent of that file's axioms: `R := ℕ` is a model where it fails.) |
| `Geometry.Euclid.metricpole_fixed_iff`, `metricpole_orbit_tendsto` | `metricpole.v:98` (comment) | **corrected** | `z ↦ z(1 + i)/2` fixes only `0` ("0 or the diagonal" is false) and contracts every orbit to `0`. |
| `Geometry.Euclid.pointReflection_fixed_iff` | `DiamondMetric.v:165, :226` | **confirmed** | |
| `Geometry.Flow.flow_add`, `hasDerivAt_flow`, `flow_fixed_iff`, `flow_tendsto` | `Flow.v:179, :204` (axioms with conclusion `True`), `:110` | **absent-in-Coq** | The flow of `x' = 1 − x`; the Rocq record `Flow` is never inhabited. |
| `Millennium.OctonionTable.oct_non_associative_false` | `OctonionMillennium.v:298` (Admitted) | **corrected** (inconsistent) | Both sides are `e₇` (the file's own comment says so). Banner: "ZERO Admitted". |
| `Millennium.OctonionTable.genuine_non_assoc`, `octMulRocq_comm` | `OctonionMillennium.v:311` | **confirmed-but-trivial** | True via the `_ => e0` fallback; the table is commutative, squares units to `+1`, leaves 28 pairs undefined. |
| `Millennium.OctonionTable.octMul_basis_sq`, `octMul_anticomm`, `octMul_nonassoc`, `rocq_orientation_zero_divisor` | — | **absent-in-Coq** | Genuine octonions from signed Fano lines; with the Rocq orientation of line 4 the signed rule has zero divisors. |
| `Millennium.TriadicMetric.i_metric_i_phase_false`, `n_metric_i_phase_false`, `both_layers_same_metric_phase_false`, `cross_layer_via_omega_false` | `triadic_riemannian_geometry.v:188, :195, :210, :289` | **corrected** (inconsistent) | The phase tag never constrains the components. |
| `Millennium.TriadicMetric.phase_mul`, `metric_phase_I` | — | **absent-in-Coq** | Phase is a monoid map to `SignType`; the true metric-phase lemma. |
| `Millennium.PoincareGodel.perelman_and_unprovability_inconsistent` | `poincare_godel_space.v:62, :386` | **corrected** (inconsistent) | `Axiom perelman_theorem : P` with `Axiom topology_cannot_prove_poincare : ¬ ∃ _ : P, True`. |
| `Millennium.PoincareGodel.template_from_poincare_false`, `template_finite` | `poincare_godel_space.v:339` (Admitted) | **corrected** (inconsistent) | Per-orbit convergence ≠ uniform convergence (`x²`, `x e^{−t}` on ℝ); true for finitely many objects. |
| `Millennium.TowerCollapse.step_kernel_empty`, `tower_domain`, `rank_positive_false`, `cohomology_class_empty`, `simply_connected_all`, `tower_kernel_empty` | `BirchSD.v`, `HodgeConjecture.v`, `Poincare.v`, `EulerZeta.v`, `ManifoldCompleteness.v:284`, `hilbert_space_filling.v` | **confirmed-but-trivial** | Records why those files' headlines are vacuous; `ManifoldCompleteness.v:284` ("finite levels have non-empty kernel") is false. |
| `Millennium.Bogomolny.bogomolny`, `bogomolny_eq` | `YangMills.v:39 Axiom self_dual_action` | **absent-in-Coq** | Pointwise Bogomolny inequality on `Λ²ℝ⁴`, equality iff (anti-)self-dual; the Rocq axiom is about uninterpreted symbols. |
| `Millennium.CriticalLine.critical_line_fixed` | `RiemannHypothesisSpectral.v:547` | **strengthened** | The critical line is the fixed set of `s ↦ 1 − s̄` (Rocq: `½` is the real fixed point of `s ↦ 1 − s`). |
| `Millennium.CriticalLine.hilbert_polya_line`, `HilbertPolyaHyp`, `rh_of_hilbertPolya` | — | **absent-in-Coq** | The Hilbert–Pólya mechanism; the operator's existence is a stated, unasserted `Prop`. |
| `Millennium.CoqHyps.GrossZagierKolyvaginHyp`, `RankLeOneConverse` | `BSD.v:198 Axiom Kolyvagin` | **corrected** | The axiom has the wrong direction (algebraic rank ≤ 1 ⇒ BSD is open in general); both directions stated against `BSDAt`, not asserted. |
| `Millennium.CoqHyps.kolmogorov_vacuous` | `NavierStokes.v:93 Axiom Kolmogorov_scaling` | **confirmed-but-trivial** | Vacuous (`C` depends on `t`): equivalent to positivity. |
| `Millennium.CoqHyps.nth_prime_facts`, `prime_factorization` | `EulerZeta.v:82, :85, :90` | **confirmed** / **confirmed-but-trivial** | True of `Nat.nth Nat.Prime`; `prime_factorization` is `∃ k e, e > 0 ∧ True`, not FTA. |

**Verdict counts** (rows above; a row with two verdicts counts under both): confirmed 6,
confirmed-but-trivial 6, strengthened 9, corrected 21 (7 of them inconsistencies), absent-in-Coq 11.

**Inconsistent axiom sets** (each is a theorem above unless noted):
`geometry-metric/metricpole.v`, `geometry-metric/triadic_geometry.v`,
`complexity-sat/ThreeSAT_InverseConstruction.v` (with `inst6_UNSAT`, re-provable in the file),
`complexity-sat/ThreeSAT_complete.v` (`compose_morph`, and two false Admitted XOR lemmas),
`millennium-problems/OctonionMillennium.v`, `millennium-problems/poincare_godel_space.v` (two ways),
`millennium-problems/triadic_riemannian_geometry.v`. Also every file with a false Admitted lemma has
an inconsistent context: `complexity-sat/ThreeSAT_Polynomial.v`, `complexity-sat/TriadicComplexity.v`.
Latent: adding "Sha is infinite for `concrete_np_cs`" (which `PvsNP_Concrete.v` lists as a needed
axiom) to `ObstructionGroup.v`'s axioms derives `False` (`kappa = 1` forces Sha trivial). Every other
axiom set in scope has a model (by hand): `Riemann.v` (`zeta ≡ (1, 0)`), `RiemannHypothesisSpectral.v`
(`SD x = (x − ½)²`), `BSD.v` (all `0`), `Hodge.v` (`unit`/`True`), `NavierStokes.v` (cascade `≡ 1`,
rest `≡ 0`), `YangMills.v`, `ObstructionGroup.v`, `EulerZeta.v` (`nth_prime n = n + 2`), `SDF.v`
(injective coding of `ℕ × List ℕ × List ℕ`), `triadic_euclidean_geometry.v` and
`triadic_riemannian_geometry.v`'s ring axioms (ℝ), `TowerGrid.v`, `geometric_complexity.v`,
`PvsNP.v`.

**Axioms, Parameters and Admitted in scope.** `geometry-metric/`: 37 `Axiom`/`Parameter`, 12
Admitted. `complexity-sat/`: 14 `Axiom`/`Parameter`, 10 module-level `Variable`/`Hypothesis`
(`geometric_complexity.v`'s 6 are outside any `Section`, so global; `PvsNP_3SAT.v`'s 4 are discharged),
13 Admitted. `millennium-problems/`: 96 `Axiom`/`Parameter` declarations (the count of 101 includes five
comment lines such as "Axiom audit:"), 6 Admitted. None became a Lean `axiom` or `sorry`. Each is
proved (`tower_covers`, `prime_factorization`, the Admitted of `set_metric.v` and
`geometric_complexity.v`, `Playfair`), refuted (the false Admitted, `compose_morph`, the
`poincare_godel_space.v` pair, `concrete_P_ne_NP_from_sha`'s conclusion), made an explicit unasserted
`Prop` (`GrossZagierKolyvaginHyp`, `RankLeOneConverse`, `HilbertPolyaHyp`), or recorded below as an
uninterpreted symbol whose faithful replacement already exists in `TDLean.Millennium`.

## Not ported (re-checked by hand or by computation)

- **Claims to resolve an open problem, with what they actually prove.**
  - P vs NP: `PvsNP.v` (12 `Parameter`s; `P_poly_time`'s conclusion is `∃ k, True`; its "open
    problem" `PNP_at_fixed_point` is provable), `PvsNP_3SAT.v` (`gap_implies_P_neq_NP` assumes the
    separation, `∃ g, chi_NP g ∧ ¬ chi_P g`), `PvsNP_BothAxes.v` and `PaperProof_PNP.v` (definitional;
    duplicates of each other), `PNPBoundary.v` (its `P_equals_NP` is provable, so its `P_neq_NP` is
    refutable inside the file). None mentions a Turing machine or a time bound.
  - RH: `Riemann.v`, `RiemannHypothesisSpectral.v` (circular, see `CriticalLine`), `EulerZeta.v`
    (no `ζ` occurs; "Axiom count: 0" over 3 axioms and a `Parameter`).
  - BSD: `BSD.v` (curves over ℝ, uninterpreted `Rank`, `VanishingOrder` unrelated to `LFunction`;
    `BSD_from_GHS` assumes its conclusion; `BSD_FunctionalEquation` false for the real `L`, since
    `L(11a1, 3) ≈ 0.7527 ≠ 0 = L(11a1, −1)` (by computation and the `Γ` pole), the symmetric one being
    `Λ`), `BirchSD.v` (`A ↔ A`).
  - Hodge: `Hodge.v` (`HodgeConjecture` provable, body `True`), `HodgeConjecture.v` (definitional,
    about an empty set).
  - Navier–Stokes: `NavierStokes.v` (a real function `NSTrajectory`, no PDE; the Admitted
    `NS_no_blowup_from_sobolev` is independent: model cascade `≡ 1`, rest `≡ 0`, `NSTrajectory ≡ 1`;
    `sobolev_kolmogorov_bound` is false for the intended norms by scaling `u_λ(x) = u(λx)`:
    `‖u_λ‖₂² = λ⁻³‖u‖₂²` while `‖∇u_λ‖₄ = λ^{1/4}‖∇u‖₄`, not formalized).
  - Yang–Mills: `YangMills.v` (the gap is the bridge axiom; `ClassicalMassGap := 8π²` is an instanton
    action, not a gap).
  - Poincaré: `Poincare.v` (true for every `FormalSystem`, hypotheses vacuous),
    `poincare_godel_space.v` (inconsistent).
- **Inconsistent or false**, beyond the theorems above: `geometry-metric/TowerGrid.v`'s
  `tower_strictly_ascending` (Admitted, 3 `admit`s) is unprovable (each `admit` fails in a model of
  its `Parameter`s; `fixpoint_iter` is the identity by a bug). `triadic_euclidean_geometry.v`'s
  Admitted `tdist_sym` and `E1_within_i_plane` are independent of its six ring axioms (models
  `R := ℤ` with `Ropp := 0`, `R := ℕ`).
- **Wrong banners.** "ZERO Admitted": `metricpole.v` (4), `SDF.v` (1 + 5 axioms; "four axioms" then
  lists five), `TriadicComplexity.v` (3), `ThreeSAT_InverseConstruction.v` (2),
  `OctonionMillennium.v` (1); `docs/triadic_gw_conjecture.md:250` for
  `triadic_riemannian_geometry.v` (3). "No external axioms": `ThreeSAT_complete.v`. "Two lemmas are
  Admitted": `ThreeSAT_complete.v` (4 + 1 axiom). `set_metric.v` and `geometric_complexity.v` list
  Admitted lemmas as PROVEN. `EulerZeta.v`: "Axiom count: 0".
- **Duplicates.** `PaperProof_PNP.v` ≈ `PvsNP_BothAxes.v`; `ThreeSAT_complete.v` is the pre-repair twin
  of `PvsNP_Sieve.v`; `EightyFourMetric.v` ≈ `DiamondMetric.v`; `PythagoreanTriangle.v` ⊂
  `PythagorasOnSymbolLengths.v`; `BSD.v`/`BirchSD.v` and `Hodge.v`/`HodgeConjecture.v` are pairs of
  unrelated treatments; `FormalSystem` is defined in at least seven files (`EulerZeta.v`,
  `RiemannContradictions.v`, `RiemannHypothesisSpectral.v` as `AnalyticSystem`, …).
- **No mathematical content / not geometry.** `Grid.v`, `Zone.v`, `TowerGrid.v` (ARC puzzle DSL),
  `SDF.v` (a document-format spec; its Admitted `different_content_different_hash` is provable),
  `Section.v` (two axioms with conclusion `True`), `EightyFourMetric.v` (`3·7·4 = 84`),
  `ObstructionGroup.v`/`ObstructionClassification.v`/`ObstructionAudit.v` (Sha in name only;
  reflexivity on hand-typed axiom counts; the classification banner "independent of kappa" is false
  relative to `ObstructionGroup.v`), `SevenMillennium.v` (a 7×7 table with no identity, not
  associative), `RiemannContradictions.v` (`{x | (0,1] and [0,1] disagree} = {0}`), `EquatorGeometry.v`
  (slopes multiply to `−1`; its comment "(p−1)(q−1) = 1 impossible for p, q ≥ 2" is false at
  `p = q = 2`), `ThreeSAT_ClauseResolution.v` (a correct, obfuscated clause evaluator; the ARC
  "verified 100%" claims are comments), `hilbert_space_filling.v` (no Hilbert space; the limit kernel
  is `False` by definition).

## File dispositions (all 57)

| File | Disposition | Lean |
|---|---|---|
| `geometry-metric/AffineTransformBetweenSpaces.v` | trivial; composition claim corrected | `SymbolTables.apply_compose` |
| `geometry-metric/DiamondMetric.v` | confirmed-but-trivial; no metric | `Euclid.pointReflection_fixed_iff` |
| `geometry-metric/EightyFourMetric.v` | not ported (numerology; duplicate) | — |
| `geometry-metric/EquatorGeometry.v` | not ported (trivial; RH framing unsupported) | — |
| `geometry-metric/Flow.v` | absent-in-Coq (vacuous axioms) | `Flow` |
| `geometry-metric/ForcedGeometryAtEachLevel.v` | absent-in-Coq (headline is `x = x`) | `Euclid.bisector_angle` |
| `geometry-metric/Grid.v` | not ported (data types, not geometry) | — |
| `geometry-metric/InverseDistance.v` | confirmed-but-trivial; metric claim corrected | `Euclid.gap_sq_not_metric`, `square_four_mul_add_one_iff` |
| `geometry-metric/Manifold.v` | axiom proved; manifold claim not ported | `SymbolTables.tower_covers` |
| `geometry-metric/ManifoldCompleteness.v` | circular; comment corrected | `TowerCollapse.tower_kernel_empty` |
| `geometry-metric/PythagorasOnSymbolLengths.v` | strengthened | `Euclid.right_angle_345`, `euclid_parametrisation`, `pythagorean_classification` |
| `geometry-metric/PythagoreanTriangle.v` | confirmed | `Euclid.no_smaller_pythagorean_triple` |
| `geometry-metric/QuotientRemainderGeometry.v` | strengthened | `Euclid.div_mod_unique` |
| `geometry-metric/SDF.v` | not ported (software spec; axioms consistent) | — |
| `geometry-metric/Section.v` | not ported (vacuous) | — |
| `geometry-metric/TowerGrid.v` | not ported (ARC DSL; strictness Admitted unprovable) | — |
| `geometry-metric/Zone.v` | not ported (partition of masks) | — |
| `geometry-metric/hilbert_space_filling.v` | not ported (circular) | `TowerCollapse` |
| `geometry-metric/metricpole.v` | corrected (inconsistent) | `SymbolTables.equator_is_attractor_false`, `Euclid.metricpole_fixed_iff` |
| `geometry-metric/metricwalk.v` | confirmed-but-trivial | `SymbolTables.metricwalk_unique`, `sym3MulEquiv` |
| `geometry-metric/set_metric.v` | confirmed; corrected to `(0, ∞)`; Admitted proved | `SetMetric` |
| `geometry-metric/three_rays_unit_metric.v` | corrected | `Euclid.three_rays_gram`, `three_rays_dependent` |
| `geometry-metric/triadic_euclidean_geometry.v` | definitional; Euclid I and Playfair strengthened | `Euclid.line_through`, `playfair` |
| `geometry-metric/triadic_geometry.v` | corrected (inconsistent) | `SymbolTables.A1_self_identity_false` |
| `complexity-sat/FanoBinary3SAT.v` | confirmed-but-trivial; NAE-3SAT absent-in-Coq | `ThreeSAT.clause_card_seven`, `fano_not_two_colourable` |
| `complexity-sat/PNPBoundary.v` | not ported (definitional; no P/NP content) | — |
| `complexity-sat/PaperProof_PNP.v` | not ported (definitional; duplicate) | — |
| `complexity-sat/PvsNP.v` | not ported (vacuous `Parameter`s) | faithful: `Millennium.PvsNP` |
| `complexity-sat/PvsNP_3SAT.v` | not ported (circular) | — |
| `complexity-sat/PvsNP_BothAxes.v` | not ported (circular, definitional) | — |
| `complexity-sat/PvsNP_Concrete.v` | corrected | `ConcreteTM` |
| `complexity-sat/PvsNP_Sieve.v` | confirmed (XOR involution); rest trivial | `ThreeSAT.xor_self_inverse` |
| `complexity-sat/ThreeSAT_ClauseResolution.v` | not ported (correct evaluator, trivial) | — |
| `complexity-sat/ThreeSAT_Instances.v` | strengthened | `ThreeSAT.inst6_UNSAT` |
| `complexity-sat/ThreeSAT_InverseConstruction.v` | corrected (inconsistent) | `ThreeSAT.inverse_construction_false`, `construct_pure`, `score_perm` |
| `complexity-sat/ThreeSAT_Polynomial.v` | corrected | `ThreeSAT.formula_with_distinct_vars_is_sat_false`, `clauseSatisfiable_wrong` |
| `complexity-sat/ThreeSAT_complete.v` | corrected (inconsistent); duplicate of `PvsNP_Sieve.v` | `ThreeSAT.compose_morph_inconsistent`, `xor_self_inverse_false` |
| `complexity-sat/TriadicComplexity.v` | corrected (3 false Admitted) | `TriadicCost` |
| `complexity-sat/geometric_complexity.v` | strengthened (Admitted proved); complexity claim absent | `Liftoff` |
| `millennium-problems/BSD.v` | Kolyvagin corrected (hypotheses explicit); rest circular | `CoqHyps.GrossZagierKolyvaginHyp`, `RankLeOneConverse`; faithful: `Millennium.BSD` |
| `millennium-problems/BirchSD.v` | not ported (`A ↔ A`) | `TowerCollapse.rank_positive_false` |
| `millennium-problems/EulerZeta.v` | axioms proved; RH absent | `CoqHyps.nth_prime_facts`, `prime_factorization` |
| `millennium-problems/Hodge.v` | not ported (`HodgeConjecture` is `True`) | faithful: `Millennium.Hodge` |
| `millennium-problems/HodgeConjecture.v` | not ported (definitional, empty) | `TowerCollapse.cohomology_class_empty` |
| `millennium-problems/NavierStokes.v` | Kolmogorov axiom vacuous; rest not ported | `CoqHyps.kolmogorov_vacuous`; faithful: `Millennium.NavierStokes` |
| `millennium-problems/ObstructionAudit.v` | not ported (bookkeeping) | — |
| `millennium-problems/ObstructionClassification.v` | not ported (enum facts) | — |
| `millennium-problems/ObstructionGroup.v` | not ported (Sha in name only) | — |
| `millennium-problems/OctonionMillennium.v` | corrected (inconsistent); octonions absent-in-Coq | `OctonionTable` |
| `millennium-problems/Poincare.v` | not ported (vacuous hypotheses) | `TowerCollapse.simply_connected_all`; faithful: `Millennium.Poincare3` |
| `millennium-problems/Riemann.v` | not ported (circular) | faithful: `Millennium.RH` |
| `millennium-problems/RiemannContradictions.v` | not ported (trivial) | — |
| `millennium-problems/RiemannHypothesisSpectral.v` | circular; fixed-point lemma strengthened | `CriticalLine` |
| `millennium-problems/SevenMillennium.v` | not ported (table) | — |
| `millennium-problems/YangMills.v` | circular; instanton bound absent-in-Coq | `Bogomolny`; faithful: `Millennium.YangMills` |
| `millennium-problems/poincare_godel_space.v` | corrected (inconsistent, two ways) | `PoincareGodel` |
| `millennium-problems/triadic_riemannian_geometry.v` | corrected (inconsistent) | `TriadicMetric` |

## Build

Per-module `lake env lean` checks took 5–60 s each; `lake build` of the 15 modules about 40–85 s
and of the three guard modules about 30 s (mathlib-only import closure plus
`TDLean.Millennium.BSD`). `scripts/check_sorry.sh`: clean.

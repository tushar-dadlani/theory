# Wave: unnamed Coq results of `00-foundations/` and `06-synthesis/` (group `agFS`)

Phase 2 of the Coq→Lean migration: every Coq `Theorem/Lemma/Corollary/Proposition/Fact/Remark`
of `00-foundations/` (631) and `06-synthesis/` (424) that no Lean `ORACLE:` line named before
this wave now has a recorded outcome. Rows: `docs/migration/dispositions/00-foundations.tsv`
(631 rows) and `docs/migration/dispositions/06-synthesis.tsv` (424 rows), one per result,
each `(file, line, name)` of the `unnamed_results.py` list exactly once.

Lean modules (every COVERED/TABLE/PORTED/FALSE row names a declaration in one of them, with an
`ORACLE:` line in its docstring):

- `lean/TDLean/Foundations/CoqCover{1,2,3}.lean` (F1: `projective_genesis`, `GodelianSpace`,
  `GodelianSpace2`, `WitnessLemma`, `StreamReduction`, `SpaceAsHom`),
  `CoqCover{4,5}.lean` (F2: 12 files), `CoqCover{7,8}.lean` (F3: 29 smaller files);
- `lean/TDLean/Synthesis/CoqCover{1,2}.lean` (F4: `CoreTheory`, `SymbolicUniverse`,
  `SymbolicReasoningTheory`, `Teaching`), `CoqCover{4,5,6}.lean` (F5: the other 24 files).

Guards: `lean/TDLean/Audit/FoundationsCover{1,2,3,4,5,7,8}.lean`,
`lean/TDLean/Audit/SynthesisCover{1,2,4,5,6}.lean` — one `#guard_msgs in #print axioms` per new
theorem, all at tier **L1 or below** (`[propext, Classical.choice, Quot.sound]` at most; no
`sorryAx`, no custom axioms): 183 guards for `Foundations` (50 axiom-free) and 90 for
`Synthesis` (22 axiom-free). All modules are registered in `lean/TDLean.lean`.

## Verdict counts

| Directory | rows | PORTED | TABLE | COVERED | FALSE | DUPLICATE | NOT-PORTED |
|---|---|---|---|---|---|---|---|
| `00-foundations/` | 631 | 202 | 202 | 33 | 12 | 7 | 175 |
| `06-synthesis/` | 424 | 79 | 140 | 41 | 3 | 18 | 143 |
| **total** | **1055** | **281** | **342** | **74** | **15** | **25** | **318** |

By part:

| Part | Directory / files | rows | PORTED | TABLE | COVERED | FALSE | DUPLICATE | NOT-PORTED |
|---|---|---|---|---|---|---|---|---|
| F1 | `00-foundations/` 6 large files | 231 | 113 | 106 | 1 | 0 | 1 | 10 |
| F2 | `00-foundations/` 12 files | 207 | 51 | 74 | 14 | 8 | 2 | 58 |
| F3 | `00-foundations/` 29 files | 193 | 38 | 22 | 18 | 4 | 4 | 107 |
| F4 | `06-synthesis/` 4 files | 210 | 26 | 91 | 6 | 0 | 3 | 84 |
| F5 | `06-synthesis/` 24 files | 214 | 53 | 49 | 35 | 3 | 15 | 59 |

## Notable findings

### New false results (refuted in Lean)

- **`foldcollapse.v`: all seven Admitted "fold" theorems are false**, each refuted by a closed
  instance (`Foundations.CoqCover5.FoldCollapse.*_false`): `helix_op_terminal_wraps`
  (terminal∘generator = (Zero,B), not the identity), hence `generator_is_terminal_inverse` and
  `master_fold_theorem`; `gap_one_closes_to_terminal`; `generator_visits_all_positions`;
  `fold_isomorphism` (`helix_pos` is not a homomorphism to ℤ/6); `helix_inv_correct`. Cause:
  `the_law2` is NOR (not a group law) and `the_law3` has identity `C`, not `A`.
- **`set_witnessing.v fermat_is_resonant` is false** (F₀ = 3 is divisible by 3); the n ≥ 1
  version is proved (`fermat_is_resonant_of_pos`).
- **`ObserverInstability.v`**: `OBSERVER_IS_UNSTABLE_EQUILIBRIUM`, `OBSERVER_CANNOT_HOLD_ITSELF`,
  `OBSERVER_INSTABILITY_MASTER` are false (they restate axioms `AxiomSets` already refutes).
  Conversely four of the file's seven axioms are **provable** (`observer_reveals_kernel`,
  `stability_requires_vanishing`, `triple_always_defined`, `practice_advances`), so four
  results are ported with no axioms.
- **`06-synthesis/Unified.v`**: `Millennium_Problems_Unified` and `Millennium_Self_Proves`
  (both Admitted) are false over their parameters (`gap_entropy` is a free `Parameter`):
  `Synthesis.CoqCover6.Unified.*_false`. LEDGER §3.8 listed them only as resting on the false
  `solved_iff_identity`.
- **`GeneratorAttractor.v master_convergence`** (Admitted) contains `walk N 2 = I`, false:
  `master_convergence_false`.
- `active_region_polynomial.v base_factor_at_log_n` (Admitted) is false, refuted in Lean
  (`Foundations.CoqCover9.base_factor_at_log_n_false`, FALSE) at `α = 4, n = 12`: `φ⁵ ≤ 12 < φ⁶`
  gives `k = 6`, `b = bf₀(4) ∈ [0.905, 0.918]` from mathlib's certified bounds on `e`, and
  `|bf₀^{φ⁶} − bf₀^12| ≥ b^12 − b^17 > 1/12` (true value ≈ 0.122). The hand counterexample
  `n = 7, α = 4.5` (≈ 0.168 > 1/7) is also valid but has a smaller margin.

### Admitted results that are true, now proved

- `projective_genesis.v`: `pi_as_limit` (the inscribed n-gon perimeter `2nR sin(π/n) → 2πR`),
  `pi_is_unique_closure`, `sin_taylor_lower` and `alternating_remainder_sin`
  (`x − x³/6 < sin x < x` for all `x > 0`, by monotonicity of `sin y − y + y³/6`; mathlib has only
  `x − x³/4` on `(0,1]`). Every theorem of the file now holds without admits — though "π
  emerges from ∅ through rational arithmetic" remains a banner: `PI` is mathlib's `π`.
- `half_to_one_over_n` (`(1/2)^{1/n} → 1`).

### Axioms that turn out to be theorems

- `SpaceAsHom.v:173 Axiom shared_kernel_no_unification` is provable, so
  `GR_QM_cannot_unify_at_D_third` needs no axiom.
- `holonomy_axiom_reduction.v`: `main_conjecture_min`, `infgpd_self_similar_min` hold with no
  axiom, `InfGpdType := Unit` (`Diagonal.reflexiveType_unit`).
- `cas_core.v cross_party_reproducibility` needs no axiom; the seeded version needs an injective
  hash, refuted for any finite digest (`Tables.not_injective_of_finite_hash`), so it is ported
  with injectivity as an explicit hypothesis.

### Vacuous or overclaiming results (NOT-PORTED, with reasons in the TSVs)

- `godelian_space.v` (all 18): assume `consistent F`, which the file's axioms refute
  (`AxiomSets.GodelianSpaceAxioms.not_consistent`), or restate axioms;
  `solving_RH_equivalent_BSD` concludes `True`.
- `SyntaxEmergence.v`: the three "perturbation" hypotheses are refuted for every `GodelSystem`
  (`perturbations_vacuous`).
- `mul_as_wit_comp.v`'s `Nat` is an empty type (`CoqCover7.wnat_empty`), so its
  `zero/one/mul` results are about nothing.
- `GodelianSpace{,2}.v`: "RH is the unique fixed point" is `1 − s = s ↔ s = 1/2`; "BSD = 2×RH" is
  `2π = 2·π`; `nesting_dist` is only a pseudometric. `WitnessLemma.v`'s "Robinson counting" is
  `30 ∤ n+1` for `n < 29`, its "critical line" is residue 2 of ℤ/5.
- `ProofOrder.v`: `P_neq_NP` is `true ≠ false`; `cascade_conservation.v P_NP_same_morphism` is
  `A ↔ A`; six `active_region_polynomial.v` theorems state `True`; `consistency_check.v`'s
  "has_model" results are `∃ x, True`.
- `CoreTheory.v godel_first`/`cause_equals_incompleteness` and `GapsClosing.v godel_first` return
  their own hypothesis. `CrossVerify.v`: 16 of 20 are Millennium problems as axioms, `P → P`
  "boundary theorems", or `x = x`. `Teaching.v` (90 results) is a web-app onboarding state
  machine; its non-trivial core (capability sets `Bool⁵` with a monotone idempotent `discover`,
  the order ladder, chatbot modes) is ported, the other 60 are UI records, relabellings, `True`
  or `P → P`.
- Names that overclaim: "Desargues" (`InterpretationTheorem.v`) is three table entries;
  "Lotus ≅ CIC" is two finite tables; `SymbolicReasoningTheory.v`'s "Lawvere obstruction" is a
  single table entry.

### Other

- `BoundaryTheorem.v`'s category is thin (morphisms are pairs of proofs), so all its category
  laws and `bt_product_unique` hold by `rfl`/`Subsingleton.elim`.
- `generative_law.v:291`: the proof comment's claim that `f0` is a second joint fixed point is
  wrong (`tatt f0 = f1`); `triadic_unique` holds (`triadic_table`, by `decide`).
- `StreamReduction.v`'s `compose5` is a non-associative 5-element magma (witness ported).
- Duplicates (25) are recorded with the named result they repeat; notably `Complete.v` ≡
  `CompleteMathProof.v` (11 each, the `MathAsEffect.v` strata facts), and four `CrossVerify.v`
  re-exports of `spectral-theory/` and `millennium-problems/` results.
- **Scanner limitation:** `lean/scripts/unnamed_results.py` is line-based, so three results named
  only on ORACLE continuation lines in §3.8 (`MathAsEffect.v effect_cannot_see_cause`,
  `HardProblems.v F_gap_decreasing`, `GeneratorAttractor.v fixed_point_is_diagonal`) were listed
  as unnamed; they are now restated with one-line ORACLEs.
- No real mathematics beyond the `sin`/polygon bounds above was newly ported; the bulk of both
  directories is finite tables (checked by `decide`) and definitional read-backs.

# TDLean.Complexity — the `complexity-sat/` port

A port of the Rocq directory `complexity-sat/` (15 files). Every headline is axiom-guarded in
`TDLean/Audit/ComplexityWave1.lean`; 31 of the 43 headlines are below tier L1 (`[propext]`,
`[propext, Quot.sound]`, or no axioms). File-by-file dispositions:
`docs/migration/wave_geometry_sat_millennium.md`.

**What this is not.** No file of `complexity-sat/` says anything about the real classes P and NP
(Turing machines, polynomial time, all algorithms). Its "P = NP" and "P ≠ NP" theorems are
definitional (`P_eq_NP Axis45 := False`), about hand-picked numbers (`cost := n` vs `cost := 1`),
circular (the hypothesis is the separation), or rest on false Admitted lemmas. The faithful
statement is `TDLean.Millennium.PvsNP` (mathlib's `FinTM2`); nothing here touches it.

| Module | Rocq source | Content |
|---|---|---|
| `ThreeSAT` | `ThreeSAT_{InverseConstruction,Polynomial,Instances,complete}.v`, `PvsNP_Sieve.v`, `FanoBinary3SAT.v` | the shared clause model verbatim; **"P = NP_construct" refuted** (`inverse_construction_false`, by `x₀ ∧ ¬x₀`); the pure-literal rule as the true version (`construct_pure`); `allSigns3` refutes `formula_with_distinct_vars_is_sat`; `clause_satisfiable` rejects a tautology; score invariant under `List.Perm`, not under set equality; XOR residual lemmas false at unequal length, true at equal length; **`compose_morph` inconsistent** (`compose_morph_inconsistent`); 7 models per 3-clause; the Fano plane is not 2-colourable (NAE-3SAT) |
| `ConcreteTM` | `PvsNP_Concrete.v` | its "concrete P, NP": **every language is in both** (`cin_P_all`, `cin_NP_all`: `accept = reject` allowed, no soundness clause for verifiers), so `cP_ne_NP` is false; even with `accept ≠ reject`, the arbitrary step function decides every `L` in time `n + 1` (`cin_P_all_honest`) |
| `TriadicCost` | `TriadicComplexity.v` | its three Admitted lemmas are false (`op_native_cost_is_constant`, `algo_A_is_I_phase`, `algo_B_is_N_phase`); true versions |
| `Liftoff` | `geometric_complexity.v` | `f(α) = (7/8)^α · 2(1 − e^{−3α/8})`: continuity, a crossing `f(κ) = ½` in `(2, 25)`; the three Admitted lemmas (`base_factor_large_lt_half`, `geom_decay`, `geometric_complexity_constant`) proved. No random-SAT model exists in the source |

## Rocq statements found false or inconsistent

| Rocq | Status | Lean |
|---|---|---|
| `ThreeSAT_InverseConstruction.v:273 construct_satisfies_first_lit` (Admitted) | **false**; with `inst6_UNSAT` the file proves `False` | `construct_satisfies_first_lit_false`, `inverse_construction_false` |
| proposed repair "conflict-free ⇒ satisfiable" | **false** (`inst6` is conflict-free) | `conflictFree_sat_false` |
| `ThreeSAT_InverseConstruction.v:362 score_permutation_same` (Admitted) | **false** (`[A,A,B]` vs `[A,B,B]`) | `score_permutation_same_false`, `score_perm` |
| `ThreeSAT_Polynomial.v:266 formula_with_distinct_vars_is_sat` (Admitted) | **false** (8 sign patterns) | `formula_with_distinct_vars_is_sat_false` |
| `ThreeSAT_Polynomial.v:194 clause_satisfiable` | **wrong** on `x₀ ∨ ¬x₀ ∨ x₀` | `clauseSatisfiable_wrong`, `clause_sat` |
| `ThreeSAT_complete.v:282 Axiom compose_morph` | **inconsistent** | `compose_morph_inconsistent` |
| `ThreeSAT_complete.v:352, :359` XOR lemmas (Admitted) | **false** at unequal length | `xor_self_inverse_false`, `residual_recovers_output_false`, `xor_self_inverse` |
| `PvsNP_Concrete.v:169 Axiom concrete_P_ne_NP_from_sha` | conclusion **false**, premise refutable (vacuous) | `cP_ne_NP_false` |
| `TriadicComplexity.v:199, :235, :241` (Admitted) | **false** | `*_false` in `TriadicCost` |

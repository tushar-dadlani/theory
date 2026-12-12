# TDLean.Symbols — the symbol ladder, steps 1–4

A port of the constructive core of `00-foundations/`, `01-symbol-point/`, `02-symbol-line/`
and `03-symbol-triangle/`: what one, two and three symbols actually force, and what 2 · 3 = 6
says about primes. Every headline is axiom-guarded in `TDLean/Audit/SymbolsWave1.lean`
(tier L1: `propext`, `Classical.choice`, `Quot.sound`, or fewer).

**What this is not.** The repository has no construction of the primes *from* symbols:
every Rocq notion of prime (`AxisSymbolCounts.is_prime`, `triadic_primes.nat_prime`, the
spectral sieve) is the standard definition written out, or takes `Znumtheory.prime` as
input. So there is no honest "symbol-generated primes = `Nat.Prime`" to state. The honest
statement is the one below: the symbols give the arithmetic of ℤ/2, ℤ/3 and ℤ/6, and ℤ/6
constrains the primes.

| Module | Step | Content |
|---|---|---|
| `Point` | 1 | `Sym1`; Rocq's `IsPoint` is `Nonempty ∧ Subsingleton` |
| `Line` | 2 | `compose2` is AND; `{I, N} ≃* ℤ/2`; five routes to ½ over ℚ and ℝ; the `2r + i` encoding is a bijection; binary round-trip |
| `Triangle` | 3 | `{F, I, N}` is `({0, ±1}, ×)` and associative (Rocq never proves it); `classify` reads only `n % 6`; `crt_class` is the CRT inverse `ℤ/2 × ℤ/3 ≅ ℤ/6`; **`COMPOSITION_IS_CRT` with Rocq's `Axiom crt_correctness` proved** |
| `Fano` | 3 | Seven symbols ≃ nonzero vectors of `GF(2)³`; the seven `FanoRayBundle` lines are exactly the collinear triples; two points ↦ one line, two lines ↦ one point |
| `Primes` | 2·3 | coprime to 6 ⇔ `≡ ±1 (mod 6)`; every prime `> 3` is `≡ ±1 (mod 6)`; Fermat numbers `≡ 5 (mod 6)` for `n ≥ 1`; `7 ∣ 1ⁿ + ⋯ + 7ⁿ ⇔ 6 ∤ n` |
| `Square` | 4 | (wave 2) the four cells are the Klein group `(ℤ/2)²`, not `ℤ/4`; "swap = ×i" only in `ℤ[i]/(2)`, `2 = -i(1+i)²`; the Fano plane minus a line is `AG(2,2)`, the projection's fibres are `1, 2, 2, 2` |
| `Polygon` | 3 | (wave 2) `2n sin(π/n) < 2π`; corrected gap bound `< π³/(2n²)`; `n sin(π/n) → π` (Admitted twice in Rocq); `unit_triangle.v`'s `fermat_gap_bound` refuted; `F₅` composite |
| `Refutations` | 2–4 | (wave 2) false Admitted lemmas of steps 2–4 refuted by evaluation, with true versions (table in the module header) |

## Rocq statements found false or inconsistent

Each is recorded in `LEDGER.md` §3.4 and, where it is a single statement, refuted by a named
Lean theorem.

| Rocq | Status | Lean |
|---|---|---|
| `FanoGeneratingFunction.v:245 Axiom W_div_7` | **false** (fails iff `6 ∣ n`) | `Primes.W_div_7_false`, corrected `W_div_seven_iff` |
| `set_witnessing.v:210 fermat_resonance_position` | **false at `n = 0`** (`F₀ = 3`) | `Primes.fermat_resonance_position_false`, corrected `fermat_mod_six` |
| `set_witnessing.v:195 pow2_exp2_mod3` (Admitted) | **false at `n = 0`** | `Primes.pow2_exp2_mod3_false` |
| `fanoplanetriadic.v:88 fano_line_Map_I_out_N_in` (Admitted) | **false** | `Fano.fano_line_Map_I_out_N_in_false` |
| `triadic_natural_numbers.v:234 F_is_top`, `:246 tLe_not_total` (Admitted) | **false** (`tLe` is total) | — |
| `encoding_any_sym_same_same.v:58, :94` (Admitted) | **false** (at One,One and Zero,Zero) | — |
| `diagonal_comparator.v:19` | the "swap" `T` is the identity, so `fixed_iff_diag` (Admitted) is false | — |
| `cascade_conservation.v:17 Axiom A1 : ∀ p q : Prop, p → q` | **inconsistent** | — |
| `declared_contradiction.v` | **inconsistent** (proves `P ∧ ¬P`) | — |
| `triadic_real_numbers.v:246 Axiom phase_mixing_limit` | **inconsistent** | — |

Not ported, by design: the `IsPoint`-style philosophy files resting on `Parameter`/`Axiom`
(most of `00-foundations/`, `OriginPassage`, `UnitProperties`, `FixedPoint`), statements that
are arithmetic identities by `reflexivity` (`set2_halfstep_forced : 1 + 1 = 2`,
`bezout_seven : 4 + 3 = 7`, the `AxisSymbolCounts` and odd-tower numerology), the
`triadic_{natural,rational,real,…}` wrappers (a phase tag on Rocq's `nat`; no
construction of ℕ). Wave 2 (`Square`, `Polygon`, `Refutations`, guards in
`TDLean/Audit/SymbolsWave2.lean`) completes steps 0–4: every file has a disposition in
`docs/migration/wave_synthesis_ladder.md`.

## Wave 3 — `05-higher-symbols/` (guards: `TDLean/Audit/SymbolsWave3.lean`)

Steps 5–9 of the ladder are composition tables on five, seven and "nine" symbols (no
nine-symbol type exists; `9` is a sum of literals), and arithmetic stated by `reflexivity`.
`05-higher-symbols/OddTower.v` was already ported as `TDLean/Spectral/OddTower.lean`. Full
disposition: `docs/migration/wave_packages_category_higher.md`.

| Module | Content |
|---|---|
| `HigherTables` | `compose5`: identity `Y`, zero `M`, all idempotent, neither commutative nor associative; **the three monoids with zero on three elements** (the honest "L3 is forced"); the 5 → 7 "homomorphisms" are not; invariance under the in↔out involution; the pyramid's "Fano face" is not a projective plane; conjugation vs. the axis swap in `ℤ[i]` |
| `HigherCounts` | **closed form of `sim_step`** (`7ⁿ⁺¹ − 6ⁿ⁺¹, 2·6ⁿ, …`) and the base distribution as a fibre count over `F₂³`; **Pell's identity for the √2 convergents**; Euclid = `Nat.gcd`; `Sym90 ⊕ Sym45 ≃ Sym0`; the halving-tree residues sum to `N` mod 3; refutations below |
| `TheoryTower` | the Gödel extension of any `GodelSystem` is complete, so the Admitted "still incomplete" is false |

| Rocq | Status | Lean |
|---|---|---|
| `RecursiveResolutionTower.v:254 sqrt2_convergent_3` (Admitted) | **`0 = 1` in ℕ; context inconsistent** | `HigherCounts.sqrt2_convergent_3_false` |
| `Layers.v:159 uniqueness_of_hopf_coord` (Admitted) | **false, even with continuity and monotonicity; context inconsistent** | `HigherCounts.hopf_uniqueness_false` |
| `L6_InitVerification.v:266 Axiom founding_axioms_unprovable` | **inconsistent** | `HigherCounts.founding_axioms_inconsistent` |
| `TheoryTower.v:412 godel_extension_still_incomplete` (Admitted) | **false**; with the file's classical imports, `False` | `TheoryTower.still_incomplete_false` |
| `full_9sym_invariant.v:61 L5_missing_F_out` (Admitted) | **false** at `s = Y` | `HigherTables.L5_missing_F_out_false` |
| `PyramidFanoFixed.v` "each face is a Fano plane" | **false** | `HigherTables.pyramid_lines_not_fano` |
| `n_to_m_symbols.v` "leaf residues sum to `N mod 3`" (comment) | **false** at `N = 4`; true mod 3 | `HigherCounts.leafSum_four`, `leafSum_mod_three` |
| `SelfSimilarRays.v` banner `6·3^(N−1)` | **false** at `N = 1` | `HigherCounts.banner_live_false` |

# TDLean.Symbols — the symbol ladder, steps 1–3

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
construction of ℕ), and all of `04-symbol-square/`.

# Number theory — `number-theory/` ported to Lean

The whole Rocq directory `number-theory/` (17 files, 306 results) restated over mathlib and
re-proved, one module per file. Every Coq result has a Lean counterpart whose docstring
starts `ORACLE: number-theory/<file>.v : <name>`, so `td-mcp coverage number-theory` measures
the port. Headlines are in `TDLean/Audit.lean`; every one uses at most `propext`,
`Classical.choice` and `Quot.sound`, and nine use none.

The point of restating is that the statement must now say exactly what it means. Most of the
gain is in what that exposed.

## The alphabets are standard objects (`Symbols.lean`)

| Rocq | Its table is | Lean |
|---|---|---|
| `Sym3 = I \| N \| F`, `field_op` (adelic_padic, three_padic_suff, odd_padic; `TPhase` in triadic_primes) | multiplication on {+1, −1, 0} | `Sym3 ≃* SignType` (the monoid of brick B7) |
| `Sym3 = A \| B \| C`, `the_law3` (directed_adic) | addition in ℤ/3, C = 0 | `Sym3Dir ≃* Multiplicative (ZMod 3)` |
| `Sym2`, `the_law` (arithgeometry, directed_adic, padic_collapse) | NOR | `Sym2 ≃ Bool`; not associative, no identity |

The two `Sym3`s are different structures under one name, and `the_law` is not a group law,
so constructions built on it (`Helix6`, `meta_law`) are not groups either.

## The mathematics underneath is CRT

`PAdelicRing`, `AdelicPadic`, `ExplainableAdelic`, `AdelicFrobenius`, `KroneckerBridge`,
`OddPadic` and `DiagonalPrimalityConjecture` are all the Chinese remainder theorem for small
moduli, now identified with `ZMod.chineseRemainder` (e.g. `ZMod 6 ≃+* ZMod 3 × ZMod 2`,
`ZMod 72 ≃+* ZMod 8 × ZMod 9`), with 3 and 4 as the orthogonal idempotents of ℤ/6 behind the
recurring "3 + 4 = 7". `TwoFactorsAndAHalf` is `Nat.divModEquiv 2`. `PadicCollapse` is the
tower `ZMod (2^(n+2)) → ZMod (2^(n+1))`, and every 2-adic integer is reached by its
construction (`build_padic_sequence_toZModPow`), which the Coq file claims but never states.
`GaussianPrimesCorollary` maps into mathlib's `GaussianInt`.

## False statements (the negation is proved)

| Coq result | Counterexample |
|---|---|
| `GaussianPrimesCorollary.brahmagupta_fibonacci` (Admitted) | (0,1,1,1): ℕ subtraction truncates; true over ℤ (`brahmagupta_fibonacci_int`) |
| `GaussianPrimesCorollary.norm_multiplicative` (Admitted) | (1,1,1,2); true in ℤ[i] (`norm_multiplicative_gaussianInt`) |
| `GaussianPrimesCorollary.primes_corollary_of_gaussian_line` ("all theorems closed") | contains the above; corrected version proved |
| `DirectedAdic.rotate3_is_outbound_step` (Admitted) | s = B |
| `DirectedAdic.law3_to_C_means_converging` (Admitted) | a = b = C (C is the identity of ℤ/3) |
| `PadicCollapse.encode_padic_is_encode_relational_at_level0` (Admitted) | s = One |

All five `Admitted` results in the directory are false as stated, and the one theorem that
used one of them (`primes_corollary_of_gaussian_line`, which Coq checked by `Qed`) is false too.

## Vacuous or mis-stated (the honest version is proved alongside)

- `AdelicPadic.crt_adelic_iso`: conclusion `True`; the CRT statement is among its hypotheses.
- `AdelicCompleteness.encoding_injective`: of the form `P → P`;
  `coords_logarithmic_in_modulus` rewrites `N = 2^k` as `2^k = N`.
- `ExplainableAdelic.coordinates_are_independent`: `x = x ∧ y = y`.
- `PrimeSelection.k_min_tight`: second conjunct holds because `modulus 0 = 1`.
- `GaussianPrimesCorollary.prime_mod4_3_stays_on_0deg`: vacuous; `gaussian_irreducible` is
  defined as primality of the norm, so "prime norm ⇒ irreducible" is the definition (the true
  converse fails: 3 is irreducible in ℤ[i] with norm 9).
- `DirectedAdic.inv_rotate3_is_inbound_step`: a tautology; the result is in fact Outbound.
- `TriadicPrimes.fta_fails`: the ±2 ambiguity in ℤ (4 = 2·2 = (−2)(−2)), which unique
  factorization up to units already allows.

## Claims in the prose that do not hold

- "fold ∘ unfold = identity" (arithgeometry): `meta_law` has no identity.
- "ring ℤ/6 × ℤ/2" (directed_adic): `helix_op` is not associative and has no identity.
- "lossless" (PAdelicRing): only on {0,…,5}; 0 and 6 collide on ℕ.
- "adding a prime strictly increases capacity" (PrimeSelection): only for k < 15; and `k_min`
  caps at 8 primes, so capacity fails beyond 9699690.
- "Frobenius" (adelic_frobenius) is reduction mod p; the actual Frobenius on ℤ/p is the
  identity. "Kronecker" (kronecker_bridge) is CRT, not a tensor product.
- three_padic_suff labels the absorbing symbol "2-adic"; its definition sends multiples of 3
  there (adelic_padic labels it the other way).
- Nothing in the directory defines p-adic numbers, adeles, or a restricted product; where the
  names say so, the content is residues mod small numbers.

## New results (true, and not in the Coq files)

`PrimeSelection.first_k_primes_fastest` (any k distinct primes, k ≤ 15, multiply to at least
the product of the first k), `GaussianPrimesCorollary.prime_splits_iff` (p splits iff
p mod 4 ≠ 3, via Fermat's two squares), `TriadicPrimes.phase_prod_eq` (the n-factor phase
law), `KroneckerBridge.kron72_bijective_fin72`, `ThreePadicSuff.field_full_not_periodic`
(6 is the least period), `AdelicCompleteness.decode_train`.

## Wave 2 — `crypto/` and `number-systems/`

Four more modules, from directories outside `number-theory/` (LEDGER.md §3.5). Neither
directory contains much number theory; these are the results worth having, several of them
stated by no Rocq file.

| Module | Content |
|---|---|
| `RSA` | **RSA is correct for every message** `m`, coprime to `n = pq` or not, with `ed ≡ 1 (mod lcm(p−1, q−1))`. `crypto/RSA.v` never states it. |
| `CRTIdempotents` | `BezoutIdempotents.v` without its 5 axioms and 4 parameters; the idempotent identities mod `pq` itself, and uniqueness of the reconstruction. |
| `TrialDivision` | The Rocq trial division is `Nat.minFac`; Liouville's recursion is `(−1)^Ω`; `f_minimality`, `f_ordered`, `semiprime_i_phase`, `prime_gcd_trivial` refuted and corrected. |
| `CyclicDistance` | `cyclic_dist_shift_invariant` refuted (unreduced inputs) and corrected via `ZMod m`; `1/10` is not dyadic. |


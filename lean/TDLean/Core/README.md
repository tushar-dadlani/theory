# TDLean.Core — constructive arithmetic on explicit matchings

`ArithmeticCore.lean` is an outside contribution (not a port of a Rocq file): arithmetic built
from positive finite collections (`line n`, `join`, `grid`) and explicit reversible matchings.
Multiplication is Cartesian pairing, addition is disjoint union, and subtraction consumes a
removal certificate supplied as data. It imports no mathlib, and every declaration is
**axiom-free (tier L0)**, enforced by the guards in `TDLean/Audit/CoreWave1.lean`.

`Bridge.lean` connects it to mathlib and to the symbol ladder (`TDLean/Symbols`).

## What the bridge adds

| Result | Statement | Tier |
|---|---|---|
| `matchingEquiv` | `Matching A B ≃ (A ≃ B)` | `Quot.sound` |
| `card_point`, `count_pos` | `count` is the cardinality of the points; every collection is positive | L1 / L0 |
| `count_eq_of_matching`, `matching_nonempty_iff` | **cardinality invariance** (a LIMITS item of the core): a matching exists iff the counts agree | L1 |
| `removal_count_eq`, `remainder_unique`, `removal_nonempty_iff` | `whole = part + remainder`; **the remainder is independent of the certificate** (a LIMITS item); a removal exists iff the part is strictly smaller | L1 |
| `hasGridShape_iff`, `prime_iff_no_grid` | **a collection has prime size iff it has ≥ 2 points and no matching onto a grid `B × C` with `B, C ≥ 2`** | L1 |
| `sym1Matching`, `sym2Matching`, `sym3Matching` | one, two, three symbols are the points of `line 0`, `two`, `three` | L0 |
| `crt6` | `TwoThreeBundle_CRT.v`'s ℤ/6 table as a matching `line 5 ≅ grid two three` | L0 |
| `fanoRemoval`, `fano_remainder_count`, `fanoRemoval_removes_zero` | the Fano plane as the cube `grid two (grid two two)` minus its origin: `7 = 2³ − 1` as a certificate | L0 / L1 |

## How it bears on the rest of TDLean

* **Primes from structure.** The Rocq ladder never constructs primes (LEDGER §3.4). Here they
  have a structural definition that needs no prior notion of divisibility: no nontrivial grid
  shape. `prime_iff_no_grid` proves it agrees with `Nat.Prime`.
* **The ladder's numerology becomes certificates.** "2 · 3 = 6", "7 = 2³ − 1" are explicit
  matchings with kernel-checked inverse laws, not `reflexivity` on numerals.
* **A stricter tier is reachable.** L0 means no `propext`, `Classical.choice` or `Quot.sound`.
  It is lost through mathlib's `Fintype` instances (`decide` over `Fintype` brings `choice`),
  `omega` (`propext`), and pattern matching on `Fin` literals (`propext`); Lean core's
  `Nat.decidableForallFin` and case splits keep finite checks at L0. Several `Symbols`
  headlines could be moved to L0 the same way.
* **Positivity has consequences.** There is no empty collection, so `n − n` has no removal
  certificate (`removal_nonempty_iff` is strict), and exact division or a zero remainder cannot
  be stated as a `Removal`. Division with remainder therefore has separate certificate shapes
  for quotient 0 and remainder 0 (below).

## Division with remainder (`DivisionCore.lean`, `Division.lean`)

Positivity is kept (no empty collection), so a division of `A` by `D` is one of three
certificates, all structure: `under` (a removal of `A` from `D`: quotient 0), `exact Q`
(`A ≅ Q × D`: remainder 0), `withRem Q R` (`A ≅ (Q × D) ⊕ R` plus a removal of `R` from `D`,
the structural `R < D`). `DivisionCore` imports no mathlib and is L0, with `13 = 2·5 + 3`,
`3 ÷ 5` and `10 ÷ 5` as certificates built from the core's own thirteen-point split.

| Result | Statement | Tier |
|---|---|---|
| `Division.spec` | every certificate's quotient and remainder counts are `Nat`'s `/` and `%` | L1 |
| `Division.unique`, `Division.shape_eq` | so they do not depend on the certificate, and the shape is fixed by the counts | L1 |
| `divide`, `divide_spec` | a computable division algorithm for every `A`, `D`, returning the matchings (built from `finSumFinEquiv`, `finProdFinEquiv`) | L1 |
| `divide_thirteen_five` | the algorithm run in the kernel: `13 = 2 · 5 + 3` | L1 |

`divide` and the hand-written certificate for `13 ÷ 5` use different matchings (the algorithm
fills rows first and puts the remainder last; the core's split removes the first three points),
and `Division.unique` is what makes them agree.

## Unique factorisation (`Factorisation.lean`)

Primes are the structural ones (`IsPrimeCollection`: ≥ 2 points, no nontrivial grid shape), and
a factorisation `FactorGrid A` is a list of prime collections with a matching of `A` onto
`gridList [P₁, …, Pₖ] = P₁ × (⋯ × (Pₖ × •))`; the one-point collection is the empty product.

| Result | Statement | Tier |
|---|---|---|
| `factorise` | every collection has a factorisation, computably (prime lines from `Nat.primeFactorsList`) | L1 |
| `FactorGrid.counts_perm`, `counts_unique` | the factor sizes of any factorisation are the prime factors of `A.count`, up to order | L1 |
| `FactorGrid.unique` | **in grid form**: two factorisations agree after reordering, with corresponding factors matchable | L1 |
| `twelveFactor` | `line 11 ≅ 2 × 2 × 3` by mixed-radix arithmetic, both inverse laws decided in the kernel | L0 |

The uniqueness rests on mathlib's `Nat.primeFactorsList_unique` (i.e. on Euclid's lemma for
`Nat`); a proof of Euclid's lemma inside the core, from matchings, is not attempted.

## Still open (from the core's LIMITS)

A removal *search* procedure (removal is supplied, not found).
Cardinality invariance and remainder independence are proved here at L1; an L0 proof (pigeonhole on `Fin` without `Fintype`) is possible but not done.

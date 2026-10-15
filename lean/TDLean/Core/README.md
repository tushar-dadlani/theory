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
  be stated as a `Removal`. Division with remainder in this setting needs either an empty
  collection or a separate exact case.

## Still open (from the core's LIMITS)

Division with remainder, unique factorisation, and a removal *search* procedure (removal is
supplied, not found). Cardinality invariance and remainder independence are proved here at L1;
an L0 proof (pigeonhole on `Fin` without `Fintype`) is possible but not done.

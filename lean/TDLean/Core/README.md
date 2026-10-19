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

`FactorGrid.unique` rests on mathlib's `Nat.primeFactorsList_unique` (mathlib's Euclid). The
next section removes that dependency.

## Euclid's lemma inside the core (`EuclidCore.lean`, `Euclid.lean`)

`EuclidCore` imports nothing (no mathlib) and proves, from division with remainder alone, with
`IsPrimeNat p := 2 ≤ p ∧ ∀ d ∣ p, d = 1 ∨ d = p`:

* `euclid`: `p ∣ a · b → p ∣ a ∨ p ∣ b`, by descent on `a` (for `a ≥ p` pass to `a − p`; for
  `2 ≤ a < p` divide `p` by `a`: the remainder `r ≠ 0` and `p ∣ r · b` with `r < a`);
* `unique_factorisation`: two lists of primes with the same product are permutations.

All of it is choice-free (`propext`, `Quot.sound` only; Lean core's `List.perm_cons_erase` uses
`Classical.choice`, so a `Nat` version is proved here). `Euclid` lifts it to collections:

| Result | Statement | Tier |
|---|---|---|
| `isPrimeNat_of_isPrimeCollection` | a structurally prime collection has a size with no proper divisor (a divisor `d·e`, `d, e ≥ 2`, would be a grid shape) | L1 |
| `divides_iff` | `Divides P A` (`A ≅ Q × P`) is divisibility of counts | L1 |
| `collection_euclid` | **a prime collection dividing `A × B` divides `A` or `B`** | L1 |
| `FactorGrid.unique_core` | unique factorisation in grid form, from `EuclidCore` | L1 |

From mathlib these use only cardinality invariance (`count_eq_of_matching`). That is checked,
not just claimed: `Audit/CoreWave4` walks the full dependency closure of `collection_euclid`,
`FactorGrid.unique_core` and `EuclidCore.unique_factorisation` and fails the build if it reaches
`Nat.Prime`, `Nat.Prime.dvd_mul` or `primeFactorsList` (the old `FactorGrid.unique` reaches all
three).

## Choice-free counting (`CountingCore.lean`) — the choice pilot

LEDGER §2 measures where `Classical.choice` enters TDLean; for the core it entered through
cardinality invariance, i.e. mathlib's `Fintype` (even `Fin.fintype` uses choice).
`CountingCore` imports no mathlib and proves, without choice: `pigeonhole` (an injection
`[0, n) → [0, m)` forces `n ≤ m`, by removing the last point and shifting), an explicit
enumeration `enum A : A.Point ≅ Fin A.count` (offset for `join`, `i·b + j`/divmod for `grid`),
`count_eq_of_matching`, `matchOfCount`, and the removal facts.

`Bridge`, `Division`, `Factorisation` and `Euclid` now use it, so **15 existing headlines lost
`Classical.choice`** with unchanged statements, among them `count_eq_of_matching`,
`remainder_unique`, `divide`, `collection_euclid` and `FactorGrid.unique_core`: the chain from
collections to unique factorisation needs only `propext` and `Quot.sound`.
`scripts/refresh_guards.py` re-records the guards and reports each change (none gained an axiom).

Pitfalls found on the way (each brings in `Classical.choice`), with the replacement used:

| Brings in choice | Use instead |
|---|---|
| `omega` with an implication hypothesis in context | apply the implication first, `omega` on the result |
| `omega` closing a non-arithmetic goal | `exfalso` first |
| `omega` on a `∧` or `↔` goal | split it: `⟨by omega, by omega⟩` |
| `decide` over a derived `Fintype` (`List.nodup_range`) | `Core.ListDecide` (`Enum` + local `decForall`/`decExists`), or `cases` |
| `decide` over `Finset` equality (`Finset.decidableEq`) | a local pointwise decision through an element list (`Symbols/Fano.lean`) |
| `norm_num` on numerals in `ℕ` | `decide` |
| `interval_cases` | `generalize n % k = r` then `revert r; decide`, or `match` |
| `by_contra`/`push_neg`, `by_cases` | `cases Nat.decLe a b` / `Nat.decLt` |
| mathlib `min_comm`, `min_def`, `min_eq_right`, `lt_of_le_of_lt` on `ℕ` | `Nat.min_comm`, `Nat.min_def`, `Nat.min_eq_right`, `Nat.lt_of_le_of_lt` |
| `monotone_nat_of_le_succ` | induction on `≤` (`Nat.le.rec`) |
| `beq_self_eq_true` on `ℕ` | `decide_eq_true rfl` |
| `simp` with default lemmas, `rcases`, `classical` | `simp only` with definitions, `cases`/`match`, explicit `Decidable` instances |
| core `List.perm_cons_erase` | `EuclidCore.perm_cons_erase` (`ℕ`) or `ChoiceFree`-style extraction |
| `exact_mod_cast`/`norm_cast` between `ℕ` and `ℤ` order facts | `Int.ofNat_le`/`Int.ofNat_lt` then `simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]` |
| `push_cast` on a term containing `↑(Int.natAbs _)` (becomes the lattice `\|·\|`) | `generalize` the quantity first, or the `simp only` cast set above |
| `Equiv.ofBijective` | an explicit inverse (e.g. a lookup table) |
| `ZMod.fintype`, derived `Fintype` in `decide` over `ZMod n` | `Enum (ZMod (n+1))` = `Enum (Fin (n+1))` (`ZModChoiceFree`) |

Safe: `cases`/`match`, `split`, arithmetic-only `omega`, core `List.Perm` lemmas, `decide` with
core instances (`Nat.decidableForallFin`, `List.decidableBAll`).

## Still open (from the core's LIMITS)

A removal *search* procedure (removal is supplied, not found).
Cardinality invariance is now proved without mathlib (`CountingCore`), using `propext` and
`Quot.sound`; a fully axiom-free (L0) proof would need to avoid `omega` as well.

## Division and addition (`DivAddCore.lean`, `DivAdd.lean`)

A second formulation of division in which **multiplication is not a primitive**: dividing `A` by
`D` is `A ≅ D ⊕ D ⊕ ⋯ ⊕ D ⊕ R`, `q + 1` joined copies of `D` (`copies D q`) and a remainder that
is smaller than `D` (a removal of `R` from `D`). It uses only `join` and removal certificates, no
`grid`; the quotient is "how many copies". Primes are defined in the same terms: `IsPrimeDA A`
says `A` has at least two points and no matching onto two or more copies of a collection with at
least two points. `DivAddCore` imports no mathlib and is **axiom-free (L0)**, including the
kernel-checked certificates `13 = 5 + 5 + 3`, `10 = 5 + 5` and `3 ÷ 5`.

| Result | Statement | Tier |
|---|---|---|
| `count_copies` | `q + 1` copies of `D` have `(q+1)·D` points | L0 |
| `thirteenSubFive`, `thirteen_sub_five` | `13 = 5 + 5 + 3` as a certificate | L0 |
| `copiesGrid`, `gridCopies` | `q + 1` copies of `D` match the grid `line q × D`, and `Q × D` matches `Q.count` copies | L1 (no choice) |
| `SubDiv.toDivision`, `ofDivision` | the two certificate kinds convert into each other with the same counts | L1 (no choice) |
| `SubDiv.count_eq`, `SubDiv.spec` | **every repeated-subtraction certificate computes `Nat`'s `/` and `%`**, proved from the counts directly (the grid route `Division.spec` uses choice; this one does not) | L1 (no choice) |
| `subDivide`, `subDivide_spec` | a computable repeated-subtraction division for every `A`, `D` | L1 (no choice) |
| `isPrimeDA_iff` | **primes in the division-and-addition view are the structural primes** `IsPrimeCollection` | L1 (no choice) |

Next in this direction: the multiplicative side in exponent coordinates (from `factorise`):
exact division as subtraction of exponent vectors, divisibility as coordinatewise `≤`, and the
bridge "exact division in the subtraction view iff the exponent vectors dominate".

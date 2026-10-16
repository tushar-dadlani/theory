# TDLean.Constructive — toward analysis without `Classical.choice`

A minimal ladder of definitions from the rationals to continuous functions on the reals, in
which nothing uses `Classical.choice` (guards in `TDLean/Audit/ConstructiveWave1.lean`).

**The principle: replace choice by data the definition carries.** Choice enters when a proof
only knows that something exists and must pick it. Here every definition carries its witness,
as the arithmetic core's removal certificates do:

| Notion | Carried as data |
|---|---|
| a real number | its sequence AND its rate `\|xₘ − xₙ\| ≤ 1/(m+1) + 1/(n+1)` |
| a product of reals | a bound `\|xₙ\| ≤ ⌊\|x₀\|⌋ + 3`, computed from `x₀` |
| `x > 0` | the index `n` with `xₙ > 1/(n+1)` (a structure, not an `∃`) |
| `x < y`, `x # y` | the index where the gap is visible; for apartness, also WHICH side |
| `1/x` | a lower bound `xₘ ≥ 1/(c+1)` for `m ≥ K` (`R.PosBound`), itself computed from a positivity witness |
| a continuous function | its modulus `ω` (`\|a − b\| ≤ 1/(ω k+1) ⇒ \|f a − f b\| ≤ 1/(k+1)`) |
| a limit | the modulus of convergence `μ`; the limit is then a diagonal, not a choice |
| `a ≤ b` from `∀ j, a ≤ b + 6/(j+1)` | the contradicting `j`, computed from the denominators |

Everything is computable: `#eval (sqrt2 * sqrt2).seq 10000` gives `51209879616/25605120256`
(≈ 1.99998); `(double.apply sqrt2).seq 1000` gives ≈ 2.8284; `invSqrt2.seq 1000` gives
`1002/1417` (≈ 0.70713); `e.seq 3` gives
`13745206960128000/5056584744960000` (≈ 2.7182815). Rationals are not normalised, so
denominators grow quickly (a 12-term partial sum of `e` has a 45-digit denominator); a
gcd-normalising step is a natural next refinement.

## Layers

| Module | Definitions | Results |
|---|---|---|
| `Rat` | `Q` = numerator in `ℤ`, positive denominator in `ℕ`, not normalised; `Eqv`, `Le`, `Lt` (decidable); `+ − ×`, `abs`, `invSucc n = 1/(n+1)` | equality is an equivalence; ring laws up to `Eqv`; order laws; triangle inequality; Archimedean property with computed witness |
| `Real` | `R` = regular sequence; `R.Eqv`; `ofQ`; `+`, `−`, `×` (index shifts `2n+1` and `2B(n+1)−1`); `R.Pos`; `R.PosBound` (a lower bound `1/(c+1)` from index `K`), `R.Pos.toPosBound` (computed from the witness's margin); **`R.inv`** (reads `K + (c+1)²(n+1)`); `isqrt` (binary search, with specification) | `R.Eqv` is an equivalence (Bishop's transitivity); Bishop's criterion `R.eqv_of_eventually`; regularity of `+ − × 1/·`; `+`, `−` respect `R.Eqv`; **`R.mul_respects`: `×` respects `R.Eqv`** (Bishop's criterion with `N j = 8C(j+1)`, reading the two products at different indices); **`R.mul_inv : x · (1/x) = 1`**; `sqrt2`, `sqrt2_pos`, **`sqrt2_mul_self : √2 · √2 = 2`**, `invSqrt2` |
| `Continuous` | `UCFun` = function on `Q` with modulus `ω`; `UCFun.apply` = its extension to `R` | regularity of the extension; `double` |
| `Complete` | `R.Near k` (within `1/(k+1)`); `CauchySeq` = sequence of reals with modulus `μ`; `CauchySeq.lim` = the diagonal `(x_{μ(2n+1)})_{2n+1}` | regularity of the limit; **`lim_spec`: `xᵢ` is within `1/(k+1)` of the limit for `i ≥ μ k`** |
| `E` | `fact`, `partialE i = Σ_{t≤i} 1/t!`, `eSeq` (Cauchy, modulus `k + 1`), **`e = eSeq.lim`** | the telescoping tail bound `S_{p+1+d} + 1/(p+d+1) ≤ S_{p+1} + 1/(p+1)` |
| `Order` | `R.Le` (`xₙ ≤ yₙ + 2/(n+1)`), `R.Lt` (index `N` with `x_N + 2/(N+1) < y_N`, as data), `R.Apart` (`Lt x y ⊕ Lt y x`) | `≤` is a preorder whose symmetric part is `R.Eqv`; transitivity via a far index; `<` ⇒ `≤`; irreflexivity; apart ⇒ not equal; `0 < x` ⇒ `Pos x`; **`sqrt2_gt_one : 1 < √2`**; **cotransitivity** `Lt.cotrans : x < y → (z : R) → x < z ⊕ z < y`, the constructive replacement for trichotomy, deciding one rational comparison at a computed index |

## What is avoided, and how

Lean core's `Rat` is not used: its multiplication depends on `Classical.choice`. Neither is
mathlib's `Nat.sqrt` (its lemmas use choice) or mathlib's lattice `|·|` (`push_cast` produces it
from `↑(Int.natAbs _)`: name the quantity first). `ring` and `omega` on `ℤ`/`ℕ` are choice-free,
as long as `omega` closes arithmetic goals without implication hypotheses in context (see the
pitfall table in `TDLean/Core/README.md`).

## Next

- multiplication respects `R.Eqv`; cotransitivity (`x < y` ⇒ `x < z ⊕ z < y`, the constructive replacement for trichotomy);
- `exp` as a series with an explicit tail bound; derivatives with a modulus of differentiability.

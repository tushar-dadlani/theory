# TDLean.PureReal — toward the reals with no axioms

The constructive reals in `TDLean/Constructive` use no `Classical.choice`, but they use `propext`
and `Quot.sound`. They do not come from the definitions, which already carry their witnesses as
data and use equality as a relation. They come from the integers and from tactics: every core
`Int` lemma uses `propext` (even `Int.add_comm`), and the rational laws are proved with Mathlib's
`ring`. This directory rebuilds the slice that Factor wave 5 (e from multiplicative flows) needs,
with **no axioms at all**. The plan (R1–R8) is in the session memory; status below.

| Wave | Module | Content | Status |
|---|---|---|---|
| R2a | `NatRing` | `nring`: semiring identities on `Nat` by normal forms (sorted monomial lists over the axiom-free exponent vectors), soundness proved once, a reifying tactic | **done** |
| R1 | `Int` | `Z` = pairs `(p, n)` read `p − n`; `Eqv` (decidable equivalence), `+ − ×`, congruence, order (`≤` from a witness `c` with `b = a + c`), `ℕ` inside, `natAbs` | **done** |
| R2b | `ZRing` | `zring`: integer identities translated to `Nat` ones (each atom becomes its two parts), and the ring laws of `Z` | **done** |
| R2c | `PRing` | **`pring`**: normal forms directly over `Z` with signed canonical coefficients; sound up to `Z.Eqv` | **done** |
| R2 bench | `RingBench` | the 21 integer identities behind `Rat.lean`'s `ring` calls, all by `pring` | **done**: 0.35 s kernel time in total (the translating `zring` needed > 10 min, from the `2^k` blow-up of degree-`k` monomials) |
| R3a | `ZOrder` | the order of `Z` replacing `omega`: **linear reasoning by sums** (`X ≤ Y` from `A ≤ B` and `Y + A ≈ X + B`, the identity by `pring`), strict forms, products of positives, multiplying and **cancelling** positive factors, decided comparisons, `|·|` with the triangle inequality and `|ab| = |a||b|` | **done** |
| R3 | `Rat` | `Q` = numerator and positive denominator in `Z`; equality, order, `+ − ×`, `abs`, `invSucc`, `frac`; congruence, ring laws (each one line of `pring`), order laws, triangle inequality, **Archimedes with its witness**, reciprocals with `\|1/a − 1/b\| ≤ (c+1)²\|a − b\|`, strict order, the gap lemma — 95 headlines, the general part of `Constructive/Rat.lean`. `\|a\| ≤ \|num a\|` replaces `\|a\| ≤ ⌊\|a\|⌋ + 1` (whose proof needs `Nat` division) | **done** |
| R4 | `Real` | regular sequences, equality (Bishop's transitivity), `+ − ×` and their congruence, a bound as data, **Bishop's criterion**, positivity witnesses, lower bounds and **the reciprocal** with `x · (1/x) = 1` — 30 headlines. The product reads at `2B(n+1)`, the bound is `\|num x₀\| + 2`, a witness's threshold is `2q(n+1)`: each avoids a `Nat` subtraction or division | **done** |
| R4 | `Order` | `\|x\|`, `≤`, `<` and apartness as data, transitivity, antisymmetry, Bishop's criterion for `≤`, `0 < x` gives a positivity witness, **cotransitivity** (from `x < y`, compute `x < z` or `z < y`) | **done** |
| R4 | `RAlg` | **the transfer**: expressions with a real and a rational reading, the approximation lemma, `RE.eqv`/`RE.le` (a rational identity or inequality holds for the reals); real ring laws, each a transferred `pring` | **done** |
| R5 | `Complete` | Cauchy sequences with their modulus, **the limit as a diagonal**, `lim_spec` | **done** |
| R5 | `Exp` | Taylor terms and sums, the tail bound, the Lipschitz bound, **`R.exp`**, its congruence, `exp 0 = 1`, boundedness on `[−M, M]`. The ceiling is `\|num\| + 1` and the degree `2M + A(2n+2)` (no `Nat` division, no `Nat.log2`) | **done** |
| R5 | `ExpAdd` | finite sums, **the binomial identity**, the triangle reindexing, the Cauchy-product estimate, **`exp(x + y) = exp x · exp y`**, lower bounds, **`exp x > 0`** with its witness, **`exp x · exp(−x) = 1`** — 93 headlines in R5 | **done** |
| R6 | `Calculus` | real lemmas (`\|·\|` congruence, `≤` with sums and nonnegative rational factors, `\|uv\| ≤ c\|v\|`, `X ≤ Y + c/(n+1)` for all `n` ⇒ `X ≤ Y`), **`R.HasDerivOnR`** (Bishop's derivative, the modulus as data), the rules for constants, congruence, `t ↦ F(−t)` and **products**, partition points, **the mean value inequality**, **zero derivative ⇒ constant**. Convexity uses `x + t(y − x) = (1−t)x + ty` (no `Nat` subtraction) | **done** |
| R6 | `ExpDeriv` | the quadratic remainder of `T`, the rational derivative estimate, **`exp' = exp` at real points** with `ω k = C²(k+1)`. The product degree is taken at `e + 1` (no `Nat` subtraction) — 68 headlines in R6 | **done** |
| R7 | `Factor/PureFlow` | **e from a normalised multiplicative flow**: `F(s+t) = F(s)F(t)`, `F(h) = 1 + h + o(h)` with modulus as data ⇒ `F(0) = 1`, `F` bounded on `[−M, M]` (via `F(x) = F(x/N)^N`, `N = M(ω₀+1) + ω₀ + 1`, no `Nat` subtraction), `F' = F`, `(F e^{−t})' = 0`, so **`F = exp`**; `exp` is such a flow; flows are unique; `F(1) = e`. Uses "zero derivative ⇒ constant" instead of the general mean value comparison | **done** |
| R8 | `Bridge` | **the bridge to `TDLean.Constructive`** (`propext`, `Quot.sound` allowed; never `Classical.choice`): `zInt : Z → Int`; `toQ`/`ofQ` with **equality and order the same relations** (`qeqv_iff`, `qle_iff`); `toR`/`ofR` **inverse up to equality**, `eqv_iffR`, `le_iffR`, `toR` a homomorphism for `+ − × \|·\|` (the product by a re-indexing estimate); **`exp` and `e` agree** (`toR_exp`, `toR_e`), by uniqueness: `toR ∘ exp ∘ ofR` is a normalised flow on the constructive reals, so wave 5's `MulFlow.eq_exp` applies — 53 guards | **done** |
| One | `One`, `OneBridge` | **three definitions of one, with exact axiom sets**: the fraction `1` (`Q.one_mul`, no axioms); the quotient point `QQ.one` in `Q/≈` with `2/2 = 1` and `1·x = x` as equalities (exactly `[Quot.sound]`); "is one" as a proposition, `a ≈ 1` = `num = den` (exactly `[propext]`). `OneBridge` threads all three through R8: `toQ 1 ≈ 1`, `toR (ofQ 1) ≈ 1` in `R` and `Cx`, `QQ → QQc` sending `QQ.one` to the class of `1` and respecting `·`, and "is one" the same proposition on both sides (`three_ones`). Guards `Audit/OneWave1` pin the sets exactly. | **done** |

`pring` first treats `ℕ`-casts as atoms and expands them only if that fails; it decides which by computing the normal forms itself (the compiled `znf`), so a non-identity fails at elaboration with a clear message. It unfolds a recursive definition only on a visible constructor argument (`tay q (K + 1)`, not `tay q (deg M m)`), and matches atoms syntactically or at reducible transparency, so it never starts an unbounded computation. `pring` unfolds goals such as `Q.Eqv x y` to their `Z.Eqv` form and sees through projections of constructed values (`(a + b).num`), so most rational laws are a bare `pring`. `Z.mul`'s minus part is `a.p·b.n + b.p·a.n`, so that `Z.ofNat (a·b)` and `Z.ofNat a · Z.ofNat b` agree by computation.

The tactics are meta-code: only the proof terms they build (`nring_sound … rfl ρ`,
`pring_sound … rfl σ`) reach the kernel, which recomputes the normal-form check.

Pitfalls (each brings in `propext`): `omega`, `simp`, `ring`, every `Int` lemma, `Nat.mul_assoc`,
`Nat.pow_one`, `Nat.succ_ne_zero`, `rw` with an `↔` lemma, overlapping `match` patterns.

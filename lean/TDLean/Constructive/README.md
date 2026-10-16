# TDLean.Constructive — toward analysis without `Classical.choice`

A minimal ladder of definitions from the rationals to continuous functions on the reals, in
which nothing uses `Classical.choice` (guards in `TDLean/Audit/ConstructiveWave1.lean`).

**The principle: replace choice by data the definition carries.** Choice enters when a proof
only knows that something exists and must pick it. Here every definition carries its witness,
as the arithmetic core's removal certificates do:

| Notion | Carried as data |
|---|---|
| a real number | its sequence AND its rate `\|xₘ − xₙ\| ≤ 1/(m+1) + 1/(n+1)` |
| a product of reals | a bound `\|xₙ\| ≤ ⌈\|x₀\|⌉ + 2`, computed from `x₀` |
| `x > 0` | the index `n` with `xₙ > 1/(n+1)` (a structure, not an `∃`) |
| `x < y`, `x # y` | the index where the gap is visible; for apartness, also WHICH side |
| `1/x` | a lower bound `xₘ ≥ 1/(c+1)` for `m ≥ K` (`R.PosBound`), itself computed from a positivity witness |
| a continuous function | its modulus `ω` (`\|a − b\| ≤ 1/(ω k+1) ⇒ \|f a − f b\| ≤ 1/(k+1)`) |
| a limit | the modulus of convergence `μ`; the limit is then a diagonal, not a choice |
| `a ≤ b` from `∀ j, a ≤ b + 6/(j+1)` | the contradicting `j`, computed from the denominators |

Everything is computable: `#eval (sqrt2 * sqrt2).seq 10000` gives `51209879616/25605120256`
(≈ 1.99998); `(double.apply sqrt2).seq 1000` gives ≈ 2.8284; `invSqrt2.seq 1000` gives
`1002/1417` (≈ 0.70713); `e.seq 3` gives
`13745206960128000/5056584744960000` (≈ 2.7182815); `(R.exp (R.ofQ 1)).seq 10` ≈ 2.718282,
`(R.exp (R.ofQ (-1))).seq 5` ≈ 0.367879. Rationals are not normalised, so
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
| `Exp` | `tm q k = q^k/k!`, `tay q K = Σ_{k≤K} q^k/k!`; for `M = R.bound x`: `Abd M = ⌈M^{2M}/(2M)!⌉`, the Lipschitz constant `Cbd M = ⌈T_{2M}(M) + M^{2M}/(2M)!⌉`, the degree `deg M n = 2M + log₂(A(2n+2)) + 1`; **`R.exp x`** with `(exp x)ₙ = T_{deg M n}(x_{C(2n+2)})` | tail bound `tay_close` (terms halve from `2M` on: `2^d · t_{2M+d} ≤ t_{2M}`); Lipschitz bound `tay_lip`, uniform in `K`; regularity of `exp x`; **`R.exp_respects`** (`exp` is a function on `R`); **`R.exp_zero : exp 0 = 1`**; **`R.exp_one : exp 1 = e`** |
| `ExpAdd` | `sumTo f n = f 0 + ⋯ + f n` (recursive; mathlib's `Finset` sums use choice); `pe M j`, `pdeg M e = 2(2M + 2e)` (the product estimate's degree) | **binomial** `tm_add : (a+b)^n/n! = Σ_{i≤n} (a^i/i!)(b^{n−i}/(n−i)!)`; triangle reindexing `fubini`; `tay_mul_sub : T_K(a)T_K(b) − T_K(a+b) = Σ_i (a^i/i!)(T_K(b) − T_{K−i}(b))`; **`tay_mul_close`** (each term `≤ 2C·M^h/h!`, `K = 2h`); **`R.exp_add : exp (x + y) = exp x · exp y`** |
| `ExpPos` | **`R.expPosBound x`**: `(exp x)ₘ ≥ 1/(4C+2)` from `m = 2C` on; `R.PosBound.toPos` (witness at `K + c + 1`); **`R.exp_pos : R.Pos (exp x)`**; `R.invExp x = 1/exp x` | `tay_lower`: at the product degree `T_K(q) ≥ 1/(2C+1)` (decide the sign of `q`; if `q < 0`, `T_K(q)T_K(−q) ≥ 1/2` with `1 ≤ T_K(−q) ≤ C`); `x + (−x) = 0`; **`R.exp_mul_exp_neg : exp x · exp (−x) = 1`**; **uniqueness of inverses** `R.eqv_inv_of_mul_eqv_one : u · v = 1 → v = 1/u` (Bishop's criterion, dividing by the computed lower bound); **`R.exp_neg : exp (−x) = 1/exp x`** |
| `ExpMono` | `R.Lt.gapIdx` (`m₀ = 6·den·den`, as in cotransitivity); `R.Lt.expWit = 8(m₀+1)(2C+1)`; **`R.Lt.exp : x < y → exp x < exp y`** (a function on witnesses) | `R.Lt.gap`: `x_p + 1/(m₀+1) ≤ y_q` past `m₀`; `tay_core`: `T(a) + d/(2C+1) ≤ T(a+d) + ε` (from `T(d) ≥ 1 + d`, `T(a) ≥ 1/(2C+1)` and the Cauchy product); five errors below the rise (`five_lt`). For `1 < √2` the witness index is `146741896` — computed, not small |
| `Log` | `bis` (bisection on indices: `P lo ∧ ¬P hi` kept, gap halves; `log₂ N + 1` steps), `grid A D i = −A + i/(D+1)`; for `y` with `R.PosBound` (`y ≥ 1/(c+1)`), range `A = ⌊√(2 bound y + 4c + 4)⌋` (from `T(A) ≥ 1 + A + A²/2`); **`R.log y hy`**: at level `k`, bisect for `T_K(t) ≤ y_q < T_K(t + 1/(D+1))` | ends of the range (`T(A) ≥ 1 + A + A²/2 > B`; `T(−A) ≤ 4/(2 + 2A + A²)` by the Cauchy product); `lg_level`; regularity `lg_side` by contradiction from `tay_core` (six errors below the rise); **`R.exp_log : exp (log y) = y`**; `R.le_of_not_lt : ¬(y < x) → x ≤ y`; **`R.eqv_of_exp_eqv`** (injectivity); **`R.log_exp : log (exp x) = x`**; `R.log_respects` (independent of the bound). `R.PosBound.mul` (a product of positive reals is bounded below by `1/((c_x+1)(c_y+1))`); **`R.log_mul : log (x y) = log x + log y`**; `R.log_one : log 1 = 0`. Practical through `R.logN` (module `Fast`): for `log 2`, `A = 3`, `C = Cbd A = 21` (the rise constant uses the bound of the grid point alone, `tay_core2`), degree 188 |
| `Deriv` | `R.abs` (pointwise); **`R.HasDerivOn F G M ω`**: Bishop's derivative with the modulus as data, at rational points of `[−M, M]`: `\|h\| ≤ 1/(ω k + 1) ⇒ \|F(a+h) − F(a) − G(a) h\| ≤ \|h\|/(k+1)` | `tay_quad`: `\|T(h) − 1 − h\| ≤ h² T(M)`; `tay_deriv`: `\|T(a+h) − T(a) − T(a) h\| ≤ C² h² + ε` (Cauchy product plus the quadratic remainder); **`R.exp_quad`** on the reals; **`R.exp_hasDeriv : exp' = exp`** with `ω k = C²(k+1)`; `R.id_hasDeriv : x' = 1`. **At real points**: `R.HasDerivOnR` (all hypotheses real inequalities, the bound `\|h\|/(k+1)` a real product); `R.le_of_eventually` (`≤` by Bishop's criterion); `deriv_core` ties the three `exp` readings and the two `h` readings to one base point and increment; **`R.exp_hasDerivR : exp' = exp`** with `ω k = C²(k+1)`, `C = Cbd (2(M+2))` |
| `RAlg` | **`RE`**: expressions over real variables (`+ − ×`, `\|·\|`, rational constants) with a real and a rational denotation; `RE.env`, `RE.envB` (variables from a list, with a bound) | **`RE.approx`**: `\|(e.toR xs)ₘ − e.ev (readings at m)\| ≤ err/(m+1)`, `err` computed from the bound; hence **`RE.eqv`**, **`RE.le`**: rational identities and inequalities transfer to the reals; `R.add_mul`, `R.mul_assoc`, `R.abs_add_le` as one-liners |
| `DerivRules` | `pidx` (a product's read index) | `R.add_le_add`; `R.mul_le_mul_ofQ` (a nonnegative rational factor); `R.abs_mul_le_of` (a factor bounded by a rational); **`R.HasDerivOnR.add`** (sum rule), **`.mul`** (product rule, factors bounded by `B`), **`.comp`** (chain rule, for `F` respecting equality and `K` mapping into `F`'s domain), each with its modulus computed |
| `LogDeriv` | `R.clampLo q y = max(y, q)` (pointwise, regular; `= y` on `y ≥ q`), `R.logC c`, `R.invC c` (`log`, `1/x` on `x ≥ 1/(c+1)` as functions on `R`); **`R.HasDerivOnPos`** (derivative on `x, x+h ≥ 1/(c+1)`) | `R.logC_bound` (uniform on `\|x\| ≤ M`); `tay_inv_lip`, **`R.exp_inv_lip : \|v − u\| ≤ G \|exp v − exp u\|`** (a priori continuity of `log`); **`R.log_hasDeriv : log' = 1/x`** (remainder `−(1/x) R(d)` with `d = log(x+h) − log x`, by `exp' = exp` and `(1/x) exp(log x) = 1`) |
| `FTC` | `R.sumR` (finite sums of reals), `R.RS f a b N` (left Riemann sum, `N + 1` steps, rational ends); **`R.IsIntegralOn f a b I δ`**: `I` is an integral with modulus `δ` (mesh `≤ 1/(δ k + 1)` ⇒ `\|I − RS\| ≤ \|b − a\|/(k+1)`) | telescoping `R.sumR_telescope`; `R.eqv_of_small`; **`R.integral_unique`** (any two integrals are equal); **`R.ftc`**: `F' = f` with modulus `ω` ⇒ `F(b) − F(a)` is an integral of `f` with modulus `ω`; **`R.integral_exp : ∫ₐᵇ exp = exp b − exp a`** |
| `Integral` | **`R.UCOn f M ω`** (uniform continuity on `[−M, M]`, modulus as data); `wmax ω` (a monotone modulus above `ω`); the stage grids `intN`; **`R.intSeq`** (Riemann sums as a `CauchySeq`, modulus `μ k = k`); **`R.integral`** (its limit) | regrouping `R.sumR_nest`; **`R.RS_refine`** (refining each step into `q + 1` moves the sum by `≤ \|b − a\|/(k+1)`); `R.RS_close` (two grids, through the common refinement); **`R.integral_spec`**: the limit is an integral (`R.IsIntegralOn`, modulus `ω(2k+1)`); **`R.integral_eq_of_deriv`**: if `F' = f`, `∫ₐᵇ f = F(b) − F(a)`. Partitions are equal-step, ends rational |
| `FTC1` | `count_eqv` (a positive rational as `p·X·L` steps of `1/(q·X·L)`); `ftcω ω` (the modulus of `∫ₐˣ f`) | **`R.RS_concat`** (grids with one step size concatenate); **`R.integral_add : ∫ₐᵇ = ∫ₐᶜ + ∫ᶜᵇ`** for `a < c < b` (commensurable rational lengths, common step `1/(q₁q₂L)`); **`R.integral_local`** (`\|∫ᵧᶻ f − f(y)(z − y)\| ≤ \|z − y\|/(k+1)`, the one-step sum); `R.integral_congr`; **`R.ftc1 : (∫ₐˣ f)' = f`** at rational `x`, `x + h > a`, by cases on the sign of `h` |
| `FTCReal` | `R.clampK K` (readings clamped into `[−K, K]`; changes nothing on `\|x\| ≤ K − 2`); `R.Gq` (`∫_{−(K+1)}` to a clamped reading); **`R.Gr x = ∫_{−(K+1)}^x f`** at real `x` (the limit of `G` at the readings, a `CauchySeq`) | `R.integral_abs_le : \|∫ₚ^q f\| ≤ B\|q − p\|`; `R.Gq_lip` (`G` is `B`-Lipschitz); `R.Gr_approx : \|Gr x − G(x_r)\| ≤ B/(r+1)`; `R.Gr_ofQ` (agrees with the rational integral); `R.le_of_le_add_small`; **`R.ftcR : Gr' = f`** at real points (`R.HasDerivOnR`), for `f` uniformly continuous and bounded |
| `ExpUC` | — | **`R.exp_lip : \|exp x − exp y\| ≤ C\|x − y\|`** at real points (`C = Cbd (M+2)`); `R.exp_ucOn` (modulus `C(k+1)`), `R.exp_bounded`; **`R.integral_exp_eq`**: the constructed `R.integral` of `exp` is `exp b − exp a`; **`R.ftc_exp`**: `x ↦ ∫ₐˣ exp` has derivative `exp` at real points |
| `FTCPos` | — | `pt_ge` (partition points stay above a common lower bound); **`R.ftc_pos`** (FTC for `R.HasDerivOnPos`); `R.logC_respects`; **`R.integral_inv : ∫ₐᵇ 1/x = log b − log a`** (as an integral with modulus); **`R.invC_lip`** (`1/x`, clamped, is `(c+1)²`-Lipschitz on all of `R`), `R.invC_ucOn`; **`R.integral_inv_eq`**: the constructed `R.integral` of `1/x` is `log b − log a`; **`R.HasDerivOnR.ucOn`**: a differentiable function with bounded derivative is uniformly continuous (modulus `ω 0 + (B+1)(k+1)`) |
| `Tagged` | **`R.TagPart a b`** (strictly increasing rational points `a = x₀ < ⋯ < x_{n+1} = b`, tags `tᵢ ∈ [xᵢ, xᵢ₊₁]`, steps of any length); `R.RSt` (the tagged Riemann sum) | `R.integral_split : ∫ₐᵇ = Σᵢ ∫_{xᵢ}^{xᵢ₊₁}`; **`R.integral_tagged`**: on every tagged partition of mesh `≤ 1/(δ k + 1)` the tagged sum is within `(b − a)/(k+1)` of `∫ₐᵇ f` (the local estimate plus uniform continuity on each piece; the lengths telescope) |
| `Fast` | **`Q.norm`** (lowest terms, by `Nat.gcd`), `tmN`, `tayN` (normalised at every step); **`R.expN`**, **`R.logN`** | `Q.norm_eqv`, `tayN_eqv`; **`R.expN_eqv : expN x = exp x`**; `lgPN_eq` (the fast test makes the same decisions), **`R.logSeqN_eq`** (`logN` is literally the sequence of `log`), `R.logN_eqv`. `(R.expN (R.ofQ 1)).seq 100000` is instant; `(R.logN (R.ofQ 2) _).seq 1000 ≈ 0.693147` in about 15 s |
| `Order` | `R.Le` (`xₙ ≤ yₙ + 2/(n+1)`), `R.Lt` (index `N` with `x_N + 2/(N+1) < y_N`, as data), `R.Apart` (`Lt x y ⊕ Lt y x`) | `≤` is a preorder whose symmetric part is `R.Eqv`; transitivity via a far index; `<` ⇒ `≤`; irreflexivity; apart ⇒ not equal; `0 < x` ⇒ `Pos x`; **`sqrt2_gt_one : 1 < √2`**; **cotransitivity** `Lt.cotrans : x < y → (z : R) → x < z ⊕ z < y`, the constructive replacement for trichotomy, deciding one rational comparison at a computed index |

## What is avoided, and how

Lean core's `Rat` is not used: its multiplication depends on `Classical.choice`. Neither is
mathlib's `Nat.sqrt` (its lemmas use choice) or mathlib's lattice `|·|` (`push_cast` produces it
from `↑(Int.natAbs _)`: name the quantity first). `ring` and `omega` on `ℤ`/`ℕ` are choice-free,
as long as `omega` closes arithmetic goals without implication hypotheses in context (see the
pitfall table in `TDLean/Core/README.md`).

## Next

The list above is done. Possible directions: Taylor's theorem with remainder (`exp` already has one), the mean value inequality, `sin`/`cos` from the same Taylor machinery, and complex numbers as pairs.

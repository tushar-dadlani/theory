# The square-root identity for `y² = x³ − n²x`: target, routes, plan

**Status:** design document, with Phase 2 started. Every identity below is marked *proved* (with the Lean
name), *kernel* (checked by `decide +kernel` for the listed `n`) or *numerical* (with its range). The script
for all the numerics is `scripts/explore/theta3h.py`. The Lean is in `Millennium/BSDTheta3h1.lean`, with
guards in `Audit/MillenniumTheta1.lean`.

## 1. The exact identity

Notation:

- `n` is odd and squarefree.
- `κ` is the 32a2 cusp value, `K41.kappa` (it satisfies `F(τ) = κ(4τ)·Φ`, where `F` is the Eichler integral).
- `S_n = Σ_{0<a<n} (a/n) κ(4a/n) ∈ ℤ[i]` is Birch's sum, `MCx.SK`. It is the sum in `BSD_Ek_of_S`, and its
  vanishing is equivalent to `Λ(E_n, 1) = 0`.
- `A(n) = #{(x, y, z) ∈ ℤ³ : x² + 2y² + 8z² = n}` and `B(n) = #{x² + 2y² + 32z² = n}`.

**The square root is**

    c(n) = (2B(n) − A(n))/2 = ½ Σ_{x²+2y²+8z²=n} (−1)^z,

which is the `qⁿ` coefficient of `g = η(8z)η(16z)θ(2z) = q − 2q³ − q⁹ + 2q¹¹ + …`, for all odd `n`.

- *numerical*: all odd `n < 3000`.
- *kernel*: `c(n) = (sgnRep n)/2`, i.e. the signed count equals `2B − A`, for `n < 200`.
- Normalisation: `c(1) = 1`, `c(3) = 2`, `c(11) = −2`, `c(17) = −4`, `c(43) = 6`.
- Note the sign: `c(n) = −t_n` in the notation `t_n = (A − 2B)/2` of `docs/patterns.md`. Only `c(n)²` enters
  the identity, but `c(n)` is the sign that makes the linear formula L3 below hold with a `+`.

**Target (T).** For every odd squarefree `n`:

    S_n = u_n · c(n)²,    u_n = 1 if n ≡ 1 (mod 8),   u_n = i if n ≡ 3 (mod 8),
    S_n = 0 = c(n)        if n ≡ 5, 7 (mod 8).

- *numerical*: all 1213 odd squarefree `n < 3000`, with no exception and in all four classes. Both sides
  vanish for `n ≡ 5, 7`.
- *kernel*: all odd squarefree `n < 120` (46 values), plus `n = 113, 123, 137, 209` (`idOk_lt120_a/b`,
  `idOk_more`).

The unit and sign conventions are exactly those of `predS`: no sign `−1` ever occurs, and `S_n/u_n` is a
perfect square.

**Range of `n`.**

- For `n ≡ 5, 7 (mod 8)`, both sides are trivially 0 on the representation side, because `A = B = 0`
  (*proved*, §3). On the κ side the reason is the root number: L2 below.
- Even `n` (Tunnell's forms `x² + 4y² + 8z²` and `x² + 4y² + 32z²` for `n/2`) is **not covered**. The repo
  has no Birch sum for even `n`: the twist `χ_{8m}` has conductor divisible by 8 and needs κ at cusps with
  even denominator. This is left as an open extension. The L3 probe suggests that the discriminant
  `64·nm` (the `χ_{−8n}` twist, i.e. `E_{2n}`) is the natural place for it.

## 2. Routes considered

| route | idea | verdict |
|---|---|---|
| (a) CM / Gauss–Poisson in ℤ[i] | `L(E_n,1) = Σ_α (α/n)_{ℤ[i]} /ᾱ`; Gauss-sum the character. This splits `f = θ_{3/2}·θ_{1/2}` into unary thetas and recovers exactly the Birch sum. | It produces `S_n` (linear), not a square. Individual `κ(4a/n)` are not products of Gauss sums (`patterns.md`: κ mod 8 is not local), so no termwise factorisation exists. **No square appears.** |
| (b) Rodriguez-Villegas–Zagier | The central value is the square of a sum of theta values at CM points. | The proof goes through Petersson products with a binary theta kernel, Siegel–Weil and holomorphic projection: analytic, with no finite core. Not attempted. |
| (c) Shintani lift (cycle integrals) | The weight-3/2 coefficient is a genus-character sum of cycle integrals of `f` over closed geodesics, i.e. a **finite κ-sum**. | **Chosen.** It gives a new finite linear identity, L3 (numerical, exact). The quadratic step L4 (Waldspurger / Gross–Kohnen–Zagier) remains, and that step blocks. |

## 3. The chain of lemmas

### L0. Definitions and checks (done)

`repA`, `repB`, `sgnRep`, `cT = c`, `predS = u_n c(n)²`, kernel checks of (T). This is all in `BSDTheta3h1`.

### L1. The representation side vanishes for `n ≡ 5, 7 (mod 8)` (*proved*: `repA_repB_zero_mod8`)

`x² + 2y² mod 8 ∈ {0, 1, 2, 3, 4, 6}`, so `8 ∤ n − x² − 2y²`, so every summand is zero.

### L2. Fricke symmetry of κ ⇒ `S_n = (−2/n) S_n` (*numerical*; *kernel* for odd `n < 60`)

    κ(4a/n) = κ(4a*/n)   whenever  32·a·a* ≡ −1 (mod n),   gcd(a, n) = 1.

- *numerical*: all 129 758 pairs with odd `n < 800`, not only squarefree `n`.
- *kernel*: `frickeOk_lt60`.
- Summing against `(a/n)` and reindexing `a ↦ a*` (a bijection of `(ℤ/n)ˣ` with `(a*/n) = (−2/n)(a/n)`)
  gives `S_n = (−2/n)·S_n`. So **`S_n = 0` for every odd squarefree `n ≡ 5, 7 (mod 8)`**: the finite form of
  root number `−1`.
- With L1, this proves (T) in the two classes `n ≡ 5, 7` **for all `n`**. The repo has this only for primes
  and analytically (`LamP_one_zero_odd`).
- Also *numerical* (same range): `κ(−x) = conj κ(x)`. This gives `S_n ∈ ℝ` for `n ≡ 1 (4)` and
  `S_n ∈ iℝ` for `n ≡ 3 (4)`, which explains the unit `u_n` up to sign.

*Proof plan.* There are two possible proofs:

1. **Combinatorial.** The κ recursion is the nearest-integer "2-continued fraction"
   `x = k₀ − 1/(2(k₁ − 1/(2(k₂ − …))))`, with `κ(x) = i^{k₀}(1 − i^{k₁}(1 − …))`. The expansion of `4a*/n`
   is the reversed expansion of `4a/n`, which is the classical reversal `p/q ↔ p'/q` with `pp' ≡ ±1`. The
   proof needs a reversal lemma for `kapO` and care with the ties `|y| = 1/2`.
2. **Analytic.** Use the proved transformation rules of `F` (`BSDpBirch`) under `τ ↦ τ + 1/4` and
   `τ ↦ −1/(32τ)`, plus a `Γ₀(32)` element taking `−n/(32a)` to `a*/n` whose cocycle vanishes.

*Size:* about 600–1200 lines for (1), less for (2) if the rules hold at every rational. *Risk:* the tie
cases in (1).

### L3. Linear Shintani formula for `c(n)` (*numerical*, exact): new

Setup:

- Take forms `Q = [a, b, c]` with `32 | a` and discriminant `Δ = 16nm`, where `m = 1` if `n ≡ 1 (8)` and
  `m = 3` if `n ≡ 3 (8)`. Take one form per `Γ₀(32)`-class.
- Let `t² − Δu² = 4` be the fundamental solution. The stabiliser of `Q` is
  `γ_Q = [[(t−bu)/2, −cu], [au, (t+bu)/2]] ∈ Γ₀(32)`.
- The cycle integral of `f` over the closed geodesic of `Q` is the modular symbol `{∞, γ_Q ∞}`, which is
  **`r_Q = κ(4·γ_Q(∞)) = κ(2(t − bu)/(au))`**, a single κ value.
- Let `χ = χ_{−4n}` be the genus character: `χ(Q) = (−4n / k)` for any `k` prime to `2n` that `Q`
  represents.

Then:

    n ≡ 1 (mod 8):   c(n)       = −(i/2) · Σ_{χ(Q) = −1, 128 | a, c ≡ 3 (4)} r_Q
    n ≡ 3 (mod 8):   c(n)·c(3)  =          Σ_{χ(Q) = −1, 128 | a, c ≡ 1 (4)} (−4 / (b/4)) · r_Q,   c(3) = 2.

- The conditions `a/32 mod 4`, `b/4 mod 8` and `c mod 4` are `Γ₀(32)`-class invariants on these
  discriminants (*numerical*), so the formulas do not depend on the representatives.
- *How it was found.* The plain genus-character sum `Σ χ(Q) r_Q` vanishes identically, because the
  symmetry `τ ↦ τ + 1/4` multiplies `f` by `i` and the four rotated classes cancel. Grouping the classes by
  2-adic type and solving exactly over `ℚ(i)` gave the formulas.
- *Evidence for `n ≡ 1`:* 138 values of `n ≡ 1 (8)` below 1400, with feature rank 34. So `c(n)` lying in
  the span is 104 independent checks, and the explicit formula then holds on all 138.
- *Evidence for `n ≡ 3`:* 100 values below 1000, rank 68.
- *Fresh range:* all 203 squarefree `n ≡ 1, 3 (8)` in `[1400, 2400)`, none used in the fit, satisfy both
  formulas exactly (`theta3h.py shintani 1400 2400`).
- *Generality in `m`:* with `m = 17` (`Δ = 272n`, target `c(n)·c(17) = −4c(n)`) the type sums of 52
  values of `n ≡ 1 (8)` are again consistent (rank 49, so only 3 checks: weak), with the solution
  `c(n) = (i/4)·Σ_{χ=−1, 128|a, b/4 ≡ 1,3 (8)} r_Q`. This is suggestive of the full Shintani lift in `m`, not
  established.

This is the half-integral-weight side made finite. `t_n` is a **linear** combination of κ values, which
answers the R2 probe of `patterns.md` positively. Bucketed *class counts* do not give `t_n` (`r2.py`,
negative); *cycle integrals* do.

*Proof plan.* This is the Shintani / Katok–Sarnak theta lift:

- (i) Show that `Σ_n R(n) qⁿ` is a weight-3/2 form on `Γ₀(128)`, via the Siegel theta function of the
  ternary form `b² − 4ac` of signature (1, 2). That is a Poisson-summation transformation law of the kind
  `Cx.theta_u` / `fourierN` prove, but in three variables, with a non-holomorphic kernel, plus an
  unfolding.
- (ii) Compare with `g = η(8z)η(16z)θ(2z)` up to a Sturm bound.

Step (ii) needs a valence formula or dimension bound for half-integral weight, which the repo does not
have. *Size:* very large (thousands of lines). *Risk:* high.

### L4. The quadratic step (*blocks*)

With L3, (T) is equivalent to the quadratic κ-identity

    S_n = −¼ (Σ_{χ(Q)=−1, 128|a, c≡3(4)} r_Q)²      (n ≡ 1 mod 8),

and similarly for `n ≡ 3`. This is Waldspurger's theorem for this form, in the explicit shape of
Kohnen–Zagier / Gross–Kohnen–Zagier (`r_{D,D'}(f)² ∝ L(f, D, 1)·L(f, D', 1)`). Every known proof is
theta-correspondence analysis: Siegel–Weil and seesaw, or Rankin–Selberg with Heegner points. **No finite
or termwise mechanism is known, and none was found here.** The R1-style congruence data
(`patterns.md` P8, P9) also show that κ is not 2-adically local, which rules out a congruence-only argument.

## 4. Feasibility verdict

- **(T) for `n ≡ 5, 7 (mod 8)`, all `n`: feasible.** L1 is done. L2 is a finite statement about the κ
  recursion, with a concrete proof plan of about 1 kloc. It is the recommended next Lean target.
- **(T) for `n ≡ 1, 3 (mod 8)`: not feasible constructively at present.** The blocking step is **L4**, the
  quadratic Waldspurger / GKZ relation. L3 reduces the half-integral-weight side to finite κ-sums, but
  proving L3 itself needs (i) a ternary indefinite theta transformation and (ii) a Sturm bound in weight
  3/2. Neither exists in the repo, and each is a multi-thousand-line project. L4 additionally needs the
  Siegel–Weil formula or an equivalent, for which there is no constructive route in sight.
- **What can be used now.**
  - Kernel checks of (T) for any concrete `n`, through `idOk` (cost about `n` κ-evaluations plus `O(n)`
    for the counts).
  - The 2-adic programme of `patterns.md` ("`v₂(A − 2B) = k + 1 ⟺ s(n) = 0`") is conditional on (T). Any
    lemma about `c(n)` (genus theory for ternary forms) combines with a kernel check of (T), not with a
    general theorem.

## 5. Lean so far (`Millennium/BSDTheta3h1.lean`, choice-free, `[propext, Quot.sound]`)

| name | statement | kind |
|---|---|---|
| `repA`, `repB`, `sgnRep`, `cT`, `predS` | the counts, `c(n)`, `u_n c(n)²` | defs (hand-rolled sums) |
| `isqrtN_ok_lt` | the integer square root is correct below 1000 | kernel |
| `cT_samples`, `cT_more` | `c(1), c(3), c(11), c(17), c(41), c(43), c(113)², c(137), c(209)²` | kernel |
| `sgnRep_eq` | `Σ(−1)^z = 2B − A` for `n < 200` | kernel |
| `repA_repB_zero_mod8` | `n ≡ 5, 7 (8) → A = B = Σ(−1)^z = c = 0` | **proved, general** |
| `predS_mod8` | `n ≡ 5, 7 (8) → u_n c(n)² = 0` | proved, general |
| `idOk_lt120_a`, `idOk_lt120_b`, `idOk_more` | `S_n = u_n c(n)²` for all odd squarefree `n < 120` and `113, 123, 137, 209` | kernel |
| `frickeOk_lt60` | L2 for odd `n < 60` | kernel |

## 6. Next steps

1. **L2 in Lean.** First the reindexing lemma for hand-rolled sums over `(ℤ/n)ˣ` (`a ↦ a*`), then the κ
   reversal lemma. Result: `S_n = 0` for all odd squarefree `n ≡ 5, 7 (8)`, which gives (T) there.
2. **A Lean kernel check of L3** for small `n`, with explicit class representatives and Pell units. This
   is cheap, but completeness of the representative list needs a reduction-theory lemma.
3. **Even `n`:** a Birch sum for `χ_{8m}` twists, then test (T) with Tunnell's even forms. L3 at
   discriminant `64nm` is the candidate square root.

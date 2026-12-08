# Scoping: which cube-sum BSD target first? (A) `x³ + y³ = p`, `p ≡ 2, 5 (mod 9)`, or (B) `x³ + y³ = 1729`

**Status (2026-12-08):** a scoping note with numerics only. No Lean was written. Scripts are in
`scripts/explore/cubesum/` (§5). They are pure Python, with exact integers wherever possible. No mpmath, sympy or PARI
is installed, so the L-series, periods and heights are implemented by hand and validated against known values (§5).

Tags:
- *exact*: integer computation;
- *numerical*: floating point, with the precision stated;
- *proved (paper)*: argued here;
- *cited, unchecked*: a literature claim not verified here;
- *estimate*.

**Model.** `E_N : x³ + y³ = N ≅ Y² = X³ − 432N²` via `X = 12N/(x+y)`, `Y = 36N(x−y)/(x+y)`. This is the sextic family
`y² = x³ + D` with `D = −432N²`. Its Hecke character is the one in `twists.py`/`BSDSChar`:
`a_p = −Tr(conj((4D/π)₆)·π)` (π primary, `p ≡ 1 mod 3`), and `a_p = 0` for `p ≡ 2 mod 3`.

## 0. Verdict

1. **(B) `x³ + y³ = 1729` has rank exactly 2, and the numerics are clean.** BSD holds numerically with `Sha = 1`.
   - Minimal model `y² + y = x³ − 20178727`.
   - Conductor `N = 3³·1729² = 80 714 907`, root number `+1`.
   - The two taxicab points are independent. A one-prime certificate shows this: mod 37 they generate a non-cyclic
     group.
   - A 3-isogeny descent gives `rank ≤ 2` with no undecided local cases.
   - `L″(1) = 63.15965706`, so `Λ″(1) ≈ 9.03·10⁴`. A lower bound would be easy.
   - **But the Lean blocker is `Λ(1) = 0` exactly.** For `y² = x³ − 1681x` the repo got this from Birch's formula,
     because that curve is a *Dirichlet* twist of 32a2 (`BSD41ZeroCx*`, `S41_eq`). `E_1729` is an *anticyclotomic
     cubic* twist of 27a. Its character `(α/π)₃/(ᾱ/π)₃` does not factor through the norm (§1.6). So no over-ℚ Birch
     sum exists. The only known exact routes are:
     - a Hecke/Damerell sum over `(O_K/1729)^×` (about 1.7·10⁶ torsion points, values in a ray class field of huge
       degree);
     - Coates–Wiles.

     Both are research-scale in Lean.
2. **(A) `p ≡ 2, 5 (mod 9)` splits into a cheap part and one hard digit.**
   - The cheap part has two pieces:
     - rank 0 for every such `p`, by descent (Sylvester–Pépin–Lucas; the analogue of `BSDpGenocchi`);
     - the conductor and root number: `N = 9p²` for `p ≡ 2, 7 (mod 9)`, `27p²` otherwise, and `ε = +1` for
       `p ≡ 1, 2, 5`.
   - Uniform nonvanishing of `L(E_p, 1)` is the hard part. Numerically it is exactly one 3-adic digit:
     `L(E_p,1)/Ω_p ≡ c₃ ≢ 0 (mod 3)`, with `c₃ = 2` for `p ≡ 2 (mod 9)` and `c₃ = 1` for `p ≡ 5 (mod 9)`.
     This holds for all 103 primes below 2000.
   - Individual instances (`p = 5, 11, 23, 29, 41, …`) need only a rigorous series lower bound. The head is 11–230
     terms for `p ≤ 101`, which is cheaper than the `n = 41` `Λ″` head of 250.
3. **Recommendation: do (A) first.** The order:
   - A1, uniform rank 0 by descent;
   - A2, the family FE, conductor and ε on top of the BSDS continuation;
   - A3, BSD instances for small `p` by numerical certificates;
   - A4, the uniform 3-adic digit, as a separate research track.

   **Do not start (B)** until an exact-vanishing mechanism for anticyclotomic twists exists in the repo. A4 needs the
   same Hecke/Damerell layer, so building it for (A) is also the prerequisite for (B).

## 1. (B): the rank-2 curve `x³ + y³ = 1729`

Script: `taxicab.py` (37 s) and `halfpoint.py`.

### 1.1 Model, conductor, root number, `a_p`

| quantity | value | tag |
|---|---|---|
| short model | `Y² = X³ − 1291438512` (`= X³ − 432·1729²`) | exact |
| global minimal model | `[0, 0, 1, 0, −20178727]`, i.e. `y² + y = x³ − 20178727` (`u = 2`: `X = 4x`, `Y = 8y + 4`) | exact (Kraus / LKC, `ec.minimal_model`) |
| `Δ_min` | `−175902197724503523 = −3⁹·7⁴·13⁴·19⁴` | exact |
| conductor | `N = 3³·7²·13²·19² = 80 714 907` (the FE fails at `3²·1729²`) | numerical FE, defect `8·10⁻¹⁵` |
| root number | `ε = +1` | numerical FE |
| `a_p` | character formula = exact point count on the minimal model at all 239 primes `p ≤ 1500`, bad primes included | exact |
| Tamagawa | `c₇ = c₁₃ = c₁₉ = 3` (Kodaira IV; `D/p²` is a square mod p). At 3: `v₃(Δ) = 9`, `f₃ = 3` give `m = 7` components (Ogg), type IV*, `c₃ ∈ {1, 3}`. BSD below fixes `c₃ = 3` | IV: standard (cite) and exact square test; `c₃`: inferred |
| torsion | trivial: `gcd #E(F_q)` over good `q ≤ 200` is 3, and a 3-torsion point of `y² = x³ + D` has `x = 0` (`y² = D < 0`, impossible) or `x³ = −4D = 1728N²` (needs `N²` a cube) | exact |

### 1.2 Points and independence

| point | `x³ + y³` | short model `(X, Y)` | minimal model `(x, y)` | `ĥ` (numerical, ±3·10⁻⁴) |
|---|---|---|---|---|
| `P₁` | `1³ + 12³` | `(1596, −52668)` | `(399, −6584)` | 1.65765 |
| `P₂` | `9³ + 10³` | `(1092, −3276)` | `(273, −410)` | 1.68554 |
| `P₁ + P₂` | — | — | `(1729, −71754)` | 2.58157 |
| `P₁ − P₂` | — | — | `(9633/4, −944779/8)` | 4.10463 |

- **Independence certificate** (*exact*, one prime). At `q = 37`, `#E(F₃₇) = 27`. The images of `P₁` and `P₂` both
  have order 9, and `P₂ ∉ ⟨P₁⟩`, so the image of `⟨P₁, P₂⟩` is not cyclic. Since `E(ℚ)_tors = 0`, any relation
  `aP₁ + bP₂ = 0` with `(a, b) ≠ (0, 0)` would make `⟨P₁, P₂⟩` cyclic. So `P₁` and `P₂` are independent. In Lean this
  is a kernel computation in `F₃₇`, a few dozen lines.
- **Heights** (*numerical*). Normalisation `ĥ = lim h(x(nP))/n²`, the BSD/LMFDB one, validated on 37a1:
  0.0511114082. Computed as `h(x(2⁸P))/4⁸` by exact doubling.
  - `⟨P₁, P₂⟩ ≈ −0.3808`.
  - `Reg(P₁, P₂) ≈ 2.6490`, while BSD predicts 2.64876.
  - The doubling sequence decreases by about 2.6·10⁻⁴ per step, consistent with that.

### 1.3 Rank upper bound: 3-isogeny descent

`E : y² = x³ + D` (`D = −432N²`) has the 3-isogeny `φ` with kernel `{O, (0, ±12N√−3)}`, defined over
`K = ℚ(√−3)`. The target is `E' : y² = x³ + (4N)²`, whose kernel point `(0, 4N)` is rational. Two descents
(*proved (paper)*, standard):

- **(α) over K.** `y − 12N√−3 = αρ³`, with `α ∈ K(S,3)` and `N(α)` a cube. So
  `α ∈ ⟨ω, π_ℓπ̄_ℓ² : ℓ | N split⟩`, which is `(ℤ/3)⁴` for 1729. With `αρ³ = P + Q√−3`, the homogeneous space is
  `Q_α(u, v) + 12N w³ = 0`.
- **(d) over ℚ.** On `E'`: `y − c = d r³`, `c = 4N`, gives `C_d : S³ − d²R³ − 2cd T³ = 0`, with
  `d ∈ ℚ^×/ℚ^{×3}` supported on `{2, 3, 7, 13, 19}`.
- `E(ℚ)[3] = 0` and `E'(ℚ)[φ̂] = ℤ/3`, so `3^{r+1} ≤ #Sel^{(α)} · #Sel^{(d)}`, i.e. `r ≤ s_α + s_d − 1`.

Local solubility is decided by:
- the classical valuation criterion for diagonal cubics at `p ≠ 3`;
- the "simple root mod p" criterion at inert `p ∥ N`;
- a Hensel tree search otherwise.

All of it is *exact*, with no undecided cases.

| N | `#Sel^(α)` | `#Sel^(d)` | bound | analytic rank (ε, `L(1)`) |
|---|---|---|---|---|
| 1, 2, 3, 4, 5, 10, 11, 23, 29, 41, 47 | 3,1,1,1,1,1,1,1,1,1,1 | 1,3,3,3,3,3,3,3,3,3,3 | 0 | 0 |
| 6, 7, 9, 12, 13, 15, 17, 20, 22 | — | — | 1 | 1 (ε = −1) |
| 19 | 9 | 3 | 2 | ≥ 2 (ε = +1, `L(1) = 0`, point `(3, −2)`) |
| **1729** | **9** | **3** | **2** | **2** |

So for 1729 the descent is sharp: **rank = 2 exactly** (*exact*, given the standard descent theory), and the 3-parts
of Sha for `φ` and `φ̂` are trivial. For Lean this is a new 3-isogeny descent. The repo has only 2-descent so far
(`BSD41Descent*`, 2.7 kloc). Each of the 81 + 243 = 324 classes must be ruled out or matched by a local obstruction at
one of `2, 3, 7, 13, 19`, or by a known point.

### 1.4 L-values (*numerical*)

Series `L^{(r)}(1) = 2·r!·Σ aₙ/n · G_r(2πn/√N)` (Cremona §2.13), with 64 344 terms. It is validated on 11a
(`L(1)`), 37a (`L′(1)`) and 389a (`L″(1)/2 = 0.7593165`).

| quantity | value |
|---|---|
| `L(E, 1)` | `−1.4·10⁻¹⁶` (zero to working precision) |
| `L′(E, 1)` | 0 by the sign (ε = +1) |
| `L″(E, 1)` | **63.1596570557** |
| `Λ″(1) = (√N/2π)·L″(1)` | `1429.87 × 63.16 ≈ 9.03·10⁴` |
| `Ω` (minimal model, one real component) | 0.147191507909 |
| BSD quotient `L″(1)/2 / (Ω·Reg(P₁,P₂)·c₇c₁₃c₁₉)` | **2.9997** (`= c₃·Sha/[E(ℚ):⟨P₁,P₂⟩]²`) |

- With `c₃ ∈ {1, 3}`, the only fit is `c₃ = 3`, `Sha = 1`, index 1. `halfpoint.py` finds no point of height
  `ĥ/4` (none with `x = a/d²`, `d ≤ 12`, `x < 6000`), which is consistent with index 1.
- **Distance from 0.** `L″(1)` is 63, which is far from 0. **Head length for a Lean lower bound** (*estimate*): with
  the crude bound `|aₙ| ≤ n` the tail after `M` terms drops below `L″(1)/2` at `M ≈ 3300`. The same estimate gives
  `M ≈ 100` for `y² = x³ − 1681x`, where the repo actually used 250 (`BSD41LTwoCx`: kernel-checked sign table,
  `CBd c41 6`). The scale ratio is `√N/2π = 1430` vs `37`, so expect a head of 3000–8000 terms.

  That needs a kernel-checked table of `aₙ` (or of `max(0, −aₙ)`) for `n ≤ 8000`. It is computed from `ψ_D` via
  `BSDSChar` plus the not-yet-built Hecke-coefficient layer. It is feasible but kernel-heavy: about 1000 split primes,
  each needing a sextic residue symbol mod p. **Cost 1–2 kloc, risk L–M.**

### 1.5 What (B) would cost

| item | content | kloc | risk |
|---|---|---|---|
| B1 | continuation + FE of `L(E_1729, s)`: `N = 3³·1729²`, `ε = +1` (sextic-twist theta side; Gauss-sum identity for χ_D mod `72D`) | 1–2 on top of the BSDS/G1 chain | M |
| B2 | points, minimal model, independence mod 37, trivial torsion | 0.3–0.5 | L |
| B3 | rank ≤ 2: 3-isogeny descent (α over ℤ[ω], d over ℚ), local obstructions at 2, 3, 7, 13, 19 | 3–5 | M |
| B4 | `Λ′(1) = 0` (symmetry, free), `Re Λ″(1) ≥ c` (head ≈ 3000–8000 terms) | 1–2 | L–M |
| **B5** | **`Λ(1) = 0` exactly** | **10–25** | **H** |

B5 is the problem.
- The n = 41 proof (`BSD41ZeroCx1–12`, `BSD41Kappa`, …, about 4.6 kloc) uses Birch's formula for a **Dirichlet**
  twist of 32a2.
- `ψ_1729 = ψ_{27a}·χ` with `χ(α) = (α/π)₃·conj((ᾱ/π)₃)`-type, a product over `ℓ = 7, 13, 19`. This character is
  anticyclotomic: `χ(ᾱ) = χ(α)^{-1}` (*proved (paper)*: the cubic symbol mod `ℓ = ππ̄` is
  `(α/π)₃·(α/π̄)₃ = (α/π)₃·conj((ᾱ/π)₃)`, whereas `χ_ℓ∘N` would give `(α/π)₃·(ᾱ/π)₃`).
- So `f_1729` is not `f ⊗ (Dirichlet)` for any small-level `f`. No exponent of 7, 13 or 19 in `D` can be removed by a
  quadratic twist either.

Exact vanishing then needs one of three things:
- (i) the Hecke/Damerell formula `L(ψ̄, 1)/Ω = Σ_{x ∈ (O/𝔣)^×/μ₆} χ̄(x)·E₁*(x/𝔣)`, plus an exact evaluation of the
  partial traces to the cubic subfield. This covers about 1.7·10⁶ torsion points;
- (ii) a rationality/denominator theorem for `L/Ω` plus rigorous numerics `|L(1)/Ω| < 1/k`;
- (iii) Coates–Wiles.

None has a template in the repo at this conductor. **Total for (B): about 16–35 kloc, dominated by B5 at high
(research-scale) risk.**

### 1.6 Comparison with the n = 41 rank-2 curve

| | `y² = x³ − 1681x` (done) | `x³ + y³ = 1729` |
|---|---|---|
| conductor | 53 792 | 80 714 907 (1500× larger) |
| `√N/2π` | 37 | 1430 |
| twist type | quadratic (Dirichlet `χ₄₁`) of 32a2 | anticyclotomic cubic of 27a |
| `Λ(1) = 0` | Birch's sum over `a mod 41` with rational κ (`S41_eq`, kernel) | no over-ℚ Birch sum; ray-class-field sum |
| rank ≤ 2 | 2-descent, 16 Selmer classes | 3-isogeny descent, 9 × 3 Selmer classes |
| `Λ″(1)` head | 250 terms | ~3000–8000 terms (*estimate*) |

## 2. (A): the family `x³ + y³ = p`

Script: `family.py` (31 s for all 301 primes `5 ≤ p < 2000`), `rvz_probe.py`.

### 2.1 Conductor, root number, descent (all classes, *numerical FE* + *exact descent*)

Conductor rule (*numerical*, found with `conductor_root` for `p < 110`, then checked by the FE for all `p < 2000`,
maximum defect `5·10⁻¹²`): **`N(E_p) = 9p²` for `p ≡ 2, 7 (mod 9)`, `27p²` for `p ≡ 1, 4, 5, 8 (mod 9)`.**

| `p mod 9` | #p < 2000 | ε | descent bound (rank ≤) | `L(1)/Ω_p` (ε = +1) | values seen |
|---|---|---|---|---|---|
| **2** | 50 | +1 | **0 for all 50** | `2·□` (all 50 integers to `9·10⁻¹⁴`), **≡ 2 (mod 3) for all 50** | 2, 8, 32 (Sha = 1, 4, 16) |
| **5** | 53 | +1 | **0 for all 53** | `□`, **≡ 1 (mod 3) for all 53** | 1, 4, 16, 25 (Sha = 1, 4, 16, 25) |
| 1 | 47 | +1 | 2 (the 8 with `p < 200`) | `9·□` | 0 (22 primes), 9 (20), 36 (5) |
| 4 | 51 | −1 | 1 (the 7 with `p < 200`) | — | — |
| 7 | 50 | −1 | 1 (the 6 with `p < 200`) | — | — |
| 8 | 50 | −1 | 1 (all 50) | — | — |

(For split `p ≡ 1 (mod 3)` above 200 the Hensel tree at `p` is too slow, so it was skipped.)

Reading the table:
- BSD (`L(1)/Ω = c₃c_p·Sha`, trivial torsion, `c_p = 1` for `p ≡ 2 mod 3`) gives:
  - **`c₃ = 2` for `p ≡ 2 (mod 9)`**;
  - **`c₃ = 1` for `p ≡ 5 (mod 9)`**;
  - **Sha a square prime to 3** in every case.
- **Descent (*exact*).** For `p ≡ 2, 5 (mod 9)`:
  - `#Sel^(α) = 1`: only `α = 1` survives among `{1, ω, ω²}`;
  - `#Sel^(d) = 3`: only the image of the torsion point `(0, 4p)` survives;
  - so `rank E_p(ℚ) = 0` and `Sha(E_p)[φ] = Sha(E'_p)[φ̂] = 0`.

  This is Sylvester–Pépin–Lucas (*classical, cited*; here *exact* for 103 primes). It is uniform in `p`. Local
  obstructions are needed only at 3 and `p`, and at `p` only via "`Q_ω` has no root mod `p`" plus the diagonal
  criterion. So it is a good fit for an elementary choice-free Lean proof in the style of `BSDpGenocchi` (438 lines),
  done over `ℤ[ω]` (`BSDSRing`).

### 2.2 Nonvanishing of `L(E_p, 1)`

- **Numerically:** `L(E_p, 1) ≠ 0` for all 103 primes `p ≡ 2, 5 (mod 9)` below 2000. The minimum is `L(1) = 0.142`
  (`Ω_p ≈ 1.03·p^{−1/3}`).
- **The 3-adic digit:** `L(E_p,1)/Ω_p ≡ c₃ (mod 3)`, i.e. `≡ 2` for `p ≡ 2 (mod 9)` and `≡ 1` for `p ≡ 5 (mod 9)`
  (103/103).

  This is the cube-sum analogue of the repo's "Birch's sum mod 8" (`BSDpMod8`, p ≡ 3 mod 8), with one important
  difference. In `BSDpMod8` the terms `κ(4a/p)` are Gaussian integers coming from modular symbols of 32a2, and the
  congruence comes from a reflection `a ↦ p − a` plus `κ ≡ 3 + 2i (mod 4)`. Here the twist is anticyclotomic, so the
  natural finite formula is the Hecke/Damerell sum over `(O/p)^× = F_{p²}^×` (p inert) of Eisenstein–Kronecker values
  at p-torsion. Those terms are algebraic of large degree, which makes it **route-C territory** (`docs/paircong_*`,
  `docs/sp_nonzero_scoping.md`), not `BSDpMod8` territory.

  The Frobenius `x ↦ x^p = x̄` on `F_{p²}`, with `χ(x̄) = conj χ(x)` for `p ≡ 2 (mod 3)`, is the natural analogue
  of the reflection. A mod-`(1 − ω)` congruence on the terms would then give the digit. This is *plausible but
  unidentified*.

  One point in its favour: the needed digit is the **first** one (`L/Ω` is a 3-adic unit). Route C's open problem
  for `p ≡ 1 (mod 8)` is a *next* digit (`S_p mod 32` after `16 | S_p`).
- **Literature** (*cited, unchecked*): nonvanishing / 3-part BSD for `p ≡ 2, 5 (mod 9)` is attributed to:
  - Stephens (1968, J. reine angew. Math. 231), classical, via explicit L-value formulas;
  - Cai–Shu–Tian ("Cube sum problem and an explicit Gross–Zagier formula", explicit Waldspurger), with the 3-adic
    unit statement.

  Either should be read for the mechanism before any Lean.
- **Bounded instances.** For a single `p`, a rigorous lower bound of `Λ_p(1)` suffices: rank 0 comes from A1, and
  ε = +1 forces nothing. Crude head length (tail `Σ_{n>M} 2e^{−2πn/√N} < L(1)/2`, `|aₙ|/n ≤ 1`) (*estimate*):

  | p | class | N | `L(1)` | `L/Ω` | head M |
  |---|---|---|---|---|---|
  | 5 | 5 | 675 | 1.03314 | 1 | 11 |
  | 11 | 2 | 1089 | 1.58872 | 2 | 14 |
  | 23 | 5 | 14283 | 0.62121 | 1 | 91 |
  | 29 | 2 | 7569 | 1.15004 | 2 | 54 |
  | 41 | 5 | 45387 | 2.04934 | 4 | 142 |
  | 47 | 2 | 19881 | 0.97907 | 2 | 101 |
  | 59 | 5 | 93987 | 1.81520 | 4 | 228 |
  | 101 | 2 | 91809 | 3.03480 | 8 | 200 |

  All of these are at or below the 250-term head the repo already handled for `Λ″` at n = 41.

### 2.3 The Rodriguez Villegas–Zagier formula

- **Cited, unchecked:** Rodriguez Villegas–Zagier (1995, "Which primes are sums of two cubes?") give, for
  `p ≡ 1 (mod 9)`, `L(E_p, 1) = (period)·S_p²` with `S_p ∈ ℤ`. `S_p` is a trace of values of a modular function at a
  CM point, computable mod p through polynomials `f_n` defined by a recursion. They deduce that `L(E_p,1) = 0` iff
  `S_p = 0`, which is decided mod p because `|S_p|` is small.
- **What was verified** (*numerical*, `family.py` + `rvz_probe.py`):
  1. **The square shape.** For all 47 primes `p ≡ 1 (mod 9)` below 2000, `L(E_p,1)/Ω_p = 9·t_p²` with
     `t_p ∈ {0, 1, 2}`. For `p ≡ 5` it is `t_p²`, and for `p ≡ 2` it is `2t_p²`.
  2. **The vanishing criterion with the recursion as recalled.** Take
     `f₀ = 1`, `f_{n+1} = −(1 − 8x³)f_n′ − (16n + 3)x²f_n − 4n(2n − 1)x f_{n−1}`. Then
     `f_{(p−1)/3}(0) ≡ 0 (mod p) ⟺ L(E_p, 1) = 0` holds for **all 47 primes**: 22 zeros and 25 nonzeros, no
     exception. A chance match has probability about `∏ 1/p`.
- **Not reproduced:** the exact identity `S_p ≡ c(p)·f_{(p−1)/3}(0) (mod p)`. No normalisation of the form
  factorial / binomial / `Lⁱ Mʲ 2^a 3^b` (`4p = L² + 27M²`) matches `t_p`. So **the RVZ formula itself is cited,
  unchecked**, while the criterion above is *numerical*.
- **Relevance:**
  - RVZ concerns `p ≡ 1 (mod 9)`, the hard (rank 0 or 2) class, not the target family.
  - For `p ≡ 2, 5` the analogous "trace" would be `t_p` with `L/Ω = c₃ t_p²`. There the digit statement
    `t_p ≢ 0 (mod 3)` is equivalent to `Sha[3] = 0`, which the descent already gives *algebraically*. The analytic
    side needs it as an L-value statement.
  - An elementary "`S_p ≠ 0`" argument of route C type therefore looks **plausible for p ≡ 2, 5 (one 3-adic unit
    digit)**. Its mechanism is not identified (§2.2).

## 3. Cost estimates and recommendation

Kloc are Lean lines, extrapolated from the repo:
- `BSDpGenocchi` 438;
- `BSDpMod8` 193 (on top of κ/Birch, about 3 kloc);
- `BSD41*` about 10.8 kloc in total (descent 2.7, `Λ(1) = 0` 4.6, `Λ″` 0.7, theta/Mellin 1.5, coefficients 0.7);
- `cm_continuation_scoping.md` §6 (S1–S3 + G1 for the sextic chain: 8–12 kloc, partly built as `BSDS*`, about 5 kloc
  so far).

All costs below are *on top of* the sextic continuation now being built (`BSDS*` → `aₙ` = Hecke coefficients →
theta FE for `u² + 3v²` → Mellin).

| target | items | kloc | risk | deliverable |
|---|---|---|---|---|
| **A1** | rank `E_p(ℚ) = 0` for every prime `p ≡ 2, 5 (mod 9)`: Sylvester–Pépin–Lucas descent in `ℤ[ω]` (`BSDSRing`), minimal model (`BSDSMinimal`) | 1–2 | L–M | uniform algebraic half |
| **A2** | family FE: conductor `9p²`/`27p²`, `ε_p = +1` for `p ≡ 2, 5 (mod 9)` (Gauss-sum identity for χ_D mod `72p²`, generic in `p`; `LamP_one_zero_odd`-style corollary `Λ_p(1) = 0` for `p ≡ 4, 7, 8`) | 1.5–3 | M | uniform analytic frame |
| **A3** | BSD for `x³ + y³ = p`, `p ∈ {5, 11, 23, 29, 41, 47, 59, 83, 101, …}`: rigorous lower bound for `Λ_p(1)`, head ≤ 250, kernel `aₙ` tables | 0.3–0.6 per curve (generic lemma about 0.5 once) | L | `BSD_E5`, … (first cube-sum BSD theorems) |
| A4 | `L(E_p, 1) ≠ 0` uniformly: Hecke/Damerell sum for the anticyclotomic cubic twist + a mod-`(1−ω)` congruence giving the first 3-adic digit (§2.2) | 8–15 | **H** (mechanism unidentified; literature exists) | `BSD_Ep` for the whole family |
| B (all) | B1–B4 | 5.5–9.5 | M | everything but `Λ(1) = 0` |
| B5 | `Λ(E_1729, 1) = 0` exactly | 10–25 | **H** (no template; ray class field of degree ~10⁶, or Coates–Wiles) | — |

**Recommendation.**
1. **Start with (A): A1, then A2, then A3 at `p = 5`.** `x³ + y³ = 5` has conductor 675, `L(1) = Ω`, and an 11-term
   head. It is the smallest cube-sum BSD instance and reuses the BSDS chain directly. A1 is uniform and elementary.
   A2 is the sextic analogue of `L_Wp_root_cf`. After that, more A3 instances are cheap.
2. **A4 is research.** First obtain Stephens 1968 and Cai–Shu–Tian, and probe numerically whether the
   Eisenstein–Kronecker terms at `p`-torsion satisfy a uniform mod-`(1−ω)` congruence. This is the analogue of route
   C's probe P1. Only then estimate Lean.
3. **(B) is not the cheapest target, although it is a single curve.** Its descent (B3) and `Λ″` bound (B4) are
   routine. Its exact central vanishing (B5) has no over-ℚ formula, and a Lean proof would need either A4's
   Hecke/Damerell layer at conductor `3·1729` (far beyond what route C handled at `p ≤ 73`) or Coates–Wiles.
   Revisit (B) after A4's layer exists. A cheaper rank-2 cube-sum instance would then be `x³ + y³ = 19`:
   `N = 9747`, `ε = +1`, Selmer bound 2 (`#Sel = 9·3`), `L(1) = 0` numerically, one point `(3, −2)`; the second
   generator was not searched. It has the same B5 problem, but the Hecke/Damerell sum runs over
   `(O/19)^×` (324 classes, times a small 3-part) instead of about 1.7·10⁶.

## 4. Open numerical points

- `c₃(E_1729) = 3` is inferred from BSD and Ogg, not from a Tate's-algorithm run.
- `c₃ = 2, 1` for the classes 2, 5 (mod 9) is likewise inferred from the BSD quotient.
- Heights are good to about 3·10⁻⁴ (doubling limit). The BSD quotient 2.9997 vs 3 is within that.
- The descent bound for split `p ≡ 1 (mod 3)` above 200 was not run (Hensel tree too slow in pure Python).

## 5. Scripts and run lines

All are in `scripts/explore/cubesum/` and run with `python3 -I` on one core.

| script | content | time |
|---|---|---|
| `cslib.py` | `a_p` via ψ_D (cross-checked against point counts), `aₙ`, conductor/ε by FE, `L^{(r)}(1)` (`G₁`, `G₂` by series + Simpson), real period (AGM, checked by quadrature), Néron–Tate height by exact doubling, local solubility of ternary cubics (Hensel tree; diagonal criterion; root criterion), both 3-isogeny Selmer groups | library |
| `taxicab.py` | §1: everything about 1729 | 37 s |
| `halfpoint.py` | §1.4: search for a point of height `ĥ/4` (index test) | ~1 min |
| `family.py [PMAX]` | §2.1–2.2: all primes `5 ≤ p < PMAX`, writes `family.json` (not committed) | 31 s for 2000 |
| `rvz_probe.py` | §2.3: RVZ recursion vs `L(E_p,1) = 0` for `p ≡ 1 (mod 9)` (needs `family.json`) | ~1 min |

Validations inside the library runs:
- 37a1 `ĥ(0,0) = 0.0511114082`;
- 11a `L(1) = 0.2538418609`;
- 37a `L′(1) = 0.3059997738`;
- 389a `L″(1)/2 = 0.7593165003`;
- 27a: `L(E_1,1)/Ω = 1/3`;
- `E_2`: 1/2;
- `E_5`: 1;
- `a_p` = exact point counts for `N = 1, 2, 5, 6, 7` (`p ≤ 600`) and 1729 (`p ≤ 1500`).

# Probe: a uniform proof of `L(E_p, 1) ≠ 0` for `x³ + y³ = p`, `p ≡ 2, 5 (mod 9)`, by a mod-3 argument

**Status (2026-12-10):** Python research probe. No Lean was written and nothing was committed. Scripts are in
`scripts/explore/cubesum/mod3/` (§6). Every claim carries one of these tags:

- **[M]** measured here (the range is given);
- **[P]** proved on paper in this note;
- **[C]** cited from the literature (§4 says what was actually read);
- **[conj]** conjectural.

## 0. Verdict

**Yes. A uniform mod-3 proof exists, and it is elementary once the analytic formula is available.** The literature
has it: Kezuka–Li 2020, §2, credit it to S. Zhang 1995 [C]. Here it is re-derived and checked [M], and its one
local lemma gets a new proof that is shorter and fits Lean better [P].

1. **Exact formula [C, M to 11–14 digits].** For `p ≡ 2 (mod 3)`, the prime `p` is inert in `O = ℤ[ω]`, so
   `O/p = F_{p²}`. Let `A : y² = 4x³ − 1` have period lattice `Ω·O`, with `Ω = √3·Ω₁ = 3.0599…`. Write
   `℘_c = ℘(cΩ/p)`; these are the `x`-coordinates of the nonzero `p`-torsion of `A`. Let
   `χ(c) = c^{(p²−1)/3} ∈ {1, ω, ω²} ⊂ O/p` be the cubic residue symbol mod `p`. Then

   > `𝓛_p := L(E_p, 1)/Ω_p = −(p^{1/3}/2p) · S_p`,  where `S_p = Σ_{c ∈ (O/p)^*} χ(c)/(℘_c − 1)`
   > and `Ω_p = Ω₁/p^{1/3}`.

   - Replacing `χ` by `χ²` and `p^{1/3}` by `p^{2/3}` gives `E_{p²}`.
   - This is route T's `T_p` (`docs/rvz_scoping.md`) for inert `p`: `S_p = 12·T_p`, so `𝓛_p = −6T_p/p^{2/3}`.
2. **Mechanism: a termwise collapse [P].** For `p ≡ 2, 5 (mod 9)` we have `χ(ω) ≠ 1`. So
   `(O/p)^* = B₀ × μ₃`, where `B₀ = ker χ`. Also `℘(ωz) = ω℘(z)`. Summing over each `μ₃`-orbit removes the
   character:

   > `S_p = Σ_{b ∈ B₀} 3℘_b^k/(℘_b³ − 1)`, with `k = 2` if `χ(ω) = ω` (p ≡ 2 mod 9) and `k = 1` if
   > `χ(ω) = ω²` (p ≡ 5 mod 9).

   There is no character left, and there are `#B₀ = (p² − 1)/3` terms. That count is prime to 3 exactly when
   `p ≢ ±1 (mod 9)`.
3. **One local lemma [P, M].** On `Y² = X³ − 16` (`X = 4℘`), every torsion point of order prime to 3 that is not
   2-torsion satisfies

   > `v₃(Y²) = v₃(X³ − 16) = 3/2`.

   This holds for every valuation extending `v₃`. As a consequence, every term `3℘^k/(℘³ − 1)` is `≡ −4 (mod 𝔓)`.
   Hence

   > `S_p ≡ −4·(p² − 1)/3 (mod 𝔓)`, which is nonzero, so `L(E_p, 1) ≠ 0`.
   >
   > More precisely, `𝓛_p ≡ −(p² − 1)/3 (mod 3)`: `𝓛_p ≡ 1` for `p ≡ 5` and `𝓛_p ≡ 2` for `p ≡ 2 (mod 9)`.

   This matches all 225 primes `5 ≤ p < 5000` [M]. The `E_{p²}` analogue, `≡ −(p² − 1)/(3p)`, matches all 47
   primes tested [M].
   - Kezuka–Li prove the lemma with Coates–Wiles' good-reduction model.
   - The proof here (§3.3) is a ten-line valuation-dynamics argument. It uses only the rational map of the
     endomorphism `√−3`, `φ(X) = −(X³ − 64)/(3X²)`, and the fact that `φ` maps the finite set of `p`-torsion
     `X`-coordinates into itself.
4. **Contrast with the congruent-number case.** There the target was the *second* 2-adic digit of `S_p`, a global
   partial trace (`docs/sp_nonzero_scoping.md`). Here the target is the *first* 3-adic digit, and it collapses
   termwise. The next digit (`𝓛_p mod 9`) is not a function of `p mod 81` [M]. So no local argument will give more
   than "`3 ∤ 𝓛_p`", but nothing more is needed.
5. **Lean route: about 4–8 kloc for `p ≡ 5 (mod 9)`, risk M; plus 1–3 kloc for `p ≡ 2 (mod 9)`, risk M–H
   (§5).** Most of the infrastructure already exists from route T:
   - `t1aTarget_proved` (Hecke's trick, generic `Q`);
   - `RVZRed*` (`E₁*` addition and oddness on `O`);
   - `RVZGal1` (generic `p`-torsion labelling, `[ω]`);
   - `RVZT4cInt` (3-adic integrality via a model change);
   - `CEisensteinRecInert` (cubic reciprocity, inert case);
   - `BridgeBSDCubeRank.Ecs_rank` / `bsdRank_Ecs_iff`: rank 0 is already uniform, and the rank half of BSD is
     *exactly* `L(E_p,1) ≠ 0`.

   The new pieces are:
   - the inert-`p` ℘-form of (H);
   - the `φ` identity;
   - the valuation lemma;
   - the collapse.

   The main risk is that the Hecke-trick target is tied to the scale `Q = 3p` (conductor `27p²`). For
   `p ≡ 2 (mod 9)` the conductor is `9p²` and the repo uses the `κ = 1 + 2ω` scale `scK`. That needs a T1a
   variant.

## 1. The data (step 1) [M]

`lvalues.py` computes `𝓛_p = L(E_p,1)/Ω_p` for every prime `p ≡ 2, 5 (mod 9)` with `5 ≤ p < 5000`, 225 primes in
all:
- `L(E_p,1)` comes from `fastan.lam_values` (Dirichlet coefficients from the sextic character);
- `Ω_p` comes from `cslib.real_period`.

`p = 2` is excluded because `E_2` has rank 1 (`1 + 1 = 2`). Output: `lvalues.out`, `lvalues.json`.

- **Period.** `Ω_p·p^{1/3}/Ω₁ = 1` to `10⁻⁶` print precision, for all 225 primes. So `𝓛_p = p^{1/3}L(E_p,1)/Ω₁`.
- **Integrality.** `𝓛_p` is within `4.5·10⁻¹³` of an integer for every `p`.

| | `p ≡ 5 (mod 9)`, 112 primes | `p ≡ 2 (mod 9)`, 113 primes |
|---|---|---|
| values (count) | 1 (40), 4 (43), 16 (16), 25 (9), 49 (3), 64 (1) | 2 (52), 8 (43), 32 (13), 50 (5) |
| shape | a square | twice a square |
| `v₃(𝓛_p)` | 0 for all | 0 for all |
| `𝓛_p mod 3` | **1** for all | **2** for all |
| `𝓛_p mod 9` | 1 (41), 4 (46), 7 (25) | 2 (52), 5 (18), 8 (43) |

- **No dependence beyond mod 3.** Within each class, the distribution of `𝓛_p mod 9` is roughly the same across
  `p mod 27`. It is also not constant on `p mod 81`: every class mod 81 shows at least two residues mod 9 (table
  in `lvalues.out`). So the residue mod 3 is the only "uniform" digit.
- **The other twist.** The `E_{p²}` values (`hecke.py`, 47 primes) are:
  - `p ≡ 5 (mod 9)`: values `{2, 8, 32, 50, 98}`, always `≡ 2 (mod 3)`;
  - `p ≡ 2 (mod 9)`: values `{1, 4, 16, 25, 49, 64, 169}`, always `≡ 1 (mod 3)`.

  The roles of `p` and `p²` swap with `p mod 9`, which agrees with Kezuka–Li Thm 2.9 [C].

## 2. The exact finite formula (step 2)

### 2.1 Statement

**Statement [C, M].** Kezuka–Li, Prop. 2.2, for `D ∈ {p, p²}`. All inputs are as defined in §0 item 1, with
`χ_p = χ` and `χ_{p²} = χ²`. Then:

    L(E_D, 1) = −(Ω/(2√3 p)) Σ_{c ∈ (O/p)^*} χ_D(c) / (℘(cΩ/p) − 1),        Ω/√3 = Ω₁,
    𝓛(E_D) := L(E_D,1)/Ω_D = −D^{1/3} S_D/(2p),                          Ω_D = Ω₁/D^{1/3}.

Notes on the ingredients:
- `χ` is canonical. `O/p = F_p[ω]` contains `ω`, so `c^{(p²−1)/3} ∈ {1, ω, ω²}` is an element of `O/p` itself, and
  no choice of a cube root of unity mod `p` is needed (contrast `rvzlib.chi_table` for split `p`).
- `χ` is trivial on `F_p^*`, because `3 | p + 1`. So it is automatically anticyclotomic.
- `℘(cΩ/p) = ℘_O(c/p)/(3Ω₁²)`. The point `℘ = 1` is the 3-torsion point `(1, √3)` of `A`.

**Verification [M]** (`hecke.py`, `hecke.out`): all primes `p ≡ 2, 5 (mod 9)` with `5 ≤ p < 700`, plus held-out
`p = 977, 983, 1931`, 47 primes in all.
- The formula with `χ_D = χ` reproduces the Dirichlet-series `𝓛_p` of §1. The absolute error is at most
  `1.5·10⁻¹³` for `p < 120`, at most `4·10⁻¹²` for `p < 700`, and `6·10⁻¹²` at `p = 1931`. These are sums of `p²`
  double-precision terms.
- The imaginary parts are below `2·10⁻¹²`.
- The `χ²` sum gives integers for `E_{p²}`, to within `1.2·10⁻¹⁰`.

### 2.2 Derivation [P, sketch, as in Kezuka–Li and route T's (H) ⇒ (T)]

1. **Hecke's trick.** `L(ψχ, 1)` is a sum over `x̃ mod 3p` with `x̃ ≡ 1 (mod 3)` of `E₁*(x̃/3p)`. Take
   `x̃ = 3c − p`, so `χ(x̃) = χ(3)χ(c) = χ(c)`. Then `x̃/3p = c/p − 1/3`.
2. **ζ-addition.** It gives `E₁*(c/p − 1/3) = E₁*(c/p) − E₁*(1/3) + ½(℘′(c/p) + ℘′(1/3))/(℘(c/p) − ℘(1/3))`.
3. **Cancellation.** Pair `c ↔ −c`, using `χ(−1) = 1`. The odd terms `E₁*(c/p)` and `℘′(c/p)/(…)` cancel, and
   `Σχ = 0` kills `E₁*(1/3)`.
4. **Result.** What is left is `½℘′(1/3)·Σ χ(c)/(℘(c/p) − ℘(1/3))`. Unlike route T at split `p`, no distribution
   relation and no ring-class form (R) is needed: the sum is directly over all of `(O/p)^* = F_{p²}^*`.
5. **Matching `χ` with the curve's Hecke character.** `E_p` corresponds to `α ↦ α·(p/α)₃` on `α ≡ 1 (mod 3)`. Cubic
   reciprocity for the inert `p` (primary) gives `(p/α)₃ = (α/p)₃ = χ(α)`. The repo has this in Lean:
   `CEisensteinRecInert.cubic_reciprocity_inert`.

## 3. The mod-3 mechanism (step 3)

### 3.1 Orbit collapse [P, M]

- **`χ(ω)`.** We have `χ(ω) = ω^{(p²−1)/3}`. It is `ω` for `p ≡ 2 (mod 9)`, `ω²` for `p ≡ 5 (mod 9)`, and `1` for
  `p ≡ 8 (mod 9)`.
- **Decomposition.** For `p ≡ 2, 5 (mod 9)`, `⟨ω⟩` is a complement of `B₀ = ker χ` (of index 3). So every
  `c = ω^j b` with `b ∈ B₀` uniquely.
- **The orbit sums.** Since `g₂ = 0`, `℘(ωz) = ω℘(z)`. Hence
  `Σ_j χ(ω)^j/(ω^j x − 1) = 3x²/(x³ − 1)` (`χ(ω) = ω`) or `3x/(x³ − 1)` (`χ(ω) = ω²`). These are partial
  fractions.
- **Check.** The collapsed sum equals `S_D` to `5·10⁻¹²` relative error, for both twists and all 47 primes [M]
  (`hecke.out`, "collapse err").
- **Why `p ≡ 8 (mod 9)` fails.** There `χ(ω) = 1`, so no collapse is possible. This is consistent with
  `L(E_p, 1) = 0` there: the root number is `−1`.

### 3.2 The local lemma and the residue [P]

Let `v` be any valuation, on a field containing the `℘_c` and `p^{1/3}`, with `v(3) = 1` and `v(2) = 0`. Let `𝓟` be
its maximal ideal. Assume the lemma of §3.3: `v(X³ − 16) = 3/2`, with `X = 4℘_c`. Then:

1. **`w` is a unit.** Put `w := (℘³ − 1)/3 = (X³ − 64)/192 = (e − 48)/192`, where `e = X³ − 16`. Since
   `v(e) = 3/2 > 1`, we get `w ≡ −48/192 = −1/4 (mod 𝓟)`.
2. **`℘ ≡ 1`.** We have `℘³ ≡ 1/4 ≡ 1 (mod 3)`. So `(℘ − 1)³ = ℘³ − 1 − 3℘(℘ − 1)` gives `v(℘ − 1) > 0`.
3. **Each term.** It equals `℘^k/w ≡ 1/(−1/4) = −4 (mod 𝓟)`.
4. **Conclusion.** `S_D ≡ −4·#B₀ = −4(p² − 1)/3 (mod 𝓟)`. This is a unit, because `v₃(p² − 1) = 1` for
   `p ≡ 2, 5 (mod 9)`. Hence `S_D ≠ 0` and `L(E_D, 1) ≠ 0`.
5. **The residue.** In the residue field `F₃` we have `x³ = x`, so `p^{1/3} ≡ p`. Hence
   `𝓛(E_p) ≡ −p·(−4)(p²−1)/3/(2p) ≡ −(p² − 1)/3 (mod 3)`, and likewise `𝓛(E_{p²}) ≡ −(p² − 1)/(3p)`.
   - `mod3_summary.py` checks this against all 225 primes of §1 and all 47 `E_{p²}` values: **0 failures** [M].
   - These residues were derived first and then tested. The data in §1 was used only to spot the pattern
     "constant mod 3".

### 3.3 Proof of the lemma by valuation dynamics [P, M]

**Lemma.** Let `R` be the set of `X`-coordinates of the nonzero `n`-torsion of `Y² = X³ − 16`, with `n` odd and
`3 ∤ n`. Let `v` be a valuation on a field containing `R`, with `v(3) = 1` and `v(2) = 0`. Then every `X ∈ R`
satisfies `v(X) = 0` and `v(X³ − 16) = 3/2`.

**Proof.**

1. **The map `φ`.** The endomorphism `[√−3] = [1 + 2ω]` acts on `X` by `φ(X) = −(X³ − 64)/(3X²)`. This was checked
   numerically as `℘(√−3 z) = −(℘³ − 1)/(3℘²)` to `10⁻¹⁵`. It is an endomorphism, so it maps `n`-torsion to
   `n`-torsion, and `φ(R) ⊆ R`.
   - `exact3.dynamics_check` verifies `f_n | numerator(f_n ∘ φ)` for `n ≤ 14`.
   - `0 ∉ R`, because `X = 0` is 3-torsion.
2. **All `X` are units.**
   - If some `X ∈ R` has `v(X) < 0`, take one with minimal `v`. Then `v(φ(X)) = 3v − 1 − 2v = v(X) − 1` is
     smaller, which is a contradiction.
   - If some `X` has `v(X) > 0`, then `v(φ(X)) = −1 − 2v(X) < 0`, which is excluded by the previous case.
   - So `v = 0` on `R`.
3. **The identity for `e`.** Write `X³ = 16 + e`. Then

       φ(X)³ − 16 = −(20736 e + 288 e² + e³)/(27 X⁶),     20736 = 2⁸3⁴, 288 = 2⁵3².

   This uses `16·27·256 = 48³`, and it is checked exactly on random rationals. With `s = v(e) ≥ 0` and
   `s′ = v(φ(X)³ − 16)`:
   - `s < 2` gives `s′ = 3s − 3`;
   - `s = 2` gives `s′ ≥ 3`;
   - `s > 2` gives `s′ = s + 1`.

   Also `e ≠ 0`, since `X³ = 16` is the 2-torsion and `n` is odd.
4. **Extremal elements.** If the minimum `s` over `R` were `< 3/2`, its image would have `s′ = 3s − 3 < s`. If the
   maximum were `> 3/2`, its image would have a larger `s′`. Both are impossible, because `φ(R) ⊆ R`. So
   `s = 3/2` on `R`. ∎

**Exact check [M]** (`exact3.py`, `exact3.out`):
- Every `n ≤ 50` with `3 ∤ n` was tested, using division polynomials mod `3^K` and the 3-adic Newton polygons of
  `Φ_n(16 + t)` and `Φ_n(64 + t)`.
- The root valuations are exactly `{3/2}` and `{1}` respectively, for all 32 values of `n`.
- This is stronger than Kezuka–Li's `v(℘³ − 1 − 3u₁³) ≥ 7/6`.
- Route T's `RVZT4cInt` gives the coarser statement `v(X₄₃₂ − 12) = 4/3`, equivalently `v(℘ − 1) = 1/3`. That
  coarser statement alone does **not** pin down the residues of the terms: `(℘ − 1)³/3` could vary. The fine
  lemma is needed.

## 4. Literature (step 3) — what was read and what is only cited

| source | relevance | how it was checked |
|---|---|---|
| Y. Kezuka, Y. Li, *A classical family of elliptic curves having rank one and the 2-primary part of their Tate–Shafarevich group non-trivial*, Doc. Math. 25 (2020) 2115–2147, arXiv:1911.04532 | §2 states the explicit mod-3 BSD for `C_p` and `C_{p²}`: Prop. 2.2 (the formula of §2), Lemma 2.6 (`ord₃(℘ − 1) = 1/3`, `℘³ − 1 ≡ 3u₁³ mod 3^{7/6}`), Thm 2.7 (orbit collapse ⇒ `ord₃ 𝓛 = 0`, "proof contained in [Zhang]"), Thm 2.9 (`𝓛(C_p) ≡ 1` resp. `𝓛(C_p)/2 ≡ 1 (mod 3)`) | ar5iv HTML, read through a fetch tool's summary, not line by line. Prop. 2.2, the collapse and Thm 2.9's residues were **re-derived and verified numerically here**. |
| S. Zhang, *The nonvanishing of L(1) for the L-series of some elliptic curves*, Adv. Math. (China) 24 (1995) 439–443 | credited by Kezuka–Li with the nonvanishing of `L(C_p,1)` and `L(C_{p²},1)` for `p ≡ 2, 5 (mod 9)` (Razar's method) | **cited only, not read** (bibliography of arXiv:2003.02772) |
| N. M. Stephens, *The diophantine equation X³+Y³=DZ³ and the conjectures of Birch and Swinnerton-Dyer*, J. reine angew. Math. 231 (1968) 121–162 | integrality of the algebraic part (per Kezuka–Li) | cited only (paywalled) |
| Y. Kezuka, *On the p-part of BSD for CM by the ring of integers of ℚ(√−3)*, MPCPS (2018), arXiv:1605.08245; arXiv:2003.02772 (Tamagawa divisibility); arXiv:2110.05521 | lower bounds `ord₃ 𝓛(C_D) ≥ k(D)+…` by Zhao-type induction for split prime factors. They **exclude** inert `p`, so they are not needed here. | abstracts and fetched summaries |
| L. Cai, J. Shu, Y. Tian, *Cube sum problem and an explicit Gross–Zagier formula*, Amer. J. Math. 139 (2017) 785–816 | rank-1 / Heegner side (`p ≡ 4, 7, 8`, `2p`, `3p`). Used by Kezuka–Li for the `C_{2p}` 3-part, **not needed** for `L(E_p,1) ≠ 0`. | cited only |
| Dasgupta–Voight (Sylvester's problem, Heegner points); Satgé 1987 (`2p` cube sums, Heegner) | rank-1 side, `p ≡ 4, 7 (mod 9)` and `2p`; not about `L(E_p,1)`, `p ≡ 2, 5` | background, not checked |
| Rodriguez Villegas–Zagier 1995 | `p ≡ 1 (mod 9)` (route T's source, `docs/rvz_scoping.md`) | per that note |

**Bottom line on the literature.** `L(E_p,1) ≠ 0` and `3 ∤ 𝓛_p` for `p ≡ 2, 5 (mod 9)` are classical (Zhang 1995,
re-proved in Kezuka–Li §2). The proof is elementary modulo:
- Hecke/Damerell's formula;
- one 3-adic lemma, which Kezuka–Li take from Coates–Wiles' good model, and which §3.3 replaces by an elementary
  argument.

## 5. Lean route (cost and risk; *estimates*)

The repo target: `bsdRank_Ecs_iff` (`Audit/BridgeBSDCubeRank`) says that the rank half of BSD for `x³ + y³ = p`,
`p ≡ 2, 5 (mod 9)`, is *exactly* "every entire continuation of `L(W, ·)` is nonzero at 1". `Ecs_rank` (rank 0) is
already uniform, by Sylvester–Pépin–Lucas. So a uniform `L(E_p, 1) ≠ 0` gives uniform rank-0 BSD (rank part) for
every such `p`, at the classical (Audit) tier. It needs no `Apart0` certificate.

| id | piece | reuse | new kloc | risk |
|---|---|---|---|---|
| U1 | (H) at `Q = 3p` for `p ≡ 5 (mod 9)`: `t1aTarget_proved` instance (`λ = lamX` periodic mod `3p`, theta FE `thetaFE_C`), as `t1a_cube` does for `p ≡ 1` | `BSDRVZH2`, `BSDRVZT1`, `BSDCubeFE4` | 0.5–1 | L–M |
| U2 | (H) ⇒ ℘-form for **inert** `p`: CRT lift `3c − p`, `E₁*` addition, `c ↔ −c` pairing, `Σχ = 0` (no distribution relation needed) | `RVZRed1` (`E1h_add_formula`, `E1h_neg`, `E1h_mul_omega`), `RVZWeier*` | 1–2.5 | M |
| U3 | `lamX(α) ↔ χ(α mod p)` via inert cubic reciprocity; `χ` as a `MulChar` of `F_{p²}^*` with `χ(ω) = ω^{±1}` from `p mod 9` | `CEisensteinRecInert`, `CEisensteinInertChar` | 0.5–1.5 | M |
| U4 | torsion side: `℘(cΩ/p)` ↦ `X`-coordinates of `p`-torsion (generic `p`), `[ω]`, and the `φ = X∘[1+2ω]` identity (one polynomial identity from the addition law) | `RVZGal1` (generic `p`, `omegaPt`), `RVZWeier7` `cubeUniformization`, `RVZDivPolyTorsion` | 0.4–1 | L–M |
| U5 | valuation lemma §3.3: a valuation on the number field generated by `R` extending `v₃` (Mathlib `HeightOneSpectrum.valuation` on `𝓞 K`, or `ValuationSubring` domination), plus the extremal-element argument | `RVZT4cInt` (integral-closure set-up) | 0.8–2 | M |
| U6 | collapse plus residue: `S ≡ −4·#B₀ (mod 𝓟)`, so `S ≠ 0`, `Λ(1) ≠ 0`, and `L ≠ 0` for every continuation, then `bsdRank_Ecs_iff` | `BridgeBSDRVZT.LZero_of_LamPE` pattern | 0.3–0.8 | L |
| U7 | `p ≡ 2 (mod 9)`: conductor `9p²`, scale `scK` (`κ = 1 + 2ω`). `T1aTarget` is stated at the `Q`-tied scale, so this needs a Hecke-trick variant with modulus `√−3·p`, or an argument that the `3p`-imprimitive form is valid | `BSDCube2FE4`, `BSDRVZB3`/`I6`/`Q4` | 1–3 | M–H |

Totals:
- **`p ≡ 5 (mod 9)` uniformly:** about 4–8 kloc, risk M.
- **Adding `p ≡ 2`:** another 1–3 kloc, risk M–H.

Risks:
- **Largest:** U7 (the scale). Then U2 (the inert coset bookkeeping of the CRT lift against the repo's `(a, b) mod Q`
  indexing).
- **Smallest new mathematics:** U5. It is a self-contained statement about a finite `φ`-stable set in a valued
  field.
- **Choice.** U5 at the Audit tier will use `Classical` (valuation existence, number-field instance). That is the
  same tier as `RVZT4cInt` and the BSD bridges. A choice-free version would need a hand-rolled `ℤ₍₃₎`-integrality
  argument in the style of route C's `UnramLoc`. That is not scoped here.

What it buys: one theorem replaces the per-prime analytic certificates (`BSDCubeCertF*`, `…2EF`, about 112 + 113
primes below 2010/3000), and extends BSD (rank part) to *all* primes `p ≡ 2, 5 (mod 9)`. The full BSD formula would
additionally need `|Ш|` and Tamagawa numbers; it is not touched here.

## 6. Files and reproduction

All under `scripts/explore/cubesum/mod3/`, run with `python3 -I`:

| script | role | runtime |
|---|---|---|
| `lvalues.py [5000]` | step 1: `𝓛_p` table, valuations, residues mod 3/9 against `p mod 27/81` → `lvalues.json`, `lvalues.out` | 6 s |
| `hecke.py [700] 977 983 1931` | step 2: torsion formula for `E_p` and `E_{p²}`, checked against the series, plus the orbit collapse → `hecke.json`, `hecke.out` | 2 min |
| `exact3.py [50]` | step 3: exact 3-adic Newton polygons of the division polynomials of `Y² = X³ − 16`; `φ`-identity and `φ(R) ⊆ R` checks → `exact3.out` | 9 s |
| `mod3_summary.py` | step 3: predicted residues `−(p²−1)/3`, `−(p²−1)/(3p)` against the data → `mod3_summary.out` | <1 s |

Reused: `frontier/fastan.py`, `cslib.real_period`, `rvz/rvzlib.py` (`wp_O`, `_pt`, `OMEGA1`).

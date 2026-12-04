# Hecke scoping: the cheapest correct path to "S_p = finite algebraic sum of division values"

**Status (2026-12-04):** scoping note. Research, repo survey and Python numerics only. No Lean was
written and no Lean build was run. The tags are those of `docs/l4_scoping.md`: *literature*,
*numerical* (with range), *unverified*. Scripts: `scripts/explore/hecke/` (§6).

**Gap V scoped (2026-12-04, `docs/v_scoping.md`):** drop valuations. Use integrality from the doubling recursion (Φ_k has odd leading coefficient and constant term 1), then a local Nakayama-style elimination in `Cx`. About 1.2–2.4 kloc at low-medium risk; the next Lean step is `LocalNakayama`.

## 0. Summary

- **A termwise finite identity exists, and it is exact.** For every rational `x = P/Q`,

      κ(P/Q) = (1/(Q·ϖ)) Σ_{β ∈ ℤ[i]/4Q, β ≡ 1 (2+2i)} e(P·Nβ/(4Q)) · E₁*(β/(4Q); ℤ[i]).      (K)

  Here `κ` is the cusp recursion `K41.kapO` of `BSD41Kappa.lean`, and `E₁*(z) = ζ(z) − πz̄` for the
  lattice `ℤ[i]`. The constant is `ϖ = 4E₁*(1/(2+2i))/(2+2i) = 2.6220575…`, so (K) is a ratio of
  `E₁*` values and no transcendental constant enters.
  - For odd `n` and `x = 4a/n` this becomes the purely algebraic statement

        κ(4a/n) = ((1 − i)/n) Σ_{β ∈ ℤ[i]/n} ζ_n^{a·Nβ} · E(t + [β]P_n).                       (K′)

    The notation:
    - `E` is the algebraic `E₁*` calculus on the torsion of `y² = x³ − x` (l4 §7.1). It is the unique
      odd function on `E_tors∖{O}` with `E(u+v) = E(u) + E(v) + slope(u,v)`.
    - `t = ±u₂`, the sign being `n mod 4` (`t = [n⁻¹ mod (2+2i)]u₂`), with `E(u₂) = (1+i)/2`.
    - `P_n` is an `O`-generator of `E[n]`.
    - `ζ_n = e_n(P_n, [i]P_n)^8`, the Weil pairing.
  - *numerical, exact (mod split primes `l`, both embeddings):* (K′) holds for **every odd `n` in
    [3, 400) and every `a mod n`**. That is 199 moduli, all residues: primes `≡ 1, 3, 5, 7 (8)`, prime
    powers, and composites such as 15, 21, 45, 105, 315, with 0 failures.
    - For `n ≤ 60` every primitive `ζ` was tried. Exactly one works (two when all `κ(4a/n)` are real,
      e.g. `n = 7`), and it is always `e_n(P_n,[i]P_n)^8`.
    - *numerical, float:* (K) holds for all 184 reduced `P/Q` with `Q ≤ 12`, even `Q` included, with
      maximum error `3.8·10⁻¹²`.
- **Hecke's formula for `S_p` is a two-line corollary of (K′).** Sum against `(a/p)` and use the Gauss
  sum:

      S_p = ((1 − i)·τ_p / p) · Σ_{β ∈ ℤ[i]/p} (Nβ/p) · E(t + [β]P_p),     τ_p = Σ_a (a/p) ζ_p^a.

  So **neither the Hecke L-function nor Deuring is needed.** The repo's Birch formula already links
  `S_p` to `Λ_p(1)`. The only analytic content left is the cusp value of the 32a2 Eichler integral,
  which the repo already has choice-free (`BSDpZeroCx4.cuspP`), equated termwise with a lattice sum.
- **No proof of (K) without analysis is known to me.**
  - `κ` is defined by two rules: the shift `κ(x+1) = iκ(x)` and the Fricke rule
    `κ(x) = iᵏ(1 − κ(−1/2y))`.
  - Define `K(x)` as the right side of (K). The shift rule for `K` is trivial algebra, because
    `Nβ ≡ 1 (4)`. Well-definedness of `K` on `ℚ` is the distribution relation, also algebra.
  - The Fricke rule for `K` is a **reciprocity law** between `E`-weighted quadratic Gauss sums of levels
    `4Q` and `8P`:

        K(P/Q) + K(−Q/(2P)) = 1.

    It is a Landsberg–Schaar-type statement, and every proof I know goes through the theta
    transformation. An algebraic proof would be new mathematics, so the "finite bypass" reduces exactly
    to one open reciprocity lemma.
- **Recommendation: route C, the "cusp route".** Prove (K) for `x = 4a/n` analytically, choice-free, by
  matching `cuspP` with a termwise lattice-sum limit. Then everything downstream is algebra. The estimate
  is 5–10 kloc, below or equal to the old "Z1 + E₁* calculus" figure, and with less risk, because no
  L-series continuation is involved.
- **A gap common to every route:** realising Lemma A's abstract valuation `LemnVal` on a concrete field
  that contains the complex torsion coordinates. See §4, piece V.
- **What it buys:** `v₂(S_p) ≥ 4` for every `p ≡ 1 (8)`, which does **not** give `S_p ≠ 0`. It is
  infrastructure only. The target `v₂(S_p) = 4` for `δ = 1` still needs (I1), whose mathematics is
  unidentified (l4 §7.4).

## 1. Derivation of (K) (classical, termwise Hecke)

- The newform of 32a2 is `f = Σ_{α ≡ 1 (2+2i)} α q^{Nα}`. This matches `BSDThetaCoeff.aN_W32_eq`; for
  example `a₅ = (−1+2i) + (−1−2i) = −2`.
- The Eichler integral is `F(τ) = Σ aₙ qⁿ/(2πin) = (1/2πi) Σ_α e(Nα·τ)/ᾱ`.
- At `τ = P/(4Q)` the phase depends only on `β = α mod 4Q`. Split into classes:

      F(τ) = (1/2πi) Σ_β e(Nβ·τ) · Σ_{γ} 1/conj(β + 4Qγ),

  and the inner Hecke-regularised class sum is `conj E₁*(β/4Q)/(4Q)`. Replace `β ↦ β̄`.
- `F(0) = L(f,1)/(2πi)`, so the ratio `F(P/4Q)/F(0)` is the repo's `κ(P/Q)` (`BSD41Kappa` header:
  `F(a/n) = κ(4a/n)Φ`).
- The non-holomorphic term `−πz̄` is exactly what the Abel/Gaussian regularisation of the
  conditionally convergent class sum produces. Numerically there is no extra constant.
- Summing (K′) against `(a/p)` gives Hecke's formula (l4 §2.1 item 1). This is check 3.1 of l4, now
  derived termwise. The derivation is the standard one: *literature*, Hecke (1920s) via Weil's *Elliptic
  functions according to Eisenstein and Kronecker* (1976) and Goldstein–Schappacher (1981). The termwise
  cusp form of it I did not find stated anywhere (*unverified* as literature; *numerical* as above).

## 2. Route A: the analytic route as originally posed (Z1: Hecke L-function, Deuring, `L(ψ̄χ, 1)`)

| piece | exists in the repo | exists in mathlib (pinned v4.29.0-rc6) | estimate |
|---|---|---|---|
| Grössencharacter `ψ` and its coefficients | yes: `aN_W32_eq` (primary Gaussian integers, Hecke relations by hand) | no Hecke characters or Grössencharacters at all | — |
| `L(E_p,s) = L(ψ̄χ_p∘N, s)` (Deuring, coefficient form) | yes in effect (`cPQ_eq_aN`, `aN_W17_eq` style; `L_Wp_cf` for every odd `p`) | no | 0.3 kloc glue |
| Continuation of the partial Hecke L-series per ray class, value at `s = 1` | no; but the Mellin/theta layer (`BSDpMellin*`, `LatP_transform`, `fubiniD`) is the template | `AbstractFuncEq` and Hurwitz exist, but **banned** in the tower (README: imports `Gamma.Deligne`) | 2–4 kloc |
| `E₁*` (Kronecker), identity with `ζ − πz̄` / theta quotient | no Eisenstein of weight 1; `Cx.theta_u` (Jacobi, `CxTheta3`), `theta_u_odd` | holomorphic `EisensteinSeries` (weight ≥ 3), `E2` with its transformation, `JacobiTheta`; **no** weight-1 or non-holomorphic `E₁*`, no Kronecker limit formula | 1–3 kloc |
| `ζ`/`℘` addition law, so that analytic `E₁*` gives the algebraic `E` calculus | no | `PeriodPair.weierstrassP`, `derivWeierstrassP`, `℘′² = 4℘³ − g₂℘ − g₃`, Liouville; **no** Weierstrass `ζ`, **no** addition theorem | 3–6 kloc (tower), 1.5–3 (mathlib) |
| Match with `S_p` | Birch's formula `birchP`, `LamP_one_zero_iff` | — | 0.5 kloc |

- **Total: 7–14 kloc, medium-high risk.** The L-series continuation row is pure overhead once (K) is
  known (§3).
- Mathlib analysis is classical (`Classical.choice` throughout), so mathlib pieces are usable only in
  `Audit/`.

## 3. Route C (recommended): the cusp route, which proves (K) termwise

`cuspP` already gives, choice-free, `R(t − 4ai/n) → κ(4a/n)·Φ̂` as `t → 0`, for every `n` and `a`.

| piece | content | estimate | risk |
|---|---|---|---|
| C1 | `R` as a lattice sum over `α ≡ 1 (2+2i)` split into classes mod `n(2+2i)` (from `aN_W32_eq`, `theta_qseries`) | 0.5–1 kloc | low |
| C2 | **Kronecker/Hecke class limit:** `lim_{t→0} Σ_{α≡β} e^{−tNα}/ᾱ = E₁*(β/g)/g`. Differentiate in `t` to get a theta series with harmonic weight `α`, apply 2-D Poisson (the repo has `thO_transform` for `u e^{−πau²}` and the ℤ² Fubini/shear tools), then integrate. Define `E₁*` by the theta formula of `l4/eis.py` | 2–4 kloc | medium |
| C3 | the addition law `E₁*(u+v) = E₁*(u) + E₁*(v) + ½(℘′u − ℘′v)/(℘u − ℘v)`, and `(℘, ℘′/2)` on `y² = x³ − x` after rescaling (the ratio in (K) is scale-free, so `g₂(ℤ[i])` never needs evaluating) | 2–4 kloc | medium-high (needs a constructive "elliptic and pole-free implies constant") |
| C4 | algebraic side: uniqueness of the cocycle `E` on torsion (a homomorphism from torsion to a char-0 additive group vanishes); Gauss sum, giving the Hecke form of `S_p` | 0.3–0.8 kloc | low |
| C5 | averaging plus `lemnA_mu4_sum`, giving `v₂(S_p) ≥ 4`. Given (K′) this is finite algebra: the `χ_π`, `χ_π̄` parts reduce to level `π` by distribution relations over `E[π̄]` | 1–2 kloc | low-medium (distribution relations: *unverified* exactly, l4 §2.2 checked in floats) |
| V | **valuation realisation:** a field `F` with `LemnField`/`LemnVal` structure, `v(2) > 0`, containing `x(E[p])`, `ζ_p`, `τ_p`, and compatible with `Cx`. Constructive `Cx` is not a decidable field, so Lemma A cannot be applied in `Cx`. The cleanest option is integrality: everything lies in a finitely generated `ℤ_(2)[i]`-module, by the monic equations `ψ_p(x) = 0` (leading coefficient `p`, a 2-unit) and `u² = −1/(x²·x_{(1+i)P}·x_{2P})` for `u = (1+i)³/(x²+1)`; then the determinant trick shows a rational in it lies in `ℤ_(2)` | 2–5 kloc | **high; unscoped before this note** |
| — | total for `v₂(S_p) ≥ 4`, choice-free | **8–16 kloc** (5–10 kloc without V) | medium-high |

- C2 and C3 are where the analysis is. Both are 19th-century, and there are no L-functions.
- The Birch formula, root numbers and `Λ_p` are not touched.

## 4. Route F: the finite bypass, which proves `K = κ` by the recursion

| piece | content | estimate | risk |
|---|---|---|---|
| F1 | `E` on torsion (incl. 2-power torsion) as an algebraic cocycle, distribution relation for `[m]`, so that `K` is well defined on `ℚ`, and `K(0) = 1` | 1–3 kloc | low-medium |
| F2 | shift `K(x+1) = iK(x)` (`Nβ ≡ 1 mod 4`) | 0.1 kloc | low |
| F3 | **reciprocity `K(P/Q) + K(−Q/2P) = 1`** | no estimate | **mathematics not identified** |
| F4 | `κ = K` by induction on the `kapO` fuel | 0.2 kloc | low |

- If F3 had an algebraic proof, route F would be about 2–4 kloc plus V, entirely choice-free and with
  no analysis.
- Candidates to look at:
  - Sczech's elliptic Dedekind sums and their reciprocity (Invent. Math. 76, 1984), and Ito
    (J. Number Theory 27, 1987);
  - the algebraic Kronecker theta function of Bannai–Kobayashi (arXiv:0709.0640), whose Fay-type
    identities are algebraic;
  - the Weil representation of `SL₂` on functions on `ℤ[i]/M` (for `x² + y²` the quadratic Gauss sums
    square to elementary values).
- None is known to contain F3. *unverified*.
- `cusp_modl.py` can test any candidate exactly.

## 5. Route H: the hybrid, with a classical Hecke formula as an `Audit/` bridge

- **What the bridge needs:**
  - C2 and C3 with mathlib: `weierstrassP` plus a new Weierstrass `ζ` and the addition theorem via
    Liouville, about 1.5–3 kloc;
  - 2-D Poisson for the Gaussian times `w̄`, about 1–2 kloc;
  - the classical cusp limits, which already exist (`BSD41Cusp`, `BridgeBSD41Zero` pattern).

  Mathlib has no `E₁*`, no Kronecker limit formula, no Hecke characters and no weight-1 Eisenstein
  series.
- **Total:** 3–6 kloc, plus V and C4/C5 (choice-free, 3–7 kloc).
- **It is meaningful, but weak.** `v₂(S_p) ≥ 4` becomes a classical theorem, but it does not imply
  `S_p ≠ 0`, so it adds no BSD result. Its value is as validated infrastructure, and as a de-risking
  step for route C, since the statements are the same.

## 6. Scripts (`scripts/explore/hecke/`)

| file | content |
|---|---|
| `cusp_modl.py` | exact check of (K′) mod split primes, both embeddings, brute force over `ζ` (`n ≤ 60`) and the Weil pairing via Miller. `python3 cusp_modl.py 3 5 7 15 17 41` or `--range 3 400` |
| `cusp_float.py` | float check of (K) for all `P/Q`, `Q ≤ QMAX`, even `Q` included. `python3 cusp_float.py 12` |

## 7. Unverified

- Literature status of the termwise form (K).
- Whether F3 has an algebraic proof.
- The exact distribution-relation bookkeeping in C5. It was checked only in floats (l4 3.2).
- The size of V, and the constructive Liouville needed in C3.
- Zhao's papers are still unread (paywalled).

## References

- E. Hecke, *Mathematische Werke* (Göttingen 1959): the Eisenstein formula for `L(ψ̄χ, 1)`.
- A. Weil, *Elliptic Functions according to Eisenstein and Kronecker*, Springer 1976 (`E₁*`, the
  Kronecker limit formula).
- C. Goldstein, N. Schappacher, *Séries d'Eisenstein et fonctions L de courbes elliptiques à
  multiplication complexe*, J. reine angew. Math. 327 (1981).
- J. Coates, A. Wiles, Invent. Math. 39 (1977); CKLZ https://arxiv.org/abs/1303.5218 (Hecke formula,
  Cor. 11).
- K. Bannai, S. Kobayashi, *Algebraic theta functions and Eisenstein–Kronecker numbers*,
  https://arxiv.org/abs/0709.0640.
- R. Sczech, *Dedekindsummen mit elliptischen Funktionen*, Invent. Math. 76 (1984) 523–551.
- F. Rodriguez-Villegas, D. Zagier, *Square roots of central values of Hecke L-series* (1993);
  Guo–Ye–Yin https://arxiv.org/abs/2505.13133.
- Mathlib `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` (`PeriodPair.weierstrassP`,
  `derivWeierstrassP_sq`).

# Scoping: the entire continuation of `L(E, s)` for every CM elliptic curve over ℚ

**Status (2026-12-07):** scoping note. It covers a repo survey, the literature and exact Python checks. No Lean was
written and no Lean build was run. Tags: *checked* means verified by a script in `scripts/explore/cm/` (range
given); *cited, unchecked* means a literature claim I could not verify numerically.

**Target.** For every `E/ℚ` with `j(E)` one of the 13 CM j-invariants, a global minimal model `W` and a
choice-free (`[propext, Quot.sound]`) entire `Λ_W(w)` with `Λ(2 − w) = ±Λ(w)` and
`Λ(w) = (√N/2π)^w Γ(w) Σ aₙ(W) n^{−w}` on a right half-plane, together with the classical bridge in `Audit/` that
gives `∃ F entire, F = BSD.L W` on `Re s > 3/2` (the analytic clause of `BSD.BSDAt`).

## 0. Summary

- **The analytic half is generic, and cheaper than it looks.** In the coordinates `α = (u + v√d)/2` we have
  `N α = (u² + |d|v²)/4` and `Tr α = u`. So for every class-number-1 field the Hecke theta series is a sum over `ℤ²`
  of a *diagonal* form `u² + |d|v²`, weighted by `u` (or `v`) times a function that is periodic mod `M`. That is a
  finite sum of products of two one-dimensional residue-class thetas. The tower already has every
  one-dimensional piece (`CxBSD41Cls*`, `CxBSDpFt`, `CxBSDnFour1.LatGN_transform`, which take any modulus). Only
  the case `|d| = 1` (`a² + b²`) has been written so far. Generalising `LatGN_transform` from `a² + b²` to
  `u² + c v²` gives **one parametrised theorem**: a periodic weight whose finite Fourier transform is `λ·`(dual
  weight) has the theta functional equation. The Mellin side (`BSDMellinCx`, `BSDpMellin1–3`,
  `GRHp3EulerMellin`) is already generic in the coefficient table, the scale and the sign. No two-dimensional
  Poisson summation is needed.
- **The Fourier hypothesis is a Gauss sum.** For the six fields `d = −q` (q = 7, 11, 19, 43, 67, 163) the base
  character is `ψ((α)) = (u/2 | q)·α`, *checked*. It depends on `u mod q` only, so the Fourier identity is the
  quadratic Gauss sum mod `q` times a mod-4 part. Both are already in the tower (`BSDnGauss1`, `CxGaussSum`). All
  six fields are therefore one uniform family on the theta side.
- **The hard part is arithmetic: `a_p(E) = ψ(𝔭) + ψ(𝔭̄)` (Deuring).** Its difficulty splits sharply by field:
  - **Elementary for `d = −4` and `d = −3`**, which give 5 of the 13 j's (1728, 287496; 0, 54000, −12288000).
    These are binomial curves with Jacobi sums of order 4 and 6, i.e. Gauss's and Jacobi's theorems. The repo
    did `d = −4` (`BSDGaussMain`, `BSD17Coeff*`); `d = −3` needs a choice-free `ℤ[ω]`. The orders of conductor
    2 and 3 follow by 2- and 3-isogeny point-count identities.
  - **Plausibly elementary but unproven here for `d = −8`, `−7`** (j = 8000; −3375, 16581375). The literature
    has character-sum evaluations (Rajwade, Williams), *cited, unchecked*.
  - **Needs genuine CM theory for `d = −11, −19, −43, −67, −163`.** Every proof I know uses CM division points
    or Deuring's reduction theorem (Rishi–Parnami–Rajwade, Joux–Morain, Stark; *cited, unchecked*).
- **The ℤ[i] proof's own shape is a general reduction.** Euler's criterion gives `a_p ≡ A_p (mod p)`, with
  `A_p = [x^{p−1}] f(x)^{(p−1)/2}`. Hasse's bound, which `BSDSharp` already has choice-free, then **pins
  `a_p` exactly from a congruence** for `p ≥ 17` (*checked*, all 13 base curves, `p < 600`). So the per-field content is
  exactly one congruence, `A_p ≡ Tr ψ(𝔭) (mod p)`:
  - for j = 0 and 1728, `A_p` is a single binomial coefficient;
  - for the other j it is a truncated `₂F₁` at a CM value, and proving the congruence is equivalent to Deuring
    for that curve.
- **Twists are cheap once the base is done.**
  - Quadratic twists give `ψ_D = ψ·(χ_D∘N)` (*checked*). The weight becomes base weight × `χ_D(N α)`, and the
    Fourier identity follows by CRT, as `BSDkFour.rhatK` does for `a² + b²`. Also `L(E^D) = L(E^{d_K D})`.
  - Quartic twists (`d = −4`) and sextic twists (`d = −3`) need the quartic, resp. sextic, residue symbol to be a
    Hecke character. That is reciprocity plus supplements (*checked* formulas, §3).
- **Minimal models are explicit.**
  - Every `y² = x³ − Dx` (D fourth-power-free) is minimal.
  - `y² = x³ + D` (D sixth-power-free) fails only at 2, exactly when `v₂(D) = 4` and `D/16 ≡ 1 (mod 4)`. It is
    never non-minimal at 3.
  - For quadratic twists of the other base curves, the scaling `u ∈ {3, 6}` depends only on `D mod 4`.
  - All of this is *checked* for `|D| ≤ 2000` (resp. 400).
  - The one Lean ingredient is the "necessary" direction of Kraus's criterion at 2: a finite residue check.
- **Recommended first target:** all quartic twists `y² = x³ − Dx` (j = 1728), then j = 287496 by 2-isogeny.
  Next the generic `u² + c v²` theta theorem, instantiated on `d = −3` (sextic, j = 0, 54000, −12288000) and on the
  `d = −q` Hecke L-functions. For `d = −11 … −163`, either take `a_p = Tr ψ(𝔭)` as a named hypothesis
  (`ApFormula_q`, as `BSD17CoeffHecke.aN_W17_eq_of` did before `ApFormula17` was proved), or open a research-scale
  CM track.

## 1. Classification table

### 1.1 The 13 j-invariants

`D = f² d_K` is the discriminant of the CM order. `h(D) = 1` was *checked* by reduced forms (`cm_table.py`).
Base curve means least conductor in its twist class.

| j | D | d_K | f | base curve (Cremona) | minimal model `[a1,a2,a3,a4,a6]` | Δ_min | N | ε (root number of base) |
|---|---|---|---|---|---|---|---|---|
| 0 | −3 | −3 | 1 | 27a3 ¹ | [0,0,1,0,0] | −3³ | 27 | +1 |
| 54000 | −12 | −3 | 2 | 36a2 ² | [0,0,0,−15,22] | 2⁸3³ | 36 | +1 |
| −12288000 | −27 | −3 | 3 | 27a4 ² | [0,0,1,−30,63] | −3⁵ | 27 | +1 |
| 1728 | −4 | −4 | 1 | 32a2 ¹ (= `CF.W32`) | [0,0,0,−1,0] | 2⁶ | 32 | +1 |
| 287496 | −16 | −4 | 2 | 32a3 ² | [0,0,0,−11,−14] | 2⁹ | 32 | +1 |
| −3375 | −7 | −7 | 1 | 49a1 ¹ | [1,−1,0,−2,−1] | −7³ | 49 | +1 |
| 16581375 | −28 | −7 | 2 | 49a2 ¹ | [1,−1,0,−37,−78] | 7³ | 49 | +1 |
| 8000 | −8 | −8 | 1 | 256a1 ² | [0,1,0,−3,1] | 2⁹ | 256 | −1 |
| −32768 | −11 | −11 | 1 | 121b1 ² | [0,−1,1,−7,10] | −11³ | 121 | −1 |
| −884736 | −19 | −19 | 1 | 361a1 ¹ | [0,0,1,−38,90] | −19³ | 361 | −1 |
| −884736000 | −43 | −43 | 1 | 1849a1 ² | [0,0,1,−860,9707] | −43³ | 1849 | −1 |
| −147197952000 | −67 | −67 | 1 | 4489a1 ² | [0,0,1,−7370,243528] | −67³ | 4489 | −1 |
| −262537412640768000 | −163 | −163 | 1 | 26569a1 ² | [0,0,1,−2174420,1234136692] | −163³ | 26569 | −1 |

¹ Label recalled from Cremona's tables: *cited, unchecked* (the LMFDB rate-limited my lookups; 32a2 is the repo's
`W32`). ² Label confirmed against the LMFDB API (`ec_curvedata`, by `cm` and conductor).

The rest of each row is *checked* in `cm_table.py`:

- `j(W)` exactly;
- minimality (Kraus / Laska–Kraus–Connell);
- `N` and `ε` from a numerical functional equation `Φ(−u) = ε e^{2u} Φ(u)`, with
  `Φ(u) = Σ aₙ e^{−2πn eᵘ/√N}` and the defect below `10⁻⁸`, `N` scanned over all admissible exponents;
- `a_p = 0` at every good inert `p < 1500`, and `a_p = Tr ψ(𝔭)` at every good split `p < 1500`, with ψ as in §1.2;
- the coefficient identity `aₙ(W) = Σ_{N𝔞 = n} ψ(𝔞)` for every `n ≤ 400`, exactly in `O_K`.

The prompt's guess "−3375: order of disc −28?" is not right. −3375 is the maximal order of `ℚ(√−7)`; the order of
discriminant −28 has `j = 16581375 = 255³`.

The non-maximal orders (`D = −12, −16, −27, −28`) give curves isogenous over ℚ to an `O_K`-curve:

| order curve | isogenous to | isogeny degree |
|---|---|---|
| 36a2 | 36a1 (`y² = x³ + 1`) | 2 |
| 27a4 | 27a3 | 3 |
| 32a3 | 32a2 | 2 |
| 49a2 | 49a1 | 2 |

So each has the same `L`-function and the same Hecke character (*checked*: identical `a_p`, and the same ψ passes
the test).

### 1.2 Hecke characters (conductor 𝔣, infinity type)

Every ψ below has **infinity type `α ↦ α`** (weight 2): `ψ((α)) = χ(α)·α` for `α` prime to 𝔣, where χ is a
character of `(O_K/𝔣)^×` with `χ(η) = η^{−1}` on units, so that the value does not depend on the generator. Always
`N(E) = |d_K|·N(𝔣)` (*checked* for the 13 base curves and for the small twists of §3).

| field | base curve(s) | 𝔣 | `ψ((π))` for π prime to 𝔣 (checked, p < 1500) |
|---|---|---|---|
| `ℚ(i)` | 32a2, 32a3 | `(2 + 2i)`, N𝔣 = 8 | the associate of π with `π ≡ 1 mod (2 + 2i)` (b even, a + b ≡ 1 mod 4). This is Gauss's `a_p = 2a`, the repo's "primary" |
| `ℚ(√−3)` | 27a3, 27a4 | `(3)`, N𝔣 = 9 | the associate `≡ 1 (mod 3)` |
| `ℚ(√−3)` | 36a1, 36a2 | `(2√−3)`, N𝔣 = 12 | `−conj((4/P)₆)·P`, with `P ≡ 2 (mod 3)` the primary associate. This is Ireland–Rosen's formula at `D = 1` (§3) |
| `ℚ(√−7)` | 49a1, 49a2 | `(√−7)` | `(u/2 ∣ 7)·π` |
| `ℚ(√−q)`, q = 11, 19, 43, 67, 163 | 121b1, 361a1, 1849a1, 4489a1, 26569a1 | `(√−q)` | `(u/2 ∣ q)·π`, π = `(u + v√−q)/2` |
| `ℚ(√−2)` | 256a1 | `(4√−2) = (√−2)⁵`, N𝔣 = 32 | `ε(π)·π` with π = `x + y√−2`: `ε = (−2/x)` if `4 ∣ y`, and `ε = −(−2/x)` otherwise. Fitted on `(x mod 8, y mod 4)` with 0 conflicts; multiplicativity follows from the `n ≤ 400` coefficient check |

For the six `d = −q` fields (`q ≡ 3 mod 4` prime) the rule is uniform, with sign +1 in all six cases (*checked*).
`π ≡ u/2 (mod √−q)`, so χ is the Legendre symbol of `(O/√−q)^× = 𝔽_q^×`, which is odd because `(−1/q) = −1`. It is
the only real choice, since `ψ(𝔭̄) = conj ψ(𝔭)` forces χ to be real. These are Gross's curves `A(q)` (*cited,
unchecked*: Gross, LNM 776). The root number is `+1` for `q = 7` and `−1` for the others (*checked*, FE).

### 1.3 Twist families over ℚ

| j | family (all E/ℚ with this j) | parameter | Hecke character of the member |
|---|---|---|---|
| 1728 | `y² = x³ − Dx` (quartic twists) | `D ∈ ℚ^×/ℚ^×⁴`, D fourth-power-free in ℤ | `ψ_D((π)) = conj((D/π)₄)·π`, π ≡ 1 mod (2+2i) (§3) |
| 0 | `y² = x³ + D` (sextic twists) | `D ∈ ℚ^×/ℚ^×⁶`, D sixth-power-free | `ψ_D((π)) = −conj((4D/π)₆)·π`, π ≡ 2 mod 3 (§3) |
| any other of the 11 | `E^{(D)}`, quadratic twists of the base | `D` squarefree, `D ≠ 1` (`E^{(D)} ≅ E^{(D')}` iff `D/D' ∈ ℚ^×²`) | `ψ·(χ_D∘N_{K/ℚ})` |

j = 54000, −12288000, 287496 and 16581375 are also quadratic-twist families. In the table they sit under their own j,
with base curves 36a2, 27a4, 32a3 and 49a2.

## 2. What carries over from ℤ[i]

### 2.1 How `j = 1728` was done (repo survey)

| layer | files | ℤ[i]-specific? |
|---|---|---|
| coefficients `a_p` | `BSDGauss*`: Jacobsthal gives `a_p² + B² = 4p`; mod-8 sign; uniqueness of `p = a² + b²` (`two_sq_unique`) | yes: Jacobsthal sums are binomial-curve sums |
| `aₙ` = theta coefficients | `BSDThetaCoeff` (764 lines): Hecke relations for `P(m) = Σ_{primary α, Nα = m} Re α`, by hand, Euclid's lemma in ℤ | the structure is generic; units `{±1, ±i}` and "primary" are specific |
| theta transformation | `CxBSDTh1–8`: `F(y) = θ_A(8y)Ψ₁(2y)` is a product of two 1-D thetas, because for 32a2 the weight factors (`(−1)^c a`) | the factorisation is specific; the 1-D transformations (`theta_u`, `theta_u_odd`, `τ(χ₄) = 2i`) are generic |
| twisted lattices | `CxBSDpFt.LatP_transform`, `CxBSDnFour1.LatGN_transform` (any χ mod odd M, weight table on `(ℤ/4M)²`), `CxBSD41Cls*` (residue-class Poisson, any modulus) | the form `a² + b²` and weight `a` are hard-wired; the modulus and character are generic, with the finite Fourier identity as a **hypothesis** `hR` |
| Mellin | `BSDMellinCx1–3`, `BSDpMellin1–3`, `BSDnCont` | generic in table `c`, scale, sign ε |
| `Re w > 3/2` | `GRHp3EulerMellin.LamP_eqL` (any table with the divisor bound `HBd`), `BSDSharp` (Hasse, every integral model) | generic |
| bridge | `Audit/BridgeBSDnL`, `BridgeBSDnTheta` | template |
| quartic twist 17 | `BSD17Coeff*` (quartic reciprocity for 17 via quartic Gauss/Jacobi sums, `ap_W17_pin`), `CxBSD17*` (mod-68 Fourier by computation) | per-D; 7.4 kloc for one curve |
| quadratic twist families | `BSDpCx` (every odd p), `BSDnTheta3` (pq), `BSDkTheta` (∏ primes ≡ 3 mod 8), `BSDe*` (2p, 2pq) | generic CRT layer (`crtN`, `rhatK`) |

The remark about `Spectral/CEisenstein*` matters for j = 0. Those files (`ℤ[ω]`, cubic residue character, cubic
Gauss and Jacobi sums, cubic reciprocity) depend on `Classical.choice`, through mathlib's `QuadraticAlgebra`,
`ZMod` and `MulChar`. So they cannot be imported into the choice-free tier. They are a correct blueprint (an
oracle port of Rocq files) for a choice-free rewrite.

### 2.2 The generic theta theorem (component G1)

Coordinates: `α = (u + v√d)/2 ∈ O_K` iff `u ≡ v d (mod 2)`. `N α = (u² + |d| v²)/4`.

For a character χ mod 𝔣 with `χ(η)η = 1` on units (`w = #O_K^×`):

    θ_χ(τ) = (1/w) Σ_{α ∈ O_K} χ(α) α q^{N α} = Σ_n aₙ qⁿ ,

and `aₙ` is real. For `d ≠ −3, −4` the character χ is ±1-valued, so

    aₙ = (1/w) Σ_{u ≡ vd (2), u² + |d|v² = 4n} χ(α) · u/2 ,

a lattice sum over `ℤ²` with the **diagonal** form `u² + |d|v²`, weight `u`, and a table `T(u mod M, v mod M)`, where
`M` is a multiple of `2|d|·N𝔣` and the table includes the parity condition. For `d = −3, −4` the values of χ are
units, and `Re(χ(α)α)` mixes `u` and `|d|v`, so a second sum with weight `v` appears (ℤ[i] avoided this with the
`(a, b) ↦ (b, −a)` symmetry; for `d = −3` both are needed).

Split by residue classes: `Σ_{r,s mod M} T(r, s)·[Σ_{u≡r} u e^{−πtu²}]·[Σ_{v≡s} e^{−π|d|tv²}]`. Each bracket has
the residue-class transformation already in the tower (odd-weight and even). Recombining gives a sum over the dual
lattice weighted by the 2-D finite Fourier transform `T̂(k, l)`. The FE `Φ(−u) = ε e^{2u} Φ(u)` at scale
`√N = √(|d| N𝔣)` holds as soon as

    (hR)  T̂ = λ · T*      (T* the dual table: χ̄ evaluated on the dual-lattice point, zero off it),

with `|λ|` and `ε` fixed by `|d|`, `N𝔣` and the Gauss sum of χ. This is literally `Cx.LatGN_transform` with
`a² + b²` replaced by `a² + c b²`: the existing proof never uses `c = 1` except in the Gaussian rescaling and the
`(1 + i)` rotation (`BSDnTheta1.rotN_*`). So **G1 is "LatGN for `u² + c v²`, weights `u` and `v`"**.

Per character, (hR) is discharged as follows:
- `d = −q`: `T(u, v) = (u/q)·[u ≡ v (2)]` up to the mod-4 bookkeeping, so `T̂` factors as the quadratic Gauss sum
  `τ_q` (`τ_q² = −q`; `BSDnGauss1` has the composite version) times a mod-4 computation. This is **uniform in q**,
  so one theorem covers 49a1, 121b1, 361a1, 1849a1, 4489a1, 26569a1 at once. Do not use the fixed-modulus
  `decide +kernel` route of `CxBSD41Four*`: `(4·163)²` table entries is too many.
- `d = −8`, `𝔣 = (√−2)⁵`: a fixed table mod 32. A kernel `decide` is fine.
- `d = −4` (quartic χ) and `d = −3` (sextic χ): for one fixed D, a kernel check as in `fourier17`. For the family,
  a generic lemma "the Fourier transform of a primitive character of `(O_K/𝔣)^×` is `g(χ)·χ̄`", which is
  elementary (orthogonality plus primitivity), plus primitivity of each `ψ_D` via CRT over prime-power pieces.

**G1 does not need Poisson summation in two dimensions, theta functions of non-diagonal forms, or modular-group
theory.** It also does not need the Euler product: the Mellin side takes the table as given.

### 2.3 The Mellin and twist steps (G2)

`BSDpMellin1–3` / `BSDnCont` are generic in the scale (`log` of the conductor's square root) and in the table
`c` with `|c(m+1)| ≤ B(m+1)`. `GRHp3EulerMellin` extends `Λ = (√N/2π)^w Γ(w) Σ cₙ n^{−w}` to every `Re w > 3/2`
for tables with the divisor bound (`BSDSharp.aN_pow_le` holds for `BSD.an` of every integral model). The bridge
`F = BSD.L W` on `Re s > 3/2` is a copy of `BridgeBSDnL.FPQ_eq_L`. `GRHp3EulerNZ.Lsharp_ne` (`L ≠ 0` on
`Re s > 3/2` via the Euler product) is also generic. It is not needed for continuation, but it is what the
"order of vanishing" half of BSD uses. **So G2 is about 0.3–0.6 kloc of glue per family, at low risk.**

### 2.4 The per-field arithmetic: `aₙ(E) = θ_χ` coefficients (the hard part)

This has two layers.

**(a) From `a_p` to `aₙ` (generic, G3).** Given `a_p = Tr ψ(𝔭)` at split p, `a_p = 0` at inert p (`a_{p²} = −p`)
and `a_p = 0` at bad p, the Hecke relations for `P(m) = Σ_{Nα = m} w(α)` give `aₙ = P(n)`.
`BSDThetaCoeff`/`BSD17CoeffHecke` did this by hand for ℤ[i]. The only arithmetic input is Euclid's lemma for prime
elements, `π ∣ αβ ⇒ π ∣ α ∨ π ∣ β`, plus the unit group:
- for `d = −3, −4, −7, −8, −11`, `O_K` is norm-Euclidean, and one parametrised division-with-remainder lemma
  suffices;
- for `d = −19, −43, −67, −163`, `O_K` is a PID but not Euclidean. Euclid's lemma needs a Dedekind–Hasse
  argument: for `x ∈ K∖O_K` there is `s ∈ {1, 2}` (−19), and suitable small `s` for the others, with
  `N(sx − t) < 1` (*cited, unchecked*: Wilson 1973 for −19; the others are finite verifications per field).

The general-field version of G3 is about 1.5–2.5 kloc, plus 0.2–0.8 kloc per non-Euclidean field.

**(b) `a_p = Tr ψ(𝔭)` at every split p (per field).** There is a uniform reduction:

1. `a_p ≡ A_p (mod p)` with `A_p = [x^{p−1}] f(x)^{(p−1)/2}` for `y² = f(x)`, by Euler's criterion and
   `Σ_x x^k ≡ −[p−1 ∣ k]`. This is elementary and the same for every curve. The repo already used it for 17
   (`ap_W17_cong`).
2. `|a_p| ≤ 2√p` (Hasse, `BSDSharp`, choice-free) and `|Tr ψ(𝔭)| ≤ 2√p`, so for `p ≥ 17` the congruence
   `Tr ψ(𝔭) ≡ A_p (mod p)` **determines** `a_p` (*checked*, `hasse.py`, all 13 base curves, `p < 600`). Primes
   below 17 are finitely many kernel checks.
3. So the whole per-field content is **the congruence `A_p ≡ Tr ψ(𝔭) (mod p)` for split p, and `A_p ≡ 0` for
   inert p.** Since `ψ(𝔭) ∈ 𝔭`, this says `A_p ≡ ψ(𝔭̄) (mod 𝔭)`.

What step 3 costs, by j:

| j | `A_p` | proof of the congruence | status |
|---|---|---|---|
| 1728, quartic twists | one binomial, `binom(m, m/2)·(−D)^{m/2}` (0 at p ≡ 3 mod 4) | Gauss's binomial congruence plus the quartic residue symbol of D; the latter needs **quartic reciprocity** in general (repo: only for 17, `BSD17CoeffRecip`). Supplements for `i`, `1 + i`. | elementary, ~70% in repo |
| 287496 | from 1728 | 2-isogeny 32a3 → 32a2: the identity `Σ χ(x³ + ax² + bx) = Σ χ(x³ − 2ax² + (a² − 4b)x)` (*checked*, 300 random triples; elementary by the descent map) | elementary |
| 0, sextic twists | one binomial (or 0 at p ≡ 2 mod 3) | Jacobi's theorem: `J(χ₃, χ₃) = π` primary (repo, but classical); `a_p = −Tr(conj((4D/π)₆)π)` (Ireland–Rosen ch. 18 Thm 4, *cited*; the formula is *checked*); periodicity of the sextic symbol needs **cubic reciprocity** (repo, classical: `CEisensteinReciprocity`) and the supplements for 2 and `1 − ω` | elementary; needs a choice-free ℤ[ω] |
| 54000 | from 36a1 | 2-isogeny identity, as above | elementary |
| −12288000 | from 27a3 | 3-isogeny 27a4 → 27a3. No two-line character-sum identity is known to me; options: (i) explicit isogeny on `𝔽_p`-points plus the dual isogeny; (ii) the Hasse congruence for 27a4 directly (its `A_p` is not a binomial) | medium risk |
| −3375, 16581375 | sum of ~`p/12` terms (a truncated `₂F₁` at the CM value) | `ℚ(√−7) ⊂ ℚ(ζ₇)`: Jacobi sums of order 7 give `ψ(𝔭)` for `p ≡ 1 (mod 7)` (Stickelberger), but `p ≡ 2, 4 (mod 7)` also split and need `𝔽_{p³}` (Hasse–Davenport). An evaluation of the character sum for this curve is in Williams 1979 / Rajwade (*cited, unchecked*). 49a2 by 2-isogeny | plausible, high risk |
| 8000 | sum | `ℚ(√−2) ⊂ ℚ(ζ₈)`: characters of order 8 on `𝔽_p`. Rajwade, "Arithmetic on curves with complex multiplication by √−2" (1968/69) gives an elementary evaluation for `y² = x³ + 4ax² + 2a²x` (*cited, unchecked*) | plausible, medium-high risk |
| −32768 … −262537412640768000 | sum | Every proof I know uses CM: `√−q` division points (Rishi–Parnami–Rajwade for 19, ~1984), Joux–Morain 1995, Stark 1996, Deuring in general (all *cited, unchecked*). No elementary route known to me | **genuine CM theory** |

What "genuine CM theory" would mean in this repo. The endomorphism `[(1 + √−q)/2]` of `A(q)` is an explicit
rational map of degree `(q + 1)/4` (2, 3, 5, 11, 17, 41), and checking it is a polynomial identity. The missing
theorem is that its reduction at a split p, together with Frobenius, forces `Frob = ψ(𝔭)` in `End(Ẽ)`. Proving
that needs the degree as a positive-definite quadratic form on endomorphisms, and that an inseparable isogeny of
degree p factors through Frobenius. Mathlib has neither; that layer is roughly 10–20 kloc at high risk. The route C
machinery (`HeckeC3*`, `EllMulAlg`) is ℤ[i]-specific and works at the level of torsion values, not of Frobenius on
`Ẽ(𝔽_p)`, so it does not shorten this.

## 3. Twists (*checked* in `twists.py`)

- **Quartic (j = 1728).** For `y² = x³ − Dx` and `p ≡ 1 (mod 4)`, `p ∤ 2D`:
  `a_p = Tr(conj((D/π)₄)·π)`, π ≡ 1 mod (2+2i); and `a_p = 0` for `p ≡ 3 (4)`. *Checked* for all 114
  fourth-power-free `D ∈ [−60, 60]` and 120 primes. (Ireland–Rosen ch. 18 §4 Thm 5, *cited*.) For the theta
  series, `ψ_D = conj((D/·)₄)·ψ₁` is a Hecke character mod `lcm((2+2i), 𝔣((D/·)₄))` only by quartic reciprocity.
  The conductor of `(D/·)₄` divides `(1+i)^k·rad(D)`.
- **Sextic (j = 0).** For `y² = x³ + D` and `p ≡ 1 (mod 3)`, `p ∤ 6D`: `a_p = −Tr(conj((4D/π)₆)·π)`, π ≡ 2 mod 3;
  and `a_p = 0` for `p ≡ 2 (3)`. *Checked* for all 120 sixth-power-free `D ∈ [−60, 60]` and 120 primes.
  (Ireland–Rosen ch. 18 §3 Thm 4, *cited*.)
- **Quadratic.** For each of the 9 base curves with `j ≠ 0, 1728`: `a_p(E^{(D)}) = (D/p)·a_p(E)` and
  `a_p(E^{(D)}) = a_p(E^{(d_K D)})` at every good p, for squarefree `D ∈ [−30, 30]` (*checked*). The second
  identity holds because `χ_{d_K}∘N` is trivial on ideals prime to `d_K`, so **the parameter space is squarefree
  D modulo `{1, d_K}`**. In Lean, the twist step is a single point-count identity: `(D/p)` times the count via the
  substitution `x ↦ Dx`, as `BSDnCoeff.ap_Wpq` already does. On the theta side the weight gets the factor
  `χ_D(Nα) = χ_D((u² + |d|v²)/4)`, and the CRT Fourier lemma generalises `BSDkFour.rhatK` (`v² + w²` → `u² + c v²`;
  for prime `ℓ ∤ c` the transform of `χ_ℓ(u² + c v²)` is `χ_ℓ(−c)·ℓ·χ_ℓ(K² + L²/c)`, an elementary computation of
  the same kind as `rhatP`).
- **Conductors of small twists** (numerical FE, `twists.py (d)`, `|D| ≤ 13`, `N ≤ 60000`). In every computed case
  `N/|d_K| = N(𝔣_D)` is an integer, consistent with `N = |d_K|·N(𝔣)`. Samples:
  - `x³ + D` (D = 1, −1, 2, −3, 5, 7): N = 36, 144, 1728, 972, 2700, 21168;
  - `x³ − Dx` (D = 1, −1, ±2, 3, −3, 5, 13): N = 32, 64, 256, 576, 288, 800, 5408;
  - 49a1: `E^{(−1)} = E^{(7)}` has N = 784, `E^{(−7)}` has N = 49 (= the base), `E^{(−3)}` has N = 441, `E^{(5)}` has
    N = 1225;
  - 256a1: the twists by −1 and ±2 all keep N = 256 (the four classes 256a–d), and by ±3 and ±6, N = 2304;
  - 121b1: `E^{(−11)}` has N = 121, `E^{(−3)}` has N = 1089, `E^{(5)}` has N = 3025.

  Root numbers vary within each family, e.g. `x³ − 2x` has ε = −1 and `x³ + 2x` has ε = +1. So the Mellin glue
  must carry the sign, as `LamP` already does.

## 4. Minimal models (*checked* in `minimal.py`)

`BSD.BirchSwinnertonDyer` asks for a global minimal `W`. The model also matters for `BSD.L` itself: `goodIndicator`
reads `p ∣ W.Δ`. Example: `y² = x³ + 16` is not minimal at 2. Its minimal model is `y² + y = x³` (27a3, good at 2).
`BSD.L` of the naive model drops the good Euler factor at 2 (it gives `a₄ = 0` instead of `−2`).

| family | naive model | minimal? (range) | rule |
|---|---|---|---|
| `y² = x³ − Dx`, D 4th-power-free | `[0,0,0,−D,0]`, `Δ = 2⁶D³` | always, `|D| ≤ 2000` | odd p: `v_p(Δ) ≤ 9 < 12`; at 2, `u = 2` would need `v₂(c₄/16) = v₂(3D) ≥ 4`, impossible since `c₆ = 0 ≢ −1 (4)` |
| `y² = x³ + D`, D 6th-power-free | `[0,0,0,0,D]`, `Δ = −2⁴3³D²` | non-minimal exactly when `v₂(D) = 4` and `D/16 ≡ 1 (mod 4)` (63 values in `|D| ≤ 2000`); then `u = 2`, e.g. `x³ + 16 → y² + y = x³`, `x³ − 432 → 27a1`. **Never** non-minimal at 3 | at 3, `u = 3` needs `v₃(D) = 5`, and then `v₃(c₆/3⁶) = 2`, which Kraus excludes |
| `E^{(D)}`, base E with j ≠ 0, 1728, D squarefree | `y² = x³ − 27c₄D²x − 54c₆D³` | `u = 3·2^e`, `|D| ≤ 400` | e = 1 iff: `D ≡ 1 (4)` for `d = −7` (49a1, 49a2); `D ≢ 3 (4)` for `d = −11, …, −163`; always for `d = −8`. The minimal model is Cremona's reconstruction from `(c₄/u⁴, c₆/u⁶)`, explicit in D per class |

At every bad prime of every minimal model, the point count gives `a_p = 0` (*checked*, 2078 cases). CM curves have
potentially good reduction, so bad reduction is additive. This matches `ψ(𝔭) = 0` for `𝔭 ∣ 𝔣`.

**What Lean needs.** (i) "`v_p(Δ) < 12` ⇒ minimal at p", as in `BSD32.W32_minimal` (`Δ' = u^{−12}Δ`).
(ii) Where `v₂(Δ) ≥ 12` but the model is minimal (e.g. `D = 4D'`, `8D'` in the quartic family, or 32a1 with
`Δ = −2¹²`): the *necessary* direction of Kraus's criterion. An integral model has `c₄ = b₂² − 24b₄` and
`c₆ = −b₂³ + 36b₂b₄ − 216b₆`, so `(c₄/2⁴, c₆/2⁶)` would have to lie in a finite set of residues mod 32. That is a
finite check, about 0.3–0.5 kloc. (iii) For the non-minimal classes, the explicit `VariableChange` and the
reconstructed `W`.

The sufficient direction of Kraus (existence) is not needed, because the minimal `W` is written down explicitly.

## 5. Build list, estimates, order

kloc are Lean lines, extrapolated from:

| repo work | size |
|---|---|
| the W32 chain (`CxBSDTh*`, `BSDMellinCx*`, `BSDThetaGlue`, `BSDThetaCoeff`, `BSDGauss*`) | 5.5 kloc |
| the W17 chain (one quartic curve, fixed modulus) | 7.4 kloc |
| the pq/k CRT layer on top of the p-family | 1.9 kloc |

Risk: L (template exists), M (new but elementary), H (no known elementary proof, or research-scale).

| # | item | gives | kloc | risk | reuses |
|---|---|---|---|---|---|
| G1 | `LatGN` for `u² + c v²`, weights `u` and `v`, (hR) as hypothesis; q-series glue | theta FE for any class-number-1 Hecke theta series | 2.5–4 | M | `CxBSDnFour1`, `CxBSD41Cls*`, `BSDnTheta1–2` |
| G2 | Mellin/sign/bridge glue per family; `Re > 3/2` via `GRHp3EulerMellin`; `F = BSD.L W` | continuation in BSD's form | 0.3–0.6 per family | L | `BSDpMellin*`, `GRHp3EulerMellin`, `BridgeBSDnL` |
| G3 | Hecke relations over a general `O_K` (h = 1): `aₙ = Σ_{N𝔞=n} ψ(𝔞)` from `a_p` | coefficient side, all fields | 1.5–2.5 (+0.3 per Euclidean, +0.5–0.8 per non-Euclidean field) | L–M | `BSDThetaCoeff`, `BSD17CoeffHecke` |
| G4 | Gauss sums of characters of `(O_K/𝔣)^×`: (hR) for primitive χ; CRT for products | (hR) for families | 1–1.5 | M | `BSDnGauss1`, `CxBSDkFour` |
| G5 | minimal-model lemmas: `v_p(Δ) < 12`, Kraus necessary at 2 (finite), explicit models per class | `IsMinimalModel` for all families | 0.5–1 | L | `BSD32.W32_minimal` |
| Q1 | quartic reciprocity, choice-free, general primary π, λ, plus supplements for `i`, `1+i` | `ψ_D` is a Hecke character for every D | 3–5 | M | `BSD17CoeffGauss/Jac/Recip` (generalise 17 to symbolic q) |
| Q2 | `a_p(x³ − Dx) = Tr(conj((D/π)₄)π)` for all D (Jacobsthal mod p plus pinning) | j = 1728, all curves | 1–1.5 | L | `ap_W17_cong`, `ap_W17_pin`, `BSDGaussMain` |
| Q3 | 2-isogeny point-count identity (elementary) | j = 287496, 54000, 16581375 from their isogenous `O_K`-curves | 0.4–0.8 | M | — |
| S1 | choice-free `ℤ[ω]`: arithmetic, primary associates, cubic/sextic symbols, cubic Jacobi sum = π | j = 0 base | 2–3 | M | blueprint `Spectral/CEisenstein*` (classical) |
| S2 | cubic reciprocity choice-free, plus supplements for 2 and `1 − ω`; sextic symbol periodic | `ψ_D` Hecke for every D | 2.5–4 | M | blueprint `CEisensteinReciprocity` |
| S3 | `a_p(x³ + D) = −Tr(conj((4D/π)₆)π)` | j = 0, all curves | 1–1.5 | M | S1, pinning |
| S4 | 3-isogeny 27a4 → 27a3 point counts (or a direct Hasse congruence) | j = −12288000 | 0.8–1.5 | M–H | — |
| T1 | theta side for `d = −q` (q = 7, …, 163), uniform: (hR) = quadratic Gauss sum mod q | `L(ψ_q, s)` entire, FE, all six fields | 0.8–1.5 (after G1) | L–M | `BSDnGauss1`, `CxGaussSum` |
| T2 | quadratic-twist layer for `d = −q`, `−8`: weight `χ_D(Nα)`, CRT Fourier for `u² + c v²` | all twists, theta side | 1–2 | M | `CxBSDkFour.rhatK` |
| T3 | `d = −8`: theta side (fixed table mod 32, kernel) | `L(ψ_{−8}, s)` | 0.5–1 | L | G1 |
| A8 | `d = −8` identification (Rajwade-type order-8 character sums, if the cited proof holds up) | j = 8000 unconditional | 3–6 | H | — |
| A7 | `d = −7` identification (Jacobi sums of order 7, Hasse–Davenport) | j = −3375, 16581375 unconditional | 5–10 | H | — |
| AC | CM theory for `d = −11, …, −163` (Frobenius = ψ(𝔭) via explicit endomorphism, isogeny degrees, inseparable factorisation) | the last five j unconditional | 10–20 | H (research-scale) | — |

**What `GRHp3*`/`LamWp` already give.** These are generic in the table:
- the Mellin identity on all of `Re w > 3/2` (`LamP_eqL`, needed for BSD's `3/2 < Re s` clause);
- `Λ ≠ 0` off the strip `1/2 ≤ Re w ≤ 3/2` (`LamWp_ne_right/left`);
- the line statements `LamWp_line_reG/imG`, Λ real on the critical line.

They do not give the theta FE or any coefficient identity. The `LamWp` objects are specific to the `E_p` scale, but
the proofs depend only on `cP` through `HBd`, and `HBd` holds for every curve (`BSDSharp`).

### Recommended order

1. **Q2 + Q1 + G5 (j = 1728, all quartic twists), then Q3 for 287496.** Cheapest and highest value: the theta
   infrastructure (`a² + b²`) already exists, and W17 is a complete worked instance. The new mathematics is quartic
   reciprocity in symbolic form, which generalises `BSD17CoeffRecip` from 17 to a variable prime, plus the
   family-wide (hR) via G4. Milestone: `L(y² = x³ − Dx, s)` entire with FE for every fourth-power-free D. That
   subsumes every `E_p`, `E_pq`, `E_k`, `E_2p` file and the curves 17 and 41. About 6–9 kloc.
2. **G1 + T1.** This proves the generic theorem, and at once gives unconditional entire continuation of the Hecke
   L-functions `L(ψ_q, s)` for all six `d = −q` fields. The bridge to `L(A(q), s)` stays conditional on a named
   `ApFormula_q` (the BSD17 pattern before `ap_W17` was proved). About 3.5–5.5 kloc.
3. **S1–S3 (+ S4, Q3) for j = 0, 54000, −12288000**, all sextic twists, on G1 with `c = 3` and the `v` weight. About
   8–12 kloc.
4. **T2, T3 + G3 in general**: quadratic twists of every base curve, conditional on `ApFormula` for `d = −7, −8,
   −11 … −163`. About 3–5 kloc.
5. **A8, then A7**, if the cited elementary evaluations survive a careful read. **AC** only as a separate research
   track. Otherwise, state the final theorem as "every CM curve over ℚ, unconditionally for j ∈ {0, 1728, 54000,
   −12288000, 287496} and conditionally on `ApFormula_d` for the other eight j".

Total for the unconditional part (items 1–3) plus the conditional rest (2, 4): roughly **20–30 kloc**. Full
unconditional coverage adds A7, A8 and AC, roughly another **20–35 kloc at high risk**.

### Main risks

1. **Deuring for `d = −11 … −163`** (and in practice −7, −8) has no elementary proof known to me. This is the one
   item that can block "every CM curve" unconditionally.
2. **The choice-free `ℤ[ω]` and reciprocity laws.** The repo's versions are classical (`Classical.choice` via
   mathlib's `ZMod`/`MulChar`/`QuadraticAlgebra`). The rewrite is large but routine; the ℤ[i] precedent took about
   3 kloc for quartic reciprocity at one prime.
3. **Family-wide (hR).** Fixed-modulus kernel checks do not scale: `(4·163)²` entries, or one modulus per D. G4
   (Gauss sums of primitive characters of `(O_K/𝔣)^×`) must be proved generically, and primitivity of `ψ_D` must be
   tracked through CRT. The 2- and 3-parts (wild conductors such as `(1+i)^k`, `(√−3)^k`) are fiddly.
4. **Euclid's lemma for the non-Euclidean PIDs** (−19, −43, −67, −163): Dedekind–Hasse verifications. They are
   finite, but each needs a careful geometric covering argument.
5. **3-isogeny for j = −12288000.** There is no two-line character-sum identity. Either a real isogeny argument on
   `𝔽_p`-points, or a direct congruence.
6. **Minimal models at 2.** Kraus's necessary direction must be done as a finite residue computation without
   mathlib's `ZMod` field lemmas.

## 6. Scripts and outputs

`scripts/explore/cm/`. Pure Python 3, exact integers, no network:

| script | what | run |
|---|---|---|
| `ec.py` | invariants, exact `#Ẽ(𝔽_p)` (`BSD.pointCount`), `aₙ` by `BSD.apk`, Kraus / global minimal model, numerical FE | library |
| `cmfield.py` | the 9 orders in `(u, v)` coordinates, prime elements, primary associates, quartic/sextic residue symbols mod π | library |
| `cm_table.py` | §1: the 13 rows, conductor and sign by FE, ψ checked at `p < PMAX`, coefficients `n ≤ 400` | `python3 cm_table.py 1500` (5 s) |
| `twists.py` | §3: quartic, sextic and quadratic twist formulas, the 2-isogeny identity, conductors of small twists | `python3 twists.py` (40 s) |
| `minimal.py` | §4: minimal-model rules for the three families | `python3 minimal.py 2000` (1 min) |
| `hasse.py` | §2.4: `a_p ≡ A_p (mod p)` and Hasse pinning | `python3 hasse.py 600` (~5 min) |

Recorded outputs (2026-12-07):

- `cm_table.py 1500`:
  - fitted signs: `s_q = 1` for q = 7, 11, 19, 43, 67, 163;
  - the `d = −8` table: 16 classes, 0 conflicts;
  - the 13 rows of §1.1, with 112–125 split and 113–126 inert primes checked per curve;
  - the coefficient check `n ≤ 400`: ok for all 13.
- `twists.py`:
  - quartic: 114 values of D, 13436 `(D, p)` checks;
  - sextic: 120 values of D, 14068 checks;
  - quadratic twists: 22607 checks;
  - 2-isogeny identity: 300 random triples;
  - conductors as in §3.
- `minimal.py 2000`:
  - quartic: no non-minimal D;
  - sextic: 63 non-minimal D, all with `v₂(D) = 4`, `D/16 ≡ 1, 5 (mod 8)`, rule exact;
  - quadratic: `u` is a function of the class of D, with the rule of §4;
  - 2078 bad-prime checks, all `a_p = 0`.
- `hasse.py 600`:
  - (1) ok at 106–107 primes per curve;
  - (2) pinned at 102–103 primes per curve;
  - `A_p` has 0–1 terms for j = 0 and 1728, and up to 17 terms (`≈ p/12`) for the others, for `p < 200`.

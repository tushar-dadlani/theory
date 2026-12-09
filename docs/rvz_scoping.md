# Scoping: `L(E_p, 1) = 0` exactly for `x³ + y³ = p`, `p ≡ 1 (mod 9)`, via Rodriguez Villegas–Zagier

**Target.** `L(E_p, 1) = 0` exactly for `p = 19, 37, 127, 163, 271, 379, 397, 433`. This is the last input to
unconditional rank-2 BSD for these curves:
- rank 2 is done: `Audit/BridgeBSDCubeR2.rank_two_E<p>_uncond`;
- `Λ″(1) ≠ 0` and the conditional BSD statement are done: `Audit/BridgeBSDCubeR2An`, `BSD_E<p>_of_zero (hz : LZero W)`.
  That module is not in this worktree's snapshot (`a29d1bdb`); the names are as reported by the caller.

Scripts: `scripts/explore/rvz/` (`rvzlib.py`, `rvz_reproduce.py`, `rvz_modl_cert.py`, `rvz_newton.py`, and their
`.out` files). Everything runs with `python3 -I` in under a minute.

---

## 0. Verdict

- **The RVZ formula is reproduced** to 13–15 digits for every prime `p ≡ 1 (mod 9)` below 500, in the rank-0 cases
  (73, 109, 181, 199, 307, 487) and the rank-2 cases alike. It is reproduced in four equivalent exact forms (§1.3).
  - The old probe (`cubesum/rvz_probe.py`) failed because the normalisation contains the factor `3^{(p−1)/3}`. That
    factor is a non-trivial cube root of unity mod `p` and varies with `p`. The probe's search family did not
    contain it (§1.4).
- **Recommended route: "T", a torsion-point form of the Hecke–Damerell route (c).** It needs neither the full
  RVZ theorem, nor Shimura reciprocity, nor Waldspurger. It rests on one new identity, derived here and checked to
  `10⁻¹³`:

  > `S_p = 2·T_p / (3·p^{2/3})`, `T_p = Σ_{x ∈ (O/p)^*} χ(x) / (X(x·P₁) − 12)`.

  Here `P₁` is a primitive `p`-torsion point of `E₁ : Y² = X³ − 432` (that is, `x³ + y³ = 1`), `O = ℤ[ω]` acts by
  complex multiplication, and `(12, −36)` is the real 3-torsion point. From this identity:
  - Galois theory, using only the fact that Galois commutes with the CM action, gives `T_p³ ∈ ℚ`. No reciprocity
    law is needed (§4, T3).
  - An explicit integral model gives `5184·T_p³ ∈ ℤ` (T4).
  - So `17496·p²·S_p³ ∈ ℤ`. Either a crude rigorous bound `|L(E_p,1)| < 9Ω_p/(17496p²)^{1/3}` (`≈ 1.4·10⁻³` at
    `p = 433`), or a mod-ℓ finite-field certificate, then pins `S_p = 0`.
  - **The mod-ℓ certificate already runs in Python for all eight primes.** In `F_ℓ`, `T ≡ 0` for every
    `S_p = 0` prime, and `T³ ≡ (27/8)p²S_p³` at every rank-0 prime (`rvz_modl_cert.out`).
- **Cost:** about 8–15 kloc in total. Most of it is generic in `p`; per-prime certificates are about 50 lines each.
- **Risk:** M. This compares with the 10–25 kloc at risk H estimated for B5 in `cubesum_scoping.md`.
- **Hardest lemma:** T1, the analytic identity `Λ_p(1) = κ·T_p`. More precisely, its core T1a: the
  Hecke-regularised weight-one Eisenstein value `E₁*(z) = ζ(z) − (π/A)·z̄`, which is the only conditionally
  convergent step.
- **Largest missing infrastructure:** T4a. Mathlib has no theorem "x-coordinates of n-torsion points are roots of
  ψₙ".

---

## 1. The exact statement

**Source.** F. Rodriguez Villegas, D. Zagier, "Which primes are sums of two cubes?", CMS Conf. Proc. 15 (1995)
295–306, MPI preprint 95-61 (archive.mpim-bonn.mpg.de/4067). The PDF is a scan with an OCR text layer, extracted
here with zlib. Formulas are partly garbled in the OCR. Where that matters, §1.3 gives an independently derived,
numerically verified equivalent.

### 1.1 Setup and normalisation (RVZ §2, verified)

- `K = ℚ(ω)`, `O = ℤ[ω]`, `ω = e^{2πi/3}`.
- `E₁ : x³ + y³ = 1` (27a) has `L(E₁, s) = L(ψ, s)`, where `ψ((α)) = α` for `α ≡ 1 (mod 3)`.
- Fix `p ≡ 1 (mod 3)` and `w₀`, a cube root of unity mod `p`. This fixes `π = (p, ω − w₀)`.
  - `χ(u) = ω^j`, where `w₀^j ≡ (u mod π / ū mod π)^{(p−1)/3}`. This is the cubic, anticyclotomic character of
    `A = (O/p)^*/(ℤ/p)^*`, which is cyclic of order `p − 1`.
  - `L(E_p, s) = L(ψχ^{±1}, s)` and `L(E_{p²}, s)` is the other one. The sign of the functional equation is `+1`
    iff `p ≡ 1 (mod 9)`. The conductor is `27p²`.
- **Normalisation:** `L(E_p, 1) = 9·S_p·Ω_p`, with `Ω_p = Ω₁/p^{1/3}` and `Ω₁ = Γ(1/3)³/(2π√3) = 1.76663875…`.
  - `S_p ∈ ℤ`. BSD predicts `c₃c_p = 9` and `S_p = |Sha|`.
  - Checked: `Ω_p·p^{1/3}/Ω₁ = 1` to `10⁻¹⁶` (cslib `real_period`).
  - `L/Ω_p = 9S_p` with `S_p ∈ {0, 1}` for `p < 500`. This matches `family.json`'s `9t_p²`, `t_p = √S_p`.
- RVZ's table of zeros below 2000 (`S_p = 0`: 19, 37, 127, 163, 271, 379, 397, 433, 523, …) agrees with ours.

### 1.2 RVZ's three answers

1. **Theorem 1 (trace).** `Tr_{H₃p/K}(α′_p) = p^{1/3}·Σ_{u∈A} χ(u)·μ_p(u) = 27·S_p`.
   - `μ_p(u)` are values of a weight-0 quotient of the weight-one theta series at the `p − 1` CM points
     `{pδ, (δ − k)/p}` (the `T_p`-orbit). They are conjugate algebraic integers in the ring class field `H₃p`.
   - Proof (sketched in RVZ): Hecke's Eisenstein-series formula for `L(ψχ, 1)` (ref. [4] = Rodriguez Villegas,
     Invent. Math. 1991) plus **Shimura reciprocity**.
2. **Theorem 2 (square root).** `Tr(λ_p-type units) = √−3·R_p` and `S_p = R_p²`.
   - The `λ_p` are η-quotients at CM points of discriminant `−3p²`.
   - Proof: Theorem 1 plus the factorisation formula of RVZ 1993, "Square roots of central values of Hecke
     L-series", and a 24th-root-of-unity chase.
3. **Third answer (recursion).**
   - Define `a₀ = 1`, `a₁ = −3t²` and
     `a_{n+1} = −(1 − 8t³)a_n′ − (16n + 3)t²a_n − 4n(2n − 1)t·a_{n−1}`.
   - Set `B_k = a_{3k}(0)`: `1, −2, −152, −6848, −8103296, …`, which matches the RVZ table.
   - Then `p | B_{(p−1)/9} ⟺ S_p = 0`.
   - Proof: a congruence between `L(ψχ, 1)` and `L(ψ^{2k−1}, k)`, `k − 1 = 2(p − 1)/3`, from the **Manin–Vishik /
     Katz p-adic L-function**. Then `L_{3n+1} = A_n = B_n²` by the methods of RVZ 1993.
   - **Proposition 2:** `|S_p| < 0.61·p^{5/6}·log p`, so `S_p` is determined by its value mod `p`.

### 1.3 What was reproduced (`rvz_reproduce.out`)

All four forms are exact identities. Each is derived in §2 and verified for all 14 primes `p ≡ 1 (mod 9)` below 500.

| form | statement | terms | max error |
|---|---|---|---|
| **(H) Hecke–Damerell** | `L(E_p,1) = (1/3p)·Σ_{x∈(O/p)^*} χ(x)·E₁*(x̃/3p)`, with `x̃ ≡ x (mod p)`, `x̃ ≡ 1 (mod 3)`, and `E₁*(z) = ζ(z; O) − (2π/√3)·z̄` | `(p−1)²` | `1.4·10⁻¹⁴` |
| **(R) ring class (RVZ Thm 1 shape)** | `27·S_p = p^{1/3}·Σ_{u∈A} χ(u)μ_p(u)`, with `μ_p(1) = Θ(pω)/Θ(ω)` and `μ_p(ω−k) = Θ((ω−k)/p)/(p·Θ(ω))` | `p − 1` | `1.4·10⁻¹⁴` |
| **(T) torsion** | `S_p = 2T_p/(3p^{2/3})`, with `T_p = Σ_{x∈(O/p)^*} χ(x)/(X(x·P₁) − 12)` on `Y² = X³ − 432` | `(p−1)²` | `1.4·10⁻¹³` |
| **(C) congruence** | `27·S_p ≡ −3^{(p−1)/3}·((p−1)/3)!²·B²_{(p−1)/9} (mod p)` | — | exact |

Notes on the forms:
- In (R), `Θ(τ) = Σ_{m,n} q^{m²+mn+n²}` is the theta series of the A₂ lattice. It is the weight-one Eisenstein
  series of level 3.
- A by-product of (R): `π·Θ(ω)/√3 = E₁*(1/3; O) = Ω₁`, i.e. `Ω₁` *is* a weight-one Eisenstein value.
- The same Hecke sum with `χ̄` gives `L(E_{p²}, 1)`. Among `p ≡ 1 (mod 9)` below 500 it vanishes at
  `p = 109, 181, 271`.

### 1.4 Why the old probe failed

`rvz_probe.py` used the right recursion. It confirmed the criterion `p | B_{(p−1)/9} ⟺ L = 0` for all 47 primes
`p ≡ 1 (mod 9)` below 2000. It then searched for `B ≡ ±c(p)·√S_p` with `c(p)` in the multiplicative span of
factorials, binomials, `L^iM^j` (where `4p = L² + 27M²`), and **fixed** powers `2^a3^b`. The true normalisation is
(C):
- it contains `3^{(p−1)/3}`, a non-trivial cube root of unity mod `p` that varies with `p`;
- it contains `((p−1)/3)!²` rather than `((p−1)/3)!`;
- it is naturally a statement about `S_p = (√S_p)²` rather than about `√S_p`. The square-root form needs
  `√−3 ∉` the search span.

The OCR shows RVZ's printed form as `S_p ≡ 3^{…}((p−1)/3)!^{…}A_{2(p−1)/9}` with `A_{2k} = B_k²`. The exponent and
constant are garbled; (C) is the version that checks.

---

## 2. Derivation of (H) → (R) → (T) (paper proof; this is the content Lean must formalise)

1. **(H)** is Hecke's trick.
   - `L(ψχ, 1) = Σ_{α ≡ 1 (3)} χ(α)/ᾱ`, summed over the residue classes `x̃ mod 3p`. Use the convention in which
     `L` is real.
   - `Σ_{α ≡ x̃ (3p)} 1/α`, regularised as `lim_{s→0} Σ ᾱ|α|^{−2−2s}`, equals `(1/3p)·E₁*(x̃/3p)`.
   - For a general lattice, `E₁*(z) = ζ(z) − e₂*·z − (π/A)·z̄`.
   - For `O`, `e₂* = 0` by `ω`-symmetry and `A = √3/2`. The quasi-period map is `η(w) = (2π/√3)·w̄` (Legendre's
     relation checks).
   - Numerically, `E₁*(z) = (2π/√3)(z − z̄) + π·cot(πz) + 4π·Σ qⁿ/(1 − qⁿ)·sin(2πnz)`, with `q = e^{2πiω}`.
2. **(H) ⇒ (R)** uses the distribution relation `Σ_{c ∈ Λ′/Λ} E₁*(z + c; Λ) = E₁*(z; Λ′)`.
   - Write `x = t·u` with `t ∈ F_p^*` and `u ∈ A`; then `χ(x) = χ(u)`.
   - The points `x̃/3p` with `t ∈ F_p` form the coset `1/3 + C_u`, where `C_u = ⟨u/p⟩`. The `t = 0` point is
     `x̃ = p`, i.e. `z = 1/3`.
   - Hence `L(E_p,1) = (1/3p)·Σ_{u∈A} χ(u)·E₁*(1/3; O + (u/p)ℤ)`. The `−E₁*(1/3; O)` terms drop out since `Σχ = 0`.
   - The lattices are `(1/p)(ℤ + pωℤ)` and `ℤ + ((ω − k)/p)ℤ`.
   - `E₁*(1/3; ℤ + τℤ) = ζ(1/3) − G₂(τ)/3 = (π/√3)·Θ(τ)` is holomorphic. With homogeneity, this gives (R).
3. **(R) ⇒ (T).**
   - ζ-addition gives `E₁*(a + b) = E₁*(a) + E₁*(b) + ½(℘′(a) − ℘′(b))/(℘(a) − ℘(b))`; the linear parts cancel.
   - Sum over `c ∈ C_u − 0`. The odd terms (`E₁*(c)`, `℘′(c)/(℘(c) − ℘(1/3))`) cancel, leaving
     `E₁*(1/3; Λ_u) = p·E₁*(1/3; O) − (℘′(1/3)/2)·Σ_{c≠0} 1/(℘(c) − ℘(1/3))`.
   - Scale to the lattice `Ω₁O`. Its curve is `y² = 4x³ − 27`, with `℘(1/3) = 3Ω₁²` and `℘′(1/3) = −9Ω₁³`.
   - Set `X = 4℘/Ω₁²`, which gives `Y² = X³ − 432`, the 3-torsion point `(12, −36)`, and
     `L(E_p,1) = (6Ω₁/p)·T_p`.
   - Lean needs neither `Ω₁ = Γ(1/3)³/(2π√3)` nor the value of `g₃(O)`. The scaling constant enters only through
     `κ ≠ 0`.
   - Equivalently, `Σ_{t∈F_p^*} 1/(X(tuP₁) − 12) = −h_u′(12)/h_u(12)`, where `h_u` is the Vélu kernel polynomial of
     `C_u`. Grouping by `χ` gives `T_p = Σ_j ω^j·(G_j′/G_j)(12)` with `G_j = Π_{χ(u)=ω^j} h_u`.

The design point: the distribution relation turns ring-class Eisenstein values, whose algebraicity needs CM theory
or Shimura reciprocity, into ℘-values at `p`-torsion points. Algebraicity of those is elementary (division
polynomials). Since `χ` is a character of the **O-module** structure of `E[p]`, the Galois behaviour of `T_p`
follows from "Galois commutes with `[ω]`" alone.

---

## 3. Routes and what each needs

### (a) The RVZ proof proper

- **Theorem 1:**
  - (H) and (R): the analytic part. The same as T1 below.
  - Algebraicity and integrality of `p^{1/3}μ_p(u)`.
  - The fact that its conjugates are `p^{1/3}χ(u)μ_p(u)`. This is **Shimura reciprocity** for weight-one theta
    quotients at CM points of conductor `p`, i.e. the CM main theorem plus class field theory for `K`. Mathlib has
    neither.
- **Theorem 2** (the square root) is not needed for vanishing. It adds the RVZ 1993 factorisation (half-integral
  weight theta products).
- **Third answer:** needs Katz's 2-variable p-adic L-function (congruence) plus Proposition 2. This is out of reach.
- **Cost:** 25–50 kloc, risk H. Not recommended; route T keeps (H) and (R) and drops everything else.

### (b) Waldspurger, explicit (Cai–Shu–Tian, "Cube sum problem and an explicit Gross–Zagier formula")

- `L(E_p,1)/Ω` is the square of a finite sum of a test vector over CM (Gross) points on a definite quaternion
  algebra. That is attractive as a computation (a Tunnell-type count).
- The proof is the theta correspondence, Siegel–Weil and local period computations: more than 50 kloc, risk H.
  **Not viable.** The formula was not reproduced here.

### (c) Finite exact routes

- **(c1) Modular symbols / Manin.**
  - `(1 + ℓ − a_ℓ)·L(f,1) ∈` period lattice of `f`. This needs:
    - modularity of `f_p` on all of `Γ₀(27p²)` (the repo has only the Fricke functional equation);
    - identification of the period lattice with `Ω_p·(lattice)`, i.e. a modular parametrisation and the Manin
      constant;
    - or explicit generators of `Γ₀(N)`.
  - `[SL₂ℤ : Γ₀(27p²)]` is about 13 700 for `p = 19` and about 6.7·10⁶ for `p = 433`.
  - The n = 41 template (`BSD41Kappa`: Eichler cusp values in `ℤ[i]·Φ` by a `T`/Fricke Euclid descent) works for
    **Dirichlet** twists of a fixed small-level CM form. `E_p` is an **anticyclotomic** twist (`χ(ᾱ) = χ(α)⁻¹`).
    Its Birch-type terms are the Eisenstein–Kronecker numbers `E₁*(x/3p)`, which have degree about `p²`, not
    elements of `ℤ[ω]Φ`. **Not viable.**
- **(c2) Rankin–Selberg product.**
  - `L(E_p,1)·L(E_{p²},1) = L(f₂₇ ⊗ θ_ρ, 1) = c·⟨f₂₇, Tr(θ_ρ·E₁)⟩`, and `dim S₂(Γ₀(27)) = 1`, so this is a
    Sturm-bound coefficient check.
  - It **fails at p = 271**: `L(E_{271²}, 1) = 0` as well (§1.3).
  - It also needs Petersson theory, holomorphic projection, the dimension formula and the Sturm bound:
    15–25 kloc. **Not recommended.**
- **(c3) Direct Damerell with exact number-field arithmetic.**
  - Compute (H) or (R) exactly in `K(E[3p])` (degree about `2(p−1)²`) or in `H_p` (degree `2(p−1)`, but that needs
    reciprocity).
  - The ring-class polynomial of discriminant `−27·433²` has degree 432 with coefficients of thousands of digits.
    **Infeasible** in the kernel for large `p`.
- **(c4) Route T: rationality, then a denominator bound, then a finite check.** Recommended; §4.

---

## 4. Route T: Lean architecture

### 4.1 Lemmas (generic in p unless marked)

| id | statement | tier | kloc | risk |
|---|---|---|---|---|
| **T1** | `Λ_p(1) = κ·T_p^{an}`, `κ ≠ 0`, where `T_p^{an} = Σ_x χ(x)/(X_x − 12)`, `X_x = c·℘_O(x/p)` | Audit (needs Mathlib ℘) with a choice-free core | 3–5 | **M–H** |
| T1a | Hecke's trick: the class-`x̃` part of `Λ(1)` (Mellin of the partial theta at `s = 1`, absolutely convergent since the dual `β = 0` term carries `β̄ = 0`) equals the Eisenstein-summed series `(2π/√3)(z − z̄) + π cot πz + 4πΣ qⁿ/(1−qⁿ) sin 2πnz` (one-variable Poisson in `m`, then `∫dt`) | choice-free (reuse `BSDAdelScale1` theta transformation, `BSDe*` Mellin) | 1.5–2.5 | M–H |
| T1b | that series equals `ζ_O(z) − (2π/√3)·z̄` (Weierstrass ζ from Mathlib ℘; `e₂*(O) = 0` by `ω`-symmetry; Legendre) | Audit | 0.5–1 | M |
| T1c | ζ-addition `E₁*(a+b) − E₁*(a) − E₁*(b) = ½(℘′a − ℘′b)/(℘a − ℘b)` by Liouville: the left side is elliptic with simple poles at `0, −b`; constant fixed by oddness | Audit | 0.5–1 | M |
| T1d | distribution relation and oddness cancellation (finite sums of lattice sums) | Audit | 0.3–0.5 | L |
| **T2** | uniformisation on `(1/p)O/O`: `z ↦ (X, Y) = (c℘, c′℘′)` is a group hom into `E₁(ℂ)` (Mathlib `W.Point`), `[ω] ↔ (ωX, Y)`, `1/3 ↦ (12, −36)`, `#E₁[p](ℂ) = p²` (℘ addition theorem by Liouville; Mathlib has ℘, ℘′, `℘′² = 4℘³ − g₂℘ − g₃`, meromorphic order) | Audit | 1.5–3 | M |
| **T3** | `T_p³ ∈ ℚ`: every `σ ∈ Aut(ℂ/ℚ)` maps `E₁[p]` to itself O-semilinearly, so `σ(xP₁) = x^σ·ρ_σ·P₁` and `σ(T_p) = χ(ρ_σ)^{−1}T_p` (uses `χ(x̄) = χ(x)⁻¹`); `Aut(ℂ/ℚ)`-fixed implies rational | Audit | 1–2 | L–M |
| **T4** | `5184·T_p³ ∈ ℤ` | Audit | 2–4 | M |
| T4a | `P ∈ W[n] − 0`, `2P ≠ 0` ⇒ `ψₙ(x(P)) = 0` for an integral Weierstrass model (**not in Mathlib**: it has `ψₙ`, `φₙ`, degrees and leading coefficients, `normEDS`, but no link to `n•P`). Alternative: a valuation/formal-group proof that n-torsion x-coordinates are integral over `ℤ[1/n]` | Audit | 1.5–3 | M |
| T4b | `ψ_p(12) = ±72^{(p²−1)/3}` on `Y² = X³ − 432`, for `3 ∤ p` (EDS at the 3-torsion point, induction with `W_{3k} = 0`; checked for `p ≤ 433`, `rvzlib.eds_at_3torsion`) | choice-free possible | 0.2–0.4 | L |
| T4c | `X = 12 + 4·3^{4/3}ξ`, `Y = −36 + 72η` transforms `E₁` into `η² − η = ξ³ + 3^{2/3}ξ² + 3^{1/3}ξ` over `ℤ[∛3]`; so `ξ_c` is integral over `ℤ[∛3, 1/p]` (division-polynomial leading coefficient `p`), `Πξ_c = ±1/p` by T4b, and `1/ξ_c = ±p·Π_{c′≠c}ξ_{c′}` is integral; at `p`, `1/(X_c − 12)` is integral (reversed `ψ_p(12 + T)` has leading coefficient `ψ_p(12)`, a `p`-unit). Hence `4·3^{4/3}·T_p` is an algebraic integer | Audit | 0.4–0.8 | L–M |
| **T5** | exactness, per `p` (two options) | | | |
| T5(i) | **L-bound**: rigorous `|Λ_p(1)| < 9Ω_p/(17496p²)^{1/3}` (`≈ 0.032` at `p = 19`, `≈ 1.4·10⁻³` at `p = 433`). Head about `10·√N/(2π)`, i.e. about 3600 terms at `p = 433`, the same scale as the existing `Λ″` heads in `BridgeBSDCubeR2An` | choice-free | 0.2–0.4 per p (a generic lemma once) | L |
| T5(ii) | **mod-ℓ**: for `π_ℓ = 1 + 3pβ` prime, `T̄ = Σ χ̄(x)/(X([x]P̄) − 12) = 0` in `F_ℓ` (`decide +kernel`; `(p−1)²` point operations per ℓ, Montgomery batch inversion), plus the glue: a prime above ℓ, a reduction hom on `E₁[p]` (distinct roots of `ψ̄_p` in `F_ℓ`), and `[α]` commuting with reduction. Needs `Πℓ > 5184·|T_p|³`; with RVZ Proposition 2, two or three ℓ of about 10⁷ | certificate choice-free; glue Audit | 0.5–1 glue + about 0.05 per p | L–M (kernel time at `p = 433`: about 1.9·10⁵ point operations per ℓ, not probed) |
| T6 | `T_p = 0 ⇒ LZero W` for `E_p` in the repo's normalisation, then `BSD_E<p>_of_zero` | Audit | 0.3 | L |

**Total:** about 8–15 kloc, of which 6–11 is generic in `p`. Per-prime work is a generated certificate. Risk M
overall, with T1a carrying the most risk.

### 4.2 Reuse

- `Millennium/BSDAdel*` (theta functions over `ℤ[ω]` with characters, functional equations at every scale;
  `BSDAdelScale1.ThetaFER`) and the `BSDe*` / `BSDQFE*` Mellin layer → T1a. The partial-class theta is a twisted
  theta of the kind these files already transform.
- `BSDCubeChar`, `BSDSXChar`, `BSDSXHecke` (`thetaX_eq_aN`: `aₙ` = Hecke coefficients) → `χ`, `ψ`, and the link from
  `Λ_p` to the Hecke L-series.
- `Audit/BridgeBSDCubeR2*` and `BridgeBSDCubeR2An` (`LZero`, `Λ″` heads, kernel `aₙ` tables) → T5(i), T6.
- Mathlib:
  - `Analysis/SpecialFunctions/Elliptic/Weierstrass` (℘, ℘′, ODE, meromorphy) → T1b, T1c, T2;
  - `AlgebraicGeometry/EllipticCurve/{Affine, DivisionPolynomial, VariableChange}` → T2, T4;
  - Galois theory and `IsIntegral` → T3, T4.
- The n = 41 chain (`BSD41*`) is not a template for the algebra (§3, c1). Its Mellin and Eichler analytic parts are
  a style template for T1a.

### 4.3 Classical vs choice-free

- **Choice-free tier:** `Λ_p` and its value at 1 as an explicit series (T1a), T4b, and the certificates (T5).
- **Audit:** everything touching Mathlib's ℘, `W.Point`, Galois or integrality (T1b–d, T2, T3, T4, glue).
- This matches the existing pattern: the rank-2 bridge already lives in Audit.

### 4.4 Evidence for the integrality step (T4)

`rvz_newton.out`, for `p = 5, 7, 13, 19, 37`:
- the 2-adic and 3-adic Newton polygons of `ψ_p(12 + T)` are single segments of slopes 2 and 4/3, so every
  `X_c − 12` has `v₂ = 2` and `v₃ = 4/3`;
- this is exactly what the T4c model predicts;
- the `p`-adic polygon is not one segment (the eigenlines `ker π`, `ker π̄` behave differently), but only
  `p`-integrality of `1/(X_c − 12)` is needed, which holds.

The mod-ℓ check `T³ ≡ (27/8)p²S_p³` at the rank-0 primes is consistent with all of T1–T4.

---

## 5. Recommendation and staged plan

1. **Stage 0 (done here).** Exact formulas (H), (R), (T), (C) reproduced. Mod-ℓ certificates computed for all
   `p ≡ 1 (mod 9)` below 500. 2- and 3-adic denominators checked for `p ≤ 37`.
2. **M1 (de-risks the hardest step): T1a, choice-free.**
   - Prove, for generic `p` and `x̃`, that the class-`x̃` Mellin integral at `s = 1` equals the explicit
     `cot` + `q`-series `𝓔(x̃/3p)`.
   - Then `Λ_p(1) = κ′·Σ_x χ(x)·𝓔(x̃/3p)`.
   - Reuse `BSDAdelScale1` for the theta transformation of the partial theta. The new ingredients are the
     one-variable Poisson sum producing `π cot πz` (choice-free cot partial fractions) and the `q`-series.
   - Exit test: the identity checks numerically (`rvzlib.hecke_sum`), and the Lean statement composes with the
     existing `Λ` definition.
   - Estimate 1.5–2.5 kloc. If this stalls, route T stalls.
3. **M2: T1b–T1d and T2 in Audit.** Weierstrass ζ, Liouville for the ζ-addition and the ℘ addition theorem, the
   hom `(1/p)O/O → E₁(ℂ)`. 2.5–5 kloc. These are classical Mathlib-style results and are candidates for upstreaming.
4. **M3: T3 and T4** (cube rationality; integrality via T4a–c). 3–6 kloc. T4a is the largest Mathlib gap; check
   for an upstream "division polynomials vs n-torsion" development before building it.
5. **M4: T5(i) for the eight primes,** reusing the `BridgeBSDCubeR2An` head machinery with a `Λ(1)` upper bound
   instead of a `Λ″` lower bound. Then T6 gives `BSD_cube_rank2` unconditionally for
   `p = 19, 37, 127, 163, 271, 379, 397, 433`. T5(ii) is a backup that avoids analytic precision entirely; its
   Python reference is `rvz_modl_cert.py`.

---

## 6. Not verified

- **RVZ's printed definitions.** The exact `θ`, `δ`, `μ_p`, `λ_p` and the intro congruence's constant and exponent
  are garbled in the OCR. (R) and (C) are independently derived equivalents with the same structure (CM points
  `{pω, (ω−k)/p}`, `27S_p`, `B²`). They are not letter-for-letter RVZ. RVZ's Theorem 2 (square roots) was not
  reproduced.
- **Cai–Shu–Tian / Waldspurger.** Not reproduced. The Dasgupta–Voight survey PDF could not be read by the fetch tool.
- **T4 for large p.** The 2- and 3-adic single-segment property was checked only for `p ≤ 37`. Its general proof
  (T4c) is a paper argument, not machine-checked. T4b (`ψ_p(12) = ±72^{(p²−1)/3}`) was checked exactly for
  `p ≤ 433`.
- **Kernel time** of T5(ii) at `p = 433` was not probed. No Lean was written.
- **T5(i) head length.** The estimate (about 3600 terms at `p = 433`) is a back-of-envelope figure, not a run of the
  repo's certified-head generator.
- **Galois argument (T3).** Not machine-checked. The mod-ℓ cube check is consistent with it but is not a proof.
- **Range.** Numerics cover `p < 500` only. The congruence (C) was checked against `L`-values only in that range.

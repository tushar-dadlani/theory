# Referee report on `docs/sp_nonzero_probe_p1.md` §6 (the inertia/complex-conjugation argument)

**Status (2026-12-06):** independent review, no Lean. Scope: §6 of the probe note and the lemmas it uses
(Lemma A in residue form, the pairing `h ↦ e·h̄`, the local algebra at a place above 2, the correction-term
congruence, the passage to `S_p`), plus a spot check of §§4–5. Tags: *verified* (checked by the referee on
paper and/or by independent computation), *gap* (missing or misattributed justification; severity given),
*error*, *unverifiable here*. Scripts: `scripts/explore/sp_nonzero/review_*.py` (§6).

## 0. Verdict

**Correct, with fixable gaps in presentation. No mathematical error found.**

- The argument proves, given the standard inputs S1 (L/K unramified at 2) and S2 (CM main theorem in its
  surjective form), and route C's identity `p·S_p = (1+i)⁷τ_pW`: `v₂(S_p) = 4` if `N(π−1)/16` is odd, and
  `v₂(S_p) ≥ 5` otherwise.
- Every step was reconstructed independently and checked. The gaps are a missing proof step (the residue
  form of Lemma A uses S1), one inaccurate attribution ("surjectivity is used only to move to a good
  place" is accurate, but the place-moving step is load-bearing), a harmless wrong reason in Step 4, and a
  wording slip about `τ ≡ id (mod 𝔓²)`. Details are in §2.
- I found no circularity. Tunnell, Waldspurger and Zhao are not used. The hypothesis translation
  `δ ⟺ N(π−1)/16 odd` is elementary (`BC.zhao_iff` plus the Gaussian form). I rechecked it here by brute
  force against `p ≠ x² + 32y²`.
- **Most serious issue (Lean interface, not mathematics).** The argument gives a congruence in a 2-adic
  local ring at one place `v₀`. It does **not** produce the `Step4` witnesses in route C's monomial span
  `B_m` that `HeckeC3Digit.ZhaoStep4` asks for. So §7's plan to feed the result into `HeckeC3Digit` needs a
  different bridge lemma: a ring map to a local ring with an involution, then `s % 32 = 16` read off there.
  The bridge itself is cheap, but `ZhaoStep4` as stated is not the statement this proof delivers (§3).
- Independent evidence (§4). A new sharp test is at the level of single orbit units, not subgroup sums.
  For `Z_f = w_1 + i·w_f`, the argument predicts exactly which `f` give conjugates with `ord₂ ≥ 1`.
  - At `p = 17, 41, 73, 89, 97, 113` the prediction holds **with equality**: exactly `p − 1` of
    `(p−1)²/4` conjugates.
  - Both controls, including the pairing that `c` itself would give, have **zero** such conjugates.
  - A fully analytic pipeline (theta functions, real torsion point, no mod-`l` code) confirms
    `c(w_O) = −i·w_{Ō}`, `c(W_π) = −iW_π̄`, the route-C identity with the correct sign against Birch's sum,
    `v₂(S_p)` versus `δ`, and the valuations of `W_H` and `V` at all places, for all primes `p ≡ 1 (8)`
    up to 809 (§4.1).

## 1. The argument, reconstructed

Notation as in the note. `L = K(x²(E[p]))`, `G = (O/p)^×/μ₄` in CRT coordinates `(x, y)`, and `h̄ = (y, x)`.
`P = ϖ/p` is real. `w_h = (1+i)(x_h²−1)/(x_h²+1)`, with `x_h = x([β_h]P)`, so `w_h ∈ L`.

| # | step | referee's reconstruction | status |
|---|---|---|---|
| 0a | `L/ℚ` is Galois and complex conjugation `c` restricts to `L` | `L` is generated over `K` by `x²` of `E[p]`, where `E/ℚ` and `p ∈ ℤ`. So `Gal(ℚ̄/ℚ)` preserves `L`. (Equivalently, `L` is the ray class field mod `pO`, whose modulus is conjugation-stable.) | *verified* |
| 0b | every `σ ∈ Gal(L/K)` acts on labels as `w_h ↦ w_{αh}` | Elementary: `σ` commutes with `[i]`, so it acts on the free rank-1 `O/p`-module `E[p]` by some `α ∈ (O/p)^×`, and `x²` kills `μ₄`. That **every** `α` occurs (`[L:K] = |G|`) is the CM main theorem / Silverman *Adv.* II.5.6 (S2). | *verified* (0b); *standard* (surjectivity) |
| 0c | `c(w_h) = −i·w_{h̄}` | Since `c(x(Q)) = x(Q̄)` and `\overline{[β]P} = [β̄]P` (P real), we get `c(x_h²) = x_{h̄}²`, so `c(w_h) = (1−i)(…) = −i·w_{h̄}`. The note's route via S3 and `E(z̄) = conj E(z)` is also right (`ū₂ = [i]u₂`). The `x²` route is simpler and needs no E-calculus. | *verified* (paper; numerically, error < 1e−45, all orbits, 31 primes) |
| 1 | inertia at `v₀ ∣ 2` in `Gal(L/ℚ)` is `{1, τ}` with `τ = σ_α c` and `αᾱ ∈ μ₄` | S1 gives `e(L/K) = 1` at 2, and `e(K/ℚ) = 2`, so `|I| = 2` and `I` surjects onto `Gal(K/ℚ)`. Then `τc ∈ Gal(L/K)`, and `τ² = σ_{αᾱ} = 1`. | *verified* given S1 |
| 1' | `αᾱ ∈ μ₄` ⟺ `α = (s, ±s⁻¹)`; moving `v₀ ↦ σ_g v₀` multiplies `α` by `g/ḡ`; two classes `(1,1)` and `(1,−1)` | `αᾱ = (st, st)`, and the only diagonal elements of `μ₄` are `±(1,1)`. Conjugation gives `σ_g σ_α c σ_g⁻¹ = σ_{αg/ḡ} c`. I checked that `(1,−1) ∉ (1,1)·{g/ḡ}·μ₄`. | *verified* (needs surjectivity, S2) |
| 1'' | local structure: `L_{v₀} = U(i)`, `O = O_U[i]`, `τ(a + bi) = a − bi` | `U` is the inertia-fixed field, so it is unramified over `ℚ₂`. `1+i` is a root of the Eisenstein polynomial `X² − 2X + 2` over `O_U`, so `O = O_U[i]`. `τ` fixes `U` and maps `i ↦ −i`. | *verified* (standard local field theory) |
| 1''' | `a_{ι(h)} = i·ā_h`, with `ι(h) = αh̄` | `τ(w_h) = σ_α(−i·w_{h̄}) = −i·w_{αh̄}`. `τ` lies in the decomposition group of `v₀`, so it commutes with the embedding at `v₀`. | *verified* |
| 2a | `a_h ≡ 1 (mod 1+i)` for every `h` | See gap G1. Lemma A (`v(x²−1) = v(2)`) forces `v(x−1) = v(2)/2` at every valuation, for every odd-order point. Apply this to `(1+i)P` and `2P` in `M = K(E[p])`. Then `w² = −x((1+i)P)/x(2P) ≡ −1 ≡ 1 (mod (1+i)O_M)`, and intersecting with `L` gives `w² ≡ 1 (mod (1+i)O_L)`. **By S1, `(1+i)O_L` is radical at 2, so `w ≡ 1`.** | *verified* given S1; the note omits the last step |
| 2b | `ι` has no fixed points (otherwise `a = iā` forces `a ∈ (1+i)O`), so `α ≁ (1,1)` | Direct check: `a = A + Bi = iā = B + Ai` gives `A = B`. Also checked combinatorially: `h ↦ e·h̄` has no fixed point in `G` for every prime `p ≡ 1 (4)` (four cases of `μ₄`). An abstract version (`B` with involution, `τ(z) ≡ z (mod 2B)`, `B/2B ≠ 0`, `1+i` a non-zero-divisor) also works. | *verified* |
| 2c | `α = e ∈ H̄`, and `ι` is an involution preserving `H̄` | `e = (1,−1)` with `(−1/p) = 1`. `ι² (h) = eē·h = (−1,−1)h = h` in `G`. | *verified* |
| 3 | `(W_H)_{v₀} ≡ (1+i)·|H̄|/2 ≡ 0 (mod 2(1+i))` | `a + iā = (1+i)(A + B)`, and `A + B = (A − B) + 2B` is odd. `|H̄|/2 = ((p−1)/4)²/2` is even when `8 ∣ p − 1`. | *verified* |
| 4 | `V_{v₀} ≡ 0 (mod 2(1+i))` | `σ_e` fixes `W_π` (labels `(x,0)`) and `W_π̄` (because `(0,−y) ∼ (0,y)` via `(−1,−1) ∈ μ₄`; see G3). `c(W_π) = −iW_π̄` (*numerical*, all 31 primes). `(π̄−1)/4 ∈ O` because `π ≡ 1 (mod 4)`. `W_π ≡ Σ(x/p) = 0 (mod 1+i)`. With `y = (1+i)(γ + δi)`, `y + iȳ = 2γ(1+i)`. | *verified* |
| 5 | `W_{v₀} ≡ −(N(π−1)/16)(1+i) (mod 2(1+i))`, hence the dichotomy for `v₂(S_p)` | Route C gives `p·S_p = (1+i)⁷τ_pW` as an identity of algebraic numbers. `τ_p² = p` is a 2-unit; adjoin `τ_p` and extend `v₀` (the congruence survives ideal extension). `S_p ∈ ℤ`, so `v₂(S_p) = ord_{v₀}(S_p)`, and **one place suffices**. `N(π−1)/16` is odd ⟺ `ord₂(π−1) = 2` ⟺ `δ = 1` (elementary; brute-force check below). | *verified* |

## 2. Gaps and errors

| id | where | issue | severity | fix |
|---|---|---|---|---|
| G1 | §5 "Consequences", §6 Step 2 | `w_O ≡ 1 (mod 1+i)` is derived from `w² = −x((1+i)P)/x(2P)` and "odd-order `x ≡ 1 (mod 1+i)`". (a) The cited source, `c5_scoping` §0, does not state the `x ≡ 1` fact. It does follow from Lemma A: `v(x²−1) = v(2)` forces `v(x−1) = v(2)/2`, by the `x+1 = (x−1)+2` argument. (b) Taking the square root `w² ≡ 1 ⇒ w ≡ 1 (mod 1+i)` needs `(1+i)O_L` to be radical at 2, i.e. **S1**. In a ramified extension one only gets `w ≡ 1` modulo the maximal ideal. | minor (S1 is assumed anyway) | State the two-line derivation and say that it uses S1. For Lean, Lemma A's integrality form plus N3's local ring gives it directly: in `O_U[i]`, `w² ≡ 1 (mod 1+i)` implies `w ≡ 1`, because the residue field is perfect of characteristic 2. |
| G2 | §0 S2; §6 Setup | "Surjectivity is used only to move to a good place" is true, but that step is **load-bearing**. At a place where `α = (s, ±s⁻¹)` with `s` a non-square, `ι` sends `H̄` to the coset `(s,1)H̄`, and Step 3 says nothing. (Consistent with this, the place test for `H` predicts only 2 of the 4 conjugates; the other 2 being `≥ 3/2` is an unexplained bonus.) | minor | Say explicitly that Step 3 needs a place with `α ∈ H̄`, and that it exists because `{g/ḡ}` contains elements `(u, 1/u)` with `u` a non-square, which needs `[L:K] = |G|` (S2). The *action* part of S2 (0b) is elementary. |
| G3 | §6 Step 4 | "fixes `W_π̄` (because `(−1/p) = 1`)": the actual reason is that `(0, −y) = (−1,−1)·(0, y)` with `(−1,−1) ∈ μ₄`, so the orbit is unchanged. The weight `(y/p)` is then trivially unchanged too. | trivial | Reword. |
| G4 | §0 item 5, §7 N3 | "`τ ≡ id (mod 𝔓²)`, i.e. `L/K` unramified at 2" is not an equivalence. Any order-2 inertia element is wild, so `G₀ = G₁` and it acts trivially on `O/𝔓²` automatically. What Steps 3–4 need is `τ(z) ≡ z (mod 2O)`, which equals `mod 𝔓²` only when `e(L_{v₀}/ℚ₂) = 2`, i.e. given S1. | minor (wording) | State N3 as: `τ` an involution of a local ring `B` with `τ(i) = −i`, `τ(z) − z ∈ 2B`, `1+i` a non-zero-divisor, and `1 ∉ (1+i)B`. That is exactly what N2 uses. |
| G5 | §1 / §6 | The argument silently uses `P` **real**, so that `c(w_h) = −i·w_{h̄}` has no twist. Route C's base point: in the Lean/heH convention `wpt(p,r,x,y) = (dlU + i·dlV)/p`, the label `(1,1)` is `u = 1/p`, which is real. So it matches. With a non-real generator `P = γ·P_real`, the twist `γ̄/γ` has the form `g/ḡ` and is absorbed by moving `v₀`. | none (checked) | One sentence in the note. |
| G6 | §0 item 3, §7 | "This is Zhao's `k = 1` criterion": the statement is *unverifiable here*. A web search found the Zhao 2005 *Acta Math. Sinica* abstract ("second lowest 2-power in L(1) (II)"), but not the text of the 2001 MPCPS paper. Not load-bearing. | info | Keep as attribution only. |
| G7 | S1 citation | Silverman, *Advanced Topics* II.5.6 (`K(j, h(E[𝔠]))` is the ray class field mod `𝔠`) is the standard reference and I believe it is correct, but I could not open the book here (*unverifiable here*, *standard*). The Serre–Tate alternative is also correct for a CM curve over `K`: inertia at `v ∤ p` acts on `T_p` through `O^× = μ₄`, which fixes `x²`. | info | — |
| G8 | §5 | Group-ring model, Noether, classes A/B. Not needed for §6. Noether's theorem applies because `L/K` is unramified at 2, which is fine. I spot-checked only that `p1_fakes.py` reproduces (17, 41: 0 failures, `D = 1`). | not reviewed in depth | — |

**Errors:** none found.

## 3. Interface with the Lean route C (most serious issue)

- `HeckeC3Digit.ZhaoStep4 p` asks for `Step4` **in route C's tower**: `z = (1+i)u + 2t` and
  `uv = 1 + (1+i)t'`, with `u, t, v, t' ∈ B_m` (the monomial span in `ζ`, `x_M`, `1/x₂`, `w`).
- The §6 argument gives `W ≡ (1+i)·odd (mod 2(1+i))` in the completion `O_U[i]` at one place, and the
  pairing `a_h ↔ a_{ιh}` exists only there. It produces no `B_m`-witnesses.
- `ZhaoStep4` does follow *a posteriori*: once `S_p ≡ 16 (32)`, `z = (1+i)·pS_p/16` and `u ∈ ℤ`. Using that
  in Lean would be circular.
- So §7's plan should not be "prove `ZhaoStep4`, then `HeckeC3Digit`". It should be a new bridge, e.g.
  `mod32_of_local`. Given:
  - a ring hom `φ` from the subring of `CxQ` generated by route C's tower into a ring `B` with involution
    `τ` (N3);
  - `τ ∘ φ ∘ σ_e c = φ` on generators, i.e. `φ(c σ_e(g)) = τ(φ(g))`;
  - `1 ∉ (1+i)B`;

  conclude `s % 32 = 16` directly from `N·s = (1+i)⁷ z`.
- The extra content is the same as N3. The cost estimate of §7 (5–15 kloc, risk in N3) stands, but the
  "reuses `HeckeC3Digit`" line overstates the reuse.
- Also, route C's orbit units are `InvOrbit CxQ` data with no Galois action. N1 (`c(w) = −iw̄`) needs the
  real structure of route C's specific torsion points `wB` (`HeckeC3CxBW`). The `wB_conj` lemma there
  looks like a starting point, but I did not check it in detail.

## 4. Independent numerical evidence

### 4.1 Analytic pipeline (`review_analytic.py`; no mod-`l` code, real `P = 1/p`)

Here `x(u) = (θ₃(πu)/θ₁(πu))²` on `ℂ/ℤ[i]`. The script self-tests the doubling formula, `x(iu) = −x(u)` and
`x((1+i)u) = (x²−1)/(2ix)`. It runs at 50 digits, on all 31 primes `p ≡ 1 (8)` with `17 ≤ p ≤ 809`.

| check | result |
|---|---|
| C1 `c(w_O) = −i·w_{Ō}`, every orbit (axis and off-axis) | max error ≤ 2e−45 at every prime |
| C2 `w² = −x((1+i)P)/x(2P)` (sampled) | ≤ 2e−46 |
| C4 `c(W_π) = −i·W_π̄` | ≤ 1e−48 |
| C3 `S := 16W/((1+i)√p)` is an integer and equals Birch's `S_p` (κ recursion, sign included); `v₂(S_p) = 4 ⟺ δ = 1`; `δ(p ≠ x²+32y²) = [N(π−1)/16 odd]` | all 31 primes: integer to ≤ 1e−44, equals Birch `S_p` with sign; `δ`-forms agree; `v₂(S_p) = 4` exactly at the 16 `δ = 1` primes (S_p ∈ {16, 144}); `δ = 0`: S_p = 0 (7 primes) or v₂ = 6 (8 primes) |
| C5 exact characteristic polynomials over `ℚ(i)` of the 4 conjugates of `W_H` and of `V` (coefficients are Gaussian **integers**) | all coefficients recognised as Gaussian integers (no `p`-denominators); `min ord₂ W_H ≥ 3/2` and `min ord₂ V ≥ 3/2` at **all 4 conjugates for all 31 primes** (so (I1) and the `V` bound hold at every place, not only the ones the argument covers); `W_H` multisets e.g. 257: 9/2⁴, 337: 7/2²·9/2², 577: 7/2²·11/2² |

The analytic `W_H` and `V` multisets agree exactly with `p1_digit_check.py` at the primes I compared
(17, 41), so the two pipelines are consistent.

### 4.2 Single-orbit pairing test (`review_pairing.py`; new, sharper than the note's subgroup test)

Claim tested: at a place `v₀` with inertia `σ_α c`, `a_h + i·a_{ιh} = a − ā = 2Bi` has `ord₂ ≥ 1`, whereas a
generic `a_k + i·a_m` only has `ord₂ ≥ 1/2`.

- For `Z_f = w_1 + i·w_f`, a conjugate `g` is a τ-pair iff `gf = αḡ`. A solution exists iff
  `f₁f₂ ≡ −1 (mod p)`, and then there are exactly `p − 1` of them in `G`.
- This prediction does not depend on how `α` is normalised or on which torsion generator is used.
- The orbit units are computed from x-coordinates directly, not from the E₁* values. Only the generic
  CRT / rational-reconstruction / Newton driver of `probe_modl` is reused, and it is cross-validated by the
  `--analytic` mode at `p = 17, 41`.

| p | `\|G\|` | `f = e` | `f = (2, −1/2)` | control `(2, 1)` | control `(2, 1/2)` (= `c`-pairing) | `(w−1)/(1+i)` integral at all conj. |
|---|---|---|---|---|---|---|
| 17 | 64 | 16 (pred. 16) | 16 | 0 | 0 | yes |
| 41 | 400 | 40 (40) | 40 | 0 | 0 | yes |
| 73 | 1296 | 72 (72) | 72 | 0 | 0 | yes |
| 89 | 1936 | 88 (88) | 88 | 0 | 0 | yes |
| 97 | 2304 | 96 (96) | 96 | 0 | 0 | yes |
| 113 | 3136 | 112 (112) | 112 | 0 | 0 | yes |

Reading:
- In every case the count matches the prediction exactly, and every other conjugate has `ord₂ = 1/2`
  exactly.
- The control `(2, 1/2)` is the pairing `h ↦ f·h̄`-type relation that complex conjugation `c` alone would
  give if `c` were an inertia element. It gains nothing, which confirms §5's "`c` is never inertia".
- The result is consistent only with an order-2 inertia element acting as the note says. If `L/K` were
  ramified at 2, or if the factor were `−i` instead of `i`, the pattern would differ. (With `−i`,
  `a_h − i·a_{ιh}` would be the high-valuation combination; that is checked implicitly because
  `w_1 − i·w_e = a + ā` also has `ord ≥ 1`. The control rows rule out a trivial explanation.)
- Lemma A residue form (`w ≡ 1 mod (1+i)`) is checked at every conjugate for `p ≤ 113`, compared with the
  note's `p = 17, 41`.

### 4.3 Reruns of the note's scripts

- `p1_fakes.py 17 41`: 0 relation failures, `D = 1`, digit flips. Reproduced.
- `p1_digit_check.py 17 41` (with `P1_ORBITS=1`): identical to the note and to 4.1.
- `p1_place_test.py 17 41`: identical to the note's table (`μ₄×μ₄` 4/4 and 10/10; `N₁` 0).

## 5. What is needed to make it rigorous

1. Write out G1. It is two lines: Lemma A gives `v(x−1) = v(2)/2`, and S1 gives radicality.
2. State the place choice in G2 explicitly, and cite S2 for `[L:K] = |G|`.
3. Fix the wording in G3 and G4.
4. Cite S1 precisely: CFT for the ray class field mod `p`, or Serre–Tate together with the CM structure.
   For Lean, N3 should be stated as the abstract local datum of G4. That makes Steps 1–5 pure algebra (N2),
   which I checked works abstractly.
5. Replace "`ZhaoStep4` ⟹ `HeckeC3Digit`" in §7 with a local bridge lemma (§3).
6. Optionally, independent confirmation of the Zhao attribution once the paper is obtained. It is not
   needed for correctness.

## 6. Scripts

| script | what it does | run |
|---|---|---|
| `review_analytic.py` | theta-function pipeline with real torsion point; C1–C5 above | `HEH_MPMATH=<dir> python3 -I review_analytic.py 17 41 73` (809: about 2 min) |
| `review_pairing.py` | single-orbit pairing prediction with controls; Lemma A residue at every conjugate; `--analytic` cross-check | `python3 -I review_pairing.py 17 41 73` (113: several minutes); `python3 -I review_pairing.py --analytic 17 41` |

Sources consulted for literature checks: the Zhao 2005 abstract, via search
(https://acnpsearch.tweb-dev.unibo.it/singlejournalindex/60401950), and a survey citing Zhao 2001
(https://arxiv.org/pdf/2201.11071). The MPCPS 2001 text was not accessible.

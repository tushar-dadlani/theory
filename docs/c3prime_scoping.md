# C3′ scoping: `B ≡ h(−4p) (mod 8)` for primes `p ≡ 1 (mod 8)`

**Status (2026-12-05):** scoping note covering research, numerics and a proof on paper. No Lean was written.
Every claim carries one of these tags:

- *literature*: with the exact reference. *(read)* means I read the statement in the source, or in a source
  that restates it; *(memory)* means a standard reference I did not re-open.
- *numerical*: with the range tested.
- *proved*: a complete argument written out here, which is elementary unless it says otherwise.
- *unverified*: not checked.

Notation follows `docs/conjectures.md` ("What C1 is"). Throughout, `p ≡ 1 (mod 8)` is prime and
`h = h(−4p)`. The counts below are over `ℤ³`, or over `ℤ²` for the binary ones:

- `A = #{x² + 2y² + 8z² = p}` and `B = #{x² + 2y² + 32z² = p}`;
- `c = (2B − A)/2`. This is Lean's `Th3h.cT`, the `q^p` coefficient of `η(8z)η(16z)θ(2z)`;
- `e = [p = x² + 32y²]`;
- `q₄ = [p = x² + 64y²]`, which by Gauss is `[(2/p)₄ = 1]`;
- `P_k(n) = #{(x, y) : x, y > 0, x² + k y² = n}`.

The scripts are in `scripts/explore/c3prime/` (§6).

## 0. Summary

1. **C3′ is proved, and it is equivalent to Barrucand–Cohn.** *proved*, given BC
   - A sign-orbit count gives `B ≡ 4(1 + e) (mod 8)` for every prime `p ≡ 1 (8)`, using only that
     `p = x² + 2y²` in exactly one way up to sign.
   - Barrucand–Cohn says `4 ∣ h`, and `8 ∣ h ⟺ e = 1`. Equivalently `h ≡ 4(1 + e) (mod 8)`.
   - Together these give `B ≡ h (mod 8)`. Conversely, C3′ together with the orbit identity gives back BC.
   - So **C3′ holds exactly when Barrucand–Cohn holds**. It is not a new arithmetic fact.
   - In the literature: BC is Barrucand–Cohn 1969. I did not find the orbit identity written down, but it is
     a two-line exercise (§3.1).
2. **This makes "C1 ⟺ Tunnell mod 32 + C3′" degenerate.** *proved*
   - The orbit identities give `c ≡ 4(1 + e) (mod 8)` with no class number and no BC. Here
     `c = (2B − A)/2` and Tunnell's formula says `S_p = c²`.
   - **So Tunnell's formula alone gives `v₂(S_p) = 4 ⟺ p ≠ x² + 32y²`**, and `v₂(S_p) ≥ 6` otherwise.
     This is D11 / Zhao's `k = 1` statement, obtained without Zhao.
   - Assuming BC, C1 is equivalent to `S_p ≡ 16(1 − e) (mod 32)`, which is the "Tunnell mod 32" half.
   - **All the difficulty of C1 sits in that half.** It is the `k = 1` case of Zhao's theorem (mod 32),
     `docs/l4_scoping.md` (T1).
3. **An exact formula for B.** *proved*, with the genus membership *numerical*
   - The genus of `f = x² + 2y² + 32z²` has exactly two classes: `f` and
     `f′ = 2x² + 4y² − 4yz + 9z² = 2x² + (2y − z)² + 8z²`. Both have `|O| = 8`, so they carry equal Siegel
     weights.
   - The two classes are in one spinor genus.
   - `r_{f′}(p) = #{A-solutions with z odd} = A − B`.
   - Hence `B = A/2 + c = 2h + c`, where:
     - `2h` is the Siegel genus average, by Gauss's `r₃ = 12h`;
     - `c = (r_f − r_{f′})/2` is the cusp-form correction, Tunnell's weight-3/2 form;
     - no unary theta (spinor) correction appears at primes.
4. **New numerical refinement mod 16 (M16).** *numerical*, all 19552 primes `p ≡ 1 (8)` `< 10⁶`, fitted on
   `p < 50000`
   - **`B ≡ 3h + 8·[p ≠ x² + 64y²] (mod 16)`**, equivalently `c ≡ h + 8(1 − q₄) (mod 16)`.
   - Squaring gives `S_p ≡ (h + 8(1 − q₄))² (mod 128)`. This is checked directly on Birch sums for
     `p < 30000`, with Tunnell's formula not assumed.
   - The content lies in the `e = 1` branch: for `p = x² + 32y²`, `v₂(S_p) ≥ 8 ⟺ h ≡ 8(1 − q₄) (mod 16)`.
   - It involves `h mod 16`, which has no governing field. So there is no elementary proof of the kind in
     item 1, and I did not locate the statement in the literature.
5. **Numerical range.** C3′ and all the orbit identities hold on **all 19552 primes `p ≡ 1 (8)` below
   10⁶** with 0 failures. Of these, 18996 lie in the held-out range `[20000, 10⁶)`.
   - The class number is computed by reduced forms, independently of `r₃`.
   - C3′ mod 16 fails on 9791 of them.
6. **Lean.**
   - C3′ is not worth formalising on its own: for `p < 20000` it follows from the orbit lemma and
     `bc_lt_20000`.
   - The worthwhile target is **`LamP_one_ne_of_Tunnell`**. It assumes Tunnell's identity
     `K41.S p = Th3h.predS p`, a published theorem, together with `p ≠ x² + 32y²`, and concludes
     `Λ_p(1) ≠ 0`. It needs neither C1 nor BC.
   - The cost is about 1–1.5 kloc, choice-free, at low risk (§4).

## 1. Literature

| claim | tag |
|---|---|
| Barrucand–Cohn: for `p ≡ 1 (8)` prime, `8 ∣ h(−4p) ⟺ p = x² + 32y²`; and `4 ∣ h(−4p)` for `p ≡ 1 (8)`. | *literature (read, restated)*: P. Barrucand, H. Cohn, "Note on primes of type x² + 32y², class number, and residuacity", J. reine angew. Math. 238 (1969) 67–70. Restated in A. Costa, Canad. Math. Bull. (abstract), and P. Milovic, Acta Arith. (UCL eprint 10048219), Introduction. `4 ∣ h` for `p ≡ 1 (8)` is Rédei's 4-rank criterion *(memory)*. |
| `h(−4p) mod 16` (`8 ∣ h` case): `h ≡ T + p − 1 (mod 16)`, where `ε = T + U√p` is the fundamental unit of `ℚ(√p)`; a second formula with `4(h(p) − 1)` applies when `h ≡ 4 (8)`. | *literature (read, restated)*: K. S. Williams, "On the class number of ℚ(√−p) modulo 16, for p ≡ 1 (mod 8) a prime", Acta Arith. 39 (1981) 381–398. Restated in Milovic, op. cit. The Carleton PDF is a scan and I did not read it. |
| `h(−4p) mod 16` for `p = a² + c⁴`: e.g. `a ≡ ±1 (16)`, `4 ∣ c` gives `16 ∣ h`; `a ≡ ±7 (16)`, `4 ∣ c` gives `h ≡ 8 (16)`. | *literature (read, search snippet)*: Milovic, "The infinitude of ℚ(√−p) with class number divisible by 16", arXiv:1502.00541. |
| Divisibility by 16 of `h(−p)` and `h(−2p)`. | *literature (memory, title confirmed)*: Leonard–Williams, Canad. Math. Bull. 25 (1982). |
| There is no governing field for `16 ∣ h(−4p)`; density results instead. | *literature (memory)*: Koymans, Milovic (16-rank papers, 2017–2019). Exact statements *unverified*. |
| Spinor genus versus genus: `r(n, spn) = r(n, gen)` except for `n` in finitely many square classes `t·ℤ²`. | *literature (memory)*: R. Schulze-Pillot, "Darstellung durch Spinorgeschlechter ternärer quadratischer Formen", J. Number Theory 12 (1980) 529–540. Also Duke–Schulze-Pillot, Invent. Math. 99 (1990). |
| Tunnell's counts: `B` and `A` are Tunnell's `2x² + y² + 32z²` and `2x² + y² + 8z²`, after renaming variables. `S_n = c(n)²` up to the period normalisation. | *literature (read, restated)*: J. Tunnell, Invent. Math. 72 (1983); Wikipedia "Tunnell's theorem"; OEIS A072069/A072071. |
| C3′ itself, the statement "B mod 8 versus h(−4p)", and the identity `c ≡ 4(1 + e) (mod 8)`. | **not located.** Searches for the form with "class number congruence", and for Tunnell together with `x² + 32y²` and the 2-adic valuation, found nothing. Given §3.1, C3′ is best described as a reformulation of Barrucand–Cohn. |
| M16: `B ≡ 3h + 8[p ≠ x² + 64y²] (mod 16)`. | **not located** (*numerical*). Combined with Williams 1981 it predicts a relation between `B mod 16`, `T mod 16` and `q₄`. I have not derived this. |

I did not use arXiv:1504.07507, as instructed.

## 2. Structure numerics

### 2.1 Genus and spinor genus (`genus.py`; *numerical*)

The method:
- enumerate reduced integral ternary forms of determinant 64;
- split them into classes by an explicit isometry search;
- apply a 2-adic filter: equal distribution of `f(v) mod 128` over `v mod 64`. This is a necessary
  condition for lying in the genus; at the odd places the determinant `2⁶` makes membership automatic.

| genus | classes | `|O|` | mass `Σ 1/|O|` |
|---|---|---|---|
| `x² + 2y² + 32z²` (det 64) | `[1,2,32; 0,0,0]` and `[2,4,9; 2r = −4, 0, 0]` | 8, 8 | 1/4 |
| `x² + 2y² + 8z²` (det 16) | `[1,2,8; 0,0,0]` only | 8 | 1/8 |

The second class is `f′ = 2x² + 4y² − 4yz + 9z² = 2x² + (2y − z)² + 8z²`.

**`r_{f′}(n) = #{x² + 2y² + 8z² = n : z odd}` for odd `n`.** *proved*
- The map `(x, y, z) ↦ (w, x, z)`, with `w = 2y − z`, is a bijection onto the solutions with `w ≡ z (2)`.
- For odd `n`, `w` is odd and therefore so is `z`.
- Hence `r_f + r_{f′} = A`.
- Siegel's average is `A/2`, and this equals `2h` on all 556 primes `< 20000` (*numerical*). In general it
  follows from Gauss's theorem.

**One spinor genus.**
- If `f` and `f′` lay in different spinor genera, then by Schulze-Pillot `r_f(p) = r_{f′}(p)` for all but
  finitely many primes.
- In fact `r_f(17) = 4` and `r_{f′}(17) = 12`, and they differ at about half of all primes.
- So the genus is a single spinor genus. There is no spinor correction at primes, and the whole deviation
  is the cusp form `c`.

**Exact formula.** *proved*, given Gauss's `A = 4h`:

    B = 2h + c,      B′ = r_{f′}(p) = 2h − c,      c = (B − B′)/2 = Tunnell's coefficient.

Neither a binary theta series nor `p = x² + 32y²` gives `c` exactly. `c²` is the Birch sum, and that is
the content of Tunnell's theorem.

### 2.2 `B` mod 8 and mod 16 (`verify.py`, `mod16.py`)

- **mod 8:** `B ≡ 4(1 + e)`. This is *proved* (§3.1) and *numerical* (19552 primes `< 10⁶`).
- **mod 16:**
  - `mod16.py` searches every feature set of size ≤ 3 among: `e`, `δ(p)`, `p mod 16`, `p mod 32`, `q₄`,
    `h mod 16`, `a mod 16`, `b mod 32` (from `p = a² + b²`), `u mod 16` and `v mod 16` (from `p = u² + 2v²`).
    It also tests `h(−8p) mod 16` for `p < 40000`.
  - **`B mod 16` is a function of `(h mod 16, q₄)`**, with 8 classes, 0 conflicts on the training range
    `p < 50000`, and 0 on all of `p < 2·10⁵`.
  - The function is `B ≡ 3h + 8(1 − q₄)`. `verify.py` then confirmed it on all `p < 10⁶`.
  - No feature set without `h mod 16` works. `|c| mod 16` is not a function of any of the features: the
    sign of `c` matters.
  - The joint table in `mod16.py` output, with `p ≤ 2·10⁵` and the number of primes in each cell:

    | branch | (c mod 16, h mod 16) | condition | count |
    |---|---|---|---|
    | `e = 1` | (0, 0) | `q₄ = 1` (`p ≡ 1 (16)`) | 551 |
    | `e = 1` | (8, 8) | `q₄ = 1` | 549 |
    | `e = 1` | (0, 8) | `q₄ = 0` (`p ≡ 9 (16)`) | 553 |
    | `e = 1` | (8, 0) | `q₄ = 0` | 567 |
    | `e = 0` | (4, 4) | `q₄ = 1` (`p ≡ 9 (16)`) | 559 |
    | `e = 0` | (12, 12) | `q₄ = 1` | 558 |
    | `e = 0` | (12, 4) | `q₄ = 0` (`p ≡ 1 (16)`) | 585 |
    | `e = 0` | (4, 12) | `q₄ = 0` | 544 |

- **Orbit form of M16.** By §3.1, `B ≡ 8·N₃ + 4(1 + e) (mod 16)`, where `N₃ = #{x, y, z > 0}`. So M16 says:

      N₃ ≡ (3h − 4(1 + e))/8 + (1 − q₄)   (mod 2).

  This links the parity of the number of positive solutions to `h/4 mod 4`, which is a 16-rank quantity.
  - The `e = 0` branch is consistent: there `h ≡ 4 (8)`, so it is a statement about `h ≡ 4` versus
    `12 (mod 16)`.
- **Consequence for Birch sums (`birch128.py`).** This uses Birch sums directly, without assuming Tunnell.
  On all 796 primes `p ≡ 1 (8)` `< 30000` (*numerical*):
  - `S_p = c²`;
  - C1;
  - `S_p ≡ (h + 8(1 − q₄))² (mod 128)`;
  - for the 391 primes with `e = 1`: `v₂(S_p) ≥ 8 ⟺ h ≡ 8(1 − q₄) (mod 16)`.

  This is a candidate **"C1 at the next level"** for the `p = x² + 32y²` branch. It is tracked as an open
  item, not as a target, because it needs 16-rank input.

## 3. Proof route

### 3.1 The orbit identities (*proved*, elementary)

Let `n ≡ 1 (mod 8)`, and consider a solution of `x² + 2y² + d z² = n` with `d ∈ {8, 32}`. Then `x` is odd,
so `x ≠ 0`.

**(O_B)** For `d = 32`:
- The group `{±1}³` of sign changes acts freely on the nonzero coordinates. An orbit has size
  `2^{#nonzero coordinates}`.
- Orbits with `y, z ≠ 0` have size 8. Those with exactly one of `y, z` zero have size 4. Those with
  `y = z = 0` have size 2 (`n = x²`).
- Hence

      B(n) ≡ 4·(P₂(n) + P₃₂(n)) + 2·[n = □]   (mod 8).

**(O_A)** For `d = 8`:
- `n ≡ 1 (8)` forces `2y² ≡ 0 (8)`, so `y = 2u` and the equation becomes `x² + 8u² + 8z² = n`.
- The group generated by the three sign changes and the swap `u ↔ z` has order 16.
- Orbit sizes:
  - generic orbits have size 16;
  - `|u| = |z| ≠ 0` gives size 8, and counts `P₁₆(n)`, since `8u² + 8u² = 16u²`;
  - exactly one of `u, z` zero gives size 8, and counts `P₈(n)`;
  - `u = z = 0` gives size 2.
- Hence

      A(n) ≡ 8·(P₈(n) + P₁₆(n)) + 2·[n = □]   (mod 16).

**(O_c)** For `n ≡ 1 (8)`, the solutions of `x² + 2y² = n` have `y` even, so `P₂(n) = P₈(n)`. Therefore

    c(n) = B(n) − A(n)/2 ≡ 4·(P₁₆(n) + P₃₂(n)) + [n = □]   (mod 8).

**Primes.** For a prime `p ≡ 1 (8)`:
- `P₂(p) = 1`. Existence is Euler's theorem `p = x² + 2y²` for `p ≡ 1, 3 (8)`. Uniqueness holds because
  `ℤ[√−2]` is a UFD. *literature (memory)*: Cox, *Primes of the form x² + ny²*, §1–2.
- `P₁₆(p) = 1`. Fermat gives `p = a² + b²`, and `a² + b² ≡ 1 (8)` with `a` odd forces `4 ∣ b`. Uniqueness
  holds in `ℤ[i]`.
- `P₃₂(p) = e ≤ P₂(p)`, because `x² + 32z² = x² + 2(4z)²`.

So for primes:

    B ≡ 4(1 + e) (mod 8),     A ≡ 0 (mod 16),     c ≡ 4(1 + e) (mod 8).

**Corollaries.**
- **C3′ ⟺ Barrucand–Cohn**, both directions. From (O_B), `B ≡ h (mod 8) ⟺ h ≡ 4(1 + e) (mod 8)`.
- **Tunnell ⟹ T1.** If `S_p = c²`, then `v₂(S_p) = 4` if `e = 0`, and `v₂(S_p) ≥ 6` if `e = 1`.
- Gauss gives `A = 4h`, so (O_A) gives `4 ∣ h`. This is the easy half of BC and needs no genus theory.

### 3.2 What C3′ does and does not buy

The route (a) in the brief works, but it runs in the opposite direction from the one hoped for. The
splitting by the parity of `z` is exactly the genus decomposition `A = r_f + r_{f′}` of §2.1. The orbit count
then determines `B mod 8` from binary data (`P₂`, `P₃₂`), and does so with no class group at all.

The class number enters only through BC, so C3′ cannot be easier than BC:
- uniform BC needs the reduction theory, composition and quartic step listed in `docs/conjectures.md`,
  "Remaining gaps";
- the Gauss-composition / μ-action idea in (a) would amount to reproving BC.

Routes (b) and (c) of the brief collapse to the same statement:
- (b) Siegel–Weil gives exactly `B = 2h + c`. The spinor correction is absent at primes.
- (c) is Barrucand–Cohn itself.

**The real C1 gap is unchanged.** Assuming BC:

    C1  ⟺  S_p ≡ 16(1 − e) (mod 32)  ⟺  [ v₂(S_p) = 4 ⟺ p ≠ x² + 32y² ]   (given v₂(S_p) ≥ 4, l4_scoping §7).

- The right-hand side is (T1) together with its converse at the mod-32 level. Proving it means Tunnell's
  identity mod 32 (L4) or Zhao's argument (`docs/l4_scoping.md`).
- C3′ adds nothing to either.

## 4. Lean plan

**What exists.**
- `BSDTheta3h1` has `repA`, `repB`, `cT`, `predS`, hand-rolled and choice-free.
- `isqrtN` correctness is only kernel-checked below 1000 (`isqrtN_ok_lt`).
- `ClassNoBC1–4` have `classNo`, `bc_lt_20000` and `four_dvd_lt_20000`.
- `BSDpV2Chain` has `C1`, `S_mod32_of_C1` and `LamP_one_ne_of_C1`, with C1 and BC as hypotheses.
- **Not in Lean:**
  - Gauss's `r₃(p) = 12h(−4p)`, i.e. `A = 4h`. This is heavy: three-squares class-number theory.
  - A choice-free Fermat or Euler theorem for `x² + y²` or `x² + 2y²`. `Spectral/SumTwoSquares` uses
    Mathlib's `Nat.Prime.sq_add_sq` and depends on `Classical.choice`.

**Proposed modules.** All are choice-free, with axiom guards.

| module | content | est. | risk |
|---|---|---|---|
| `Millennium/TunnellOrbit1` | Uniform correctness of `sqrtAux`/`isqrtN` (invariant `lo² ≤ n < hi²`, fuel 70 for `n < 2⁶⁴`, or restate with fuel `n + 1`). Then `zCnt d m ∈ {0, 1, 2}`, with `zCnt = 1 ↔ m = 0` and `zCnt = 2 ↔ ∃ z ≥ 1, m = d z²`. | 150–250 | low |
| `Millennium/TunnellOrbit2` | The termwise reduction of `repW` mod 8 / mod 16, the sum rearrangement and the definitions of `P_k` as `sumN` counts: **`repB n % 8 = (4(P₂ + P₃₂) + 2[□]) % 8`**, **`repA n % 16 = …`** and **`cT n % 8 = (4(P₁₆ + P₃₂) + [□]) % 8`** for `n ≡ 1 (8)`. | 300–500 | low |
| `Millennium/TwoSqCF` | Choice-free Fermat (`p ≡ 1 (4) ⟹ p = a² + b²`), via Thue's lemma or Hermite–Serret descent, and uniqueness for primes. This yields `P₁₆(p) = 1`. Euler's `x² + 2y²` is analogous, but only needed for C3′. | 400–800 | medium (the existence proof is the work; the repo already has choice-free `−1` QR pieces) |
| `Millennium/BSDpV2Tunnell` | `S_mod32_of_Tunnell`: `K41.S p = predS p` and `p ≠ x² + 32y²` imply `Re S_p % 32 = 16`. Then **`LamP_one_ne_of_Tunnell`** via `LamP_one_zero_iff`. Optionally `C3prime_lt20000` from the orbit lemma and `bc_lt_20000`. | 80–150 | low |

The total is about **1–1.7 kloc**.

**What it buys.**
- The uniform non-vanishing theorem's hypothesis changes from the **conjecture** C1 plus BC to Tunnell's
  identity. That identity is a **published theorem** (Tunnell 1983, via Waldspurger), already kernel-checked
  in the repo for small `n` (`BSDTheta3h1`).
- BC is no longer needed at all, even for `p ≥ 20000`.
- **What remains:** the Tunnell identity itself, which is blocker L4 in
  `docs/theta_correspondence_plan.md`, or Zhao's route Z (`docs/l4_scoping.md`, 12–30 kloc). Only its value
  mod 32 is needed.

**C3′ + C1 in Lean.** `LamP_one_ne_of_C1` needs C1 and BC. C3′ is implied by BC (§3.1), so adding C3′ as a
hypothesis buys nothing. The `C1 ⟺ Tunnell mod 32 + C3′` split should be read as
`C1 ⟺ Tunnell mod 32 + BC`.

## 5. Verification table

| statement | range | failures | held out | script |
|---|---|---|---|---|
| `A = 4h` (Gauss; `h` by reduced forms) | 19552 primes `p ≡ 1 (8)` `< 10⁶` | 0 | 18996 in `[2·10⁴, 10⁶)` | `verify.py` |
| C3′: `B ≡ h (8)` | same | 0 | same | `verify.py` |
| BC: `4 ∣ h`, `8 ∣ h ⟺ e = 1` | same | 0 | same | `verify.py` |
| (O_B) `B ≡ 4(1 + e) (8)` | same | 0 | same (also *proved*) | `verify.py` |
| (O_A) `A ≡ 0 (16)` | same | 0 | same (also *proved*) | `verify.py` |
| (O_c) `c ≡ 4(1 + e) (8)` | same | 0 | same (also *proved*) | `verify.py` |
| general `n ≡ 1 (8)` orbit identities for `A`, `B` | all `n < 60000` | 0 | — (*proved*) | `verify.py` |
| `B ≡ h (16)` | same primes | 9791 (refuted) | — | `verify.py` |
| **M16** `B ≡ 3h + 8(1 − q₄) (16)` | same primes | 0 | fitted on `p < 50000`; 18295 held out | `mod16.py`, `verify.py` |
| genus of `f` has 2 classes; genus average `= 2h` | 556 primes `< 20000` | 0 | — | `genus.py` |
| `S_p = c²`, C1, `S_p ≡ (h + 8(1 − q₄))² (128)` | 796 primes `< 30000` | 0 | — | `birch128.py` |
| `e = 1`: `v₂(S_p) ≥ 8 ⟺ h ≡ 8(1 − q₄) (16)` | 391 primes `< 30000` | 0 | — | `birch128.py` |

## 6. Scripts (`scripts/explore/c3prime/`)

| script | what it does | run |
|---|---|---|
| `c3lib.py` | sieve; diagonal ternary theta series; `h(−4n)` for `n ≡ 1 (8)` by reduced forms (a global loop, independent of `r₃`); `P_k`; `δ(p)` | library |
| `verify.py` | every check in rows 1–9 of §5 | `python3 verify.py 1000000` (≈ 40 s) |
| `mod16.py` | functional-dependence search for `B`, `c`, `|c| mod 16` over feature sets; joint tables | `python3 mod16.py 200000 50000` (≈ 10 s) |
| `genus.py` | genus and classes of `x² + 2y² + 32z²` and `x² + 2y² + 8z²`, `|O|`, Siegel average | `python3 genus.py 20000` (≈ 70 s) |
| `birch128.py` | Birch-sum checks of `S_p = c²`, C1 and the mod-128 refinement | `python3 birch128.py 30000` (≈ 60 s) |

## 7. Open items

1. **Ledger update.** C3′ should move to "proved (paper), equivalent to BC" in `docs/conjectures.md`, and
   the "C1 ⟺ Tunnell mod 32 + C3′" line should be restated as above. This note does not edit existing files.
2. **M16 and the mod-128 refinement.**
   - Locate them, or derive them from Williams 1981 (`h ≡ T + p − 1 (16)`) and a unit formula for `c`.
   - The `e = 1` branch criterion is the natural "third-lowest 2-power" analogue of Zhao.
   - Check whether Zhao's later papers (for example on the 2-part for `p = x² + 32y²`) contain it.
     *unverified*
3. **Lean.** The `LamP_one_ne_of_Tunnell` package (§4), starting with the low-risk orbit modules. The
   choice-free Fermat theorem is the only part of real substance.
4. **Literature gap.** Read Barrucand–Cohn and Williams 1981 directly. Both were seen only as restatements;
   the Williams PDF is a scan.

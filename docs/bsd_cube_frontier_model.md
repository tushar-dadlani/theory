# Error and cost model for the analytic BSD certificates of `x³ + y³ = p`

**Status (2026-12-10):** phase 1 (model + calibration, §0–§8) and phase 2 (recommendations 1–3 implemented,
re-fitted, frontiers extended: **§9**, which supersedes the cost model of §4 and the predictions of §6). Phase 1
changed no committed module. Scripts are in
`scripts/explore/cubesum/frontier/` (§8). They are pure Python, run with `python3 -I`.

Tags used throughout:
- **[M]** measured: computed from the coefficients, or read from a build log;
- **[D]** derived: a formula or fit built from [M] data;
- **[E]** estimate: not probed.

**Correction to the brief.** The p ≡ 2 (mod 9) rank-0 frontier on main is **2153**, not 400
(`BSDCube2CertM{641,…,2153}`, `Audit/BridgeBSDCube2E2`, 55 primes). The audit doc's last status line still says 400.

## 0. Summary

| family | on main | binding constraint (first prime where it fails) | predicted frontier |
|---|---|---|---|
| rank 0, p ≡ 5 (mod 9) | < 1400 | **module time** (table rows); 1409 measured at 569 s | committed generator ≈ 1420; with `D6 = 10⁹` still ≈ 1420 (time), but no longer stuck at 2399 |
| rank 0, p ≡ 2 (mod 9) | ≤ 2153 | **module time**; 2963 measured at 715 s | ≈ 2690 with the current machinery (`D6 = 10⁹`) |
| rank 0, p ≡ 1 (mod 9), L(1) ≠ 0 | none | module time | ≈ 1780 (68 such primes below 5000, none certified yet) |
| rank 1, p ≡ 4, 7, 8 (mod 9) | < 500 | three limits close together: the List-literal stack limit (N0 > 2912, **first at p = 503**), the loss floor (generator rule fails at **607**; hard at **1129**), the point search (**≈ 1040**) | ≈ 600 as is; ≈ 1100 with generator-only fixes; beyond that, see §6 |
| rank 2, p ≡ 1 (mod 9), Λ″ | 8 primes < 500 | **memory per process** of `der2_gen` files (0.94 MB per head term): 523 measured at 6.49 GB; 631 predicted 7.2 GB | 523 (next: 631 is borderline) |
| rank 2, route T (M4) | 8 primes < 500 | module time, 0.031 s per head term | ≈ 1170 |

Main findings:
1. **Margins are never near zero at rank 0, and they are quantised [M].** L(1)/Ω = c·Ш exactly, for every rank-0
   prime below 5000:
   - p ≡ 5: c·Ш ∈ {1, 4, 16, 25, 49, 64};
   - p ≡ 2: c·Ш ∈ {2, 8, 32, 50};
   - p ≡ 1: c·Ш ∈ {9, 36, 81}.

   The margin enters N0 only through `ln(1/Λ(1))`. The head length follows a closed form to ±0.02·X (§2.1).
2. **For rank 1 and rank 2 the binding analytic quantity is L^{(r)}(1) itself, not the tail.** The
   telescoped Tₘ tables (a first-order Riemann bound on the grid λₘ = (m+1)/X) lose a fixed amount:
   - rank 1: ≈ 0.74·X absolute;
   - rank 2: ≈ 1.7·X ln X.

   So a certificate exists only if L′(1) ≳ 1.5, or L″(1) ≳ 3.4·ln X [D, fitted on all primes]. A longer head
   cannot help. This fails at 6 rank-1 primes and 8 rank-2 primes below 5000. The first ones are
   **p = 1129, 1489 (rank 1)** and **p = 1657, 1801 (rank 2)**.
3. **Generator-only bugs/limits found** (no Lean change needed, both checked by a build):
   - the rank-0 rate rounding `D6 = 10⁶` makes the head diverge for X ≳ 2000 (no head at 16 + 4 primes);
     `D6 = 10⁹` fixes it and shortens heads by 4–25% (`BSDCubeCertM1409`, `BSDCube2CertM2963` built with it);
   - `der_genM` emits U/L tables as `List Int` literals. At 6367 entries the elaborator dies with
     *Stack overflow* (`BSDCubeDer1021`, first attempt). Splitting the literal into 1500-entry chunks joined by
     `++` builds (389 s, 4.87 GB).
4. **Cost [M]: the theta-row coefficient table dominates every family** (47–66% of module time). The second
   term differs by family:
   - rank 0: the one-declaration head pass and tree linting;
   - rank 1: two quadratic terms, the exact powers rᵐ in the U/L tables and the list `drop`s in the head
     checkpoints;
   - rank 2: the Tabs2 row checks, with peak memory growing 0.94 MB per head term.
5. **Non-analytic limits [D]:**
   - descent is uniform in p for all three families (`img_inert`, `img_split`, `img_split2`), so it never binds;
   - rank 1: the generator height ĥ = L′(1)/(Ω·c·Ш) with c·Ш ∈ {3, 6, 12} [M]. It reaches 27 by p ≈ 1000 and
     87 by p ≈ 5000, so the 3-cover box search becomes infeasible from p ≈ 1040;
   - rank 2: points have ĥ ≲ 12 up to 5000, so they never bind;
   - the mod-ℓ T_p = 0 certificate cannot replace M4 at scale: it costs about p² point operations per ℓ, against
     ≈ p log p for M4.

## 1. Normalisation and families

`E_p : x³ + y³ = p`, minimal model `y² + y = x³ + k`, `4k + 1 = −27p²`. The conductor is N = 9p² for
p ≡ 2, 7 (mod 9) and N = 27p² otherwise. The root number is ε = +1 for p ≡ 1, 2, 5 and −1 for p ≡ 4, 7, 8. Write

    X = √N / 2π  ( = 0.8270 p  or  0.4775 p ),        Λ(s) = X^s Γ(s) L(E_p, s).

All generators share the grid λₘ = (m+1)/X. In rational bounds this is e^ℓ = √(N/32), β = π/√8 ∈ [1.1106, 1.1108].

Basic series:

    Λ(1)  = 2X Σ aₙ/n e^{−n/X}          (ε = +1)
    Λ′(1) = 2X Σ aₙ/n E₁(n/X)           (ε = −1)
    Λ″(1) = 4X Σ aₙ/n G₂(n/X)           (ε = +1, Λ(1) = 0)

with G₂(x) = ∫₀^∞ u e^{−x eᵘ} du. `fastan.py` computes these for all 667 primes 5 ≤ p < 5000 in 3 minutes. It uses
a_q from the sextic character with a per-q table of the six unit values. It reproduces `cert_gen.an_table` exactly
(self-test) and `rvz_u_theta.md`'s Λ₇₃(1) = 229.67171….

Classification [M]:
- p ≡ 1 (mod 9): |Λ(1)| < 10⁻¹¹ at **41 primes** below 5000 (rank 2); |Λ(1)| ≥ 229 at the other 68 (rank 0).
  The route-T gap is θ = κ/5184^{1/3} = 0.5065, so the split is unambiguous.
- The rank-2 primes are 19 37 127 163 271 379 397 433 523 631 829 883 919 937 1063 1171 1459 1531 1567 1621 1657
  1801 2089 2269 2539 2557 2647 2791 3169 3313 3457 3547 3691 3709 3907 3943 4177 4231 4447 4933 4951.

## 2. Error budgets per family

N0 is the last head index: the head is a₁ … a_{N0+1}. "Target" is the generator's stopping rule. Every rule below
was mirrored exactly (rank 0, rank 2, route T: the generators' own `design`/`plan` with fast coefficients) or in
floating point (rank 1: `margins.design1f`). Each was checked against **every committed N0** of these generators: 61 cheap rank-0 files
(25 `BSDCubeCertM<p>` + 36 `BSDCube2CertM<p>`), 45 rank-1, 8 Λ″, 8 M4. All match.

### 2.1 Rank 0 (`certM_gen.py`, `certM2_gen.py`)

Ingredients:
- **Head:** a one-pass rounded sum, Σ ⌊t·X·rᵐ/(m+1)⌋ at denominator DEN = 10¹². The running powers
  r_L^m and r_H^m are floored and ceiled.
- **Tail:** |aₙ| ≤ 4n, so tail(N0) = 4X_H r_H^{N0+2}/(1 − r_H) ≈ 4X² e^{−N0/X}.
- **Target:** S − tail > 0.1·S with S = head ≈ Λ(1)/2. So [D]:

      N0 ≈ X · ( ln(8X²/Λ(1)) + c ),    c = 0.11 ± 0.02 (all 293 rank-0 primes < 5000, D6 = 10⁹) [M]

- **Rounding:**
  - DEN: ≤ N0·10⁻¹², negligible;
  - **rate rationals at denominator D6:** |r − e^{−λ}| ≤ 2/D6 relative to λ ≈ 1/X. This biases term n by
    e^{±2n/D6} against the margin. The bias acts on Σ|terms| ≈ 60–330 × Λ(1)/2 [M]. With the committed
    D6 = 10⁶ the constant c is 0.59 ± 0.70 (p ≡ 5) and grows with X. For X ≳ 2000 the generator finds no head
    at all: 16 primes p ≡ 5 (first **2399**) and 4 primes p ≡ 2 (first **4349**) [M]. With D6 = 10⁹ every rank-0
    prime below 5000 closes, and N0 drops: 1373: 13114 → 12573; 2381: 29152 → 23259; 4091: 49807 → 37692.
- **Margin:** Λ(1) = X·Ω·(c·Ш) with the integers of §0 [M] (`L(1)/Ω` from `cslib.real_period`, exact to 10⁻³).
  So Λ(1) ≈ X·Ω ∝ p^{1/3}. The smallest margins belong to the Ш = 1 primes, e.g. p ≡ 5: 1877, 2633, 2687, 3119,
  3371, 4127 with L(1)/Ω = 1. Their only cost is +X·ln(1/(c·Ш)) ≲ 0 to +4X relative to the Ш = 64 primes.
  **Rank-0 margins never set the frontier.**

### 2.2 Rank 2, route T (`rvz_u_gen.py`, M4)

- **Target:** |Re Λ(1)| ≤ δ = 1/20 against the p-independent gap θ = 0.5065 (5184·T_p³ ∈ ℤ, Λ = κT_p).
- **Rule:** stop (in steps of 50) when the tail 2X_H·D_u·r^M ≤ 0.6δ = 0.03, with D_u = 12/(1−r) (|aₙ| ≤ 12n).
  So [D]:

      M ≈ X · ln(800 X²)                      (matches all 8 committed heads and p = 523: M = 8150)

- **Rounding:** DEN = 10¹⁸ for the running powers and terms (the enclosure at 523 is ±0.0294 [M]). The margin is
  structural, so there are no near-zero cases. The head grows like p ln p, reaching 95 500 at p = 4951.

### 2.3 Rank 1 (`der_gen.py` design, `der_genM.py` emitter)

`Λ′(1) = 2I′(1)` and `I′(1) = Σ aₙ ιₙ ∫ u e^{u−λₙeᵘ} du`.

- **Head:** term m is bounded by aₙ·ιₘ·Tₘ(±ε) (ε = 1/(k+1), k = 10⁴). The tables Uₘ ≥ Tₘ(ε) and Lₘ ≤ Tₘ(−ε) are
  **telescoped first-order along the grid**: Tₘ ≤ Tₘ₊₁ + (r^{m+1} + εTₘ)/(m+1). U starts at
  U_{N0} = Um(N0)·r^{N0+1} and L at L_{N0} = 0.
- **Tail:** |aₙ| ≤ 12n, so 12X³/(N0+2)·e^{−N0/X} [D].
- **Target:** Cc ≥ 0.3·I′(1), with N0 = ⌊f√N⌋, f = 0.5, 0.6, ….
- **Loss floor [M/D]:** Cc(N0 → ∞)/I′(1) = 1 − κ₁·X/I′(1) with κ₁ = 0.736 (fit over 314 primes, residual
  sd 0.066). That is,

      floor = 1 − 1.47 / L′(1).

  The loss comes from the Riemann telescoping of the first few Tₘ: relative error ≈ Σ_{j≥m} 1/(2j²) at small m.
  ε and the 10⁻⁴ slack in β contribute < 0.2 together (k = 10⁶ raises the floor by 0.03–0.2).
  - The committed rule needs a floor above 0.3, i.e. L′(1) > 2.1. It fails at **19 primes below 5000, the first
    at 607**.
  - Any positive target works for the Lean side. With frac = 0.05 and k = 10⁶ the hard failures are only
    **1489, 4153** (floor ≤ 0.02); with k = 10⁴: 1129, 1489, 4153, 4219, 4751, 4787 [M].
- **Margin:** L′(1) = Ω·ĥ·c·Ш [M: c·Ш ∈ {3, 6, 12} on the 45 committed points]. Its median is ≈ 7 at all p, but
  the lower tail reaches 1.0 (4153), 1.18 (1489), 1.25 (1129), 1.42 (607). These small-regulator primes set the
  rank-1 frontier. The tail constant does not.
- **Closed form [D]:** for N0 away from the floor, N0 ≈ X·(ln(24X²/Λ′(1)) + c₁) with c₁ = −0.8 ± 0.5.

### 2.4 Rank 2, Λ″ (`der2_gen.py`)

- **Head:** the same structure with six tables (D⁺, D⁻ from T(±ε), T(±2ε)).
- **Tail:** |aₙ| ≤ 12n, u² ≤ 0.5414eᵘ, so ≈ 6.5X² e^{−N0/X}.
- **Target:** frac = 0.05.
- **Loss floor [M/D]:** floor = 1 − 1.72·X ln X/I″(1) = 1 − 3.4 ln X / L″(1) (residual sd 0.11). ε is irrelevant
  (K₂ = 5·10⁵ changes nothing, [M] at 163, 523, 1657).
  - Floor < 0.05 at **1657, 1801, 2269, 3313, 3907, 3943, 4177, 4933**.
  - The committed 163 and 19 already sit at 0.20 and 0.22.

## 3. Measured margins: where they are small

From `report.out` and `r1floor.out`; all [M].

| family | smallest (normalised) margin | consequence |
|---|---|---|
| rank 0 p ≡ 5 | L(1)/Ω = 1 (Ш = 1): 40 of 112 primes, e.g. 1877, 2633, 2687, 3119, 3371, 4127 | +≤ 4X head terms vs Ш = 64; never blocking |
| rank 0 p ≡ 2 | L(1)/Ω = 2: 52 of 113, e.g. 2423, 2477, 3863, 4457, 4583, 4943 | same |
| rank 0 p ≡ 1 | L(1)/Ω = 9: 53 of 68, e.g. 1693, 2521, 2719, 3061 | same |
| rank 1 | L′(1) = 1.01 (4153), 1.18 (1489), 1.25 (1129), 1.42 (607), 1.48 (4219), 1.53 (3571), 1.74 (2203) | loss floor ≤ 0.3 → committed rule fails |
| rank 2 | L″(1) = 9.5 (19), 13.7 (37), 16.0 (3907), 16.1 (1801), 16.2 (1657), 17.1 (4933), 17.6 (163) | floor < 0.05 at the four large ones |
| route T | none (θ/δ ≈ 10 for every p) | — |

## 4. Cost model

### 4.1 Calibration builds of this study [M]

Each build was one module, `lake build` under `/usr/bin/time -v` in a capped systemd unit (8 GB, no swap), one at a
time. Imports came from a local copy of the import closure (`/var/tmp/agM_build`, 3.2 GB). Every file was produced
by the committed generators, with coefficients from `fastan` and `set_option profiler true`. The in-file
`#guard_msgs` axiom guards passed in every build (`[propext, Quot.sound]`).

| file | p | N0 (head) | theta rows | module | wall | peak RSS | breakdown (profiler, declarations ≥ 1 s) |
|---|---|---|---|---|---|---|---|
| `BSDCubeCertM1409` (D6 = 10⁹) | 1409 | 12 947 | 132 514 | 569 s | 9:51 | 5.77 GB | table 376 s (66%), head pass 23 s, tree linting 23 s |
| `BSDCube2CertM2963` (D6 = 10⁹) | 2963 | 15 356 | 166 604 | 715 s | 12:11 | 6.50 GB | table 453 s (63%), head pass 30 s, linting 29 s |
| `BSDCubeDer1021`, as generated | 1021 | 6 366 | 50 221 | — | 0:48 | 3.49 GB | **Stack overflow** elaborating the 6367-entry `List Int` UD/LD |
| `BSDCubeDer1021`, lists chunked | 1021 | 6 366 | 50 221 | 389 s | 6:42 | 4.87 GB | table 120 s, head checkpoints 83 s, U/L tables 81 s |
| `BSDCubeDer2nd523` | 523 | 3 668 | 23 976 | 438 s | 7:35 | 6.49 GB | coefficient table 206 s (21 s per 400 entries), Tabs2 rows 62 s, linting ≈ 40 s |
| `BSDRVZU523` | 523 | M = 8 150 | 69 242 | 254 s | 4:26 | 4.29 GB | table 152 s (60%), head pass 15 s |

Per-chunk growth [M]:
- rank 1 U/L chunks of 400 entries go from 1.0 s to 4.9 s, and head checkpoints of 250 terms from 1.1 s to 4.4 s.
  Both grow linearly in m, so the totals are **quadratic in N0**. The causes are the exact running powers
  r^{m+1} = (a/10⁸)^{m+1} in `chkU`/`chkL`, and `UD.drop k` / `trD.toL` at every checkpoint;
- rank-0 table chunks (4000 rows) go from 3.6 s to 10–19 s: the per-row cost grows with n.

### 4.2 Fitted curves [D]

Inputs: 17 committed p ≡ 5 builds (b4 logs) plus the calibration builds above, and 8 committed route-T builds
(build logs). The rank-1 builds on main ran in parallel, so their logged times are only upper bounds; they are used
as a check.

| family | module time | peak RSS |
|---|---|---|
| rank 0 | t ≈ 0.0070·N0 + 0.00379·rows (rms 39 s, 19 builds) | m ≈ 3.19 GB + 0.205 MB·N0 (rms 0.08 GB) |
| rank 1 | t ≈ 106 s + 0.00238·rows + 4.0·10⁻⁶·N0² | m ≈ 3.27 GB + 0.25 MB·N0 |
| rank 2 Λ″ | t ≈ 0.119·N0 | m ≈ 3.04 GB + **0.94 MB·N0** (433 ≤ 5.9 GB, 523 6.49 GB) |
| route T M4 | t ≈ 0.031·M + 8 s (rms 5 s, 9 builds) | 4.3 GB at M = 8150 |

Here rows = Σ (2·mbs(n) + 1) over prime powers n ≡ 1 (mod 3), n ≤ N0 + 1, which grows like N0^{1.5}/ln N0. With
N0 ≈ X·ln X, every family's dominant term is ≈ (p ln p)^{1.5}.

**What binds.**
- **Rank 0:** module time binds first. The 600 s line is N0 ≈ 13 000; 7 GB is N0 ≈ 18 600. The memory slope
  (0.2 MB per head term, on top of a 3.2–3.4 GB import baseline) is probably a per-declaration effect. The single-declaration head pass (`VM`, `hhead_of_F`) is the likely carrier [E].
- **Rank 1:** the quadratic terms overtake the table near N0 ≈ 7000.
- **Rank 2 Λ″:** memory per process binds at N0 ≈ 4200 (p ≈ 630). The coefficient chunks (`TbOKRX`, 400 entries)
  cost 3× the rank-1 `TbOKXR` per row and are the probable memory carrier [E].
- **Route T:** time only.

## 5. Non-analytic limits

- **Descent.** It is uniform in p for every family, so it never binds:
  - rank 1: `img_inert` (p ≡ 8) and `img_split` (p ≡ 4, 7, given `SplitData`: two small constants);
  - rank 2: `img_split2` (image of order 9).

  The per-prime inputs are FG (`fg_Ecs` / `fg_split`, generic) and the points.
- **Points, rank 1 [M/D].** On all 45 committed points, L′(1)/(Ω·ĥ(S)) is an integer: 3, 6 or 12. So the generator
  height is ĥ = Q/(c·Ш) ≤ Q/3 with Q = Λ′(1)/(XΩ) (`heights.py`). The 3-cover witness γ of `points_r1x.py` has
  log max|γ| ≈ 0.33–0.9 × ĥ (median 0.5) [M]. The search with B = 3000 covers ĥ ≲ 16. Predicted ĥ = Q/3 [D]:

  | p range | max ĥ | primes needing B > 3000 | needing B > 10⁶ |
  |---|---|---|---|
  | < 500 | 17.5 | 1 | 0 |
  | 500–1000 | 27 | 12 of 37 | 0 |
  | 1000–1500 | 37 | 15 of 36 | 8 (first 1039) |
  | 3000–5000 | 87 | 97 of 126 | 59 |

  Box search cost is ≈ B²/p. **Points bind rank 1 from p ≈ 1000.** Beyond that you need Heegner points (as
  `heegner_ep.py` does for the congruent family) or a 9-cover / 3-descent on the 3-cover.
- **Points, rank 2.** The regulator is det of a 2×2 pairing, R ≤ Q/3 ≤ 140 up to 5000, so generator heights are
  ≈ √R ≲ 12. Small solutions of x³ + y³ = pz³ suffice (`r2_points.py`); points never bind.
- **Mod-ℓ T_p = 0 instead of M4 [E, not probed].** `rvz_modl_cert.py` evaluates
  T̃ = Σ_{x∈(O/p)^*} χ(x)/(X([x]P) − 12) in F_ℓ for ℓ = N(1 + 3pβ).
  - Replacing M4 also needs:
    - an a-priori bound 5184|T_p|³ < Πℓ. A crude series bound |Λ(1)| ≤ 24X² gives ≈ 3·10⁴·p⁶, so three ℓ of
      ≈ 10⁹ at p = 5000;
    - the Lean glue (reduction hom on E[p], a prime above ℓ; ≈ 0.5–1 kloc Audit, not in the repo).
  - Cost: (p² − 1) point evaluations per ℓ, ≈ 15–20 modular multiplications each. At the kernel's measured
    ≈ 3 ms per theta row (one modexp mod p), that is hours at p ≈ 1000 (1.4·10⁶ points × 3 ℓ). M4 there costs
    10 min, and its head grows only like p ln p.
  - **Verdict:** keep M4. Mod-ℓ is a cross-check for small p (and splittable across modules), not a scaling route.

## 6. Predicted frontier per family (≤ 7 GB per process, ≤ 10 min per module) and recommendations

From `costmodel.out`: the first prime at which each constraint fails [D].

**Rank 0, p ≡ 5.**
- Committed generator: time 1373 (built at 568 s: at the line), RSS 1733, no head 2399.
- D6 = 10⁹: time **1427**, RSS 2273, no head never.
- So "every p ≡ 5 below 1400" is already at the time line. 1409 builds in 569 s with D6 = 10⁹, and the next few
  are marginal.

**Rank 0, p ≡ 2.**
- Committed: time 2549, RSS 3323, no head 4349.
- D6 = 10⁹: time **2693**, RSS 3701.
- Extending from 2153 to ≈ 2690 with the existing generator plus D6 = 10⁹ is about 14 primes at 6–10 min each.

**Rank 0, p ≡ 1 (L(1) ≠ 0).** Not certified at all yet. The same machinery reaches ≈ 1780 by time.

**Rank 1.** The committed generator stops at three nearby points:
- N0 > 2912 at **503**: the List literal stack limit, somewhere between 2912 and 6367 entries [M];
- the frac-0.3 rule fails at **607**;
- time reaches 600 s at 1223, and the point search needs B > 10⁶ from ≈ 1040.

With generator-only fixes (frac 0.05, k = 10⁶, chunked lists):
- the first hard failure is **1489** (1129 needs k = 10⁶; its floor is 0.05);
- time binds at **1367**.

So the realistic rank-1 frontier is ≈ 1000–1100, **set jointly by the point search and the 1129/1489 small-L′
primes**.

**Rank 2.**
- Λ″: memory 631 (predicted 7.2 GB), time 829, no head 1657.
- Route T M4: time 1171.
- Points and descent never bind.

So 523 is certifiable now. Build `BSDCubeDer2nd523` (6.49 GB, 438 s) and `BSDRVZU523` (254 s), then add the
Audit glue. 631 needs the Λ″ memory fix below.

Recommendations, ordered by value per effort:
1. **Generator-only (no Lean change):**
   - add D6 = 10⁹ to `certM_gen` / `certM2_gen`;
   - chunk the `List Int` literals in `der_genM` (and check `der2_gen`/`rvz_u_gen` tables, which are Braun
     trees);
   - lower the rank-1 target to frac 0.05 with k = 10⁶.

   These are all exercised by `frontier/gen.py`. They unlock rank 1 to ≈ 1100 and prevent the rank-0 cliff at 2399.
2. **Split certificates across modules.** The table chunks `htb*_c` and the U/L chunks are independent theorems
   over shared data. Put the data (trees, tables) in one module, the chunks in k modules, and the join in a last
   one. This removes the 10-min-per-module limit for every family; only per-process memory and total CPU remain.
   No new mathematics needed.
3. **Prime coefficients from the character formula instead of theta rows.** `ap_ED` (`BSDSApZ`) gives
   a_q = −Tr(conj(χ)π); supply π per prime as data. This replaces Σ√n rows by O(N0·log p) work and removes the
   dominant term of every family (47–66% now). After 2 + 3 the rank-0 limit becomes memory at N0 ≈ 18 600
   (p ≡ 5 ≈ 2270, p ≡ 2 ≈ 3700). Splitting the head pass `sumGoF` into checkpoints (as rank 1 does) would push that
   further.
4. **Rank 1/2 tables:**
   - round the running powers rᵐ to 10⁻¹² as `der2_gen`'s PU table does, and index the head checkpoints into the
     tree instead of `List.drop`. This removes both N0² terms;
   - replace the first-order Riemann telescoping by a second-order (trapezoid/convexity) bound, or by a
     sub-grid for the first ~X/10 indices. That shrinks the loss floor and closes 1129, 1489, 4153, … (rank 1) and
     1657, 1801, … (rank 2), which no head length can fix today.
5. **Rank 1 points beyond ≈ 1000:** a Heegner-point generator (high-precision modular parametrisation) or a deeper
   descent. A larger box search will not do it.
6. Do not pursue mod-ℓ as a replacement for M4.

## 7. What is measured vs derived

- **[M]:**
  - every margin, classification and head length below 5000 (`margins.json`, `r0d6.json`, `r1floor.json`);
  - the c·Ш quantisation;
  - the point heights of the committed points;
  - all build times, RSS and profiles (§4.1, b4 logs, build logs).
- **[D]:**
  - the closed forms for N0;
  - the loss-floor fits;
  - the cost curves;
  - the predicted-ĥ table;
  - the frontier predictions;
  - the rank-2 time model, which rests on one calibration point; its memory slope rests on two (one of them a
    README upper bound).
- **[E]:**
  - the mod-ℓ cost;
  - which declaration carries peak memory (no per-declaration RSS was measured);
  - the effect of recommendations 2–5.

## 8. Scripts (`scripts/explore/cubesum/frontier/`)

| script | what it does | output |
|---|---|---|
| `fastan.py` | fast aₙ, Λ, Λ′, Λ″ (self-test vs `cert_gen.an_table`, E₁, G₂) | — |
| `margins.py` | per prime < 5000: family, margin, generator N0 (exact or mirrored), rows, loss floor, M4 head | `margins.json` (3 min, 8 cores) |
| `report.py` | per-family tables, closed-form constants, smallest margins | `report.out` |
| `r0d6.py` | rank-0 N0 with D6 = 10⁹ | `r0d6.json` |
| `r1floor.py` | rank-1 loss floors (k = 10⁴, 10⁶) and N0 under frac 0.05 | `r1floor.json`, `r1floor.out` |
| `heights.py` | BSD regulator bounds, calibration on the committed points | `heights.out`, `heights.json` |
| `gen.py` | runs the committed generators with fast coefficients; `--profile`, `--d6=9`, `--chunk-lists` | Lean files |
| `calib_build.sh` | one capped calibration build | build log |
| `profsum.py` | profiler log → seconds per declaration kind | — |
| `costmodel.py` | fits and frontier prediction | `costmodel.out` |
| `calib.json` | the calibration measurements of §4.1 | — |

The calibration Lean files are not committed. Regenerate them with `gen.py KIND p OUTDIR --profile [...]`:
- `r0 1409 --d6=9`
- `r0b 2963 --d6=9`
- `r1 1021 --chunk-lists`
- `r2 523`
- `u 523`

## 9. 2026-12-10, phase 2: recommendations 1–3 implemented, re-fit and new frontiers

Everything in this section was built under the same conditions as §4.1: `lake build` under `/usr/bin/time -v`,
capped unit (8 GB, no swap), one build at a time, imports from a local copy of the import closure. Times are the
module times lake prints; RSS is the peak of the process. The in-file axiom guards passed in every build. During
the extension batches (§9.4) the machine also ran point searches on 5 of its 8 cores, so those times are ≈ 10–40%
high; the calibration rows of §9.2 were built with the machine otherwise idle.

### 9.1 What changed

- **Generators (rec. 1)**, every change behind a flag; the defaults still reproduce the committed files byte for
  byte (checked: `certM_gen` 383, `certM2_gen` 641, `der_genM` 103 and 499, `der2_gen` 37 and 433, `rvz_u_gen` 37
  and 433):
  - `certM_gen.py` / `certM2_gen.py --d6=9` (rate rationals at 10⁹);
  - `der_genM.py --chunk` (`List Int` literals in 1500-entry chunks joined by `++`), `--frac`, `--k`;
    `der_gen.plan(p, frac, k)` passes `k` through;
  - `--fast` in all five generators (below).
- **Prime coefficients by the character formula (rec. 3)**, `Millennium/BSDCubeApFast.lean` (choice-free):
  - `TbOKF E tr st pd m`: the check of table entry m + 1. Zero off n ≡ 1 (mod 3); 1 at n = 1; a prime q
    (trial division `primeF`, fuel 1000) has `a_q = trW (−conj(χ₆(4E)) · (a + bω))` with the primary
    π = a + bω and w = −a·b⁻¹ mod q supplied as data (`pd`), checked by `N(π) = q`, `π ≡ 2 mod 3`,
    `w² + w + 1 ≡ 0`, `a + bw ≡ 0 (mod q)`; χ₆ is the fast power-mod `chiK6M`; bad primes give 0; prime powers
    the Hecke recursion; composites the coprime split recorded in `st`;
  - `tb_aNF`: `(∀ m < N+1, TbOKF …) → ∀ m < N+1, CF.aN (WXc k) (m+1) = tr.get 0 m`, the conclusion every
    certificate needs. Its proof goes through `SX.ap_ED` (`BSDSApZ`), `SX.apkZ_change`, `CF.aN_split`,
    `thetaX_eq_aN` / `thetaG_mod3M` (n ≢ 1 mod 3) and the Hecke recursion;
  - wrappers with the same conclusions as the committed ones: `cube_certF_apart`, `cube2_certF_apart` (rank 0),
    `cube_der_apartCF` / `KF` (rank 1), `BSDCubeApFast2.cube_der2_apartF` (Λ″); route T uses `tb_aNF` directly.
- **Rank-0 head pass in checkpoints**: `goT` (the strict pass reading the tree), `goT_add`, `goT_step`,
  `CCertM.hhead_of_T`. The generators emit 2000-term chunks `hg…_j` (each its own `decide +kernel`) and a
  chain; `hheadM` then needs only the end state.
- **Compact literals**, `Millennium/BSDCubeTreeLit.lean`: term elaborators `btmZ%`, `btmN%`, `btmZ3%`, `listZ%`
  build the Braun trees / lists from a string as one `Expr`. Finding [M]: with written-out trees half of the
  module time was spent writing the `.ilean` (info trees of ~10⁵ syntax nodes): `BSDCubeCertF1409` wrote its
  `.olean` at 3 min and its `.ilean` at 6 min. `noncomputable` alone did not help; the elaborators did.
- **Split modules (rec. 2)**, `scripts/explore/cubesum/modsplit.py` + `certF_gen.py`: `<M>a` holds the data and
  every definition, `<M>b`, `<M>c`, … the heavy kernel checks (theorems `…_<j>` proved by `decide +kernel`), grouped
  to ≤ 240 estimated seconds each (`certF_gen.COST`), and `<M>` the assembly, the certificate and the axiom guards.
  Parts import only `<M>a`, so the 10-minute limit is now per part.
  `python3 -I certF_gen.py {r0,r0b,r1,r2,u} p OUTDIR [--parts=N] [--budget=S] [--profile]`.
- **Generator speed**: `certF_gen.design1_int` is `der_gen.design` with the U/L tables in integer floor/ceil
  (identical output, checked at 103 and 499). The `Fraction` version is cubic in N0 because of the exact rᵐ
  (minutes at N0 ≈ 6000); the integer one takes 3 s at 1021.

### 9.2 Calibration, before and after [M]

| file | p | N0 / M | before (§4.1): module, RSS | after: modules (a + b [+ c] + final), RSS | profile after (b parts) |
|---|---|---|---|---|---|
| rank 0, `BSDCubeCertF1409` | 1409 | 12 947 | 569 s, 5.77 GB | 12 + 52 + 63 + 14 = **141 s**, **4.49 GB** | table 7 × 2000 entries ≈ 12 s each, head pass 7 × 2000 terms ≈ 3 s each |
| rank 0, `BSDCube2CertF2963` | 2963 | 15 356 | 715 s, 6.50 GB | 12 + 128 + 14 = **154 s**, **4.49 GB** | table 10.6–13.1 s per 2000, head pass 2.0–3.3 s per 2000 |
| rank 1, `BSDCubeDerF1021` (frac 0.3, k 10⁴, as §4.1) | 1021 | 6 366 | 389 s, 4.87 GB | 13 + 179 + 17 = **209 s**, **4.74 GB** | table 35 s (was 120), head checkpoints 53 s (83), U/L 73 s (81) |
| Λ″, `BSDCubeDer2ndF523` | 523 | 3 668 | 438 s, 6.49 GB | 13 + 87 + 13 = **113 s**, **4.29 GB** | table 18 s (was 206), Tabs2 rows 53 s |
| route T, `BSDRVZUF523` | 523 | 8 150 | 254 s, 4.29 GB | 12 + 71 + 13 = **96 s**, 4.43 GB | table 46 s (was 152), pass 12.5 s |

Intermediate rank-0 steps at 1409 [M]: fast table with written-out trees 360 s / 6.10 GB (table 80 s, ≈ 190 s
writing the `.ilean`); plus compact literals, one module: 104 s / 5.53 GB. Per-declaration RSS then showed the
memory carrier: the single-declaration head pass `VF1409` took the process from 3.3 GB to 5.5 GB. With the head
pass in checkpoints the peak is 4.5 GB at every N0 built (up to 18 421, §9.4). This settles the [E] of §7.

### 9.3 Re-fitted costs [D]

| family | heavy kernel time (split over parts) | per-part peak RSS | imports + overhead per part |
|---|---|---|---|
| rank 0 | ≈ 0.0063 s per table entry + 0.0016 s per head term ≈ **0.008·N0** | **4.5 GB, flat** in N0 (12 000–18 400) | ≈ 12 s (data part, 3.3 GB) + 14 s (final) |
| rank 1 | table ≈ 0.0055·N0 + U/L tables and head checkpoints ≈ 3.1–3.5·10⁻⁶·N0² | 4.7 GB at N0 = 6366 | same |
| Λ″ | table ≈ 0.005·N0 + Tabs2 rows ≈ 0.0144·N0 | 4.3 GB at 3668 (was 6.49) | same |
| route T | table ≈ 0.0056·M + pass ≈ 0.0015·M | 4.4 GB at 8150 | same |

The coefficient table is no longer the dominant term in any family: per entry it costs 4.6× less than the theta
rows at 1409 (6.3 ms against 29 ms) and grows only mildly with n (the q-th power-mod). The remaining quadratic
terms are the rank-1 U/L tables and head checkpoints (rec. 4, not done).

### 9.4 Extension batches [M]

**Rank 0** (`certF_gen.py r0 / r0b`, D6 = 10⁹, one heavy part each, budget 240 s):

| family | primes built | N0 | heavy part (b) | data part (a) | final | peak RSS |
|---|---|---|---|---|---|---|
| p ≡ 5 | 16: 1409, 1427, 1481, 1499, 1553, 1571, 1607, 1697, 1733, 1787, 1823, 1877, 1913, 1931, 1949, 2003 | 11 001 – 18 421 | 80 – 206 s | 12 – 15 s | 11 – 17 s | 4.46 – 4.58 GB |
| p ≡ 2 | 23: 2207, 2243, 2297, 2333, 2351, 2423, 2441, 2459, 2477, 2531, 2549, 2621, 2657, 2693, 2711, 2729, 2801, 2819, 2837, 2909, 2927, 2963, 2999 | 9 487 – 15 356 | 74 – 120 s | 11 – 13 s | ≈ 13 s | 4.42 – 4.52 GB |

The heavy part fits 0.0078·N0 (idle) to 0.011·N0 (loaded). The Audit bridges `BridgeBSDCubeEF` /
`BridgeBSDCube2EF` took 249 s / 283 s and 4.7 / 4.8 GB (they import every certificate of the family).

**Rank 1** (`certF_gen.py r1`, frac = 0.05, k = 10⁶, 1 or 2 heavy parts):

| primes built | N0 | heavy parts (b [+ c]) | data / final | peak RSS |
|---|---|---|---|---|
| 43: 503, 521, 547, 557, 571, 593, 601, 607, 619, 643, 647, 673, 683, 691, 701, 709, 719, 727, 733, 751, 769, 773, 787, 809, 823, 827, 853, 859, 863, 877, 881, 907, 953, 967, 971, 997, 1021, 1033, 1051, 1069, 1087, 1093, 1097 | 1 476 – 6 270 | 28 s (547) – 180 s (1097) | 12 – 14 s / 13 – 18 s | 3.93 – 4.80 GB |

Fit [D]: heavy ≈ 10 s + 0.0055·N0 + 3.5·10⁻⁶·N0². 607 (L′(1) = 1.42, where the committed frac-0.3 rule had no
head) built at N0 = 5046 with frac 0.05. Points (`points_r1x.run`, the 3-cover box search): found with B = 4000
for 36 of the 46 rank-1 primes in (500, 1100), with B = 40 000 for the five inert 557, 647, 773, 809, 881, with B = 12 000 for 571 and 967; **not found** for 661 and 1039 (B = 12 000, ≈ 17 min each) and 1061
(inert, B = 2·10⁵, 22 min). Those three are left out.

### 9.5 New predicted frontier per family [D]

Limits per part: ≤ 7 GB, ≤ 10 min. With the split every family's time is now total CPU, not a per-module wall.

| family | now proved (Audit) | binding constraint after recs 1–3 | predicted frontier |
|---|---|---|---|
| rank 0, p ≡ 5 | every prime < 2010 (`BridgeBSDCubeEF.BSD_cube_provedF`) | none analytic or per module below 5000: RSS 4.5 GB flat, ≈ 0.008·N0 s per prime (N0 ≤ 45 005 below 5000 with D6 = 10⁹, so ≤ 6 min CPU in ≤ 2 parts) | **every p ≡ 5 below 5000** (58 more primes, ≈ 4 CPU-hours) |
| rank 0, p ≡ 2 | every prime < 3000 (`BridgeBSDCube2EF.BSD_cube2_provedF`) | same | **every p ≡ 2 below 5000** (35 more primes, N0 ≤ 27 234) |
| rank 0, p ≡ 1, L(1) ≠ 0 | none | **not analytic**: the bridge needs rank E(ℚ) = 0, and descent cannot give it (§9.6) | none without a new rank-0 argument |
| rank 1 | every p ≡ 4, 7, 8 < 1100 except 661, 1039, 1061 (`BridgeBSDCubeR1Y.BSD_cube_rank1_allF`, 85 primes) | **points** (3-cover box search fails at 661, 1039 with B = 12 000 and at 1061 with B = 2·10⁵); then the loss floor at 1129 (k = 10⁶ needed) and 1489 (hard) | analytic certificates to ≈ 1450 (≈ 10 s + 0.0055·N0 + 3.5·10⁻⁶·N0² per prime, N0 ≈ 9000 at 1450: ≈ 6 min CPU in 2–3 parts); BSD statements limited by points from ≈ 1000 (doc §5 prediction confirmed) |
| rank 2, Λ″ | 8 primes < 500 (unchanged) | the loss floor (1657, 1801); memory no longer binds (4.3 GB at 523) | ≈ 1650 analytically; 523 and 631 now buildable |
| rank 2, route T | 8 primes < 500 (unchanged) | CPU only (≈ 0.007·M s, M ≈ X ln(800X²)) | the T_p = 0 certificate for every p ≡ 1 below 5000 (M ≤ 95 500 → ≈ 11 min CPU in parts); rank-2 BSD as a whole stays bounded by Λ″ (≈ 1650) |

New Lean modules of this phase: `BSDCubeTreeLit`, `BSDCubeApFast`, `BSDCubeApFast2`; certificates
`BSDCubeCertF<p>{a,b,}` (16), `BSDCube2CertF<p>{a,b,}` (23), `BSDCubeDerF<p>{a,b,[c,]}` (43); Audit
`BridgeBSDCubeEF`, `BridgeBSDCube2EF`, `BridgeBSDCubeR1An3`, `BridgeBSDCubeR1Y`. Scripts: `certF_gen.py`,
`certF_audit.py`, `r1y_gen.py`, `apfast.py`, `modsplit.py`.

Rank 2 at 523 was not carried to an Audit statement: it needs the Λ″ and route-T certificates (both built here as
calibration, not committed), the rank-2 points and the RVZFinal-style glue; that is a separate step.

### 9.6 p ≡ 1 (mod 9), L(1) ≠ 0: skipped

The rank-0 bridge `BridgeBSDeL.BSDAt_of_apartE` needs `Module.rank ℤ E(ℚ) = 0`. For p ≡ 2, 5 that comes from
`BridgeBSDCubeRank.Ecs_rank` (the descent shows E(ℚ) is torsion: `Ecs_two_torsion`). For p ≡ 1 the descent in the
repo (`img_split2`) has image of order 9 for every such p and so bounds the rank by 2, not 0. At a prime with
L(1) ≠ 0 the rank is 0, so the gap is a nontrivial Ш[φ]-part (consistent with the measured L(1)/Ω ∈ {9, 36, 81},
§0): no descent through this isogeny can prove rank 0, at any of the 68 such primes below 5000. Rank 0 there
needs Coates–Wiles-type input (L(1) ≠ 0 ⇒ E(ℚ) finite for CM curves), which is not formalised (`BSDLedger`). The analytic certificate (L(1) ≠ 0) would build with the rank-0 machinery, but it would prove
nothing about BSD, so it was not generated.

### 9.7 2026-12-12, rank 1 to 1500: Heegner points, staged powers, two exceptions [M]

**Points.** `points_heegner.py` (needs the cypari2 venv, `/var/tmp/pari-venv/bin/python -I`) takes PARI's
`ellheegner` on `Y² = X³ − 432p²` as an untrusted oracle, picks the sign of `Y` whose class is the `ξ` of
`points_r1x.run`, computes `γ = (κ/ξ)^{1/3}` exactly and the odd-numerator multiple, and writes the
`points_r1x.run` record (`points_heegner.jsonl`). Lean re-checks all of it (`rank_ge_one_of`, `ClsX`). About 1 s per
prime; a point for every one of the 30 rank-1 primes tried (661, 1039, 1061 and every p ≡ 4, 7, 8 in (1100, 1500)),
heights 2.5–37.2 (661: 23.9, 1039: 30.9, 1061: 33.6, 1327: 37.2). PARI's `ellanalyticrank` gives 1 at all 30.
So the point search no longer binds (§9.5).

**Stack overflow at N0 ≈ 6500.** `BSDCubeDerF1151` (N0 = 6578) failed in the assembly module with "Stack overflow
detected. Aborting." (exit 134). Bisected to `tabsDF1151.hUe := by decide +kernel`, which contains `pwQ r 6579`:
the kernel evaluates `(…(1·r)·r…)·r` by native recursion of depth n. Depth 6271 (1097) and 6401 (the last U/L chunk
of 1151) are fine, 6579 is not. The same applies to the last Cc check (`pwQ r (N0 + 2)`) and, for N0 ≳ 6500, to
the U/L chunks (`chkU_ok … (pwQ r (A0 + 1))`). Fix without touching existing Lean: `BSDCubeDerStage.stage_ok`
(`(a && decide P) = true → P`, axiom-free) and `certF_gen.py r1 --stage=S`: those checks become
`decide +kernel` on `decide (0 ≤ pwQ r S) && decide (0 ≤ pwQ r 2S) && … && decide P`, so the kernel caches
the shared subterms `pwQ r (jS)` and never recurses deeper than S. Checked: the unstaged `hUe` of 1151 overflows,
the staged one (S = 2000) builds. Used for the 14 primes with N0 > 6300; the other 11 use the unchanged generator.
Without `--stage` the generators reproduce the committed files byte for byte (checked `certF_gen r1 1097`,
`der_genM 499`).

**Builds** (`certF_gen.py r1`, frac 0.05, k = 10⁶; seconds per module as lake prints them; one prime per capped
unit, its heavy parts in parallel; peak RSS of the largest process):

| p | N0 | a / heavy parts / final | wall | RSS GB |
|---|---|---|---|---|
| 661 | 3091 | 23 / 61 / 16 | 116 | 4.34 |
| 1039 | 4858 | 12 / 97, 36 / 18 | 141 | 4.53 |
| 1061 | 4961 | 13 / 97, 34 / 14 | 138 | 4.50 |
| 1123 | 3032 | 14 / 63 / 16 | 111 | 4.37 |
| 1151 | 6578 (staged) | 13 / 137, 58 / 14 | 173 | 4.82 |
| 1187 | 6167 | 14 / 129, 51 / 18 | 176 | 4.65 |
| 1201 | 6240 | 11 / 125, 54 / 23 | 171 | 4.79 |
| 1213 | 3638 | 12 / 63, 20 / 15 | 103 | 4.38 |
| 1223 | 8261 (staged) | 13 / 193, 42, 76 / 26 | 245 | 5.04 |
| 1231 | 3692 | 13 / 65, 20 / 16 | 107 | 4.35 |
| 1237 | 7070 (staged) | 13 / 165, 69 / 19 | 210 | 4.69 |
| 1249 | 3372 | 12 / 71 / 15 | 111 | 4.38 |
| 1259 | 7196 (staged) | 13 / 163, 68 / 19 | 207 | 4.90 |
| 1277 | 6635 (staged) | 13 / 145, 63 / 16 | 188 | 4.86 |
| 1291 | 6708 (staged) | 13 / 145, 60 / 15 | 186 | 4.74 |
| 1303 | 3908 | 12 / 73, 21 / 16 | 113 | 4.40 |
| 1321 | 3962 | 13 / 78, 25 / 16 | 119 | 4.43 |
| 1327 | 6895 (staged) | 13 / 158, 65 / 15 | 199 | 4.99 |
| 1367 | 9234 (staged) | 15 / 306, 71, 153 / 19 | 353 | 4.89 |
| 1381 | 9328 (staged) | 19 / 319, 53, 105 / 19 | 376 | 5.03 |
| 1399 | 7996 (staged) | 18 / 188, 37, 75 / 17 | 236 | 4.76 |
| 1429 | 4715 | 17 / 86, 29 / 13 | 130 | 4.57 |
| 1439 | 7477 (staged) | 13 / 164, 29, 58 / 15 | 205 | 4.86 |
| 1447 | 4775 | 19 / 91, 33 / 18 | 142 | 4.51 |
| 1453 | 7550 (staged) | 14 / 181, 38, 71 / 16 | 226 | 4.90 |
| 1471 | 8407 (staged) | 19 / 206, 42, 77 / 17 | 256 | 5.12 |
| 1483 | 4448 | 18 / 82, 25 / 13 | 127 | 4.49 |
| 1493 | 9309 (staged) | 14 / 244, 54, 101 / 19 | 290 | 5.22 |

Total 5155 s wall for the 28 certificates. Part `b` always takes 2–3× the other heavy parts (it gets the table
`htb` and the first U/L chunks; `certF_gen.COST` underestimates them). At 1381 it is 319 s, so below ≈ 1800 the
10-minute part limit is still safe, but the split should be rebalanced before going much further.

**Exceptions 1129 and 1489: the loss floor is negative.** With the integer design of `certF_gen.design1_int`
(rate rationals at 10⁸), Cc(N0)/I′(1) at head length f·√N:

| p | k | f = 2 | 3 | 4 | 6 |
|---|---|---|---|---|---|
| 1129 (L′ small, I′(1) = 583) | 10⁶ | −0.0188 | −0.0138 | −0.0138 | −0.0138 |
| 1129 | 10⁸ / 10¹⁰ | | −0.01237 / −0.01236 | | |
| 1489 (I′(1) = 725) | 10⁶ | | −0.1597 | | −0.1597 |
| 1489 | 10¹⁰ | | | −0.1576 | |

So no head length and no ε give a certificate at either prime; `certF_gen.py r1 1129` fails at every frac
(0.05, 0.04, 0.03: the plan runs past its table). The float mirror of `r1floor.py` had 1129 just positive at
k = 10⁶ (f6 = +0.048); the measured integer design is −0.012 to −0.014, so the doc's §6 hope ("1129 needs
k = 10⁶") does not hold. Closing these needs recommendation 4 of §6 (a second-order telescoping or a finer grid
in the first ~X/10 terms), which changes the certificate's Lean side.

**Audit.** `BridgeBSDCubeR1An4` (analytic rank 1, 28 primes) and `BridgeBSDCubeR1Z` (`r1z_gen.py`): per prime
`rank_one_E<p>_uncond`, `BSD_E<p>_rank1`, and
- **`BSD_cube_rank1_below`**: `∀ p, IsPrime p → p % 9 = 4 ∨ p % 9 = 7 ∨ p % 9 = 8 → p < 1500 → p ≠ 1129 → p ≠ 1489 →
  ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`;
- **`BSD_cube_rank1_below1129`**: the same for p < 1129 with no exceptions.

The case split is one kernel check `okZ_all : (List.range 1500).all okZ = true` (trial division `hasDivZ`, which
`IsPrime` refutes, and list membership). `decide` on the ∀-statement itself fails: instance synthesis breaks on
the 85-element `Finset` literal, and on `Nat.decidableBallLT` at bound 1100 (max recursion).

**Frontier now.** Rank 1 is proved for every p ≡ 4, 7, 8 below 1500 except 1129 and 1489. The analytic side
binds next: the floor (1129, 1489, then 4153, …) and CPU (§9.4 fit: heavy ≈ 10 s + 0.0055·N0 + 3.5·10⁻⁶·N0²
per prime, plus ≈ 30 s for the data and final modules). Points do not bind anymore.

### 9.8 2026-12-12, second-order telescoping: 1129 and 1489 closed [M]

**Which inequality loses.** The rank-1 tables bound `Tₘ(±ε) = ∫ e^{±εu − λₘeᵘ} du` by telescoping along the grid
with `e^{−a} − e^{−b} ≤ (b − a)e^{−a}` (upper, `telUE`) and `≥ (b − a)e^{−b}` (lower, `telLE`). For ε → 0 the
increments are `∫_{λₘ}^{λₘ₊₁} e^{−t}/t dt`, bounded by left/right Riemann sums: the loss at small m is
`Σ (1/j − log(1 + 1/j)) = γ ≈ 0.58` (U) and `1 − γ ≈ 0.42` (L), times `ιₘ ≈ X/(m+1)` and |aₙ|: the 0.74·X of §2.3.

**Second-order steps** (`Millennium/BSDCubeApFast3`, choice-free):
- upper (`tel_pt2`): split at the midpoint and use AM-GM `2e^{−(a+b)/2} ≤ e^{−a} + e^{−b}`:
  `e^{−a} − e^{−b} ≤ (b − a)(¾e^{−a} + ¼e^{−b})`;
- lower (`tel_ptL2`): `e^{d} ≥ (1 + d/2)²`: `e^{−a} − e^{−b} ≥ e^{−b}((b − a) + ¼(b − a)²)`;
- on the grid (`telUE2`, `telLE2`, with `TQ_rec` for `T(x+1)`, `T(x+2)` and `q₀ ≤ λₘ₊₁ − λₘ`) these give the local
  checks `PU2`, `PL2` (`TabsE2`), the chains `chainUE2`, `chainLE2`, and `LamPED_one_geE2`, `cube_der_apartCF2/KF2`.

**Loss floor Cc/I′(1)** (float mirror of the integer design, head 4√N, k = 10⁶; `old` reproduces §9.7):

| p | L′(1) | old | U2 + L¼ (built) | U4 + L⅜ | trapezoid + L½ |
|---|---|---|---|---|---|
| 607 | 1.42 | +0.120 | +0.473 | +0.685 | +0.826 |
| 1129 | 1.25 | −0.014 | **+0.376** | +0.611 | +0.765 |
| 1489 | 1.18 | −0.160 | **+0.270** | +0.527 | +0.699 |
| 4153 | 1.01 | −0.802 | −0.300 | +0.002 | +0.203 |
| 4219 | 1.48 | +0.016 | +0.363 | +0.570 | +0.709 |
| 4751 | | −0.101 | +0.180 | +0.348 | +0.460 |

"U4 + L⅜" (four-point dyadic AM-GM, `(1 + d/4)⁴`) and the exact trapezoid are not formalised; 4153 needs at least
U4 + L⅜ (margin 0.002) — more realistically the trapezoid bound (`(2 − d)eᵈ ≤ 2 + d`).

**Rank 2 (Λ″, not formalised).** The same steps in the base tables of `der2_gen` and in its D-chain
(`P = e^{xu} − e^{yu} ≥ 0`, same pointwise lemmas) give, at head 3·√N: 1657: −0.461 → −0.287 (base only) → +0.039
(base + D); 1801: −0.492 → −0.318 → +0.014; 163: +0.197 → +0.515. Positive but too thin to rely on; rank 2 needs
the higher-order variant.

**Certificates** (`certF_gen.py r1 p --tel2 --stage=2000`, frac 0.05; without `--tel2` the outputs are byte-identical,
checked 1097, 1151 staged, `der_genM 499`, `r1z_gen` B):
- 1129: N0 = 8213, `CcE ≥ 959/25` (Cc ≈ 38.36, I′(1) ≈ 583.1); modules a / b / c / d / final = 13 / 268 / 44 / 79 / 21 s,
  peak RSS 5.31 GB (parts in parallel);
- 1489: N0 = 11605, `CcE ≥ 9743/250` (Cc ≈ 38.97, I′(1) ≈ 724.8), `--budget=150` (6 heavy parts, built two at a
  time): a 15 s; b / c 394 / 195 s (6.43 GB); d / e 40 / 63 s; f / g 78 / 116 s; final 27 s (4.37 GB). Part `b`
  again takes ≈ 3× its estimate (table `htb` plus the first U/L chunks): at N0 ≈ 11 600 it is 394 s, so `COST`
  needs rebalancing before larger heads.

**Audit.** `r1z_gen.py points_heegner.jsonl 1500 --extend 1129 1489` (points from §9.7's `points_heegner.jsonl`):
`BridgeBSDCubeR1An5` (analytic rank 1), `BridgeBSDCubeR1Z2`: `BSD_E1129_rank1`, `BSD_E1489_rank1` and
**`BSD_cube_rank1_below1500`**: `∀ p, IsPrime p → p % 9 = 4 ∨ p % 9 = 7 ∨ p % 9 = 8 → p < 1500 →
∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`, no exceptions.
Build: R1An5 72 s, R1Z2 56 s, peak 5.11 GB. **Rank 1 is now proved for every prime p ≡ 4, 7, 8 (mod 9) below 1500.**


### 9.9 2026-12-12, cost re-fit, dyadic telescoping (`BSDCubeApFast4`), scale rounding, rank 1 to 2000 [M]

**1. Cost model re-fit** (`frontier/cost_fit.py`, `certF_gen.py --cost=fit`). Fitted on the 66 heavy parts of
§9.7/§9.8 (per-part seconds as lake printed them), with the blocks read back from the committed part files:

    part ≈ 10.9 s + Σ_U/L entries m  c·(m/1000)^1.5   (c = 0.00089 first order, 0.00128 tel2/tel3)
                  + 0.0077 s per table entry + 0.182·i s for head checkpoint i (250 terms each)

rms 13.6 s, worst relative residual 0.48 (1367 under load). γ = 1.5 fits a little better than 1 or 2
(rms 15.3 / 13.7 s): the U/L check multiplies the running power `r^m` (≈ 27m bits, not normalised) by small and by
big rationals. The old `COST` charged a constant 0.006 s per U/L entry and 12 s per checkpoint; that is why part `b`
(all U/L chunks and the table) ran 3× over and the checkpoint parts ran under. With `--cost=fit` the parts come out
balanced; check on new primes: 1699 `b` 201 s predicted / 211 s measured, and the table below. Default (no flag)
outputs are byte-identical: regenerated 1489 (`--tel2 --stage=2000 --budget=150`), 1129 (`--tel2 --stage=2000`),
1223 (`--stage=2000`), 1097, 661, all 25 files `cmp`-equal.

**2. Where the loss really was: the 10⁻⁶ scale rationals.** A float mirror that rebuilds the integer design's own
constants (`frontier/r1floor3.py`, `consts`) reproduces every number of §9.8's floor table to 10⁻³. It shows that a
large part of the loss is not the telescoping: `scale(p)` rounds `fL`, `fH ≈ 1/E ≈ 10⁻³` to 10⁻⁶, i.e. 10⁻³ relative.
So `e₀ = e^{−QBU·fH}` and `r = e^{−BLO·fL}` are off by about 10⁻⁶ each, and `e₀^m`, `r^m` lose a factor
`(1 ± 10⁻⁶)^m`, which is 1 % to 10 % over the head. At 1129 that costs 0.06·I′(1); at 4153 (N0 ≈ 86 000) it costs 0.5·I′(1). `certF_gen.py --sd=9` puts the scale rationals at
10⁻⁹. Nothing changes on the Lean side (`GQ` takes any rationals). Exact integer design at 1129, N0 = 8213:
CcE = 38.36 (committed), 74.66 with `--sd=9`, 300.2 with `--tel3=8 --sd=9`.

**3. `BSDCubeApFast4`** (choice-free; new, the old wrappers untouched). It formalises the whole dyadic family of
steps instead of the trapezoid rule itself: `αⱼ = ½ + 2^{−j−1}`, `βⱼ = ½ − 2^{−j−1}` (`alF4`, `beF4`).
- `upOK4_all j`: `e^{−a} − e^{−b} ≤ (b − a)(αⱼe^{−a} + βⱼe^{−b})`, by induction on j (`upOK4_step`: halve
  `[a, b]`, apply the step on both halves, use AM-GM at the midpoint).
- `loOK4_all j`: `eᵈ ≥ 1 + d + βⱼd²` (`loOK4_step`: `eᵈ = (e^{d/2})²`).
- On top of these, the same chain as ApFast3: `TabsE3 g r e0 k j U L M`, `chkU3_ok`/`chkL3_ok`, `LamPED_one_geE3`,
  `cube_der_apartCF3`/`KF3`.

`j = 1` is exactly `TabsE2`. As j → ∞ the steps tend to the trapezoid rule together with
`eᵈ ≥ 1 + d + d²/2`; at j = 8 the floor is within 0.004 of that limit. No series bounds of `exp` are needed, only
`1 + x ≤ eˣ`, `exp_add` and AM-GM. Proof size: about 160 new lines. The rest is copied from ApFast3 with `(αⱼ, βⱼ)` in
place of `(¾, ¼)`. Generator: `certF_gen.py r1 p --tel3=J [--sd=S]` (`design3_int`, `check_tel3`;
`design3_int(j = 1)` reproduces `design2_int` exactly).

**Loss floor Cc/I′(1)** (head 4√N, k = 10⁶, `r1floor3.py`; "before" = §9.8's built bound):

| p | first order, sd 6 | **before**: tel2, sd 6 | tel2, sd 9 | tel3 j = 8, sd 6 | **after**: tel3 j = 8, sd 9 | j → ∞, sd 9 |
|---|---|---|---|---|---|---|
| 607 | +0.120 | +0.473 | +0.496 | +0.823 | +0.846 | +0.849 |
| 1129 | −0.014 | +0.376 | +0.437 | +0.762 | +0.824 | +0.827 |
| 1489 | −0.160 | +0.270 | +0.384 | +0.696 | +0.811 | +0.814 |
| **4153** | −0.802 | **−0.300** | +0.267 | +0.199 | **+0.768** | +0.772 |
| **4219** | +0.016 | **+0.363** | +0.502 | +0.707 | **+0.847** | +0.849 |
| **4751** | −0.101 | **+0.180** | +0.590 | +0.458 | **+0.870** | +0.872 |

(j = 2, the four-point AM-GM "U4 + L⅜", gives −0.048 at 4153 with sd 6; §9.8 had +0.002.) So the floor no longer
binds anywhere below 5000. 4153 already passes with the existing tel2 bound once `--sd=9` is set; it was not built,
because at N0 ≈ 32 000–37 000 (j = 8 resp. tel2, sd 9) the certificate costs ≈ 2.2 h of kernel time by the fit. Rank 2, Λ″ (not formalised), mirror of
`der2_gen` at head 3√N with the base tables `U1, L1, U2, L2` telescoped by `(αⱼ, βⱼ)` and the D-chain left at first
order ("base only"):

| p | first order, sd 6 | j = 1, sd 6 | j = 1, sd 9 | j = 8, sd 6 | j = 8, sd 9 |
|---|---|---|---|---|---|
| 1657 | −0.461 | −0.287 | −0.222 | −0.115 | −0.049 |
| 1801 | −0.492 | −0.318 | −0.252 | −0.145 | −0.078 |
| 163 | +0.197 | +0.338 | +0.339 | +0.478 | +0.479 |

§9.8's "base + D" at j = 1, sd 6 was +0.039 / +0.014. The D-chain at higher order was not mirrored here, because its
second-order term needs the `T(x+2)` bookkeeping of `der2_gen`. Since the base alone gains +0.24 from j = 1 to j = 8
and sd 9, rank 2 at 1657 and 1801 should no longer be thin. This is not measured.

**4. Rank 1 on [1500, 2000).** The 33 primes p ≡ 4, 7, 8 (mod 9) in [1500, 2000) all have analytic rank 1. A scan
with `r1floor3.py` gives floors ≥ +0.64 for tel2 at sd 6 on all of them, so the head N0 (4490 to 12 760) is set by
the tail, not by the floor, and tel2 suffices. 32 primes were built with `certF_gen.py r1 p --tel2 --stage=2000
--cost=fit`. 1699 was built with `--tel3=8 --sd=9` as the end-to-end test of `TabsE3`/`cube_der_apartCF3`.
Points come from `points_heegner` (PARI, untrusted oracle; Lean re-checks): 33 records were appended to
`points_heegner.jsonl` in ≈ 12.7 min. The largest canonical height is 54.6 (1669).

Builds ran under the shared lock, one prime per lock hold, in a capped unit (MemoryMax 20G). Parts were built in
groups of 3 (N0 < 9000) or 2. "wall" is the time spent holding the lock:

| p | N0 | a / heavy parts / final (s) | wall s | RSS GB |
|---|---|---|---|---|
| 1511 | 9421 | 13 / 158, 161, 181 / 20 | 416 | 6.00 |
| 1543 | 8017 | 12 / 210, 216 / 19 | 277 | 5.22 |
| 1579 | 8204 | 12 / 174, 198 / 20 | 257 | 5.62 |
| 1583 | 9048 | 13 / 266, 271 / 22 | 335 | 5.72 |
| 1597 | 9957 | 13 / 162, 168, 207 / 22 | 451 | 5.52 |
| 1601 | 8319 | 14 / 231, 244 / 22 | 314 | 5.78 |
| 1609 | 5309 | 13 / 162 / 17 | 221 | 4.86 |
| 1619 | 10095 | 13 / 171, 179, 209 / 22 | 463 | 6.04 |
| 1627 | 4880 | 12 / 136 / 16 | 191 | 4.49 |
| 1637 | 10207 | 13 / 200, 210, 211 / 22 | 499 | 5.93 |
| 1663 | 4490 | 13 / 121 / 16 | 180 | 4.77 |
| 1669 | 7805 | 13 / 168, 181 / 19 | 242 | 5.31 |
| 1699 (tel3 j=8, sd 9) | 6116 | 28 / 211 / 19 | 258 | 4.81 |
| 1709 | 10656 | 14 / 187, 204, 254 / 23 | 535 | 6.13 |
| 1723 | 10743 | 14 / 186, 202, 251 / 24 | 532 | 6.07 |
| 1741 | 9951 | 13 / 169, 175, 216 / 22 | 469 | 5.85 |
| 1753 | 4733 | 12 / 129 / 16 | 186 | 4.76 |
| 1759 | 11882 | 14 / 152, 215, 220, 294 / 37 | 607 | 6.63 |
| 1777 | 10156 | 13 / 178, 182, 211 / 22 | 471 | 5.98 |
| 1789 | 4830 | 12 / 137 / 17 | 194 | 4.47 |
| 1831 | 10465 | 14 / 219, 242, 218 / 24 | 545 | 6.14 |
| 1861 | 6141 | 12 / 204 / 18 | 260 | 4.73 |
| 1867 (rbump 1) | 10671 | 14 / 193, 215, 273 / 25 | 569 | 6.18 |
| 1871 | 11666 | 16 / 159, 218, 187, 325 / 29 | 644 | 6.36 |
| 1879 | 5636 | 24 / 245 / 34 | 350 | 4.71 |
| 1889 | 12760 | 29 / 200, 263, 329, 472 / 40 | 860 | 6.80 |
| 1907 | 10899 | 16 / 202, 239, 289 / 28 | 624 | 6.33 |
| 1933 | 6378 | 15 / 239 / 22 | 314 | 4.79 |
| 1951 | 6438 | 15 / 257 / 22 | 326 | 5.15 |
| 1979 | 11311 | 16 / 194, 243, 168, 264 / 28 | 602 | 6.46 |
| 1987 | 7749 | 14 / 225, 233 / 21 | 305 | 4.95 |
| 1993 | 12427 | 15 / 245, 311, 223, 390 / 55 | 826 | 6.78 |
| 1997 | 11414 | 19 / 148, 210, 186, 271 / 26 | 576 | 6.44 |

33 primes, 13 899 s wall in total (3.86 h), max RSS 6.80 GB (1889).

Wall time is roughly linear in N0: wall ≈ −161 + 0.0665·N0 s. The `--cost=fit` parts are balanced (spread ≤ 1.6×
within a prime, against 3× before).

**Surprise: a 5× kernel slowdown at one r.** At 1867 the first build ran for more than 3.5 h in the final heavy
part. Bisection: `hLe` checks in 19 s and `hUe` hangs. `pwQ (rr 99935274 64725)` up to power 6000 alone takes 88 s
in the kernel, against 17 s for 1831's r and 16–18 s for the numerators a + 1 or a + 2. The cause is not known (a
GCD-free `Nat` product path in the kernel is a guess). The workaround is `certF_gen.py --rbump=K`, which uses r + K/10⁸.
A larger r is still a valid upper bound for `e^{−λ₀}`, so the bound stays sound. 1867 with `--rbump=1` built in
569 s. Defaults are unchanged (regenerated 1489, 1097, 1699, 1511 `cmp`-equal).

**Audit.** `r1z_gen.py points_heegner.jsonl 2000 --range=1500 <33 primes>` produces `BridgeBSDCubeR1An6` (analytic
rank 1 for the 33 primes) and `BridgeBSDCubeR1Z3`. The latter contains **`BSD_cube_rank1_below2000`**:
`∀ p, IsPrime p → p % 9 = 4 ∨ p % 9 = 7 ∨ p % 9 = 8 → p < 2000 → ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`.
Below 1500 it reuses `BSD_cube_rank1_below1500`; on [1500, 2000) coverage is checked by `decide +kernel` over
`List.range 2000`. Build (one locked unit): R1An6 276 s, R1Z3 287 s, 584 s wall, peak RSS 6.89 GB. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`, as for `below1500`: choice enters only through the Audit bridge. **Rank 1 is now proved for every prime p ≡ 4, 7, 8 (mod 9) below 2000, with no
exceptions.**

**Extrapolation.** N0 grows with p roughly like the tail allows, and the largest N0 per 500-block grows ≈ 1.35× per
block: 12 760 on [1500, 2000) and an estimated ~17 000 near p ≈ 2500. With the fit, U/L cost scales as
(N0)^2.5 ⇒ ×2.05. That gives ≈ 1800 s for the largest prime and ≈ 6–7 h of locked build time for the ~35 primes of
[2000, 2500), with peak RSS ≈ 8–9 GB (RSS grows ≈ 0.25 GB per 1000 of N0). Set `--sd=9` above ≈ 2500: it is free,
and at 4153 it decides whether the floor is positive at all.

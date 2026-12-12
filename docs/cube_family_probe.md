# Probe: uniform rank 0 for the intermediate cube-sum families `x³ + y³ = p²` and `x³ + y³ = 2p`

**Status (2026-12-12):** Python research probe. No Lean was written and nothing was committed. PARI (`cypari2` in
`/var/tmp/pari-venv`) was used only as an exploratory oracle. Scripts are in `scripts/explore/cubesum/mod3/`
(§6). It continues `docs/cube_l1_mod3_probe.md` (the `x³ + y³ = p` probe) and `docs/cube_uniform_scoping.md`
(the Lean proof U1–U7). Every claim carries one of these tags:

- **[M]** measured here (the range is given);
- **[E]** exact computer algebra (PARI, exact arithmetic; the cases are given);
- **[P]** proved on paper in this note or the earlier one;
- **[PROVED]** proved in Lean in the repo (name given);
- **[C]** cited from the literature and not checked here;
- **[conj]** conjectural.

## 0. Verdict

| family | rank 0 [M] | `Lalg = L/Ω` | the mod-3 argument | Lean readiness |
|---|---|---|---|---|
| **(a) `x³+y³ = p²`, `p ≡ 2, 5 (9)`** | 150/150 primes `< 3000` | `v₃ = 0`; `≡ 1 (mod 3)` (`p ≡ 2`), `≡ 2` (`p ≡ 5`) | **works verbatim** with `χ ↦ χ²` | **formalise first**: about 1.5–3 kloc, risk L–M |
| (b) `x³+y³ = 2p`, `p ≡ 5 (9)` | 72/72 primes `< 3000` | `v₃ = 1` always (`c₃ = 3`); `Lalg/3 ≡ 1 (mod 3)` | **first digit vanishes**: no termwise collapse, and every summand has `v₃ = 1/2` [E] | not ready: needs a second-digit 3-adic argument (open) **and** a new descent for algebraic rank 0 |

- **(a) is a relabelling of the proved cases.** The `E_{p²}` sum is the `E_p` sum with the character squared. Since
  `χ²(ω) = χ(ω)⁻¹`, the `p ≡ 2` case of `E_{p²}` has the shape of the `p ≡ 5` case of `E_p`, and conversely. This
  holds for:
  - the conductor (`27p²` vs `9p²`);
  - the Hecke-trick scale (`√3`-factor `t1aTarget` vs `t1aTargetR` at `scK`);
  - the collapse identity (`36 T`, `48X` vs `144 T`, `48X²`).

  The `φ`-dynamics lemmas apply unchanged, because the set of `p`-torsion `X`-coordinates is literally the same.
- **(b) needs new mathematics.** The 2p character `χ_D = χ₂χ_p` is trivial on `ω`. The `μ₃` average then
  produces an explicit factor `3`, and the remaining sum has unit-size terms whose residues cancel. The analytic
  side is fine: the formula and the decompositions were found and checked [M, E]. The missing step is a proof that
  `T_{2p}` is a 3-adic unit, i.e. that the second 3-adic digit is uniform. That step is measured [M, 72/72] but
  not explained.
- **Rank 0 on the algebraic side.**
  - For (a), the existing Sylvester–Pépin–Lucas descent (`BSDCubeSPL`) extends from `p` to `p²` with the same
    mod-9/mod-27 kills [P, sketch §5.1].
  - For (b), that descent's mod-9 kill fails, because `2p ≡ 1 (mod 9)`. No uniform algebraic rank-0 proof is in
    the repo.

## 1. Data (task 1) [M]

`family_lvalues.py` (PARI). For each `D`, `E_D : y² = x³ − 432D²` is reduced to a minimal model and PARI computes:
- the conductor, root number, analytic rank, Tamagawa numbers and torsion;
- `L(E_D,1)` (`ellL1`) and the real period `Ω`;
- `Lalg = L/Ω`;
- `Sha_an = L/ellbsd` (the BSD quotient `L·#tors²/(Ω ∏ c_l)`).

Output: `family_lvalues.out`, `family_lvalues.json`.

- **Period.** `Ω·D^{1/3}/Ω₁ = 1` for every curve in both families (one real component), so
  `Lalg = D^{1/3} L(E_D,1)/Ω₁`.
- **Integrality.** `Lalg` and `Sha_an` are within `1.2·10⁻¹³` of integers.
- **Torsion.** It is trivial everywhere.

| | (a) `p²`, `p ≡ 2 (9)`, 78 primes | (a) `p²`, `p ≡ 5 (9)`, 72 primes | (b) `2p`, `p ≡ 5 (9)`, 72 primes |
|---|---|---|---|
| analytic rank / root number | 0 / +1 (all) | 0 / +1 (all) | 0 / +1 (all) |
| conductor | `27p²` | `9p²` | `108p²` |
| Tamagawa `(c₂, c₃, c_p)` | `(–, 1, 1)` | `(–, 2, 1)` | `(1, 3, 1)` |
| `Lalg` | `= Sha_an` ∈ {1, 4, 16, 25, 49, 64, 100, 121, 169, 196, 289, 361, 400, 625} | `= 2·Sha_an` ∈ {2, 8, 32, 50, 98, 128, 200, 242, 338, 578} | `= 3·Sha_an` ∈ {3, 12, 48, 75} |
| `v₃(Lalg)` | 0 (all) | 0 (all) | **1** (all) |
| `Lalg mod 3` | **1** (all) | **2** (all) | 0 (all); **`Lalg/3 ≡ 1`** (all) |
| `Lalg mod 9` | 1, 4, 7 (27/22/29) | 2, 5, 8 (21/34/17) | 3 (all) |
| `v₃(Sha_an)` | 0 | 0 | 0 |

- **The residues.**
  - For (a) the residues match the prediction `Lalg(E_{p²}) ≡ −(p² − 1)/(3p) (mod 3)` of
    `docs/cube_l1_mod3_probe.md` §3.2. That prediction had been checked on 47 primes; it now holds on 150/150.
  - For (b) the unit part `Lalg/3 mod 3` is constant. Like (a), it does not depend on `p mod 27`.
- **Control classes** (`p < 600`, notes only):
  - These are not uniform; positive rank occurs:
    - `3p` with `p ≡ 1, 4, 7`: 11/50 have rank 2;
    - `2p` with `p ≡ 1`: 5/17 have rank 2;
    - `p²` with `p ≡ 1`: 3/17 have rank 2.
  - Root number `−1` (rank 1) everywhere: `2p` with `p ≡ 2, 8`, and `p²` with `p ≡ 4, 7, 8`.
  - So within the `2p` family, only `p ≡ 5 (mod 9)` is a rank-0 class.

## 2. The torsion formula and the collapse (task 2)

Notation as in the earlier probe:
- `A : y² = 4x³ − 1` with lattice `ΩO`;
- for modulus `m`, `℘_c := ℘_A(cΩ/m) = ℘_O(c/m)/(3Ω₁²)`, and `X := 4℘_c` (a point of `Y² = X³ − 16`);
- `χ_p(c) = c^{(p²−1)/3} ∈ μ₃ ⊂ O/p`;
- `χ₂(c) = (c mod 2) ∈ F₄^* = μ₃`;
- `T := S/12`. This is the repo's `RVZGal.Tp u χ m`, normalised by `u²℘(1/3) = 12`.

### 2.1 Family (a), `D = p²` (modulus `m = p`) [M]

`family_hecke.py`: 47 primes `5 ≤ p < 800` (22 with `p ≡ 2`, 25 with `p ≡ 5`).

    Lalg(E_{p²}) = −p^{2/3} S/(2p) = −6 p^{2/3} T(χ²)/p,     S = Σ_{c ∈ F_{p²}^*} χ_p(c)² / (℘_c − 1)

- **Agreement with PARI.** The absolute error is at most `3.7·10⁻¹¹` (values up to 625, so about `10⁻¹³`
  relative), and `|Im T| ≤ 1.7·10⁻¹²`.
- **Hecke's trick, in the form the Lean proof uses.** For `p < 60` the ratio
  `Σ χ(c) E₁*(c/p − 1/3) / Σ χ(c)/(℘_O(c/p) − ℘_O(1/3))` equals `−℘′_O(1/3)/2` to `10⁻¹²`. That is the
  `Re(u²℘′(1/3)T)` shape of `red_cube5_real`/`lam_cube5_Tp`, with `χ` replaced by `χ²`.
- **Collapse identities.** Write `w = χ_D + χ_D² + χ_D³`, which is `3·[χ_D = 1]` on units; for `χ_D = χ²` it is
  the same weight as for `χ`. The identities hold to a relative error of at most `6.5·10⁻¹²`:
  - **`p ≡ 2 (9)`**, `χ²(ω) = ω²` (shape of `Tp_main5`):
    `36 T(χ²) = Σ_y w(y)(48X/(X³ − 64) + 4) − 4(p² − 1)`
  - **`p ≡ 5 (9)`**, `χ²(ω) = ω` (shape of `Tp_main2`):
    `144 T(χ²) = Σ_y w(y)(48X²/(X³ − 64) + 4) − 4(p² − 1)`

  These are exactly the identities proved in `RVZInert4.Tp_main5` and `RVZInert7.Tp_main2` [PROVED for `χ`].
  Here `χ` is replaced by `χ²`, and the residue class of `p` with the same value of `χ(ω)` is used.
- **The 3-adic step.** `dyn_unit`/`dyn_eps`/`dyn_t4`/`dyn_t4b` [PROVED] give `v(48X^k/(X³−64) + 4) < 1` on the
  `p`-torsion set `TX`, and `v(4(p² − 1)) = v(3)`. So `T(χ²) ≠ 0` for every `p ≡ 2, 5 (mod 9)` [P].
  - The residue `Lalg(E_{p²}) ≡ −(p² − 1)/(3p) (mod 3)` follows as in the earlier probe [P]. It matches 150/150
    primes [M].
  - **`T(χ²) ≢ 0 (mod 3)` for every prime tested** [M, 150/150 via `Lalg`].

### 2.2 Family (b), `D = 2p` (modulus `m = 2p`, `O/2p = F₄ × F_{p²}`) [M, E]

`family_hecke.py`: 11 primes `p ≡ 5 (9)`, `p < 300`. All four characters `χ₂^{±1}χ_p^{±1}` were tried.

    Lalg(E_{2p}) = +(2p)^{1/3} S/(4p) = 3 (2p)^{1/3} T/p,     S = Σ_{c ∈ (O/2p)^*} χ₂(c) χ_p(c) / (℘_c − 1)

- **Agreement with PARI.** The error is at most `1.4·10⁻¹²` and `|Im T| ≤ 7·10⁻¹³`.
- **The sign.** It is `+`, because the CRT lift is `3c + 2p ≡ 1 (mod 3)`, so the shift is `+1/3`.
  `Σχ E₁*(c/m + 1/3)/Σχ/(℘ − ℘(1/3)) = −℘′(1/3)/2` to `10⁻¹²` (`p < 60`).
- **The other characters.** `χ₂²χ_p²` gives `Lalg(E_{4p²})` (after rescaling by `(2p)^{1/3}`). The two mixed
  characters give `0`.

So the scale/character change for `2p` is:
- the modulus is `2p` (Hecke modulus `Q = 6p`, conductor `108p² = 3·(6p)²`);
- the character is `χ₂·χ_p`, with `χ₂` the cubic residue character of `F₄^*` (`2` is inert in `O`).

**What changes: `χ_D(ω) = χ₂(ω)χ_p(ω) = ω·ω² = 1`.**

1. **`μ₃` average (exact identity).** Since `Σ_k 1/(ω^k x − 1) = 3/(x³ − 1)` and `Σχ_D = 0`:

       9 T_{2p} = Σ_{c ∈ (O/2p)^*} χ_D(c) (X_c³ − 16)/(X_c³ − 64)        [M: rel. err ≤ 1.5·10⁻¹³]

   - The `φ`-dynamics lemma also holds for points of exact order `2p`: `v₃(X³ − 16) = 3/2` and
     `v₃(X³ − 64) = 1` [E: `p = 5, 11`, Newton polygons]. So **every summand has `v₃ = 1/2`**.
   - But `9T` has `v₃ = 2` (`T` is a unit, see below), so the cancellation is real. There is no residue to
     collapse to: mod `𝔓` we have `χ_D ≡ 1`, which gives `S ≡ −4(p² − 1) ≡ 0`.
2. **2-torsion splitting + 9-fold average (exact).**
   - The ingredients: `z = z₂ + z_p`, `℘(h_j) = ω^j e₀` (`4e₀³ = 1`), and
     `℘(z + h_j) = e_j(x + 2e_j)/(x − e_j)` with `x = ℘(z_p)`.
   - Averaging over `μ₃ × A[2]^*` gives, symbolically in `Q(ω, 2^{1/3})` [E]:

         S_{2p} = Σ_{b ∈ ker χ_p} H(x_b),   H(x) = 9κ · x(7x⁶ + x³ + 1)/(−x⁹ + 57x⁶ − 3x³ + 1),   κ = 4^{1/3}

     (`p ≡ 5`; for `p ≡ 2` the numerator is `x²(2x⁶ − 10x³ − 1)`, consistent with root number `−1`).
   - The decomposition was checked numerically to `7·10⁻¹³` [M].
   - The denominator factor `x³ − 3x² − 3x − 1` vanishes where `z + h_j` is 3-torsion.
   - **The sum now runs over `#ker χ_p = (p² − 1)/3` terms, a number prime to 3.** But termwise:
     - `v₃(num) = 3`;
     - `v₃(den) = 9/2`, dominated by `−ε³`, where `x³ = 1/4 + ε` and `v(ε) = 3/2`;
     - so `v₃(H(x_b)) = 1/2` [E: all `p`-torsion, `p = 5, 11`].

     A first-order expansion is therefore impossible. The residue of `ε²/27` is permuted by Frobenius
     (`r ↦ r³`, from `φ(X)³ − 16 ≈ −e³/(27X⁶)`), so it is not constant on the orbit.
3. **The empirical target [conj, M 72/72].**

       T_{2p} ≡ (p² − 1)/3 ≡ 2 (mod 𝔓),   equivalently   Lalg(E_{2p})/3 ≡ 1 (mod 3).

   The `(p² − 1)/3` matches `#ker χ_p`. This suggests that each `μ₃ × A[2]` orbit contributes `3·(1 + 𝔓)`
   *on average*. A proof would need either:
   - a pairing on `ker χ_p` under which the `v = 1/2` parts of `H` cancel in pairs (`c ↦ c̄` and Frobenius are
     the candidates; not tested); or
   - a second-order version of the `φ`-dynamics that tracks the residue of `e/3^{3/2}`.

   **Not found here.** Kezuka–Li (Doc. Math. 25, 2020) and Cai–Shu–Tian treat `C_{2p}` 3-parts via
   Gross–Zagier/Waldspurger [C, not read]. That machinery is not elementary.

## 3. What is PROVED / MEASURED / CONJECTURED

| statement | status |
|---|---|
| rank-part BSD, `x³+y³ = p`, every prime `p ≡ 2, 5 (9)`, `p ≠ 2` (`RVZInert.BSD_cube25_all`) | **PROVED** (Lean, Audit tier) |
| `E_{p²}` and `E_{2p}`: analytic rank 0, Tamagawa, `Sha_an`, `Lalg` table (§1) | MEASURED (PARI, `p < 3000`) |
| `Lalg(E_{p²}) = −6p^{2/3}T(χ²)/p`, and the two collapse identities with `χ²` | MEASURED (`p < 800`, `≤ 6.5·10⁻¹²` rel.) |
| `T(χ²) ≠ 0`, hence `L(E_{p²},1) ≠ 0`, for all `p ≡ 2, 5 (9)` | P (paper: the proved Lean argument with `χ ↦ χ²`); not in Lean |
| `E_{p²}(ℚ)` has rank 0 for `p ≡ 2, 5 (9)` (descent of `BSDCubeSPL` with `p²`) | P (sketch §5.1; Sylvester's classical claim [C]) |
| `Lalg(E_{2p}) = 3(2p)^{1/3}T/p`, `9T = Σχ_D(X³−16)/(X³−64)`, `S = Σ_{ker χ_p} H` | MEASURED (`p < 300`) + EXACT (closed form of `H`) |
| termwise `v₃ = 1/2` for both 2p decompositions | EXACT (`p = 5, 11`) |
| `T_{2p} ≡ (p² − 1)/3 (mod 𝔓)` / `Lalg(E_{2p})/3 ≡ 1 (mod 3)` | CONJECTURED (72/72) |
| `E_{2p}(ℚ)` rank 0 for `p ≡ 5 (9)` | CONJECTURED here (analytic rank 0, 72/72); classical status not checked |

## 4. Which Lean pieces carry over (task 3)

Reused unchanged for (a). These are generic in the character, or only see the torsion set `TX u p`, which is the
same for `E_p` and `E_{p²}`:
- `RVZInert1.red_main2` (generic `WeightH (p·3) λ`, any `χ` with `Per2 p χ`);
- `sq2_prim2`, `sum_chiE2`, `third_add_per`;
- `RVZInert2.wp_sqrt3` / `Xs_phi` / `wp_ne_zero`;
- `RVZInert3` (`dyn_unit`, `dyn_eps`, `dyn_t4`, `exists_val3`, `val3_unit`);
- `RVZInert7.dyn_t4b`;
- `TX_finite`, `TX_props`, `TX_props2`, `sq2_twist`, `sq2_twist2`;
- `BSDRVZG1.t1aTargetR`, `BSDRVZH2.t1aTarget_proved`, `t1a_aN_of_agg`;
- `scC`, `scK`, `cube_scale`, `cube2_scale`;
- `RVZGal.Tp`, `sq2_wp_eq_Tp`, `RVZRed*`.

Generic FE infrastructure that should cover `E = −27p⁴`:
- `AD.thetaFE_X` / `thetaFE_X2` (`SF6`);
- `selfDual_sexticX`, `lamX`, `chiX`;
- `ECS`/`QCS`/`rootCS`/`condCS` and `cubeX_FE` (`BridgeBSDCubeAll`), with `m = p²` (cube-free, prime to 6).

Re-instantiated for (a), as copies with `χ ↦ χ²` (`= conj χ` on units):

| id | new piece | template | est. lines | risk |
|---|---|---|---|---|
| A1 | descent: `x³ + y³ = p² z³ ⇒ z = 0` (`p ≡ 2, 5`), `EQ(−432p⁴)` rank 0, minimal model (`−432p⁴ ≡ 16 mod 64`, sixth-power-free), `bsdRank_iff` | `BSDCubeSPL` (680), `BridgeBSDCubeRank` | 300–700 | L–M |
| A2 | local data at `E = −27p⁴`: `tcond (p²) = p` (`tcond_peel`), `sf6`, `QX = 3p`, `k3X ↔ p ≡ 5 (9)` (conductor `9p²`) / `p ≡ 2` (`27p²`), root number `+1` | `BSDCubeDer3` (272), `rootCS_prime` | 150–300 | L |
| A3 | Hecke trick, `p ≡ 2`: `λ = lamX(−27p⁴)` periodic mod `3p`, `thetaFE` with `ε = +1`, `t1aTarget_proved` (factor `√3`) | `BSDCube5Hecke` (116) | 100–200 | L |
| A4 | Hecke trick, `p ≡ 5`: conductor `9p²`, scale `scK`, `t1aTargetR` (factor 1). Either the generic `thetaFE_X2` at `scK`, or a `chiI p`-squared copy of the `BSDCube2FE1–4` chain (about 1.3 kloc) if the generic route does not reach `scK` | `BSDCube2Hecke` (121) (+ `BSDCube2FE*`) | 150–300 (generic) / +0.6–1.3k (copy) | **M** (main risk) |
| A5 | character identification: `conj λ_{p²}(−p + 3y) = chiC p y ^ 2` (cube of the symbol of `p⁴` = symbol of `p`, squared relative to `E_p`) | `RVZInert1.cube_prim5`, `RVZInert6.cube_prim2`, `BSDCubeChar.chiX_cube` | 100–300 | M |
| A6 | `Σ χ² = 0`, `Tp` real for `χ²`, `lam_Tp`: `T(χ²) ≠ 0 ⇒ Λ(1) ≠ 0` | `chiC_sum5/2`, `Tp_conj5`, `c_real5`, `lam_cube5_Tp`, `lam_cube2_Tp` | 200–400 | L |
| A7 | collapse with `χ²`: `p ≡ 2` uses `Tp_main5`'s argument (`χ²(ω) = ω²`), `p ≡ 5` uses `Tp_main2`'s (`χ²(ω) = ω`); `Σ (χ²)³ = p² − 1`; `Tp_ne_zero` | `RVZInert4` (330), `RVZInert7` (366) | 250–500 | L |
| A8 | bridges `BSD_cubeSq_all`, `L_cubeSq_ne`, ledger, audit guards | `RVZInert5` (96), `RVZInert8` (109) | 100–200 | L |

- **Total for (a):** about 1.4–3 kloc. Add about 1 kloc if A4 needs the dedicated FE chain. Risk L–M.
- **Cheaper alternative for A6/A7 (recommended).** Restate `Tp_main5`/`Tp_main2`/`Tp_ne_zero*` over an abstract
  `χ : ℤ → ℤ → ℂ` with hypotheses `Per2 p χ`, `χ(ω·) = ω^j χ(·)`, `χ³ = [unit]` and `χ(F_p^*) = 1`, and
  instantiate twice. That removes the duplication, and later families get the collapse for free.

For (b), the parts that would carry over:
- the `φ`-dynamics (it holds on order-`2p` points, see §2.2 [E]);
- `t1aTarget_proved` at `Q = 6p` (conductor `3·(6p)²`, factor `√3`), with the route-D generic `lamD`, `thetaFE_D`,
  `selfDual_sextic`, `DCS 1 0 p`, `epsD_CS`, `QD_DCS`.

What is new for (b):
- a red lemma for the lift `3c + 2p` (sign `+`);
- the 2-torsion addition formula and the closed form of `H` (one polynomial identity);
- **the missing 3-adic second-digit argument (open)**;
- **a rank-0 descent for `x³ + y³ = 2pz³`.** `spl_int`'s kill `F ≡ 0, ±1` vs `p a³ ≡ ±2, ±4 (mod 9)` fails at
  `2p a³ ≡ ±1`.

No estimate is meaningful until those two open items have a paper proof.

## 5. Notes

### 5.1 Descent for `p²` [P, sketch]

Take a primitive solution of `x³ + y³ = p²z³`, with `S = x + y` and `X = N(x + yω)`, so `S X = p²z³`. Since `p`
is inert, `p ∤ X`, so `p² ∣ S`.

- **Case `3 ∤ S`.** `S = p²a³`, and `p²a³ ≡ ±p² ≡ ±4, ±7 (mod 9)`. This is never `0, ±1`, so `killF` applies.
- **Case `3 ∣ S`.** `3p²a³ ≡ ±3p² ≡ ±12, ∓6 (mod 27)`. This is never `±3`, so `killG` applies.
- **The descending branches.** The factor product is `p²a³` with pairwise coprime factors, so exactly one factor
  carries `p²`. Both branches therefore descend inside the `p²` equation.

The proof of `BSDCubeSPL` should go through with `p` replaced by `p²` (`n ∈ {p, p²}` as a parameter).

### 5.2 Not tried

- Pairings on `ker χ_p` for (b).
- The 2-Selmer bound (`ellrank`) for (b).
- `x³ + y³ = 4p`, `4p²`, and `2p²`.

## 6. Files and reproduction

All under `scripts/explore/cubesum/mod3/`:

| script | role | runtime |
|---|---|---|
| `family_lvalues.py [3000] [600]` (PARI venv python) | task 1: table of §1 for `p²`, `2p` and the control classes → `family_lvalues.json`, `family_lvalues.out` | 5 s |
| `family_hecke.py [800] [300]` (`python3 -I`) | task 2: torsion formula, Hecke-trick ratio, collapse identities (a); character search, `μ₃` identity, 2-torsion decomposition (b) → `family_hecke.json`, `family_hecke.out` | 2 min |
| `family_exact2p.py [5 11]` (PARI venv python) | task 2 exact: closed form of `H` in `Q(ω, 2^{1/3})`; 3-adic Newton polygons of `X³ − 16`, `X³ − 64`, num/den of `H`, `H/κ`, `(X³−16)/(X³−64)` on `p`- and exact-`2p`-torsion → `family_exact2p.out` | 5 s (`p = 23`: > 3 min, not run) |

Reused: `hecke.chi_table`, `rvzlib` (`OMEGA`, `OMEGA1`, `ETA1`, `Q`, `_reduce`, `primes_upto`). `family_hecke.py`
uses 14 `q`-terms; with 8 terms the precision drops to `10⁻⁹`.

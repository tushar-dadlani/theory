# Millennium: the seven problems, stated

One module per Clay problem, stated as faithfully as the pinned mathlib (`v4.29.0-rc6`) allows,
each with sanity or non-vacuity theorems. They replace the placeholders of
`Spectral/SpectralEvent.lean`, where all six open problems are defined as `True`
(`millennium_defs_trivial`).

**What is and is not here.** No open problem is closed, and no result here is new as mathematics.
What the directory adds is machine-checked known mathematics against faithful statements, built by
one method: a choice-free proof in the tower (`[propext, Quot.sound]`), a classical bridge to the
statement, and kernel-pinned axiom guards.

**The spine is L-functions.** RH and BSD are both statements about an L-function with a functional
equation (`ζ` under `s ↦ 1 − s`, `L(E, s)` under `s ↦ 2 − s`, BSD at the centre `s = 1`), and they share
the machinery: Mellin transforms, theta functional equations by Poisson summation, Gauss sums,
certified evaluation in the constructive reals, the constructive identity theorem. The other four
problems do not share this structure.

| Problem | Strongest results | Kind |
|---|---|---|
| RH | verified to height 308 with no axioms; Hardy, Selberg, zero-free region, PNT with error; many equivalent forms (`docs/rh_status.md`); GRH for `L(y² = x³ − 9x, s)` to height 9.4 and `L(E_p, s)` zero-free off the strip for every odd `p` | known theorems, finite verification, reformulations |
| BSD | the rank statement `BSDAt` for `y² = x³ − x`, `− 25x`, `− 1681x` (ranks 0, 1, 2) and **`BSD_Ep` for every prime `p ≡ 3 (mod 8)`** (an infinite family), `BSD_Epq_small` for `n = pq` (`p < q ≡ 3 mod 8`, `pq < 1000`) and `BSD_Ek_triple_lt10000` for Iskra triples; even `n = 2p`, `2pq` (`p, q ≡ 5 mod 8`) below 500; in general BSD whenever Birch's sum `S_n ≠ 0` (Iskra's family, any number of primes; `2p`, `2pq`); rank 1: `− 169x` (`BSD_E13`), and rank `E_p = 1` for every prime `p ≡ 5 (mod 8)` with a rational point | known theorems about the conjecture itself |
| P vs NP | the statement; the MSW "O(n·m) 3-SAT" claim refuted (`PvsNPMSW.msw_incomplete`) | refutation of a claimed proof |
| Yang–Mills | ℤ/2 lattice gauge theory on finite lattices: reflection positivity, exact small cases | finite model; no continuum |
| Navier–Stokes, Hodge, Poincaré | statements (Hodge: linear-algebra core only) | — |

**Not part of this theory.** `docs/millennium_metric_recovery.md` (all seven problems as "metric
recovery" in a triadic I/N/F geometry) and `docs/pnp_rh_msw_theorem.md` (MSW: polynomial-time 3-SAT and
an RH argument) are speculative documents that the formal work does not support: the MSW algorithm is
refuted, and the formal I/N/F files (`Spectral/TriadicSpectral`, `NumberTheory/TriadicPrimes`) prove only
table lookups, with a phase table that is not associative (`phase_mul_not_assoc`). The one true residue
is that `{I, N, F}` is the sign monoid and the Legendre symbol is a monoid map into it
(`Spectral/LegendreMonoidHom`).

Tiers. The statements sit on mathlib's ℝ, ℂ, Turing machines and Weierstrass curves (classical,
`[propext, Classical.choice, Quot.sound]`). The results are being moved to the choice-free tier
of the rest of the repository (`[propext, Quot.sound]`, as in the Constructive tower), with
classical bridges back to the statements:

| Choice-free (`[propext, Quot.sound]`) | Bridge (classical) | Guards |
|---|---|---|
| `PvsNPMSW.lean`: the MSW refutation, all of it | none needed (the algorithm is defined there) | `Audit/MillenniumWave4` |
| `BSDCount.lean`: `a_p` from literal counts over `[0, p)²`, `\|a_p\| ≤ p`, **Hasse `a_p² ≤ 4p` for every integral model** (`hasseZ`, on the axiom-free `PureReal.Hasse.hasse`), `a_{pᵏ}² ≤ (k+1)²pᵏ` (good), `≤ p^{2k}` (bad) | `BSDCountBridge.lean`: `apZ_eq : CF.apZ = BSD.ap`, `apkZ_eq : CF.apkZ = BSD.apk` | `Audit/MillenniumWave5` |
| `BSDSeries.lean`: `aₙ` as `Cx.mulN` of the local data, **`aₙ² ≤ n³`**, and **convergence of `L(E, s)` on `Re s > 5/2`** in the Constructive reals (`lT_dbound`, `Lfive`, explicit modulus) | `BSDSeriesBridge.lean`: `aN_eq : CF.aN = BSD.an` (factorisation graph = `Nat.factorization`) | `Audit/MillenniumWave6` |
| `BSDBad.lean`: **`\|a_p\| ≤ 1` at every bad prime** (`apZ_bad`; `p ≥ 5`: the singular short cubic is `(X − r)²(X + 2r)` and `a_p = #{Y² ≡ 3r} − 1`; `p = 2, 3`: every singular curve checked by `decide +kernel`) | via `BSDCountBridge` | `Audit/MillenniumWave7` |
| `BSDSharp.lean`: a divisor bound, **`(aₙ²)^m ≤ K_m n^{m+1}`**, and **absolute convergence of `L(E, s)` on `Re s > 3/2`** (`lT_dbound_sharp`, `Lsharp`, explicit modulus): the choice-free counterpart of `BSDConv` | via `BSDSeriesBridge` | `Audit/MillenniumWave7` |
| `BSDEulerCx.lean`: **the Euler product in the tower**, `‖Π_{i<I} (1 − a_{p_i} p_i^{−s} + 1_{good} p_i^{1−2s}) · L(E, s) − 1‖ ≤ 2K_m(j+1)(p_I − 1)^{−1/(j+1)}` (`euler_product_explicit`, `euler_product_small`), by Dirichlet convolution of local data (`cconv_step`: the Euler factor at `p` kills `p` in the local data, by the `apk` recursion) | the classical `HasProd` form is `Audit/BridgeBSDL.Lsharp_euler` | `Audit/MillenniumWave9` |
| `BSDRank.lean` (BSD-2): **`y² = x³ − x` has only the four 2-torsion rational points** (`curve_points`), by Fermat's descent (`fermat_quartic`, `no_square_triangle`, own Pythagorean parametrisation) | `BSDRankBridge.lean`: **`E32_rank : Module.rank ℤ E32(ℚ) = 0`** | `Audit/MillenniumWave10` |
| `BSDGauss*.lean` (BSD-3, first wave): **Gauss's formula for `y² = x³ − x`**: `a_p = 0` at every prime `p ≡ 3 (mod 4)` (`ap_W32_three`), **`a_p = 2a` at every prime `p = a² + b² ≡ 1 (mod 4)`, `b` even, `a + b ≡ 1 (mod 4)`** (`gauss_formula`, `gauss_theorem`), via Euler's criterion, the Legendre symbol, Jacobsthal's identity `a_p² + B² = 4p`, `a_p ≡ 3 − p (mod 8)` and uniqueness of two-squares representations; Fermat's two-squares theorem falls out (`fermat_two_sq`) | via `BSDCountBridge` | `Audit/MillenniumBSD3` |
| `BSDThetaCoeff.lean` (BSD-3, theta series): **`aN_W32_eq : aₙ(y² = x³ − x) = c_n`**, the coefficients of `f = Σ_{a ≡ 1 (4), c} (−1)^c a q^{a² + 4c²} = η(4τ)²η(8τ)²`, for every `n ≥ 1` (Hecke relations for primary Gaussian integers, by hand) | `BSDThetaCoeffBridge.lean`: `an_W32_eq_theta` | `Audit/MillenniumBSD4` |
| `BSDTheta.lean` (BSD-3, analytic half, from scratch, classical): **`F_transform : F(1/(32y)) = 32y²F(y)`** for the theta function of `η(4τ)²η(8τ)²`, from two one-dimensional theta transformations proved by general Poisson summation and the Gaussian's Fourier transform (`thB_transform`; `thO_transform`: Poisson for `u e^{−πau²}`, Fourier transform via `Real.fourier_deriv`); own Mellin argument: **`differentiable_Lambda`**, **`Lambda_feq : Λ(2 − s) = Λ(s)`**, `Lambda_eq`; **`L_W32_eq`**, **`L_W32_entire`** (entire continuation of `L(E, s)`), **`L_W32_functional_equation`** (conductor 32, root number `+1`). No Hurwitz kernels, no `AbstractFuncEq`, no `MellinEqDirichlet` (it imports the banned `Gamma.Deligne`; `hasSum_mellin` is reproved) | is itself classical; cross-check on banned imports, not in the build: `Audit/CrossCheckBSDTheta.lean` (mathlib's Hurwitz kernels and `AbstractFuncEq`, same headlines) | `Audit/MillenniumBSD4` |
| `BSDLOne.lean`, `BSDLOneInt.lean`, `BSDLOneGlue.lean` (BSD-3, classical): **`L(y² = x³ − x, 1) = 2S > 0`**, the analytic rank is `0`. `Λ(1) = ∫₀^∞ φ = 2∫₁^∞ φ` (`integral_split_feq`, from `φ(1/x) = x²φ(x)`) `= 2S/α` (`integral_Ioi_one_lattice`), so **`Lcont_one : Lcont(1) = 2S`**, `S = Σ tc(a,c)/(a² + 4c²) e^{−α(a² + 4c²)}`, `α = 2π/√32`; certificate **`S_pos`**: `S ≥ r − r³((1 + r)/(1 − r))² > 0` with `r = e^{−α} < 0.37` (`S_ge`). **`Lcont_one_ne_zero`**, **`analyticOrderAt_Lcont_one`**, and **`L_W32_one`**: every entire continuation of `L(E, s)` takes the value `2S` at `1` | is itself classical | `Audit/MillenniumBSD4` |
| `BSD32.lean` (BSD-3, classical): **`BSD_E32 : ∃ W, IsMinimalModel W E32 ∧ BSDAt W E32`**, the Clay rank statement for `y² = x³ − x` (Cremona 32a2). `W32_minimal`: `Δ = 2⁶` is minimal, since `Δ' = u^{−12}·2⁶` and `v_p(2⁶) < 12` force `v_p(u) ≤ 0`. **`BSD_W32`**: the entire continuation `Lcont`, order of vanishing `0` at `1` (`L(E, 1) = 2S > 0`), rank `0` (`E32_rank`) | is itself classical | `Audit/MillenniumBSD4` |
| `Constructive/CxBSDTh1–8.lean` (BSD-3, **the theta functional equation, choice-free**): `F32 t = θ_A(8y)·Ψ₁,χ₄(2y)` (`y = eᵗ`, the theta function of `η(4τ)²η(8τ)²` on the imaginary axis as a product of one-sided tower series) and `Phi32 u = F(eᵘ/√32)`; **`Phi32_feq`**: `Φ(−u) = e^{2u}Φ(u)` for every real `u`, **`F32_transform`**: `F(1/(32y)) = 32y²F(y)`. From `thA_transform` (`θ_A(1/v) = √v θ_B(v)`, via the Jacobi `theta_u`), `psi1_transform` (via `theta_u_odd`, `τ(χ₄) = 2i`) and the lattice identity `lattice_mellin` (`θ_B(4y)Ψ₁(y) = 2θ_A(8y)Ψ₁(2y)`, by Fubini for dominated double series over ℤ², `fubiniD`, `bzs_fubini`, and a shear of ℤ²) | — | `Audit/MillenniumBSD5` |
| `BSDThetaReg.lean`, `BSDThetaRegCx.lean` (BSD-3, theta series as a `q`-series, choice-free): **`thetaCoeff_reg`**: `c_n = regB n + 2 Σ_{d+e=n} regA d · regB e`, the coefficients of `(1 + 2Ψ_A)Ψ_B` with `Ψ_A = Σ_{c≥1} (−1)^c q^{4c²}`, `Ψ_B = Σ_{k≥1} χ₄(k) k q^{k²}` (box of `thetaCoeff` folded by `tcBox_reindex`); in the tower, **`theta_qseries`**: `Ψ_B + 2Ψ_AΨ_B = Σ_n c_n q^n` for `q = e^{−λ}`, real `λ ≥ 1/(L+1)`, via sparse reindexing (`Constructive/CxSparse`: `Cx.dLim_sparse`) and the Cauchy product of dominated series (`Constructive/CxCauchyMul`: `Cx.cmul_lim`); domination `qe_dbound` from `x⁸ ≤ 8! eˣ` | — | `Audit/MillenniumBSD7` |
| `BSDMellinCx1–3.lean` (BSD-3, Mellin side of `L(E, s)`, choice-free): `Φ(u) = Σ_{n≥1} aₙ e^{−βn eᵘ}`, `β = 2π/√32` (`PhiE`); **`mellin_W32`**: `∫_ℝ e^{wu}Φ(u) du = (√32/2π)^w Γ(w) L(E, w)` on `Re w ≥ 3 + 1/(j+1)` (tower `Lsharp`; `|aₙ| ≤ 256n`, `aN_W32_bd`); the half-line integrals `I(v) = ∫_0^∞ e^{vu}Φ(u) du` are holomorphic everywhere (`IvC_holo`); **`LamE w = I(w) + I(2 − w)`** is entire (`LamE_holo`), `Λ(2 − w) = Λ(w)` (`LamE_symm`), and **`LamE_eq`**: `Λ` is the completed L-function, *given* the theta transformation `Φ(−u) = e^{2u}Φ(u)` as a hypothesis (`foldB`) | — | `Audit/MillenniumBSD6` |
| `BSDThetaGlue.lean` (BSD-3, **the entire continuation and functional equation of `L(y² = x³ − x, s)`, choice-free**): the Mellin side's `Φ` is the theta side's (`PhiE_eq_Phi32`: termwise `π(m+1)²e^{u−(3/2)log 2} = (m+1)²λ`, `theta_qseries`, `aN_W32_eq`), so `PhiE_feq: Φ(−u) = e^{2u}Φ(u)` and **`L_W32_continuation`**: `Λ(w) = I(w) + I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, `Λ(w) = (√32/2π)^w Γ(w) L(E, w)` on `Re w ≥ 3 + 1/(j+1)` — unconditional, `[propext, Quot.sound]` | the classical counterpart is `BSDTheta.L_W32_functional_equation` | `Audit/MillenniumBSD7` |
| `BSDLOneCx1–2.lean` (BSD-3, **`L(E, 1) ≠ 0` in the tower, choice-free**): `Λ(1) = 2I(1)`, termwise `I(1) = Σ aₙ e^{−βn}/(βn)` (`IvC_one`, `I1_W32`; `∫_0^∞ e^{u−λeᵘ} = e^{−λ}/λ` from `Tint_rec`); certificate with `a₁ = 1, a₅ = −2, a₉ = −3` (others `≤ 12` zero, by `decide`), `e^{−β} ≥ 2/9`, `e^{−1} ≤ 3/8`, tail from `|aₙ| ≤ 256n`: **`LamE_one_ge`**: `Re Λ(1) ≥ 1/4`, `Im Λ(1) = 0`, `LamE_one_apart`; **`L_W32_rank0`** packages it with `L_W32_continuation` (analytic rank 0) | the classical counterpart is `BSDLOneGlue.Lcont_one` | `Audit/MillenniumBSD8` |
| `BSD32Cx.lean`: **`BSD_W32_cf`** — BSD (rank 0) for `y² = x³ − x` entirely in the choice-free tier: `E(ℚ)` is the four 2-torsion points (`curve_points`), `L(E, s)` is entire with `Λ(2 − w) = Λ(w)` (`L_W32_continuation`), and `‖Λ(1)‖ ≥ 1/4` (`LamE_one_norm`) | classical form: `BSD32.BSD_E32` | `Audit/MillenniumBSD8` |
| bridge (classical, `Audit/BridgeBSDCx.lean`): **`tower_eq_Lambda`**: the tower's `Λ` is `Theta.Lambda` on all of ℂ (identity theorem from agreement on `Re z > 4`), so the tower certificate alone gives `Theta.Lcont 1 ≠ 0` and **`analyticOrderAt_Lcont_one_of_tower`**. Reusable bridges: `Audit/BridgeCxHolo.differentiable_of_holo` (tower `HoloOn` on every ball ⇒ mathlib `Differentiable`), `Audit/BridgeCxInt.toC_intI01` (tower integrals over `[0, 1]`), `Audit/BridgeCxGamma.toC_Gam` (tower `Γ` = `Complex.Gamma`) | — | the bridge files' own guards |
| `BSD800Recip.lean`, `BSD800Coeff.lean` (rank-1 target `y² = x³ − 25x`, Cremona 800): **`aN_W800`**: `aₙ(W800) = χ₅(n) aₙ(W32)` for every `n ≥ 1`, choice-free; `leg_five`: `(5/p) = (p/5)` via the Gauss sum in `ℤ[C₅]` mod `p` and Frobenius; `ap_W800` at every prime (the substitution `x = 5u`) | `BSD800CoeffBridge.an_W800`, `chi5_eq_legendreSym` | `Audit/MillenniumBSD9` |
| `BSD800Descent.lean` (rank-1 instance `y² = x³ − 25x`, Cremona 800, choice-free part): the rational points of naive height `≤ 157` by a kernel enumeration (`small_pos`, `small_neg`: `x ∈ {0, ±5, −4, 25/4, 45, −5/9}`) | `BSD800Curve/Arith/Height/Step/RankBridge.lean` (classical): explicit 2-descent and height descent, **`E800_good`**: `2R ∈ ℤP` for every rational point (`P = (−4, 6)`), **`P_not_torsion`**, **`E800_rank : Module.rank ℤ E800(ℚ) = 1`**, **`W800_minimal`** (`Δ = 2⁶5⁶`) | `Audit/MillenniumBSD10` |
| `CxBSD800Pc`–`Ft`, `BSD800ThetaQ1–4`, `BSD800Mellin1–3`, `BSD800ThetaGlue` (tower): the χ₅-twisted CM form of 32a2 — the 𝔽₅ identities for `χ₅(A² + B²)`, the twisted lattice identity `tw800`, **`F800_transform`**: `F(1/(800y)) = −800y² F(y)`, **`Phi800_feq`**: `Φ(−u) = −e^{2u}Φ(u)` (root number −1), `Phi800_eq_PhiN` (Φ is `Σ χ₅(n) aₙ(32a2) e^{−2πn eᵘ/√800}`), and **`L_W800_continuation`**: `Λ = I(w) − I(2 − w)` holomorphic on every ball, `Λ(2 − w) = −Λ(w)`, `Λ(w) = (√800/2π)^w Γ(w) L(E, w)` on a right half-plane | — | `Audit/MillenniumBSD11` |
| bridge (classical, `Audit/BridgeBSD800.lean`): `F800 s = Λ(s)(2π/√800)^s/Γ(s)` from the tower's `Lam800`, entire, `= L(W800, s)` on `Re s > 3/2` (`F800_eq_L`, identity theorem), `F800(1) = 0` by antisymmetry; **`BSD_W800_of`**, **`BSD_E800_of`**: `BSDAt W800 E800` (rank 1 = order 1) from a tower derivative of `Λ` at 1 whose image is nonzero. Reusable: `hasDerivAt_of_hasDerivOnD_at` (tower derivative ⇒ mathlib `HasDerivAt`), `L_analyticOnNhd` | — | the bridge file's own guards |
| `BSD800LOneCx1–4.lean`, `BSD800Cx.lean` (tower): `c800_W800` (the continuation's coefficients are `aN W800`), `L_W800_cont'`, `Lam800_one`: `Λ(1) = 0`, `Lam800_hasDeriv`: `Λ′ = 2I′`-form derivative on every ball, **`Lam800'_one_ge`: `Re Λ′(1) ≥ 1`** (exact ray integrals `T(k)`, 14 coefficients by kernel `decide`, geometric tail); **`BSD_W800_cf`** packages it | classical: `Audit/BridgeBSD800Final.BSD_E800` | `Audit/MillenniumBSD12` |
| `Audit/BridgeBSD800Final.lean`: **`BSD_E800 : ∃ W, IsMinimalModel W E800 ∧ BSDAt W E800`** — BSD (Clay rank statement) for the rank-1 curve `y² = x³ − 25x`: order of vanishing 1 = rank 1, unconditional | — | own guard |
| `BSD800DescentCF1–6.lean` (choice-free): the rank-1 descent on integer triples `(a, b, d)` (`x = a/d²`, `y = b/d³`) — normal form `norm800`, descent classes `uclass800`/`vclass800`/`five800`, explicit doubling / 2-torsion / `S₁` maps with `halve800`, heights `ht_xS800` (`≤ 6220 H²`), `dbl_low800` (`H⁴ ≤ 4 ht(2R)`), **`step800`**, `small800`, `grow800`, and **`desc800`/`algebraic800`**: every point reaches the small points by explicit formula steps, and `2ᵏ(−4, 6)` has growing height. `BSD800Step`/`BSD800RankBridge` now only translate triples to mathlib points; `BSD_W800_cf` carries `algebraic800` | classical: `E800_rank` | `Audit/MillenniumBSD13` |
| `BSD17Curve`, `BSD17Arith`, `BSD17Height`, `BSD17Descent` (choice-free enumeration), `BSD17Quad`, `BSD17Step`, `BSD17RankBridge` (rank-2 target `y² = x³ − 17x`, conductor 9248): **`E17_rank : Module.rank ℤ E17(ℚ) = 2`** — explicit Mordell–Weil `E(ℚ) = ℤ(−1, 4) ⊕ ℤ(−4, 2) ⊕ {O, (0, 0)}`: two descent maps on `E` itself (x mod squares; `x − √17` mod squares in `ℚ(√17)` via ℝ), heights `ht(R + S) ≤ 8500 ht(R)²`, `4 ht(2R) ≥ ht(R)⁴`, enumeration to height 184, independence by infinite descent; `W17_minimal` | — | `Audit/MillenniumBSD14` |
| `BSD17Coeff*.lean` (choice-free): **`aN_W17_eq`: `aₙ(y² = x³ − 17x) = Σ_{α primary, Nα = n} Re(χ̄(α)α)`**, `χ = (17/·)₄` — quartic reciprocity for 17 via Gauss and Jacobi sums in `ℤ[i][ℤ/p]`, Jacobsthal sums, Hecke relations for the lattice sums | `BSD17CoeffBridge.an_W17` | `Audit/MillenniumBSD15` |
| `CxBSD17Defs`, `CxBSD17Cls1–6`, `CxBSD17Four1–5`, `CxBSD17Q1–4`, `CxBSD17Ft`, `BSD17ThetaQ1–2`, `BSD17Mellin1–3`, `BSD17ThetaGlue` (tower): residue-class Poisson, the mod-68 finite Fourier identity of the quartic-character weight (`fourier17`), **`Phi17_feq`: `Φ(−u) = e^{2u}Φ(u)`** (root number +1, conductor 9248), **`L_W17_continuation`**: `Λ = I(w) + I(2 − w)` entire, `Λ(2 − w) = Λ(w)`, `= (√N/2π)^w Γ(w) L(E, w)` on a half-plane | — | `Audit/MillenniumBSD16` |
| `BSD17LTwoCx1–5`, `BSD17LTwoCx` (tower, generic in the coefficients and the shift): `LamTwo_hasDeriv`, `LamTwo'_hasDeriv`, **`LamTwo'_one`: `Λ′(1) = 0`**, `LamTwo''_one`, **`LamTwo''_one_ge`: `Re Λ″(1) ≥ 20`** under a finite coefficient table (`decide +kernel`) and `CBd c 256`; `BSD17_LTwo_cf`. Missing for BSD at `y² = x³ − 17x`: `Λ(1) = 0` exactly (modular symbols at level 9248; the rank-2 instance moved to `y² = x³ − 1681x`) | — | `Audit/MillenniumBSD17` |
| `BSD41Recip.lean`, `BSD41Coeff.lean` (rank-2 target `y² = x³ − 1681x`, conductor 53792, χ₄₁-twist of 32a2): **`aN_W41`: `aₙ(W41) = χ₄₁(n) aₙ(W32)`**, choice-free; `leg_41`: `(41/p) = (p/41)` via the Gauss sum in `ℤ[C₄₁]` (`G² = 41` by table check) and Frobenius | `BSD41CoeffBridge.an_W41`, `chi41_eq_legendreSym` | `Audit/MillenniumBSD19` |
| `CxBSD41Defs`, `CxBSD41Cls1–6`, `CxBSD41Four1–5`, `CxBSD41Q1–4`, `CxBSD41Ft`, `BSD41ThetaQ1–3`, `BSD41Mellin1–3`, `BSD41ThetaGlue` (tower): weight `P·χ₄₁(r² + s²)` on `(ℤ/164)²`, its finite Fourier transform (43 representative directions by `decide +kernel`, the rest by scaling), **`Phi41_feq`: `Φ(−u) = e^{2u}Φ(u)`** (root number +1, conductor 53792), `c41_bd : CBd c41 6`, **`L_W41_continuation`** | — | `Audit/MillenniumBSD20` |
| `BSD41DescentCF1–5`, `BSD41Descent` (choice-free), `BSD41Curve`, `BSD41CurveIndep`, `BSD41Step`, `BSD41RankBridge`: **`E41_rank : Module.rank ℤ E41(ℚ) = 2`**, `E(ℚ) = ℤ(−9, 120) ⊕ ℤ(841, 24360) ⊕ E[2]` — complete 2-descent on integer triples (2-Selmer image of order 16), weighted height `max(|a|, 41d²)`, enumeration to height 29540; `W41_minimal` | — | `Audit/MillenniumBSD21` |
| `BSD41Kappa` (choice-free, axiom-free), `BSD41Eichler`, `BSD41Cusp`, `BSD41Birch`, `BSD41Lambda` (classical): **`L(E₄₁, 1) = 0` exactly** — the cusp recursion κ with **`S41_eq : Σ χ₄₁(a) κ(4a/41) = 0`** (kernel), the Eichler integral of 32a2 with `E(τ + 1/4) = iE(τ)`, `E(−1/(32τ)) = −E(τ) + Φ` (`E41_fricke`), cusp limits `cusp41`, Birch's formula `birch_pt41`, **`integral_Psi41_tendsto_zero`** (`∫₀^∞ Ψ₄₁ = 0`) and `half_integral_tendsto_zero41` (`I(1) = 0` given the theta FE) | — | `Audit/MillenniumBSD18` |
| `BSD41ContCx`, `BSD41LTwoSign`, `BSD41LTwoCx`, `BSD41Cx` (tower): `c41_W41` (the continuation's coefficients are `aN W41`), `L_W41_cont'`, `Lam41_LamTwo`, `Lam41_hasDeriv`; **`Lam41''_one_ge`: `Re Λ″(1) ≥ 100`** (first term over `[3, ∞)`, head `n ≤ 250` with a kernel-checked sign table, geometric tail with `CBd c41 6`); **`BSD_W41_cf`**: both generators on the curve, continuation and symmetry, `Λ′(1) = 0`, `Re Λ″(1) ≥ 1` | classical assembly: `Audit/BridgeBSD41*` | `Audit/MillenniumBSD22` |
| `Audit/BridgeBSD41Zero.lean`, `BridgeBSD41.lean`, `BridgeBSD41Final.lean` (classical): the tower FE gives the classical `ThetaFE41` (`thetaFE41_of_tower`), tower ray integrals are limits of interval integrals (`tendsto_toC_HInt`), hence **`toC_Lam41_one`: `Λ(1) = 0`**; `F41 = L(W41, ·)` on `Re s > 3/2`, `analyticOrderAt F41 1 = 2`; **`BSD_E41 : ∃ W, IsMinimalModel W E41 ∧ BSDAt W E41`** — BSD (Clay rank statement) for the rank-2 curve `y² = x³ − 1681x`: order of vanishing 2 = rank 2, unconditional | — | own guards |
| `BSD41DescentCF6.lean` (choice-free): `tors41` (2-torsion classification on triples), `dbl_sq41` (doubles have square data), **`no_half41`** (no class `ε₁P₁ + ε₂P₂ + T` is a double, one kernel check), `small_cls41`, **`algebraic41`**, now a conjunct of `BSD_W41_cf`; `BSD41Curve`/`Step`/`CurveIndep` reduced to the translation to mathlib points and group theory | classical: `E41_rank` | `Audit/MillenniumBSD23` |
| `BSD41ZeroCx1–12` (tower): **`L(E₄₁, 1) = 0` choice-free** — the Eichler integral of 32a2 (`RZ41_hasDeriv`), its Fricke rule on the half-plane by the constructive identity theorem (`frickeW32Z41`), shift rules and decay, cusp limits `κ(4a/41)Φ̂` with explicit moduli (`cusp41Z41`), Birch's sum (`twistZ41`, `tau41_sq : τ(χ₄₁)² = 41`, `S41_eq`), **`Lam41_one_zero41 : Λ(1) = 0`**, now the last conjunct of `BSD_W41_cf` | classical counterpart: `BSD41Birch`/`BridgeBSD41Zero` | `Audit/MillenniumBSD24` |
| `CxBSDpDefs`, `BSDpRecip`, `BSDpCoeff`, `BSDpThetaQ3` (family `E_p : y² = x³ − p²x`, every odd prime `p`, choice-free): the theta lattice data symbolic in `p` (`chiP` by Euler's criterion, `TP p`, `TqP p`, `cPL p`, `LatP p`); **`legP_recip`**: `(q/p) = (p/q)` for `q ≡ 1 mod 4` (Gauss sum in `ℤ[C_q]` + Frobenius, no tables); **`aN_Wp_chiP`**: `aₙ(E_p) = (n/p)·aₙ(32a2)` for all `n ≥ 1`; `cP_eq_L`, `cP_bd : CBd (cP p) 6`, `cP_eq_aN` | uniform-in-`p` analytic side in progress | `Audit/MillenniumBSD25` |
| `CxBSDpQ1–2`, `BSDpThetaQ1–2`, `BSDpMellin1–3`, `BSDpThetaGlue`, `BSDpTheta41` (family `E_p`, every odd prime `p`, choice-free): q-series `Lat_qP`, `Phi_latP`; the rotation `LatRotP` (factor `4χ_p(2)`, `chiP_mulP` symbolic); Mellin side with a sign `ε` (`LamP`, `LamP_holo`, `LamP_symm`, `LamP_eq`); **`PhiP_feq`, `L_Wp_continuation`**: under the lattice Poisson identity `LatPoissonP p s`, `Λ` is entire, `Λ(2 − w) = s·χ_p(2)·Λ(w)`, and `Λ = (√(32p²)/2π)^w Γ(w) L(E_p, w)` on a half-plane; at `p = 41` the hypothesis is proved (`latPoisson41`, `L_W41_viaP`) | `LatPoissonP p s` for general `p` in progress | `Audit/MillenniumBSD26` |
| `CxBSDpFour1–5`, `CxBSDpFt`, `BSDpCx` (family `E_p`, every odd prime `p`, choice-free): **`Cx.LatP_transform`**, the lattice Poisson identity symbolic in `p` (`rhatP`: `Σ_{v,w<p} χ_p(v²+w²) e((Kv+Lw)/p) = p·χ_p(K²+L²)` from fibre counts `fibP_val`; `sum_eP`; CRT split mod `4p`; sign `sgnP p = ±1` as `p ≡ ±1 mod 4`); **`L_Wp_cf`**: for every odd prime `p`, `Λ_p` is entire, `Λ_p(2 − w) = ε_p Λ_p(w)` with `ε_p = sgnP p · χ_p(2)`, and `Λ_p = (√(32p²)/2π)^w Γ(w) Σ aₙ(E_p) n^{−w}` on a half-plane — **unconditional** | — | `Audit/MillenniumBSD27` |
| `BSDpRoot` (family `E_p`, every odd prime `p`, choice-free): **`chiP_two_mod8`** (second supplement, Gauss's lemma for 2 without Wilson), `chiP_neg_one`, **`rootNP_mod8`**: `ε_p = +1 ⇔ p ≡ 1, 3 mod 8`; **`LamP_one_zero_odd`**: `Λ_p(1) = 0` for `p ≡ 5, 7 mod 8`; `L_Wp_root_cf` | — | `Audit/MillenniumBSD28` |
| `BSDpGenocchi` (family `E_p`, every prime `p ≡ 3 mod 8`, choice-free): **`curve_pointsP`**: the only rational points of `y² = x³ − p²x` are `(0,0)`, `(±p, 0)` (Genocchi; reduction to a right triangle of area `p·□` and descent on the hypotenuse, `triP`; only `p ≡ 3 mod 8` and Euclid's lemma) | `Audit/BridgeBSDpRank`: **`rank_Ep`**: `∃ W, IsMinimalModel W E_p ∧ rank E_p(ℚ) = 0` (`Wp_minimal` for every odd prime) | `Audit/BridgeBSDpRank` (in-file guards) |
| `BSDpZeroCx1–4`, `BSDpBirch` (family `E_p`, every odd prime `p` with `ε_p = +1`, choice-free): **Birch's formula** `birchP`: `τ_p · (β/p) · Λ_p(1) = S_p · Φ̂` with `S_p = Σ_{a<p} (a/p) κ(4a/p) ∈ ℤ[i]` (`K41.S p`, computable); `tauP_sq : τ_p² = χ_p(−1)p`, `gaussP`, `twistP`, cusp limits `cuspP` for all `a < p`, `Re Φ̂ ≥ 1/4` (`PhZ41_re`); **`LamP_one_zero_iff`: `Λ_p(1) = 0 ↔ S_p = 0`**, with an explicit lower bound when `S_p ≠ 0` (`LamP_one_apart`); checks `LamP_one_zero41`, `LamP_one_apart3` (`S_3 = 4i`) | — | `Audit/MillenniumBSD29` |
| `BSDpKappaMod4`, `BSDpMod8` (every prime `p ≡ 3 mod 8`, choice-free): **`S_p_mod8`: `Re S_p = 0`, `Im S_p ≡ 4 (mod 8)`** — `κ(P/Q) mod 4` is a function of `(P mod 8, Q mod 8)` (`kap_mod4`, a 48-class table closed under the recursion, kernel-checked), `κ(4a/p) ≡ 3 + 2i (mod 4)`, the reflection `kappa_conj`, and a mod-8 count; so **`S_p_ne`** and **`LamP_one_ne_p3`: `Λ_p(1) ≠ 0` for every prime `p ≡ 3 mod 8`** | — | `Audit/MillenniumBSD30` |
| — | **`Audit/BridgeBSDpL`, `BridgeBSDpFinal`: `BSD_Ep`: for every prime `p ≡ 3 (mod 8)`, `∃ W, IsMinimalModel W E_p ∧ BSDAt W E_p`** (the Clay rank statement for an infinite family): the generic bridge `FP_eq_L`, `analyticOrderAt_FP_of_apart`, `BSDAt_Wp_of_apart` (any odd prime, `Λ_p(1)` apart from 0 and rank 0), with `rank_Ep` (Genocchi) and `KM8.S_p_ne` (Birch's sum mod 8); also `BSD_Ep_of_S` | `Audit/BridgeBSDpFinal` (in-file guards) |
| `GRHpLineG`, `GRHp3TruncG`, `GRHp3EvalG`, `GRHp3CoefG`, `GRHp3E_*`, `GRHp3V*_*`, `GRHp3CertG` (choice-free): **GRH for `L(E_p, s)`, first steps** — `Λ_p(w̄) = conj Λ_p(w)`, so `Λ_p(1+it)` is real for root number `+1` (imaginary for `−1`) (`LamWp_line_imG`, `LamWp_line_reG`), sign changes on the line give exact zeros (`lamP_sgn_zeroG`); a certified evaluator for `Λ_3(1+it)` (truncation `336·U27`, third-order midpoint rule on 500 pieces, ±1.26·10⁻⁶ at 8 heights) and **`E3_zeros_lineG`: seven zeros of `L(y² = x³ − 9x, s)` on `Re s = 1` with heights in `[0, 9.3]`** (near 1.62, 3.26, 4.70, 6.00, 6.63, 8.15, 8.95). Not yet a count: that all zeros up to a height lie on the line needs polynomial models of `Λ_p` (the ξ / χ₅ counting machinery carries over; the models do not) | — | `Audit/MillenniumGRH1` |
| `GRHp3Trunc2G`, `GRHp3Eval2G`, `GRHp3ModelG`, `GRHp3PolyG`, `GRHp3SymG`, `GRHp3A*`, `GRHp3B*` (choice-free): **GRH for `L(E_3, s)` up to height 7.3** — polynomial models of `Λ_3` (ports of the χ₅ `CxLamModel`/`CxLamPoly`/`CxLamSym` machinery), boundary tiles and winding counts: **`E3_nozero_lowG`**: no zero of `Λ(E_3, w)` in `[1/4, 7/4] × [−1, 1]`; **`E3_grh_uptoG`**: every zero with `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ 7.3` has `Re w = 1` (winding number 10 = the ten sign changes; zeros near 1.62, 3.26, 4.70, 6.00, 6.63 and conjugates), all simple (`E3_all_simpleG`). Not covered: `Re w > 7/4` (needs Euler-product nonvanishing) and heights above 7.3 (needs a finer quadrature) | — | `Audit/MillenniumGRH2` |
| `GRHp3EulerMellin`, `GRHp3EulerNZ`, `GRHp3EulerStrip` (choice-free): **the box restriction removed** — the Mellin identity for `Λ_p` down to `Re w > 3/2` (`LamP_eqL`, via the Hasse/divisor bound), the Euler product (`CF.euler_product_small`) giving **`LamWp_ne_gt` / `LamWp_ne_lt`: for every odd prime `p`, `Λ(E_p, w) ≠ 0` for `Re w > 3/2` and (by the FE) `Re w < 1/2`**; hence **`E3_grh_strip_uptoG`: every zero of `Λ(E_3, w)` with `|Im w| ≤ 7.3` has `Re w = 1`** and `E3_nozero_low_stripG` (no zero with `|Im w| ≤ 1`), with no condition on `Re w` | — | `Audit/MillenniumGRH4` |
| `GRHp3Fine*`, `GRHp3CModG`, `GRHp3CTilesG`, `GRHp3CCountG`, `GRHp3Strip94` (choice-free): **GRH for `L(E_3, s)` up to height 9.4** — a 1000-piece quadrature and a fourth model centre (`1 + 9i`), top edge between the zeros at 8.95 and ≈9.99; **`E3_grh_upto94G`** (box, winding number 14 = the 14 sign changes: zeros near 1.62, 3.26, 4.70, 6.00, 6.63, 8.15, 8.95 and conjugates, all simple: `E3_all_simple94G`) and **`E3_grh_strip_upto94G`: every zero of `Λ(E_3, w)` with `|Im w| ≤ 9.4` has `Re w = 1`**, any `Re w` | — | `Audit/MillenniumGRH3`, `Audit/MillenniumGRH5` |
| `BSDnGenocchi`, `BSDnBirchSum` (choice-free) and `Audit/BridgeBSDnRank` (classical): **toward BSD for `y² = x³ − (pq)²x`, `p ≠ q` primes `≡ 3 (mod 8)`** — Genocchi's descent for `pq` (`CF.triPQ`, `CF.curve_pointsPQ`: the only integer points are 2-torsion), so **`rank_Epq`: rank `E_pq(ℚ) = 0`** with minimal model (`Wpq_minimal`); the composite Birch sum `KN.SN` (Jacobi symbol) with `SN_ne_lt1000` (kernel check, `S_pq ≡ 16 mod 32`, for the 23 pairs with `pq < 1000`). **Not yet `BSDAt`**: needs the analytic tower (continuation, FE, Birch formula) for composite modulus and a uniform `S_pq ≠ 0` (numerically `S_pq ≡ 16 mod 64`; the mod-4 κ table only reaches mod 16) | `Audit/MillenniumBSD31` | `Audit/BridgeBSDnRank` (in-file guards) |
| `BSDnCoeff`, `BSDnCont` (choice-free) and `Audit/BridgeBSDnL` (classical): **the pq tower, conditional** — `aN_Wpq`, `cPQ_eq_aN` (`aₙ(W_pq) = (n/p)(n/q)·aₙ(32a2)`), `chiPQ_two`, `chiPQ_neg_one`, `rootNPQ_eq_one`; `L_Wpq_cf_of_theta` (continuation, FE with sign `+1`, Euler form, from the hypothesis `ThetaFEPQ`); **`BSD_Epq_of_theta`: `ThetaFEPQ → Λ_pq(1)` apart from 0 → BSD for `E_pq`**. Open: `ThetaFEPQ` (the 2-D Fourier transform mod `4pq`) and Birch's formula for `pq` | `Audit/MillenniumBSD32` | `Audit/BridgeBSDnL` (in-file guards) |
| `CxBSDnFour1–3`, `BSDnTheta1–3` (choice-free) and `Audit/BridgeBSDnTheta` (classical): **the theta transformation mod `4pq`, unconditional** — the p-tower's Fourier/rotation layer generalised over any character table mod odd `M` (`fourierN`, `LatGN_transform`, `LatRotN`, `PhiN_feq`), the CRT split mod `pq` (`crtN`, `crt_prodN`, `eQ_splitN`) and `rhatPQ`, giving **`ThetaFEPQ_holds`** and **`L_Wpq_cf`** (continuation, FE `Λ_pq(2−w) = Λ_pq(w)`, root number `+1`); **`BSD_Epq_of_apart`: `Λ_pq(1)` apart from 0 → BSD for `E_pq`**. Open: Birch's formula for `pq` | `Audit/MillenniumBSD33` | `Audit/BridgeBSDnTheta` (in-file guards) |
| `BSDnGauss1`, `BSDnBirch1–2` (choice-free): **Birch's formula for `pq`** — the Jacobi Gauss sum via CRT (`tauN_eq`: `τ_pq = χ_p(q)χ_q(p)τ_pτ_q`, `tauN_sq_pq`: `τ_pq² = pq`, the twist `gaussN` for all `m`), the twist/Birch derivation for a general character (`birchG`), `birchPQ`, **`LamPQ_one_zero_iff`: `Λ_pq(1) ≈ 0 ↔ S_pq = 0`** and `LamPQ_one_apart` (given the theta transformation) | `Audit/MillenniumBSD34` | `Audit/BridgeBSDnBirch` (in-file guards) |
| — | **`Audit/BridgeBSDnFinal`: `BSD_Epq_of_S`: for distinct primes `p, q ≡ 3 (mod 8)` with `S_pq ≠ 0`, `∃ W, IsMinimalModel W E_pq ∧ BSDAt W E_pq`; `BSD_Epq_small`: unconditionally for every pair of primes `p < q ≡ 3 (mod 8)` with `pq < 1000`** (23 curves; `mem_pairsLt1000` shows the list is complete, `SN_ne_lt1000` the kernel check). A uniform `S_pq ≠ 0` is open (numerically `S_pq ≡ 16 mod 64`) | `Audit/BridgeBSDnFinal` (in-file guards) |
| `BSDkRecip`, `BSDkGenocchi`, `CxBSDkFour`, `BSDkCoeff`, `BSDkTheta`, `BSDkBirch`, `BSDkBirchSum*` (choice-free) and `Audit/BridgeBSDkRank`, `BridgeBSDkL`, `BridgeBSDkFinal` (classical): **Iskra's family, any number of primes** — `CF.Iskra ps` (primes `≡ 3 mod 8`, `(p_j/p_i) = −1` for `j < i`); `legP_recip3` (reciprocity for `p ≡ q ≡ 3 mod 4`), `curve_pointsK` (descent: rank 0 for every Iskra `n`, any `k`), `rhatK`/`scaleK`/`gaussK` (CRT by induction), `ThetaFEK_holds`, `L_Wk_cf`, `birchK`, `LamK_one_apart`; **`BSD_Ek_of_S`: Iskra `n` with `S_n ≠ 0` → BSD for `E_n`**, and **`BSD_Ek_triple_lt10000`: unconditionally for every Iskra triple with `pqr < 10000`** (17 curves; completeness kernel-checked, `SK_ne_lt10000` in 100 blocks). Uniform `S_n ≠ 0` open (`docs/patterns.md`) | `Audit/MillenniumBSD35`, `37`, `39` | `Audit/BridgeBSDkFinal` (in-file guards) |
| `BSDeGenocchi`, `BSDeGenocchiPQ`, `BSDeCoeff`, `BSDeMellin1–3`, `CxBSDeFour1`, `BSDeTheta1–2`, `BSDeZeroCx2`, `BSDeBirch1–2`, `BSDeCheck1–3` (choice-free) and `Audit/BridgeBSDeRank`, `BridgeBSDeL`, `BridgeBSDeFinal` (classical): **even `n`: `2p` (`p ≡ 5 mod 8`) and `2pq` (`p, q ≡ 5 mod 8`)** — twists of `y² = x³ − 4x` (conductor 64): Genocchi/Bastien descent (`curve_points2P`, `curve_points2PQ`), `aN_W2m` (`χ₈χ_m·a_n(32a2)`), the Mellin layer at a general scale (conductor `64m²`), `LatG2N_transform`, **`L_W2p_cf`, `L_W2pq_cf`** (continuation, FE, root number `+1`), Birch's formula (`birch2P`, `birch2PQ`, apartness from `S ≠ 0`); **`BSD_E2p_of_S`, `BSD_E2pq_of_S`**, and unconditionally **`BSD_E2p_small` (every prime `p ≡ 5 mod 8`, `p < 500`) and `BSD_E2pq_small` (`pq < 500`)**, lists kernel-checked complete; `BSD_E10`, `BSD_E130` | `Audit/MillenniumBSD36` | `Audit/BridgeBSDeFinal` (in-file guards) |
| `BSDHecke1`, `BSDHecke2` (choice-free): **the Hecke relation on κ** — `heckeR` (the 32a2 Eichler integral, `ℓ ≡ 3 mod 4`), **`heckeK`: `Σ_{b<ℓ} κ(4(a+nb)/nℓ) = −κ(4ℓa/n)`** (any `n`, `a`), and the lifting identities (`docs/patterns.md` P13/P14): `lift_p` (`Σ κ(4a/p) = −2`, any `p ≡ 3 mod 4`), `lift_pq`, `lift_pq_p`, `S_eq_Q` (`S_p = Q_p + 2`), `QN_eq`, `Cpp_eq`; `BSDHecke3`: `chiP_recip3`, and the reciprocity forms `QN_eq'` (`S_pq = Q_pq − 4 + 2(q/p)(S_p − S_q)`), `Cpp_eq'` | `Audit/MillenniumHecke1`, `MillenniumHecke2` | — |
| `BSDFricke1–3` (choice-free): **the Fricke symmetry of κ** — κ extended to all integer pairs (`kq`) with `κ(x+b) = iᵇκ(x)` (`kq_shift`) and `κ(−1/2x) = 1 − κ(x)` (`kq_W`), equivariance under `Γ₀(2)⁺` with an explicit character (`equivA`, `equivB`), hence **`kappa_fricke`: `κ(4a/n) = κ(4a*/n)` when `32aa* ≡ −1 (mod n)`**, and **`SK_fricke_zero`: Birch's sum vanishes for every odd `n ≡ 5, 7 (mod 8)`** (any product of odd primes; `SN_fricke_zero`, `S_fricke_zero`). Turning this into `Λ(E_n, 1) = 0` for composite such `n` needs a Birch formula for those `n` | `Audit/MillenniumFricke1` | — |
| `BSDTheta3h1` (choice-free): **Tunnell's square-root identity, first steps** (`docs/theta_correspondence_plan.md`) — `c(n) = ½ Σ_{x²+2y²+8z²=n} (−1)^z`; `repA_repB_zero_mod8` (`c(n) = 0` for `n ≡ 5, 7 mod 8`); kernel checks `idOk_*`: `S_n = u_n·c(n)²` for every odd squarefree `n < 120` and a few more, and `frickeOk_lt60` (the Fricke symmetry of κ). The general identity for `n ≡ 1, 3 (mod 8)` is Waldspurger-type and open here | `Audit/MillenniumTheta1` | — |
| `BSDp5Desc1–3`, `BSDp5LOne1` (choice-free) + `Audit/BridgeBSDp5*` (classical): **rank `E_p(ℚ) = 1` for every prime `p ≡ 5 (8)` with a rational point `y ≠ 0`** (`rank_Ep5`, uniform: Mordell–Weil by height descent, 2-descent `|E/2E| ≤ 8`, infinite order), **unconditionally for `p = 13, 29, 37`** (`rank_E13/29/37`); `Λ_p(1) = 0` and `Λ_p′(1) = 2I′(1)` uniformly; **`BSD_Ep5_of_point_deriv`**: BSD for `E_p` given a point and a certificate `Re Λ_p′(1) ≥ 1/(k+1)`; `BSD_E13_of_deriv`. **`BSD_E13`: BSD holds for `y² = x³ − 169x` (rank 1), unconditionally** — certificate `LamPD13_cert` (choice-free, `Re Λ₁₃′(1) ≥ 16`) from `BSDp5LOne2` (generic termwise expansion of `I′(1)`), `BSDp5LOne3` (bound for `p = 13`), `BSDp5LOne4` (signs of `c₁₃(n)`, `n ≤ 73`, by kernel check). Open: `p = 29, 37` (needs optimised first-term/negative-term bounds and longer heads, ≈ 200/300 terms) | `Audit/BridgeBSDp5Final`, `Audit/BridgeBSDp5E13` | — |
| `ClassNoBC1–4`, `BSDpV2Chain` (choice-free): **toward `v₂(S_p) = 4` for primes `p ≡ 1 (8)`, `p ≠ x² + 32y²`** (`docs/conjectures.md`, C1). `classNo N` = `h(−N)` by reduced forms; **`classNo_four_p_even`: `2 ∣ h(−4p)` for every prime `p ≡ 1 (4)`** (involution on reduced forms); **`bc_lt_20000`: Barrucand–Cohn, `h(−4p) ≡ 4 (mod 8)` for `p ≠ x² + 32y²`, every prime `p < 20000`** (kernel check, sound checker `bc_of_chk`). **`LamP_one_ne_of_C1`**: C1 (`S_p ≡ 4h(−4p) mod 32`) + Barrucand–Cohn ⟹ `Re S_p ≡ 16 (mod 32)` (`S_mod32_of_C1`) ⟹ `Λ_p(1) ≠ 0`, uniformly; for `p < 20000` only C1 is assumed. Open: C1 itself, and uniform Barrucand–Cohn (genus theory + quartic step) | `Audit/MillenniumV2` | — |
| still classical: `BSDHasse.lean` (superseded by `BSDCount`), `BSDConv.lean` (superseded by `BSDSharp`) | | `Audit/MillenniumWave2`, `…Wave3` |
| (classical) `BSDEuler.lean`: **the Euler product** `L(E, s) = Π_p (1 − a_p p^{−s} + 1_{good} p^{1−2s})^{−1}` on `Re s > 3/2` (`L_euler`; local factor from the `apk` recursion, `local_factor`) | `Audit/BridgeBSDL.lean`: **`toC_Lsharp : toC (Lsharp …) = BSD.L W (toC s)`**, every `Re z > 3/2` reached (`Lsharp_eq_L`), and `Lsharp_euler` | `Audit/MillenniumWave8` |

## The statements

| Problem | Lean | Faithful? | Sanity / non-vacuity |
|---|---|---|---|
| Riemann hypothesis | `Millennium.RH` (`RH.lean`) = `Constructive.Cx.RiemannHypothesis` | **yes**: `Audit.MillenniumWave1.rh_iff_mathlib : RH ↔ _root_.RiemannHypothesis` | the RH towers, `docs/rh_status.md` |
| P vs NP | `PvsNP.P_ne_NP`, `PvsNP.P_eq_NP` (`PvsNP.lean`) | **yes**, on mathlib's polynomial-time multi-stack TMs (`TM2ComputableInPolyTime`); NP via polynomial-time verifiers with polynomial-length certificates | `const_polyTime` (a real machine, linear time), `empty_inP`, `univ_inP`, `empty_inNP`, `univ_inNP`; **`PvsNPMSW.msw_incomplete`**: the MSW "O(n·m) 3-SAT" algorithm of `docs/pnp_rh_msw_theorem.md` returns UNSAT on a satisfiable 3-variable 3-CNF, under every reading (P vs NP-1, below) |
| Navier–Stokes | `NavierStokes.Millennium = A ∨ B ∨ C ∨ D` (`NavierStokes.lean`) | **yes**, Fefferman's (A)–(D) exactly: Schwartz initial data, smoothness on `ℝ³ × [0, ∞)`, energy bound with integrability explicit | `zero_solves`, `zero_smooth`, `zero_energy` |
| Birch–Swinnerton-Dyer | `BSD.BirchSwinnertonDyer` (`BSD.lean`) | **yes, rank form** (the Clay statement): global minimal model, `a_p = p + 1 − #Ẽ(𝔽_p)` (correct at bad primes too), `L` as an `LSeries`, entire continuation, `analyticOrderAt F 1 = rank_ℤ E(ℚ)`. The refined leading-coefficient formula is not stated | `ap11_2` … `ap11_11`: the curve 11a1 gives the coefficients of `η(q)²η(q¹¹)²`, bad prime included, by `decide`; **`BSDHasse.ap_sq_le`**: `a_p² ≤ 4p` at every good prime; **`BSDConv.L_summable_of_model`**: `L` converges absolutely on `Re s > 3/2` at every model of an elliptic curve (BSD-1, below) |
| Poincaré (solved) | `Poincare3` (`Poincare.lean`) | **yes**: mathlib's own `proof_wanted` statement, made a `Prop` | none needed |
| Hodge | `Hodge.HodgeStructure`, `hodgeClasses`, `HodgeFor` (`Hodge.lean`) | **partial**: the linear-algebra core is exact; the variety side (`H^{2k}(X, ℚ)`, the Hodge decomposition, cycle classes) does not exist in mathlib | `weight0` (Hodge structures exist), `hodgeClasses_weight0` |
| Yang–Mills mass gap | `YangMills.EuclideanTheory`, `HasMassGap` (`YangMills.lean`) | **partial**: the mass gap of an OS-reconstructed theory (`‖e^{−tH}ψ‖ ≤ e^{−tΔ}‖ψ‖` on `Ω^⊥`), exact; "a quantum Yang–Mills theory for `G` exists" has no formal definition, not even in the official statement | `trivial_hasMassGap` (cautionary: the trivial theory has every gap); `twoVacua_noGap` (the condition is not vacuous) |

Modelling choices worth knowing:

* P vs NP. mathlib's halting configuration requires every non-output stack to be empty, so even a
  constant machine reads its whole input (`constTM`). Certificates are encoded `x ++ [sep] ++ w`
  over `Option Bool`.
* Navier–Stokes. Fefferman's decay (4) is exactly "Schwartz", so `u⁰ : 𝓢(ℝ³, ℝ³)`. A Bochner
  integral of a non-integrable function is `0`, so the energy bound requires integrability.
* BSD. Minimality is prime by prime among `ℤ`-models; over `ℚ` this agrees with the usual
  definition. The statement has the form `∃ W minimal, …`, so an error in `IsMinimalModel` makes it
  false, not vacuous. mathlib has no `L(E, s)`; the one here is new.

## Machinery that can help

What exists now, in this repository and in the pinned mathlib, ranked by leverage. "Progress"
means formal partial results that are known in the literature, or kernel-checked instances.
None of them closes a problem.

### 1. RH: the towers (already in use)

See `docs/rh_status.md`. It has the most machinery by far: certified evaluation of ξ and of
Dirichlet `Λ(s, χ)`, winding-number zero counts, Turing's method, explicit formulas for abstract
systems (`ExplSys`), Weil-positivity certificates.

### 2. BSD: shortest path to new theorems

| Tool | Where | Use |
|---|---|---|
| Hasse's theorem with no axioms, literal point counts | `PureReal/PHasse.lean` (`Hasse.hasse`: short form `y² = x³ + ax + b`, odd `p`, `p ∤ 4a³ + 27b²`) | bridge to `BSD.ap`: `a_p² ≤ 4p` at good `p ≥ 5`, after a change of variables to short form. At `p = 2, 3` and bad primes the trivial bound `\|a_p\| ≤ p + 1` suffices. Together these give absolute convergence of `BSD.L` on `Re s > 3/2`. **The first real theorem about our `L`.** |
| Abstract descent theorem (heights + finite `G/nG` ⇒ finitely generated) | mathlib `GroupTheory/Descent.lean` | Mordell's theorem `E(ℚ)` finitely generated, once weak Mordell–Weil (`E(ℚ)/2E(ℚ)` finite, by 2-descent) and the naive height are supplied. Then `Module.rank` in `BSDAt` becomes `finrank`. |
| Group law on rational points | mathlib `EllipticCurve/Affine/Point.lean` | torsion, explicit points; `rank E(ℚ) = 0` for 11a1 once descent is in |
| Dedekind η, q-expansions, Eisenstein series | mathlib `NumberTheory/ModularForms/` | `f = η(z)²η(11z)²` as a modular form of level 11. The analytic side of 11a1 needs modularity (the Eichler–Shimura relation), which is a research-scale formalisation |
| Periodic L-functions, Euler products with rates, theta/Mellin functional equations, certified zero counts | Constructive `CxLch*`, `CxLam*` (W1330–W1405) | template for certified evaluation of `Λ(f, s)` for a weight-2 form, once `f` is available |

### 3. P vs NP: the claim in `docs/pnp_rh_msw_theorem.md` can be tested

| Tool | Where | Use |
|---|---|---|
| TM2 machines, polynomial-time computability | mathlib `Computability/` | missing pieces: composition of polynomial-time machines (needed even for `P ⊆ NP`), a SAT encoding, Cook–Levin (done in Isabelle and Coq, not in mathlib) |
| Kernel-checked finite search (`decide`), certificate checkers | throughout the repo | **falsification of the MSW "O(n·m) 3-SAT" claim**: write its algorithm as a Lean function and compare it with brute force on all small formulas by `decide`. One counterexample refutes it. Cheap and decisive |
| Matrix-multiplication algebraic complexity: Brent equations, TPP, the abelian barrier ω ≤ 3 | `Inference/Bilinear.lean`, `Inference/TPP.lean`, `Omega/` | unconditional lower bounds in restricted models (algebraic, monotone, AC⁰) are the formalisable kind of progress |
| Proof theory: PTS consistency and normalisation | `TypeSys/` | relevant to barriers (what a proof system can show), not to P vs NP directly |

### 4. Yang–Mills: finite lattice gauge theory is formalisable

| Tool | Where | Use |
|---|---|---|
| Spectral gaps of finite transfer matrices | `Spectral/MassGap.lean`, `MassGapQ.lean` | the same notion as `HasMassGap`, on a finite state space |
| Positivity certificates for quadratic forms (Gram, Toeplitz) | Constructive Weil-positivity waves (W880–W994, W1124) | reflection positivity is a positivity statement of the same shape |
| Hilbert spaces, adjoints, Schwartz space and its dual | mathlib | the OS axioms could be stated (Schwinger functions as tempered distributions) |

Known theorems in reach: reflection positivity of Wilson's lattice action for a compact group
(Osterwalder–Seiler), and the mass gap at strong coupling on the lattice (cluster expansion).
Neither touches the continuum limit, which is the Millennium problem.

**YM-1, done (choice-free, `Audit/MillenniumYM1.lean`): ℤ/2 lattice gauge theory on a finite
periodic lattice** `ℤ/2N × Σ`, `Σ` any finite spatial 2-complex (instances: the circle `ℤ/L`,
`d = 2`, and the torus `ℤ/L₁ × ℤ/L₂`, `d = 3`). Weights are exact integers
`Π_p (b + a σ_p)`, `t = a/b = tanh β`; configuration sums are explicit recursions (mathlib's
`Fintype` on function spaces uses `Classical.choice`).

| Result | Where |
|---|---|
| plaquette variables and the weight are gauge invariant (`plqT_gauge`, `plqS_gauge`, `weight_gauge`, `torus2_closed`) | `YMLattice.lean`, `YMLatticeTransfer.lean` |
| **reflection positivity** `Σ_U w(U) F(U) F(θU) ≥ 0` for the time reflection through two time slices, every observable `F` of the half `0 ≤ t ≤ N`, all `N`, all `Σ`, all `t ∈ [−1, 1]` (`reflection_positivity`) | `YMLattice.lean` (core: `rp_abstract` in `YMLatticeSum.lean`) |
| the configuration sum is over every configuration exactly once (`idx_inj`, `idx_surj`); `Z > 0` (`Z_pos`) | `YMLattice.lean` |
| transfer matrix `K`: symmetric, nonnegative entries (`tK_symm`, `tK_nonneg`); **`Z = Σ_{s,s'} D(s) D(s') P(s,s')²`**, `P = K D ⋯ D K`, every period (`Z_slices`, `expNum_plane`) | `YMLatticeTransfer.lean`, `YMLatticeSlices.lean` |
| exact spectrum of `K` on the rings `ℤ/2`, `ℤ/3`, symbolic in `a, b` (`ring2_spectrum`, `ring3_spectrum`); gap `16a² < 16b²` for `0 ≤ t < 1` (`ring2_gap`) | `YMLatticeTransfer.lean` |
| exact solution of `ℤ/2N × ℤ/2`: `Z = 4^{4N}(a^{4N} + b^{4N})`; **exponential decay** `t^{2N} ≤ ⟨W₀ W_N⟩ ≤ 2 t^{2N}` of the Wilson-loop correlation (`Z_ring2`, `wilson_ring2`, `wilson_decay`, `wilson_lower`) | `YMLatticeExact.lean` |

Not done: reflection through a plane between time slices (the site reflection is proved), the
general Walsh-character spectrum of `K` on `ℤ/L`, a strong-coupling (cluster-expansion) gap in
`d ≥ 3`, non-abelian groups. The continuum limit is untouched.

### 5. Navier–Stokes: mathlib has the analysis; the repo brings certificates

| Tool | Where | Use |
|---|---|---|
| Schwartz space, Fourier transform, Fourier series on tori (`AddCircleMulti`), Laplacian, Gagliardo–Nirenberg–Sobolev | mathlib | energy equality for smooth bounded-energy solutions; Galerkin truncation on the torus, where the nonlinear term conserves energy (a finite identity) |
| Kernel-checked interval certificates at scale (~10⁵ guards) | Constructive / PureReal | the method of computer-assisted blowup proofs (Chen–Hou for 3D Euler with boundary, not NS) |

### 6. Hodge: farthest from reach

mathlib has singular homology, schemes, Kähler differentials and complex manifolds, but no
cohomology with coefficients, no de Rham comparison, no Hodge decomposition, and no cycles.
The first meaningful formal step would be weight-1 Hodge structures of complex tori, using
mathlib's Weierstrass ℘ (`Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`). Even that is
far from Lefschetz (1,1).

### Poincaré

Solved (Perelman). A formal proof would need Ricci flow with surgery. Not a target.

## Suggested order

1. **BSD-1**: bridge `PureReal` Hasse to `BSD.ap` (**done**, `BSDHasse.lean`: `ap_sq_le`, via
   `ptN_eq`, `pointCount_eq_short`, `short_good`, and `small_two`/`small_three` by `decide`).
   Then absolute convergence of `BSD.L` on `Re s > 3/2` (**done**, `BSDConv.lean`: `L_summable`,
   `L_summable_of_model`, guards in `Audit/MillenniumWave3.lean`): `|a_p| ≤ p` at every prime
   (two roots per quadratic), `|a_{pᵏ}| ≤ (k+1)p^{k/2}` at good `p` from the invariant
   `a_{p^{k+1}}² − a_p a_{p^{k+1}}a_{pᵏ} + p a_{pᵏ}² = p^{k+1}` (no complex roots needed), and
   mathlib's smooth-number Euler product for the summation.
2. **P vs NP-1**: the falsifier for the MSW algorithm (**done**, `PvsNPMSW.lean`:
   `msw_incomplete`). On `F = (x₁∨x₂∨x₃) ∧ (x₁∨x₂∨¬x₃) ∧ (¬x₁∨x₂∨x₃)`, satisfied by `x₂ = 1`,
   `MSW-SOLVE` returns UNSAT for either lex convention, any lex-minimal `ρ*`, and *any*
   minimisation step that only turns true variables off (every tie-break, both readings of
   `min`, any fallback). Reason (`run_le_union`): true variables only come from the residues
   `ρ*(Cᵢ)`, here `{x₃}, ∅, ∅`, so `x₂` is never set. The MSW claims built on it (k-SAT, HAM,
   all of NP, and the RH argument of §9, which applies `MSW-SOLVE`) lose their basis.
   Still to do: composition of polynomial-time machines and `P ⊆ NP`.
3. **BSD-2**: weak Mordell–Weil by 2-descent, then Mordell via mathlib's descent theorem;
   `E(ℚ) ≅ ℤ/5` for 11a1.
4. **YM-1**: ℤ/2 (then compact-group) lattice gauge theory on a finite lattice: reflection positivity and
   strong-coupling gap.
5. **NS-1**: Galerkin energy identity on the torus; energy equality on ℝ³ for smooth solutions.

Choice-free track (current priority): BSD-1 is now entirely choice-free (`BSDCount`, `BSDBad`,
`BSDSeries`, `BSDSharp`: Hasse, `|a_p| ≤ 1` at bad primes, convergence on `Re s > 3/2`). The
Cx-to-ℂ bridge (`toC_Lsharp`) and the classical Euler product (`L_euler`, `Lsharp_euler`) are
done, and the Euler product is also proved inside the tower, choice-free, with a rate
(`BSDEulerCx`). BSD-1 is complete on the choice-free track. BSD-2/3 target the CM curve
`y² = x³ − x` (32a2) rather than 11a1, whose analytic side needs Eichler–Shimura: BSD-2 (rank 0,
`BSDRank`) is done; BSD-3 has `a_p` in closed form (Gauss, `BSDGaussMain`), `L(E, s)` equal to the CM theta
series coefficientwise (choice-free, `BSDThetaCoeff`), and the entire continuation and functional equation of
`L(E, s)` choice-free in the tower (`BSDThetaGlue.L_W32_continuation`) and from scratch classically (`BSDTheta`: general Poisson summation, own Mellin argument; cross-checked
against mathlib's banned theta/FE modules in `Audit/CrossCheckBSDTheta`), and the certified value
`L(E, 1) = 2S > 0` (`BSDLOneGlue`, analytic rank `0`). **BSD-3 is done**: `BSD_E32` (`BSD32`) is the
conclusion of `BirchSwinnertonDyer` for this curve, at its global minimal model (classical tier), and
`BSD_W32_cf` (`BSD32Cx`) is the same rank-0 statement with every ingredient choice-free.

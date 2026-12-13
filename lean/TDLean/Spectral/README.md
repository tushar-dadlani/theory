# Spectral theory — `spectral-theory/` in Lean (in progress)

The Rocq directory `spectral-theory/` (1,016 files, ~10,000 results; 4 `Admitted`, no global
axioms) is being restated over mathlib, one module per file, in dependency order. Every
ported result's docstring starts `ORACLE: spectral-theory/<file>.v : <name>`, so progress is
`td-mcp coverage spectral-theory`, and `td-mcp frontier spectral-theory` lists the files whose
imports are all done. Headlines are in `TDLean/Audit.lean`.

**Wave 1**: the foundation layer and every file that imports nothing else from the
repository — 99 Rocq files, 1,174 results. **Wave 2**: the 88 files whose imports were all
in wave 1 — 868 results. **Wave 3**: 63 files — 643 results. **Wave 4**: 55 files — 471
results. **Wave 5**: 42 files — 408 results. **Wave 6**: 33 files — 320 results. **Wave 7**: 29 files — 205 results.
**Wave 8**: 22 files — 179 results. **Wave 9**: 22 files — 297 results. **Wave 10**: 16 files — 182
results. **Wave 11**: 18 files — 247 results. **Wave 12**: 18 files — 176 results. **Wave 13**: 19 files —
231 results. **Wave 14**: 19 files — 153 results. **Wave 15**: 12 files — 120 results. **Wave 16**: 10 files — 113 results. **Wave 17**: 14 files — 92 results. **Wave 18**: 13 files — 132 results. **Wave 19**: 12 files — 179 results. **Wave 20**: 11 files — 171 results. **Wave 21**: 13 files — 171 results. **Wave 22**: 16 files — 197 results. **Wave 23**: 14 files — 145 results. **Wave 24**: 14 files — 163 results. **Wave 25**: 12 files — 110 results. **Wave 26**: 13 files — 84 results. **Wave 27**: 11 files — 127 results. **Wave 28**: 10 files — 106 results. **Wave 29**: 10 files — 119 results. **Wave 30**: 13 files — 161 results. **Wave 31**: 15 files — 93 results. **Wave 32**: 23 files — 223 results. **Wave 33**: 26 files — 221 results. **Wave 34**: 19 files — 166 results. **Wave 35**: 18 files — 98 results. **Wave 36**: 17 files — 99 results. **Wave 37**: 9 files — 94 results. **Wave 38**: 8 files — 99 results. **Wave 39**: 10 files — 72 results. **Wave 40**: 15 files — 180 results. **Wave 41**: 13 files — 96 results. **Wave 42**: 14 files — 98 results. **Wave 43**: 7 files — 50 results. **Wave 44**: 13 files — 97 results. **Wave 45**: 10 files — 120 results. **Wave 46**: 12 files — 99 results. **Wave 47**: 11 files — 88 results. **Wave 48**: 6 files — 61 results. Together 980 files and 9,792 results, 3 stated but pending. `PORTING.md` is the procedure each wave follows.

## The foundation is mathlib (`DICTIONARY.md`)

Rocq's spectral theory builds complex analysis from scratch: `ComplexField.v` (imported by
461 files) defines `Record C := { Re; Im }`, then modulus, derivatives, holomorphy, series,
`exp`, and segment/arc integrals on top. Each is now identified with mathlib's, so later
files are stated over `ℂ` directly:

- `toComplex : C ≃+* ℂ` (Rocq's `Cinv 0 = 0` matches mathlib's), `Cmod = ‖·‖`,
  `is_Cderiv ↔ HasDerivAt`, `HolomorphicOn ↔ DifferentiableOn` (open sets), `Cexpf = exp`.
- Rocq's `RiemannInt` (step functions, field by field) equals `∫ x in a..b` for every
  integrability witness (`RiemannInt.RiemannInt_eq`); the arc integral is `circleIntegral`.
- Series: partial-sum convergence is exact; against `HasSum` the bridge is one-way, and the
  gap is real (`CSeries.Cseries_cv_not_hasSum`, the alternating harmonic series).
- `DICTIONARY.md` lists every Rocq name, its mathlib object, the bridge theorem, and whether
  the bridge is exact, conditional or one-way. `CoqReals.lean` does the same for the stdlib
  vocabulary (`Un_cv`, `derivable_pt_lim`, `Rpower`, …).

## Findings

**Admitted.** All 4 `Admitted` in the directory (`DiracOnCategory.v`) are true and now proved.
`knaster_tarski` there is a bounded ascending chain stabilising, not the lattice theorem.

**Placeholders named after open problems.** These are definitions or theorems whose content
is trivial, proved as such in Lean:

- `SpectralEvent.v`: `riemann_hypothesis`, `p_vs_np`, `hodge`, `bsd`, `navier_stokes`,
  `yang_mills_mass_gap` are all defined as `True` (`millennium_defs_trivial`).
- `SpectralTripleRH_closed.vacuous_spectral_statement ↔ True` (`vacuous_spectral_statement_iff_true`; the Rocq name is `RIEMANN_HYPOTHESIS`, renamed in Lean on 2026-11-16);
  `SpectralTripleRH.RH_from_spectral_triple` holds for every predicate.
- `TriadicSpectral.triadic_RH` says only that no record has phase F, and a constant record
  satisfies it. `PrimorialSpectralTheory.RH_vacuous_at_primorial_limit` has hypothesis
  `False` and conclusion `True`.
- `KroneckerSelfAdjoint`: the "Hilbert–Pólya operator" `N ⊗ I` is an involution with
  eigenvalues ±1 only; `is_zeta_zero` means "an odd number of N entries".

Nothing in this wave is about ζ's zeros or the Riemann hypothesis.

**False.** `KappaInvariant.kappa_eq_kappa_star` (negation proved for every operator);
`SpectralAlgebra.SpanClosedUnderAddition` (so `compose_in_span`'s hypothesis can never be
met); `BiView.shared_reflection` at `n = 0`; FanoSelfAdjoint's master-theorem claim 6.

**Vacuous or mis-stated** (honest versions proved alongside): `DiracDiagonal`'s
certification results conclude `∃ x, x = 0`; `SpectralTripleRH_closed.has_functional_equation`
is `P → P`; `TriadicSpectral`'s orbit claim (no 3-cycle exists); `phase_mul` is not
associative; FanoSelfAdjoint's "polar" map is not a polarity; `PrimorialSpectralTheory`'s
"number of idempotents = number of primes" (there are `2^(k+1)` idempotents); `LnSeries`'
"ten terms give 1e-10" (eleven do); FourierSincCore's localiser factor is the reciprocal of
the one stated.

**Genuine connections.** The Fano incidence structure is `PG(2,2)`
(`Configuration.ProjectivePlane`, order 2); the Hopf group algebras are mathlib's
`MonoidAlgebra` with its coalgebra and antipode; `PadicIntegers ≃+* ℤ_[p]` (p prime);
`ProfiniteInteger` is the inverse limit of `ZMod (n!)`; `VonMangoldtGlobal.Lam` is
`ArithmeticFunction.vonMangoldt` and the repo's `TDLean.Zeta.LamC`; Walsh–Hadamard is
`H₂ ⊗ H₂ ⊗ H₂`; `Ell2` is `lp _ 2`; `JacobiTheta` reuses the repo's θ-transform; the Cichoń
diagram's 15 arrows are correct, and 𝔟, 𝔡 are now defined with `ℵ₀ < 𝔟 ≤ 𝔡`.

**Axioms.** Rocq's "Closed under the global context" (for example `LandauerBoundL`, over ℚ)
has no Lean counterpart: Lean results report `propext`, `Classical.choice`, `Quot.sound`
(LEDGER §2). Some finite results here use fewer.

## Wave 2 findings

Nothing in wave 2 is false. It is where the analytic number theory lands on mathlib and on
the repository's from-scratch ζ: Dirichlet convolution is `*` in `ArithmeticFunction`, Rocq's
μ is `moebius`, Rocq's ψ is `TDLean.PNT.psi`, the Rocq ζ continuation is
`TDLean.Zeta.zetaCont` (whose holomorphy the repository proves, which the Rocq file
disclaims), the limit in `CZetaRegular2` is exactly γ, ∮ dz/z = 2πi is checked against
mathlib's `circleIntegral`, `#ℤ_[2] = 𝔠`. Other results now proved that Rocq left
unproved or only checked: `DirichletVonMangoldt`'s identity in general (Rocq: n ≤ 100), the
p-adic additive inverse (Rocq: deferred), heat-flow convergence and the ℚ decay bound, the
Wallis asymptotic, `W_{n+1}/W_n → 1`. Several constants are sharpened (exp remainder 3 → 1,
ML bounds 2 → 1); the remaining names that sound like ζ/RH (`BerryKeating`,
`BitCountContrast`, `PrimorialRiemann`, `MobiusReciprocal`) are elementary identities, said
so in their headers. New bridges are in `DICTIONARY.md` ("Wave 2 additions").

## Wave 3 findings

Nothing in wave 3 is false or vacuous. Highlights: Goursat for entire functions
(`CGoursatFTC.tri_int_eq_zero_of_differentiable`, through the repository's radial
primitive); `ConstructivePi.constructive_pi_eq_pi` — the identification the Rocq file lists
as "not formalized" (Rocq's constructive version stays stronger on axioms); the Rocq
`gtermC` is `TDLean.Zeta.zetaDiff` for every complex `s ≠ 1`, with the sharp bound for
`Re s ≥ 0`; `ChebyshevBound` gives `ψ(x) ≤ (2 log 2 + 2)x` for real `x`, sharper than the
repository's earlier constant (≈3.39 vs ≈59); the existence half of unique factorization
(`PrimeFactorizationN`) and the greatest-ness of the polynomial gcd (`QPolyGcd`), both open
in Rocq; `ZMod n ≃* WithZero G` iff `n` is prime; a constructive Riemann-integrability
witness for continuous functions (the converse bridge wave 1 lacked); `MellinElem` (deferred
in wave 1). Names that sound physical are elementary and say so: `MassGapQ` is the spectral
gap 1/3 of an 8-state averaging walk; `LandauerQ`'s "heat" is the drop in a sum of squares;
the Berry–Keating files are 2×2 Pauli matrices and a formal power-series algebra.

## Wave 4 findings

Nothing in wave 4 is false. **The Basel problem is proved from scratch**: ζ(2) = π²/6
(`BaselZeta.basel`, `zetaSeries_two`), from the ported cotangent/Vieta pieces, without
mathlib's banned `ZetaValues`; and beyond Rocq, ζ(4) = π⁴/90 (`BaselZeta4.zetaSeries_four` —
the Rocq file proves only the cotangent sum). Also: the product formula `|x|·∏|x|_p = 1` for
ℚ (`ArakelovDegree`; Rocq's "Arakelov degree" is a real number, no divisors);
`constructive_sqrt_pi = √π = Γ(1/2) = 2∫₀^∞e^{−x²}`; `(s−1)ζ(s)` holomorphic across `s = 1`
and `→ 1` (deferred in Rocq); `ZMod p`ˣ cyclic; Mertens' `|∑Λ(d)/d − log N| ≤ 2log2 + 2`;
the grouplike elements of the multiplicative Hopf polynomial algebra are exactly `X^k`;
the chain-tower inverse limit is `ℕ∞` (Rocq's "ω+1"). Names that promise more:
`SelbergEndgame` is only the setup (`ψ(N) − N` bounded by Chebyshev; no Selberg formula —
`ψ(N) − N = o(N)` here comes from the repository's Newman-route PNT);
`MertensSecond` has no primes; `StirlingSharp` is O(log N) off.

## Wave 5 findings

Nothing in wave 5 is false. Beyond Rocq: ζ(6) = π⁶/945 from scratch; the Euler product over
the primes converges to π²/6 (`PrimorialZeta.EP_nthPrime_tendsto` — Rocq has it only on two
hypotheses); Fermat's two-squares theorem (Rocq: "the next target"); unique factorization in
ℤ[i] and ℤ[ω] (Euclidean, PID, UFD); the completed ζ has residue 1 at `s = 1`; the ζ
difference sum at `s = 1` is γ; the von Mangoldt multiplication operator is unbounded on ℓ²
(the Rocq header claims it). Where names promise more: `SelbergSymmetry` has Selberg's
pointwise identity `Λ log + Λ∗Λ = μ ∗ log²` (now in `ArithmeticFunction`), not the summatory
formula `2x log x + O(x)` — neither Rocq nor Lean proves that; `ZetaTrap` is a trapezoid
bound (constant sharpened 1/6 → 1/12) and `ZetaClosureBridge` a closure operator on ℕ —
neither concerns ζ's zeros; `FEResidue` places Γ(1/2) at `s = 1/2`, where it is the gamma
factor at the pole `s = 1`; `BerryKeatingRep`'s "H acts as 0" is false (only the vacuum
moments vanish); `RemSpike` and `PerronSeriesInt` are elementary.

## Wave 6 findings

Nothing in wave 6 is false. ζ(8) = π⁸/9450 completes ζ(2), ζ(4), ζ(6), ζ(8) from scratch.
Complex analysis lands on mathlib: differentiation under the circle integral, the Cauchy
coefficient formula `∮ g/z^{n+1} = 2πi/n!·g⁽ⁿ⁾(0)` (the Rocq header's unproved target);
`ζ(s) − 1/(s−1) → γ`; `ζ''` as a series. Quadratic reciprocity for the Rocq Legendre symbol
(`legendre = legendreSym`); the exact spectrum `closure (range a)` of a diagonal operator
(Rocq's "spectral theorem" is a reconstruction formula); the von Mangoldt operator's nonzero
point spectrum is `{log p}`; `Ell2Fock`'s operators are isometries, not the CCR
(`[a, a†] ≠ I`); γ ∈ [0.5765495, 0.5774830].

**Selberg's formula.** `SelbergRForm` and `SelbergSum` have the exact identities
(`selberg_identity`, `selberg_sum_eq`, Selberg's pointwise identity from wave 5) and the
conditional R-form; Selberg's summatory formula is stated there as
`SelbergRForm.SelbergSummatory` (↔ its ψ-form, `selberg_forms_iff`). Wave 7 proves it — see
below.

## Wave 7 findings

**Selberg's symmetry formula is proved** (`SumLogSq.selberg_symmetry_formula :
SelbergRForm.SelbergSummatory`, standard axioms only):
`∃ C, ∀ N ≥ 1, |Σ_{n≤N} (Λ(n) log n + Σ_{d∣n} Λ(d)Λ(n/d)) − 2N log N| ≤ C·N`, with Λ mathlib's
`vonMangoldt`. The Rocq files reduce it to Möbius-sum estimates and the asymptotic of
`Σ log² m` but prove neither; Lean proves `|Σ_{d≤N} μ(d)/d| ≤ 2`,
`|Σ μ(d)/d·log(N/d)| ≤ 7`, `Σ μ(d)/d·log²(N/d) = 2 log N + O(1)` and the `Σ log² m` bracket,
and assembles them. Consequences: the ψ-form, and the R-form bound `|Rform N| ≤ C·N`
unconditionally. The Erdős–Selberg derivation of the PNT from it is not formalised; the
repository's PNT comes from Newman's route (`TDLean.PNT`).

Also: ζ(10) = π¹⁰/93555 (completing ζ(2)…ζ(10) from scratch); ζ'(s) as a series; the full
splitting of rational primes in ℤ[ω] (`p` inert ↔ `p ≡ 2 mod 3`, 3 ramifies) and uniqueness of
factorization there; Eisenstein's lemma and quadratic reciprocity from the Rocq lattice count
(Rocq has only the count); the full two-squares characterisation over ℤ by valuations;
`Xⁿ − 1` squarefree (claimed in Rocq, not proved); the clamp is 1-Lipschitz (Rocq: 2).
Names that promise more: `WaveSieveSpectral` has no operator or spectrum;
`Ell2Partition.partition_function_is_zeta` only shows a limit exists (Lean identifies it).

## Wave 8 findings

Nothing in wave 8 is false. ζ(12) = 691π¹²/638512875 completes ζ(2)…ζ(12) from scratch.
Goursat in full (the Rocq bisection lemmas, plus star-shaped regions and rectangles via
mathlib); the Rocq complex ζ (`zetaC`) is the repository's `zetaCont`; the Gaussian is its own
Fourier transform (`fourier_exp_pi` — the step the Rocq file leaves open); infinitely many
primes ≡ 1 (mod 4) by the elementary route; the residue field `ZMod p ≃+* ℤ[ω]/(π)` at a split
prime and the cubic-symbol trichotomy; the Euler product for general real `s > 1`. Names that
promise more: `Ell2SpectralTriple` builds no spectral triple (no algebra; `D` unbounded);
`CFEChainCont` is about Cauchy-power integrals, not the functional equation; the Jacobi
"universal quotient" is not proved, only the value formula and multiplicativity.

## Wave 9 findings

Nothing in wave 9 is false. ζ(14) = 2π¹⁴/18243225 (ζ(2)…ζ(14) from scratch). **Quadratic
reciprocity is proved along the Rocq chain itself** (LegendreSymbol → GaussLemma →
EisensteinLemma → ReciprocityCount → QuadraticReciprocity), with both supplements, and checked
against `legendreSym.quadratic_reciprocity`, `χ₄`, `χ₈`. Closed-triangle Goursat by bisection
(`CGoursatConv.tri_int_conv'`; the hull is mathlib's `convexHull`); the cubic residue symbol as
a hom onto `μ₃`, and primary associates; rational primes in ℤ[i] classified; ζ's derivative
identified with the Rocq ε–δ witness; the first explicit bound on `‖zetaCont s‖` on `Re s > 0`
(O(|s|), nothing about zeros); a sharp truncated Euler–Maclaurin error for ζ;
`Σ_p −log(1 − p⁻²) = 2 log π − log 2 − log 3`. Jacobi's `r₂(n) = 4(d₁(n) − d₃(n))` was
only a finite kernel check here (n ≤ 100); wave 10 proves it in general. Names that promise more:
`Ell2Symmetry`'s "characters" exclude every non-real character and do not form a group
(`sym_not_injective_example`); `CDirichlet` is the series `Σ n^{−s}`, not characters.
Note: the older brick `TDLean.Newman.StarPrimitive` names `CGoursatConv.v` as ORACLE (file-level,
no result names) but proves the open star-shaped version; the closed-triangle theorem is in
`CGoursatConv`.

## Wave 10 findings

Nothing in wave 10 is false. **Jacobi's two-squares formula is proved**
(`JacobiRHS.jacobi_two_squares`, standard axioms only): for every `n ≥ 1`,
`#{(a, b) ∈ ℤ² : a² + b² = n} = 4 Σ_{d∣n} χ₄(d)` with mathlib's `ZMod.χ₄`. The Rocq files defer it
(`JacobiRHS.v`) or build only groundwork; Lean adds the multiplicativity of the Gaussian norm
count at each prime type (`cnt_two_pow_mul`, `cnt_p3_pow_mul`, `cnt_p1_pow_mul`, the last by
inclusion–exclusion over `π`, `π̄`) and assembles it. Also: ζ(16) = 3617π¹⁶/325641566250
(ζ(2)…ζ(16) from scratch); the Cauchy integral formula; primitives on any open convex set
(`isExactOn_PrimC`); `(3) = (1 − ω)²` in ℤ[ω]; the residue bound `|(s−1)ζ(s) − 1| ≤ 2|s−1|`
with exact slope γ; Θ_t genuinely C² (Rocq's "C²" lacks continuity of Θ''). `Ell2Chi4`'s
"unitary" U_χ₄ is only a self-adjoint contraction.

## Wave 11 findings

Nothing in wave 11 is false. ζ(18) = 43867π¹⁸/38979295480125 (ζ(2)…ζ(18) from scratch).
`(s−1)ζ(s)` continued holomorphically to `Re s > −1` (`ZetaEMExt.Bfn1_differentiableOn` — the
Rocq header claims regularity at 1 and the continuation; the file proves neither);
`|ζ(s)| ≤ log|t| + 10` on `1 ≤ Re s ≤ 2`, `|t| ≥ 2` (`ZetaLogBound` bounds |ζ|, not log ζ);
`Σ σ₀(n)/n² = ζ(2)²`; Goursat with one exceptional point and primitives on open convex sets
for functions differentiable off a point; `IsMultiplicative` for the Rocq "multiplicative"
and its closure under convolution; the prime-power values of r₂ in all three cases.

## Wave 12 findings

Nothing in wave 12 is false. ζ(20) = 174611π²⁰/1531329465290625 (ζ(2)…ζ(20) from scratch).
The constructive ζ(2) is π²/6 (`ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six`, closing the gap
`ZetaConstructive` recorded; Rocq's constructive versions stay stronger on axioms), and
`Σ σ₀(n)/n² = π⁴/36`. `‖ζ'(s)‖ ≤ L² + 12L + 36` with `L = log|Im s|` on `1 ≤ Re s ≤ 2`. The
interior Cauchy formula; primitives on discs; Euler's criterion for cubes (the cubic symbol's
kernel is the cubes; nothing toward cubic reciprocity in that wave — proved in wave 27), with the symbol
executable by the kernel. `MobiusBound` is the pointwise `|μ| ≤ 1` only — the Möbius-sum
bounds are in `SumLogSq` (wave 7).

## Wave 13 findings

Nothing in wave 13 is false. `ζ(s)² = Σ σ₀(n) n^{−s}` for every `Re s > 1`
(`ZetaSquareAnalytic.hasSum_sigma_zero_cpow`; Rocq has only `s = 2`); the sharp
`|Σ_{d≤N} μ(d)/d| ≤ 1` (Rocq: 2); `r₂/4 = χ₄ ∗ ζ` is multiplicative; `|ζ(s)|` and `|ζ'(s)|`
bounds extended to strips of width `1/log|t|` left of `Re s = 1` (nothing about zeros); the
constructive Euler product converges to π²/6; zero-free holomorphic functions on a disc have
holomorphic logarithms; the mean value property as mathlib's `circleAverage`; the cubic
character sums to 0 over `(ZMod p)ˣ` — and still no Gauss/Jacobi sums, so no cubic
reciprocity (Gauss and Jacobi sums came in waves 18–22; cubic reciprocity in wave 27).

## Wave 14 findings

Nothing in wave 14 is false. A second, independent proof of Jacobi's two-squares formula
along the Rocq route (`R2Jacobi.jacobi_two_squares_card`); `DirichletAP` proves the residue
class 1 for every modulus, elementarily via cyclotomic polynomials (Dirichlet's theorem for a
general class is not proved there; for prime moduli it is proved in wave 45, without the banned
`LSeries.PrimesInAP`);
`ζ(s)² = Σ τ(n) n^{−s}`; `Σ_{d∣n} |μ(d)| = 2^ω(n)`; Liouville `λ ∗ 1 = 1_squares` (the PNT
equivalent "mean of λ → 0" is a definition only); DFT inversion as mathlib's `ZMod.dft`;
holomorphic logarithms of entire zero-free functions; products of absolutely convergent
Dirichlet series. `SelbergIterate` is only the reindexing identity of the Erdős–Selberg route
— no inequality, no PNT from it; `SmoothingLemma` gives `Σ Λ₂(n)/n = log²N + O(log N)` from
Mertens alone.

## Wave 15 findings

Nothing in wave 15 is false. The order-1 Hadamard step is unconditional: the Rocq file
assumes a Borel–Carathéodory-type statement, which Lean proves from mathlib's
`Complex.borelCaratheodory` plus Cauchy estimates, so an entire zero-free `H` with
`log|H| = o(r²)` is `A·e^{bz}` (`COrderOne.order_one_mathlib`). Plancherel/Parseval and the
convolution theorem for `ZMod.dft` (not in mathlib); additive characters of ℤ/N and the dual
group `ZMod N ≃+ AddChar (ZMod N) ℂ`; the Dirichlet kernel as mathlib's `fourier` sum;
`ψ(x) ≤ π(x) log x` over `TDLean.PNT`; Part B of Selberg's main term
(`Σ μ(d)/d·Q(⌊N/d⌋) = 2 log N + O(1)`). `ZeroFreeMVP` is the mean value property of
`log|F|` for entire zero-free `F` — not a zero-free region for ζ. The PNT-equivalent "mean of
Liouville λ → 0" remains a definition only.

## Wave 16 findings

Nothing in wave 16 is false. The von Mangoldt series is `−ζ'(s)/ζ(s)` for every complex
`Re s > 1` (`CVonMangoldtSeries.pterm_hasSum_logDeriv`; Rocq proves convergence only); the
Rocq Chebyshev file behind the `TDLean.PNT.Chebyshev` brick is ported in full, with a better
upper constant; every complex Dirichlet character mod p is a Rocq `dchar` and is completely
multiplicative (claimed in Rocq, not proved) — but no file gives primes in progressions beyond
class 1; finite Poisson summation on ℤ/N (not in mathlib); `λ = 1_□ ∗ μ` and `λ ∗ |μ| = ε`;
`L(x) = Σ_{e≤√x} M(x/e²)`; higher prime powers contribute `≤ 8` to Mertens' sum.
`DirichletIntegral` is the kernel normalisation `∫ D_N = 2π`, not `∫ sin x/x`.

## Wave 17 findings

Nothing in wave 17 is false. Several Rocq hypotheses are now theorems: θ/N → 1 (`pnt_theta`,
an open target in Rocq) from the repository's PNT, so `ThetaPiBound.pi_lower` and
`PrimorialChebyshev.primorial_rate` (log N#/N → 1) are unconditional; Rocq's assumed
`HigherPPTailBounded` is proved (`MertensPrime.ppTail_le_eight`), giving Mertens' first theorem
for primes `|Σ_{p≤N} log p/p − log N| ≤ K + 8` unconditionally. The Dirichlet L-function's Euler
product holds for `Re s > 1` (`DirichletLEuler.dirichlet_L_euler_hasProd`; Rocq leaves it as
prose); `Σ −log n/n^s = ζ'(s)` (`CZetaDerivDirichlet`; claimed, not proved, in Rocq); Abel
summation `Σ_{n≤x} Λ(n)n^{−s} = ψ(x)x^{−s} + s∫₁^x ψ(t)t^{−s−1}dt`; `0 ≤ ψ − θ ≤ √N log N`;
`Σ_{d≤N} log²(N/d) = 2N + O(log² N)` (Rocq: only `≤ 6N`). Misnamed: `Ell2VMPartition`'s
"trace is −ζ'/ζ" (Rocq proves a limit exists; Lean identifies it). `dlog_triad`'s first conjunct
is `x = x`. Mertens' second theorem remains a stated target only (proved in wave 19).

## Wave 18 findings

Nothing in wave 18 is false. Gauss sums: `|τ(χ)|² = p` for every nontrivial character mod p
(`GaussSum.gaussSum_mul_conj_eq_card`; Rocq's sum is mathlib's `gaussSum`), and for the principal
character τ = −1, so Rocq's `0 < a₀` is necessary. Rocq's degenerate Jacobi sum is mathlib's
`jacobiSum χ χ⁻¹ = −1`. `−ζ'/ζ(s) = s∫₁^∞ ψ(x)x^{−s−1}dx` (`CVonMangoldtIntegral`; Rocq has
only a limit of cell sums). The Fourier partial sum is the Dirichlet-kernel convolution
(`FourierKernelRep.kernel_representation`). A second, independent proof of Selberg's summatory
formula along the Rocq route (`SelbergMainTerm.selberg_summatory_rocq_route`); θ(N)/N → 1
unconditionally (`ThetaLimit.theta_asymp`); Mertens for primes with constant 2 log 2 + 10.
For a real character, `f = χ ∗ 1 ≥ 0` and `f(m²) ≥ 1` — the positivity half of L(1,χ) ≠ 0; the
divergence step and L(1,χ) ≠ 0 itself are not proved (both proved in waves 20 and 23). Misnamed: `chisq_sum_zero` sums conj χ
(equal to χ² only for cubic χ; both proved); `CLFamily`'s "infinitely many L-functions" is p − 1
distinct coefficient sequences per prime plus Euclid. Audit guards now go in one module per
wave (`TDLean/Audit/SpectralWaveN.lean`), so the 2,645-guard `Audit.lean` is not re-elaborated.

## Wave 19 findings

Nothing in wave 19 is false. Mertens' second theorem: `|Σ_{p≤N} 1/p − log log N| ≤ C`, and
`Σ_{p≤N} 1/p − log log N` converges (`MertensSecondThm.mertens_second_converges`; the
`MertensPrime.MertensSecond` target of wave 17 is now a theorem). The truncated Euler product
tends to ζ(s) for Re s > 1 (`CEulerProductConv`). Quadratic Gauss sums with the sign Rocq leaves
open: `G² = (−1)^((p−1)/2) p` (`QuadraticGaussSum.gauss_sq_sign`), the character being
`legendreSym p`. Cubic characters have order exactly 3 (Rocq: only `χ³ = 1` pointwise) and
`‖g(χ₃)‖ = √p`; `N(J(χ,χ)) = p` for the cubic Jacobi sum, identified with mathlib's `jacobiSum`.
Pólya-type `‖Σ_{n≤N} χ(n)‖ ≤ p` for non-principal χ. Selberg's inequality in ψ-form along the
Rocq route. `nfix p` (fixed points of x ↦ x^x mod p) is 1, 2, 3 at p = 11, 13, 17: Rocq's
"feasible only up to p = 7" is its unary `nat`. Redundant hypotheses: `7 ≤ p` in
`cubic_gauss_sum_abs`, `H0`/`H1` in `cEF_cv`. Not proved: L(1,χ) ≠ 0 (proved in wave 23), pointwise Fourier
convergence.

## Wave 20 findings

Nothing in wave 20 is false. Mertens' third theorem as a limit: `(∏_{p≤N}(1 − 1/p))·log N → c > 0`
(`MertensThirdThm.mertens_third_converges`; `c = e^{−γ}` is not proved, in Rocq or here).
`ζ(s) ≠ 0` for Re s > 1 by the Euler product, with the sharp `1/ζ(σ) ≤ |ζ(s)|` (Rocq's square is an
artifact). Newman's `Φ(s)/s` term as a Laplace integral `s∫₀^{log(M+2)} ψ(eᵗ)e^{−st}dt → −ζ'/ζ`.
Rocq's cyclic convolution is the group ring `AddMonoidAlgebra EisQA (ZMod p)` (`toAMA_cmul`), and
mathlib's cubic `jacobiSum χ χ` is primary and associated to π or π̄. Pointwise Fourier
convergence is proved for a supplied localiser `g` (realised for `f = cos`); Rocq's `Hg` for all
real `y` silently forces 2π-periodicity, and `y ∈ [−π, π]` suffices (`fourier_pointwise_on`).
Misnamed or partial: `B_diverges` is a lower bound (divergence: `Bt_tendsto_atTop`);
`ErdosSelberg` is only the entry inequality, not the bootstrap; `CEisensteinSupp2` proves two
forms of the second supplementary law equivalent, not the law; `Lchi1` is L(1,χ) by definition,
nonvanishing not proved. `unit_of_same_norm` needs `p ≠ 0`, which Rocq takes from section context.

## Wave 21 findings

Nothing in wave 21 is false. Newman's g in full (Rocq: a comment): for Re z > 0,
`∫₀^{log(M+2)} (ψ(eᵗ)e^{−t} − 1)e^{−zt}dt → Φ(z+1)/(z+1) − 1/z` (`NewmanG.newman_g_cv`).
`Φ·ζ = −ζ'` by the Dirichlet-product route, a second proof of `Φ = −ζ'/ζ`. The cubic Jacobi sum is
`π·u` with `π·u` primary (`CEisensteinPiDivJ`); Rocq's `ceq` is the quotient by the ideal `(N)` of
the group ring (`ceq_iff_mem_span`; Rocq proves only "differ by a constant"). The Gaussian theta
coefficient `∫₀¹ Θ_t cos(2πmx) = t^{−1/2}e^{−πm²/t}`; `Σ rᵏcos kθ/k = −log|1 − re^{iθ}|` via mathlib's
log series, for all |r| < 1 (Rocq: 0 ≤ r). Trivial convergence: `S_N cos(m·) = cos(m·)` for N ≥ m,
so `FourierCosSin`/`FourierMode` limits are eventually constant. The local Fourier hypothesis is
strictly weaker than the global one (`loc_strictly_weaker`). `MertensThirdReduction` is circular:
its "deep input" is equivalent to `(∏(1 − 1/p))·log N → e^{−γ}` itself, unproved here and in Rocq.
`sigma_crossing_dip`'s "positive log-measure" is not bounded below.

## Wave 22 findings

**`SelbergCollapse.selberg_collapse` is vacuous**: its hypotheses `is_limsup Vrem L` and
`avg_below L` are contradictory (`collapse_hyps_inconsistent`, elementary, no PNT — the Rocq proof
itself derives `False` and never uses the `L > 0` case it splits on). So the header's plan, "PNT
modulo the single lemma `avg_below (limsup Vrem)`", cannot work: that lemma is refuted. With the
repository's PNT, `limsup Vrem = 0` directly (`limsup_eq_zero`), and `V = v = α = 0`
(`SelbergSignedExtremes.extremes_eq_zero`). Otherwise nothing is false. Jensen's integral
`∫₀^{2π} log|1 − a e^{iθ}| dθ = 0` for every complex |a| < 1 (Rocq: real 0 ≤ r < 1, kernel form);
the 3-4-1 inequality `‖1−r‖³‖1−re^{iφ}‖⁴‖1−re^{2iφ}‖ ≤ 1`, where `0 ≤ r` is necessary
(fails at r = −½); `Re(−ζ'/ζ(σ)) → +∞` as σ → 1⁺. The diagonal operator has spectrum exactly
`{Λ(n)n^{−s}}` (`CDmulL_hasEigenvalue_iff`; Rocq: eigenvectors only) and its trace → −ζ'/ζ.
The cubic Gauss sum: `g³ ≡ p·J(χ,χ)` modulo `(N)` in the group ring, with Rocq's `gs` identified as
mathlib's `gaussSum` for a universal additive character. Misnamed: `CountTwoCollapse` ("ZFC
cardinality" is `|{x, y}| = 2`), `JensenIntegral` (no Jensen formula for zeros); the
`FourierTrigPoly` convergence is eventual equality.

## Wave 23 findings

**`L(1,χ) ≠ 0` for a real non-principal character mod a prime**, by the hyperbola method
(`HyperbolaUpper.Lchi1_ne0`; `legendre_L1_ne_zero`: `Σ_{n≤N} (n/p)/n → L ≠ 0` for every odd prime p
with a primitive root), without mathlib's `LSeries`. The positivity half (waves 18–19) and the
divergence (wave 20) were the inputs; the earlier notes "L(1,χ) ≠ 0 not proved" are superseded.
Nothing in wave 23 is false. A second, Fourier-route proof of `θ(1/t) = √t θ(t)`
(`GaussThetaTransform`), checked against the Poisson one. `η(s) = (1 − 2^{1−s})ζ(s)` over all
partial sums (Rocq: even cutoffs). Jensen's formula (mathlib) restated; the Rocq header calls it
"absent". 3-4-1 for `Re(−ζ'/ζ)` and for complex z; `−L'/L(σ, χ₀) → +∞`; Rocq's setoid ring is the
group ring `ℤ[ω][ℤ/p]` (`quotEquivAMA`). Misnamed: `FunctionFieldPNT` never mentions F_q[t] — it
proves `(q^· ∗ μ)(n) ~ qⁿ`, not a count of irreducibles; `PrimeInfinities` never uses primality;
`PrimorialGrid` defines no grid or measure; `whole_picture`-style bundles are conjunctions of
independent facts.

## Wave 24 findings

Nothing in wave 24 is false. `ζ(1+it) ≠ 0` for t ≠ 0 by the Rocq route (3-4-1, the pole bound,
the slope at an assumed zero; `ZetaLineNonzero.zetaC_line_nonzero`) — a second proof, via the
Euler product, of the repository's `TDLean.Zeta.NonVanishing`; no zero-free region, nothing about
RH, and "equivalent to PNT" is commentary. In the strip `0 < Re s < 1`, `ζ(s) = 0` iff the
alternating η-series tends to 0 (`EtaZetaStripC.strip_zero_iff_eta_zero`); no zero is located.
The Euler product at s = 1 diverges (Rocq: claimed only). Jensen's one-zero formula for entire G
(`JensenOneZero.integral_log_norm_one_zero`); the Riemann Ψ is the repository's `psiNat`
(`RiemannPsi.Psi_eq_psiNat`). Frobenius in `ℤ[ω]/(q)` for inert q: `x^q = x̄` and `x^(q²−1) = 1`
(`CEisensteinInertFermat.inert_fermat_mk`; Rocq's `5 ≤ q` is unused). `CDirichletClass` turns a
divergence hypothesis on the class sum into infinitely many primes `≡ m⁻¹ (mod p)`; the
hypothesis is not proved there, so this is not Dirichlet's theorem (it is proved in wave 45). `EulerProductAssembly` takes no
limit and never uses primality; at the actual primes `euler_prod = p#/φ(p#)`.

## Wave 25 findings

Nothing in wave 25 is false (one header over-requires: `CEisensteinInertChar` says `q ≥ 5` is
needed; everything but `qq_ge7` holds for every prime q ≡ 2 mod 3, including q = 2). L(s,χ) for
Re s > 0, every nontrivial χ mod p (`CLContinue.exists_tendsto_dirichletCharacter`), agreeing
with the series for Re s > 1; the Euler product of L(s,χ) (`CTwistedSmooth.euler_product_dcharMC`;
Rocq assumes the limit exists); `L(s, χ₀) = (1 − p^{−s})ζ(s)`; `Φ(s,χ)·L(s,χ) = Σ log n χ(n)n^{−s}`
(the identification with `−L'` is not made). The inert cubic symbol `(ℤ[ω]/(q))ˣ →* μ₃`, trivial on
integers (`chiq_int`; Rocq: promised). `−ζ'/ζ` is holomorphic on an open set containing
`{Re s ≥ 1} \ {1}`; `ψ(t) ~ e^{−πt}` and `ψ(t) → ∞` as t → 0⁺. `PNTZetaLine`: `NewmanTransfer`, open
in Rocq, holds — but only because the repository's PNT is already proved, so it isolates
nothing; likewise `zfl_of_pnt` is redundant here. `ThetaTailBounds`' "first ζ zero" is commentary.

## Wave 26 findings

`L(s,χ) ≠ 0` and `−L'/L = Σ Λ(n)χ(n)n^{−s}` for Re s > 1, every character mod p
(`CTwistedEuler.tsum_dirichletCharacter_ne_zero` via `L·Σμχn^{−s} = 1` — the Rocq note says infinite
products are needed; they are not; `CVonMangoldtLChi.vonMangoldt_dcharMC_eq_neg_logDeriv`, closing
wave 25's open `Φ·L = −L'`). Cubic "relation A" `χ_θ(pJ) = conj χ_π(q)` in the group-ring quotient
(`CEisensteinRelA.relation_A`). `L(s,χ)` on Re s > 0 agreeing with the series on Re s > 1;
`ψ'(u) = −Σ πk²e^{−πk²u}`; `(ψ(t) − e^{−πt})e^{4πt} → 1`; `−ζ'/ζ − 1/(s−1) → −γ` at s = 1, while
Rocq's `PhiMinus` takes the junk value 0 there (discontinuous; `poleCancel` is the honest one).
Four files outside `spectral-theory/` that seven spectral files `Require` are ported here too
(`00-foundations/ClosedSystems`, `packages/Stratum/TowerConstruction`, `05-higher-symbols/OddTower`,
`physics/four_fundamental_forces`): the Rocq `Axiom terminal_universal` is provable (a terminal
object in mathlib's sense); the header claim "the tower over any F converges to GodelianOne" is
false (the tower is constant from depth 1; counterexample: empty domain); OddTower's "/∘/ = I" is
false on the 7-symbol table; the physics names (curvature, Einstein, mass gap, forces) label
finite-table facts.

## Wave 27 findings

**Cubic reciprocity**: for distinct primary primes π, θ of ℤ[ω] of degree one (norms p, q prime,
≡ 1 mod 3), `χ_π(θ) = χ_θ(π)` (`CEisensteinReciprocity.cubic_reciprocity`, along the Rocq route
through `relation_A`; also in mathlib's `QuadraticAlgebra ℤ (−1) (−1)`). Not vacuous (p = 7,
q = 13: both symbols are ω²), and "primary" is necessary (`not_reciprocity_without_primary`). Inert
primes are not covered. **`KappaOmega.kappa_omega_lower_bound` is false** (its header: "new
mathematics"): ν and ‖∇u‖ are unconstrained positives, so `√(ν/‖∇u‖)` takes every positive value
over every base system (`not_kappa_omega_lower_bound`, `range_kappa_omega`). `MassGap`: the "mass
gap" is `has_mass_gap excite κ ↔ κ = 1` for a typed-in list padded with 1, a permutation of the
weights of the 8-state cube's nonzero modes; the actual Laplacian gap is 1/3; no Yang–Mills. The
Mellin head and tail sum to the completed ζ (`MellinHead.T_add_Hu`); `Gam = Real.Gamma`; the tail
transform `TC` is entire and is the repository's `mellinTail`; the residue-class selector gives
`Σ_{n≡r} Λ(n)n^{−s} = (p−1)⁻¹ Σ_a conj χ_a(r)(−L'/L)(s,χ_a)`.

## Wave 28 findings

Nothing in wave 28 is false. **Cubic reciprocity for inert primes**: `χ_q(π) = χ_π(q)` for
primary π of degree one and q ≡ 2 mod 3 (`CEisensteinRecInert.cubic_reciprocity_inert`), which with
wave 27 covers both kinds of rational prime. The Rocq hypothesis `5 ≤ q` ("inert primes start at
5") is unnecessary and silently excludes the inert prime 2; the Lean statement covers q = 2
(kernel example: both sides ω). Riemann's ξ: Rocq's `XiC` is the repository's `FE.xi`, entire,
symmetric, with zeros exactly those of Λ and all in `0 ≤ Re z ≤ 1` — no zero is exhibited;
`xi_eq_J` is misnamed (`Hu + T` is Λ(s), not ξ(s)). Perron's residue `∮ y^z/z = 2πi`. The upper
incomplete Γ(z, 1) is entire and splits mathlib's Γ (`gnearC_add_gtailC`); `M(a, c) = c^{−a}Γ(a)`;
`Γ(1) = 1` by FTC and `Γ(s+1) = sΓ(s)`; Ψ'' as a series.

## Wave 29 findings

Nothing in wave 29 is false; **RH is not proved**. The Rocq RH statements (`RiemannHypothesis`,
`RH_zeta`, `RH_XiC`) and the Nicolas criterion are `def … : Prop`, never asserted; they are shown
equivalent to each other and to `TDLean.Zeta.RiemannHypothesis` (`RiemannHypothesisXi`,
`NicolasCriterion.RH_XiC_iff`), and the Rocq `Nicolas_equiv_RH` is likewise only a Prop. Proved
unconditionally: every zero of ξ has `0 < Re z < 1` (Rocq's `RH_implies_strip` is the trivial
closed-strip consequence), zeros come in quadruples `z, 1−z, z̄, 1−z̄` and are isolated — none is
exhibited. `ZeroAsLimit`'s equivalences are stated only for real s > 1, where both sides are false.
`∫₀^∞ t^{s−1}/(eᵗ − 1) dt = Γ(s)ζ(s)` for s > 1 (Rocq: named, not proved); `GamN = Real.Gamma` on
`s > −N` including the poles; the Perron kernel's removable singularity gives an entire function
(Rocq: holomorphic off 0); the Mellin tail is a convergent series for every real s (Rocq: s > 1).

## Wave 30 findings

Nothing in wave 30 is false; RH is not proved. `SpectralReflectionBridge` and `ZetaZeroQuadruple`
restate RH (no zero with `0 < Re s < ½`; every ξ zero fixed by `z ↦ 1 − z̄`) — equivalences between
unproved statements; the header's "self-adjoint involution" is an affine point reflection with no
operator. `EtaZetaStrip` is empty on its domain: s is real, ζ has no zero on (0, 1), so both sides
of its "collapse ⇔ zero" are false — no non-real s, nothing in the strip of nontrivial zeros.
Cauchy's formula for every derivative at every interior point,
`g⁽ᵏ⁾(w) = k!/(2πi)∮ g(z)/(z−w)^{k+1}` (`CAnalyticTower.iteratedDeriv_eq_cauchyTower`; mathlib has
it only at the centre); `rphi = dslope F w` is entire (Rocq: holomorphic off w); the Perron
rectangle integral is 2πi and equals the circle integral. Mertens' third theorem with the constant
`e^{−γ}` is still only stated; it is shown equivalent to the all-N product form and to wave 21's
`mertens_deep_input`. Newman's left-arc integral → 0 (Rocq: in words). `IntegrandLip`'s header
numerics are stale: `Mfin 16 (log 5) < 9`, not ≈ 190.

## Wave 31 findings

Nothing in wave 31 is false; RH is not proved. **`WeilPositivityReduction` is circular**: given
`rho_zero`/`rho_onto`, its two W hypotheses hold iff its conclusion `RH ↔ WeilPositive W` does
(`W_hyps_iff_conclusion`), a trivial W (`0` if RH else `−1`) satisfies them, and `WeilPositive` is
non-negativity of an arbitrary functional — not Weil's quadratic form. `CoherenceSingularity`
restates RH; its content is `ξ(1−z̄) = conj ξ(z)` and Riemann's Ξ (`xir = ξ(½+it)`, continuous,
even, `Ξ(0) > 0`). ξ is real on the critical line and `ξ(½) > 0`; `ζ(½) < 0`, so the only real
point of the line is not a zero (Rocq's header claims it; not proved there). The "explicit
formula" files contain no ζ: they are rectangle residues `∮ y^s/(s−a) = 2πi y^a`, now equal to
mathlib circle integrals, with every Rocq continuity witness unnecessary. Cauchy's interior
formula from `DiffContOnCl` alone; `√2 M r` replaces Rocq's `4 M r` in the square no-zero lemma;
Perron's edges as interval integrals (sharp constant 1); a kernel-checked interval enclosure
`gint 14 (1/2) ∈ [−0.0060, −0.0059]`; Newman's near-axis arc integral → 0 as δ → 0⁺ (Rocq: claimed).

## Wave 32 findings

Nothing in wave 32 is false; RH is not proved and no zero is exhibited. **ξ has order ≤ 1**:
`‖ξ(z)‖ ≤ exp(4(‖z‖+2) log(‖z‖+2))` (`XiGrowthBound.xi_order1_bound`; the Rocq header lists it, the
file stops short, and `TDLean.FE.Growth` records it as not proved — it is now); only the upper half
of "order 1", no Hadamard product. Riemann's Ξ is the repository's `Zline`, `Ξ(t) = ½ −
(t²+¼) Re TC(½+it)` with `Re TC(½+it) = ∫₁^∞ ψ(u)u^{−3/4} cos((t/2) log u) du` and a tail bound to
compute it; ξ has no real zero outside (0, 1); its critical zeros are countable. The FE weight is
forced to be 1 (`wrefl_symmetry_iff`; Rocq shows only that 1 works). `BerryKeatingDilation`
defines no dilation operator; its `hilbert_polya_target` is exactly "Ξ has a real zero"
(`hilbert_polya_target_iff`; true by Hardy, not proved here). `ζ(4) = π⁴/90` for the holomorphic ζ
without ZetaValues. Perron: the classical bound `‖V − 1‖ ≤ y^c/(πT log y)` (Rocq: twice it) and
`Σ Λ(n)V(x/n) = (2π)⁻¹∫(−ζ'/ζ)(s)x^s/s`. Jensen for finitely many zeros; Taylor coefficients are
`2πi f^{(k)}(0)/k!`; `XiReflection.Xi` is Λ, not ξ; `ExplicitFormulaPole01` contains no ζ.

## Wave 33 findings

Nothing in wave 33 is false; RH is not proved, and **no zero of ζ is located or counted** (the
first is located, kernel-checked, in wave 34).
`ZeroCounting` is conditional throughout: its sign hypotheses (`Ξ(a) < 0 < Ξ(b)`) are never
established — the only proved sign of Ξ is `Ξ(0) > 0`; the Rocq comment "xir 10 > 0, xir 16 < 0,
xir 22 > 0" is not a result. Proved: every zero of ξ has `‖z‖ > 2` (`XiHlow.xi_zero_norm_gt_two`;
Rocq: ≥ 1) by kernel-checked bounds; ξ grows faster than any exponential along the even integers;
a kernel-checked `−1.47 ≤ Re ζ(½) ≤ −1.45` (`ZetaEnclose`; the Rocq file computes no enclosure);
quadrature error bounds for Ξ with certified constants (no value of Ξ). Misnamed:
`DilationBoundary.Bxi_no_offaxis_zero` — its hypothesis is unused; it says `½ + it` has real part ½
(no operator, boundary or dilation in the file); `SelfAdjointExtension` builds no operator (a
Cayley phase; target = "Ξ has a real zero", unproved); `XiTwoSided.Xic` is Λ. `ζ(6) = π⁶/945` for
the holomorphic ζ; Newman's g identity (Rocq: "remaining") and sharp arc bounds tied to the
repository's Newman PNT; Perron for y < 1; Cauchy/Taylor results from `DiffContOnCl` alone.

## Wave 34 findings

**A nontrivial zero of ζ, kernel-checked**: `∃ t ∈ (14, 15), ζ(½ + it) = 0`
(`XirSignChange.zetaCont_zero_14_15`, ζ the repository's continuation `TDLean.Zeta.zetaCont`;
axioms `[propext, Classical.choice, Quot.sound]`, no `native_decide`). Proof: `Ξ(14) > 0` and
`Ξ(15) < 0` (`xir_14_pos`, `xir_15_neg`) by Simpson's rule at n = 64 on the x-space integral,
each of the 2 × 129 node enclosures a separate `decide +kernel` check against a rational table
in the file, with certified error bounds (`ReTCSimpson`, `XirConstants`); margins ≈ 3.9·10⁻⁷ and
2.4·10⁻⁶; then IVT. This is the first zero (14.1347…); nothing about simplicity, other zeros or
RH. The Rocq `XirSignChange` proves only conditional sign lemmas (its numeric hypotheses are never
discharged); the `hilbert_polya_target`s (= "Ξ has a real zero") now hold, and are not Hilbert–Pólya
statements. Also: trivial zeros `ζ(−2m) = 0` genuinely (the continuation is differentiable there);
`ζ(−1) = −1/12` unconditionally (Rocq: assumes Γ(½) = √π); ζ's removable singularity at 0 with
`ζ(s) → −1/2` (left open in `TDLean.FE.Continuation`; `ZetaZero` is ζ *at* 0, not a zero);
`ζ(8) = π⁸/9450`; Borel–Carathéodory without the monotonicity Rocq calls necessary; Morera +
Weierstrass on the full ball; truncated Perron for ψ. `WeylFunction`/`WeylHerglotz` construct no
Weyl or Herglotz function (Cayley-map facts); `Smat` is 1 off the zeros and 0 at them.

## Wave 35 findings

**Three zeros of ζ on the critical line, kernel-checked**: ζ(½ + itᵢ) = 0 for some
14 < t₁ < 15 < t₂ < 22 < t₃ < 26 (`ThirdZeroChk26.three_zeros_critical_line`, ζ = `zetaCont`;
standard axioms, no `native_decide`) — a lower bound only, nothing about simplicity, other zeros
or RH. Signs now kernel-checked: Ξ(10) > 0, Ξ(14) > 0, Ξ(15) < 0, Ξ(16) < 0, Ξ(22) > 0, Ξ(26) < 0.
At t = 22, 26 the per-node `Igint` route is too slow (1025/2049 Simpson nodes forced by the crude
`M4fin` bounds; margin ≈ 9.5·10⁻¹⁰ at t = 26), so `SecondZeroChk22` adds an exact-integer Taylor
evaluator for exp/cos with outward rounding (`g_sound`, ≈ 40 ms/node) and a 16-node block
certificate against exact tables. **Two Rocq results are pending** (`chk22`, `chk26`):
each is a `vm_compute` boolean over Rocq's interval fold that would take 20+ minutes in Lean's
kernel; what each implies (the Simpson-sum bound) is proved unconditionally, and the signs they
serve are proved by the faster certificates. (`chk16` was pending too; it is now kernel-checked
in `FirstZeroChk16Full`, 768 step declarations over a checked partial-sum table, LEDGER §3.14a
wave 2.) The Rocq `Chk` files themselves state no sign or
zero. Also: `ζ(10) = π¹⁰/93555`; `Γ(½) = √π` by substitution; the identity theorem on a domain and
on a half-plane (Rocq: small discs); `WeylWinding` has no winding number (the phase stays in
(−2π, 0)); `RatioLimit` ("sharp PNT upper bound") uses no primes.

## Wave 36 findings

Nothing in wave 36 is false; RH is not proved. **`HilbertPolyaCapstone`'s "single remaining open
step" `hilbert_polya_open` is not open**: it is equivalent to "Ξ has a real zero"
(`hilbert_polya_open_iff`) and is now a theorem from the kernel-checked zero in (14, 15) — neither
RH nor Hilbert–Pólya; its `rh_conditional_realization` is conditional on `RH_XiC` (unproved), and
`berry_keating_summary`'s "no zero off the axis" part holds for every t by definition. The upper
half of PNT unconditionally (`PiUpperAssembly`; Rocq assumes θ(N)/N → 1, a theorem here). The
argument principle on a rectangle, `∮ (prodfac l · G)'/(prodfac l · G) = #l · 2πi`, over mathlib's
`logDeriv`. `ζ(12) = 691π¹²/638512875`; `ζ(−3) = 1/120 = −B₄/4` unconditionally; kernel-checked
enclosures of ζ(½+2i) (≠ 0) and ζ(3/2+2i). `CIdentityPropDom`'s margin hypothesis forces the
"domain" to be ∅ or ℂ; `CZetaMarchH`/`CRealDisk` are the identity theorem on {Re > 0} (no ζ);
`IzetaS_matches_Izeta2` holds by definition, so it tests nothing off σ = ½. Sharp constants:
`‖F(0)‖ ≤ M/3ⁿ` for peeling, Cauchy estimates `M` and `2M/R` (Rocq: 4M, 8M/R).

## Wave 37 findings

Nothing in wave 37 is false. **PNT, unconditionally in Rocq's form**: `π(N)/(N/ln N) → 1`
(`PNTConditional.pi_asymp`; the Rocq header says the theorem is conditional, "the single remaining
input being Erdős–Selberg" — the input is proved here, by the repository's analytic route). The
filtered argument principle: `∮ F'/F = 2πi · #{zeros in the rectangle}` with zeros allowed outside
(`CArgPrincipleFilter`; non-vacuous for two poles, one outside); the turning of `arg F` along each
edge as an `Real.Angle`. Gauss's limit for Γ through mathlib's `GammaSeq`; `gnear + gtail = Γ` over
ℂ; `ζ(14) = 2π¹⁴/18243225`, `ζ(−5) = −1/252 = −B₆/6` unconditionally (with `B'₆ = 1/42` proved,
beyond mathlib's examples). Misnamed: `CZeroFree` is an abstract one-disc peel factorisation (no
zero-free region of ζ); `CRectTurning.rect_logmod_zero` is the ring identity `(b−a)+…+(a−e) = 0`;
`CWalk.reach` follows from the identity theorem from any real interval.

## Wave 38 findings

**`PsiAsymp`'s headline theorems are vacuous**: `psi_asymp_of_avg_below` and `pnt_of_avg_below`
assume `∀ L, is_limsup Vrem L → avg_below L`, which is false (`not_avg_below_hyp`: limsup Vrem = 0
and `avg_below 0` fails) — the header's "PNT modulo the one lemma `avg_below (limsup Vrem)`"
reduces PNT to a false lemma (cf. wave 22's `selberg_collapse`). Its conclusions, ψ(N)/N → 1 and
π(N) ~ N/ln N, are proved without hypothesis from the repository's PNT. Weierstrass's product
`s e^{γs} ∏(1 + s/k)e^{−s/k} → 1/Γ(s)` for real s > 0; Γ' = d(gnear) + d(gtail) on Re z > 0
(`GammaNearC.gnearC_entire` is misnamed: holomorphic on the half-plane only). `ζ(16)`, `ζ(−7) = 1/240
= −B₈/8`. `CZeroFreeGen`/`JensenCountComplete`: one-disc zero factorisation and Jensen count for
an abstract F (no ζ, no ξ). `CRectStretch.exp_box_hypotheses_hold` is `nil = nil`; its intended
content is proved as `exp_box_edges_pos`.

## Wave 39 findings

**`SelbergDip.dip_avg_below` is vacuous** (`dip_hyps_inconsistent`): `dip_scales L` forces `L > 0`
(no PNT needed) while limsup Vrem = 0, so the header's "wall isolated to `dip_scales`" is the false
`dip_scales 0` — the third Rocq Selberg route to PNT with an unsatisfiable hypothesis (after
`SelbergCollapse`, `PsiAsymp`). **`PNTUnconditional` is misnamed**: it proves PNT from
"no positive limsup of Vrem", which is equivalent to PNT itself (`self_improve_hyp_iff_psi`) — true
here, by the repository's PNT, but not a reduction. `TauberianSqueeze`'s hypothesis `TintCauchy`
is a theorem (`tint_cauchy`, from Newman's `cauchy_tail`), giving PNT along that route too. The
complex Weierstrass product `Pc z = 1/Γ(z)` for every z ∈ ℂ, `Γ·Pc = 1` on Re z > 0 (Rocq:
announced); `GammaC_entire` holomorphic on the half-plane only. ξ's zero count:
`6 ≤ n(R) ≤ (log 4 + 4(8R+2) log(8R+2))/log 3` for R ≥ 27 (`XiZeroCount.xi_zeros_ncard_bounds`;
the lower bound from the three kernel-checked zeros and their conjugates). `ζ(18)`,
`ζ(−9) = −1/132 = −B₁₀/10`; a rectangle with `Re G > 0` on its edges has no zero of `prodfac l·G`.

## Wave 40 findings

Two more Rocq Selberg routes have unsatisfiable hypotheses given the repository's PNT
(limsup Vrem = 0): `SelbergPin.signed_pin`/`sign_oscillation` (`pin_hyps_inconsistent`; the
conclusion of `sign_oscillation` is also false) and `SelbergSelfImprove.self_improve_of_dip`
(`self_improve_hyps_inconsistent`); `pnt_of_lambda2_dip`'s hypothesis is PNT itself
(`lambda2_dip_hyp_iff_psi`), and the header's "lambda2_dip is FALSE for α > 0" is wrong for the
predicate as defined (`lambda2_dip L ↔ 0 < L`). The honest PNT-free content is kept:
`limsup u = −liminf u` for any bounded u with bounded signed Selberg average
(`SelbergPin.limsup_eq_neg_liminf`) and the one-step improvement `improved_bound`.
`SelbergSignedConc` and `SelbergDlogWeight` are true and unconditional. `TintCoV`'s capstone is
not conditional (`NfCauchy` is a theorem). Σ 1/|ρ|² ≤ 2568 over the zeros of ξ, unconditionally
(Rocq leaves the growth hypothesis open); the Euler–Maclaurin and functional-equation
continuations of ζ agree on Re s > −1. Γ: `Γ(z+1) = zΓ(z)` unconditional (Rocq: "remaining
gap"), Γ ≠ 0 on Re z > 0 (Rocq: "standing gap"), `1/Γ(z) = z e^{γz + L(z)}`, the Weierstrass
product is entire, `arg Γ` as an arctan series. `ζ(20)`, `ζ(−11) = 691/32760 = −B₁₂/12`.

## Wave 41 findings

**ξ has infinitely many zeros**, unconditionally (`XiFiniteFactor.FE_xi_zeros_infinite`,
standard axioms): ξ is not `prodfac l · G` with G entire and zero-free (G would have
`log‖G‖ = o(r²)` by ξ's order ≤ 1, hence `G = A e^{bz}` by Borel–Carathéodory, contradicting ξ's
super-exponential growth along the even integers). So `XiFiniteFactor.xi_finite_factor` is
**vacuous**: its hypothesis "all zeros of ξ lie in one disc" is false for every R0. Nothing about
where the zeros lie. L(s,χ) is holomorphic on Re s > 0 for every non-principal χ mod p
(`CLHolo2.LFun_analyticOnNhd`; uniform convergence on boxes, Weierstrass); 3-4-1 for every mathlib
Dirichlet character; `ξ(z) = z(z−1)/2 π^{−z/2}Γ(z/2)ζ(z)` on Re z > 0, z ≠ 1 (Rocq: Re z > 1; it
fails at z = 1 and Re z < 0 for the Rocq definitions); `Wc` vanishes exactly at −1, −2, …;
Newman's truncated transform → `gNewman`; `ζ(−13) = −1/12 = −B₁₄/14`. The three Selberg files
this wave are true and Mertens-strength, not routes to PNT; `SelbergDlogControl`'s plan needs
`Wc = o(log² N)`, false for every δ < α (`wnt_mass_not_littleo`).

## Wave 42 findings

**An enumeration of all zeros of ξ, sorted by modulus**: `XiZeroEnum.zeroEnum_exists` constructs
`rho : ℕ → ℂ` with range exactly the zero set, `|rho n| → ∞`, finite fibres and `Σ |rho n|⁻² < ∞`
(Rocq assumes `ZeroEnum` as a hypothesis; it is consistent and now built, by staged peeling and
`xi_zeros_infinite`). Its `enum_sum_bound` hypothesis `1 ≤ |rho n|` holds by `XiHlow`
(zeros have |z| > 2). Dyadic sums over zeros: `Σ_{|ρ|<2^K} 1/|ρ| = O(K²)` and the tail
`Σ_{|ρ|≥2^K} 1/|ρ|² ≤ 1284(K+2)/2^K → 0`; peel lists at growing radii are sub-permutations, i.e.
multiplicity-respecting (`peel_subperm`, by continuity alone — the Rocq header says this "cannot
be had"); `log‖ξ(z)‖ = O(|z| log|z|)`. −L'(s,χ) = Σ χ(n) log n · n^{−s}, and L' is the termwise
derivative on all of Re s > 0 (Rocq: Re s > 1 with a redundant convergence hypothesis).
`ζ(−15) = 3617/8160 = −B₁₆/16`. `SelbergD2Reduce`'s header: D2 = o(log² N) is true (by PNT) but its
proposed route via `Wc = o(log² N)` is false for δ < α. Rocq's `XiM_pos` holds only through its
`Rpower` convention (`XiM_neg3` with mathlib's `rpow`). `CLHolo3`/`CGammaComplete` re-prove
existing Lean results along the Rocq route.
The 3-4-1 inequality for L-functions, `1 ≤ ‖L(a,1)‖³‖L(a+ib,χ)‖⁴‖L(a+2ib,χ²)‖` for a > 1 and every
Dirichlet character mod a prime (`CTwistEuler341.tfo_dirichletCharacter`) — L(1+it,χ) ≠ 0 is not
proved. ξ(z) = 0 ↔ ζ(z) = 0 on {Re z > 0} \ {1} (`CZetaStripId`); Newman's transform is entire.

## Wave 43 findings

**L(s,χ) ≠ 0 on Re s ≥ 1 for every non-principal Dirichlet character χ mod a prime p**,
unconditionally (`CLLineNonzero.exists_tendsto_ne_zero`: for `χ : DirichletCharacter ℂ p`, χ ≠ 1,
Re s ≥ 1, `Σ χ(n)n^{−s}` converges to a nonzero limit; standard axioms, no mathlib `LSeries`).
Rocq proves it only when χ² is non-principal; the χ² = χ₀ case is closed for t ≠ 0 by
`L(s,χ²) = (1 − p^{−s})ζ(s)` and for t = 0 by the hyperbola-method `L(1,χ) ≠ 0` for real χ
(wave 23). This is the analytic input to Dirichlet's theorem for prime moduli; primes in
progressions are derived in wave 45. −L'/L = Φ(s,χ) as mathlib's `logDeriv` on Re s > 1.
**ξ = hadProd ρ · H** with `hadProd ρ = ∏(1 − z/ρₙ)e^{z/ρₙ}` entire (locally uniform `HasProd`,
zeros exactly the ρₙ, multiplicities matched) and H entire and nowhere zero
(`XiHadamardProd.xi_eq_hadProd_mul`); `H = e^{A+Bz}` is NOT proved (needs a minimum-modulus bound
for the product, in later Rocq files). Rocq's `hadamard_prod_cv` proves only convergence and
assumes `Hlow`, a theorem here. ξ and ζ share zeros on Re z > 0, z ≠ 1; `ζ(−17) = −B₁₈/18`.
Header errors: `XiLxiMajor`'s "Lxi is NOT monotone on [0, ∞)" is false (`Lxi_strictMonoOn`);
`XiZeroModulus`'s "r0 = 1 needs low-zero numerics" is outdated (`XiHlow`).

## Wave 44 findings

**Hadamard's factorisation of ξ**, unconditionally: for every enumeration ρ of the zeros,
`ξ(z) = e^{A+Bz} ∏'ₙ (1 − z/ρₙ)e^{z/ρₙ}` for all z (`XiProdFactor.xi_hadamard`; for `FE.xi` along
the modulus-sorted enumeration, `xi_hadamard_exists`; standard axioms). The proof needs no
minimum-modulus estimate: split the zeros at |ρ| = 2R, bound the finite part by the maximum
principle on |z| = 4R, the tail by dominated convergence, so log‖H‖ = o(R²), then
Borel–Carathéodory. The Rocq files prove only convergence (`XiHadamardUnif`, as
`TendstoUniformlyOn` on discs) and finite products (`XiProdFactor`, whose header claims the
cofactor "is forced to converge" — not in the file). `XiFiniteSubQuad` is **vacuous** (the false
`Hall` again; its conclusion is also false); its honest form `cofactor_subQuadLog` is kept.
Log-derivative of the product: `Σ [1/(z−ρ) + 1/ρ] → logDeriv hadProd` (`CSpecDet`, which is
misnamed — no operator or determinant); the product's lower bound off the zeros (`CEfacLower`).
Hardy's Z identified: `Ξ(t) = −c(t)·Z(t)`, `c > 0`, `|Z(t)| = |ζ(½+it)|` (`XirSignZ`); the
repository's `FE.Zline` ("Z") is Ξ, opposite in sign to Hardy's Z. ζ zeros lie in the open strip;
the "collapse" theorems hold unconditionally on (14,15), (15,22), (22,26); the "conditional"
strip-confinement headers are stale. Rocq's `digamma` is `dG/Γ` for an arbitrary `dG` (a ring
identity); L(1,χ) ≠ 0 for every χ ≠ 1 mod p in mathlib form; `ζ(−19) = −B₂₀/20`.

## Wave 45 findings

**Dirichlet's theorem for prime moduli**, unconditionally: for p prime and p ∤ a,
`{q | q.Prime ∧ q ≡ a [MOD p]}.Infinite` (`CClassPartial.primes_modEq_infinite`; also the
`ZMod p` form `setOf_prime_and_eq_mod_infinite`; standard axioms; mathlib's `LSeries.PrimesInAP`
is not imported, directly or transitively). Route: the class sum Σ_{q≡a} Λ(q)q^{−σ} =
Re[(p−1)⁻¹ Σ_χ χ̄(a)Φ(σ,χ)]; the principal term → +∞ as σ → 1⁺ (`CLPhi0Lower`) while each
non-principal Φ(σ,χ) → −L'(1,χ)/L(1,χ) finite (`CLPhiBounded.Phichi_tendsto`, using
L(1,χ) ≠ 0 from wave 43), so the class sum diverges and `CDirichletClass.class_primes_infinite`
applies. Composite moduli are not covered. The explicit-formula bridge
`ζ'/ζ = ξ'/ξ − 1/z − 1/(z−1) + ½log π − ½(Γ'/Γ)(z/2)` on Re z > 0 (Rocq: announced); the
Riemann–Siegel θ modulo 2π; zeros of ζ in a unit window at height t: finite, at most
O(log t) (an upper bound only; ≥ 1 at t = 14.5 from the kernel-checked zero). The ξ-product
cofactor sequence → e^{A+Bz}; head × tail factorisation. `CriticalDepth` restates RH in a logit
coordinate (unproved).

## Wave 46 findings

Nothing in wave 46 is false; RH is not proved. **ξ'/ξ and ζ'/ζ as sums over the zeros**: for
any enumeration ρ there is B with `B + Σ_{n≤N}[1/(z−ρₙ) + 1/ρₙ] → ξ'/ξ(z)` wherever ξ(z) ≠ 0
(`ExplicitFormulaXiLogDeriv.logDeriv_XiC_hadamard`, from `xi_hadamard` + `hadProd_logDeriv`), and
ζ'/ζ in the same terms on Re z > 0, z ≠ 1 (`logDeriv_zetaCont_hadamard`); B is not computed.
**N(T) = O(T log T)**: the zeros of ζ with 0 < Re < 1, 3 ≤ Im ≤ T number at most
`(22/log(11/9)) T log T` (`ZetaNTBound.NSet_ncard_le_T_log_T`; upper bound only, no asymptotic).
**`ZeroFreeOpt` proves no zero-free region**: its content is real arithmetic (`quartic_opt`, sharp)
and a region assumed as a hypothesis; the repository still has only ζ ≠ 0 on Re ≥ 1, and
`DepthBound`'s sub-strip is per disc, not uniform in height. Kernel-checked
`5.048 ≤ θ(26) ≤ 5.084` (Riemann–Siegel θ, `ThetaEnclose`; ~10 s, 500 arctan terms over ℚ). The
digamma series `ψ(z) = −1/z − γ − Σ'…` on Re z > 0; the ξ product's minimum-modulus bound on good
circles (`XiProdLower`); the cofactors `Hcof N → e^{A+Bz}` for every z, zeros included (Rocq:
open); the least modulus of a zero of ξ is attained and exceeds 2; Φ(s,χ) bounded uniformly in
χ near s = 1.

## Wave 47 findings

**`ZeroFreeRegion` proves no zero-free region**: it is a per-zero bound β ≤ 1 − 27/(256K) with
K built from an assumed bound M on ζ' along a segment; for every zero such an M exists
(`region_hyps_of_zero`), giving only β < 1. The uniform region is Rocq's later `ZetaZeroFree.v`.
**Independent kernel-checked signs via the Euler–Maclaurin ζ evaluator** (no quadrature):
`Z(10) ≤ −1` (`CheapSign`, ~14 s) and `Z(26) ≥ ½`, `Ξ(26) < 0`, `‖ζ(½+26i)‖ ≥ ½`
(`ThirdZeroCheap`, ~2 min build) — agreeing with the Simpson certificates; the Rocq files state
these as conditional lemmas or a boolean check. **Rocq's `Bxi_nonneg` is false over mathlib's
`rpow`** (`Bxi_nonneg_false`, via `XiM(−3) < 0`); ported for s ≥ −1, which covers its uses. The
Hadamard cofactors are M-independent and equal e^{A+Bz} (`Hcof_TM_eq_exp`); the product's lower
bound `exp(−C r log² r)` on a circle in [2r, 4r] (`hadProd_lower_circle`). Newman's g extends
holomorphically to an open set containing Re z ≥ 0 and is the repository's `gNewman`, `g(0) = −γ−1`.
Re ψ(z) ≤ 3 + ½log(1+(Im z)²) on 0 < Re z ≤ 1; the class sum diverges at 1⁺ (Rocq: lower bound
only). Stale headers: `XiHlowRelax`'s "Hlow unproved" (`XiHlow`), `XiTMSelect`'s "axiom-clean"
(Rocq's `sig_forall_dec`).

## Wave 48 findings

**A genuine, unconditional zero-free region, uniform in the height** (`ZetaZeroFree`): every zero
β + ig of ζ with β > 0, |g| ≥ 3 has β ≤ 1 − c/log⁹|g| (`zeta_zero_free_region`, c ≈ 1.7·10⁻¹⁷;
Rocq: β ≤ 1 − 27/(256 Kg g), the log⁹ shape is Lean's `Kg_le`). Far from de la Vallée Poussin's
c/log|t|, so no classical PNT error term, but the first region to the left of Re s = 1 with an
explicit width (wave 47's `ZeroFreeRegion` is per-zero only). **At least nine zeros of ζ(½+it) in
(0, 49)** (`MoreZeros.nine_le_encard_zeros`): Rocq's `MoreZeros.v` proves five signs of Ξ and no
zero; a sixth sign at t = 31.5 (beyond Rocq) separates the zeros near 30.42 and 32.94, and the
alternation gives the zeros (`zeros_26_49`). Kernel-checked by `decide +kernel` in 10-term blocks
(~33 min build here). **Dirichlet's theorem, prime moduli only** (`CDirichletAP`): the title
claims arithmetic progressions in general; composite moduli are proved nowhere in the repository;
the primitive-root hypotheses are superfluous (`dirichlet_ap_noroot`). **Hadamard glued**
(`XiHadamardLocal.xi_hadamard_global`): the Rocq header leaves the local-to-global step open; every
local cofactor is the restriction of e^{A+Bz}. A qualitative zero-free box near Re s = 1 for ζ itself
(`BfnUniform.zF_ne0_unif`), and Newman's limit gN = gext = gNewman including z = 0 (`NewmanGN`).

## Not yet

The remaining files, in waves from the frontier (`td-mcp frontier spectral-theory`).

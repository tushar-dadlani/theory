# Where `Classical.choice` is in TDLean, and what removing it would cost

Triage made 2026-12-13 from the axiom guards in `lean/TDLean/Audit/**`. Read-only: no Lean source
was changed. Files:

| File | What it is |
|---|---|
| `docs/constructive/classical_triage.tsv` | one row per guarded declaration whose recorded axioms include `Classical.choice` (3,923 rows) |
| `lean/scripts/ClassicalTriage.lean` | Lean meta program: dependency closure, classical entry points (compiled, not part of the build) |
| `lean/scripts/classical_triage.py` | `collect` (guards → inputs) and `classify` (tool output → TSV + tables) |

TSV columns: `decl`, `source_file` (with line), `guard_file`, `group` (A/B/C), `subgroup`, `area`,
`entry_points` (the first 8 of the decl's entry points, statement-level ones first, then `… (+n)`),
`note`, `step1` (added by the step 1 work, see "Step 1 progress": `fixed` when the guard no longer
records `Classical.choice`, `reclassified: <class>: <reason>` for an A1 row that cannot lose choice
without changing its statement, empty otherwise). The `group`/`subgroup` columns keep the original
triage, so the TSV still matches `classical_triage.py classify`, apart from the extra column.

## Method

1. **Headlines.** `collect` reads every `/-- info: '<decl>' depends on axioms: [...] -/` +
   `#print axioms` guard and keeps those listing `Classical.choice`. The qualified name comes from
   the info text, because 11 guards print a name relative to the namespace. Result: 3,926 guards,
   **3,923 distinct declarations, 284 guard files**. That is more than the ~1,100 expected; the
   area table below shows where they are.
2. **Entry points.** `ClassicalTriage.lean` walks each headline's dependency closure the way
   `#print axioms` (`Lean.CollectAxioms`) does. That means type and value; for an inductive, also
   its constructors' types; a constructor or recursor depends on its inductive. It reports:
   - **gateways**: non-TDLean constants that use choice and that some TDLean constant in the
     closure references directly (the same definition as `scripts/ChoiceGateways.lean`);
   - **T**: the subset reached from the statement (type) alone;
   - **direct `Classical.*` references** inside TDLean constants.

   A `SCAN` pass lists every TDLean definition that refers directly to an undecidable test or
   choice operator (`Real.decidableLT`, `limUnder`, `Classical.choose`, ...).

   *Caveat on the older tool:* `ChoiceGateways.lean` follows only type and value. An inductive's
   type is just a sort, so it sees mathlib's `Real` as choice-free (choice enters through
   `Real.ofCauchy`). It therefore under-reports statement-level choice.
3. **Groups.** Mechanical rules in `classical_triage.py` (first match wins), plus 14 manual
   overrides:
   - **C, inherently classical statement.** The statement itself reaches a choice operator or an
     undecidable test.
     - **C-piecewise:** an `if` on a real or complex comparison inside a definition the statement
       uses.
     - **C-choiceop:** `Classical.choose`, `Exists.choose`, `limUnder`.
     - **C-card:** `Set.ncard`.
     - **C-logical:** found by reading; the logical form needs LEM, DNE or LPO.
   - **B, analysis.** The statement or the proof reaches mathlib's ℝ/ℂ/analysis.
     - **B-stmt:** the statement uses ℝ/ℂ beyond basic arithmetic.
     - **B-arith:** the statement uses ℝ/ℂ only through their basic instances (no exp, log, norm,
       limit or integral).
     - **B-proof:** only the proof is analytic.
     - **B-bridge:** the declaration lives in a `TDLean/Audit` bridge module.

     The `Int.instNormedCommRing` instance path does not count as analysis.
   - **A, incidental.** Choice enters through library lemmas, instances or tactics.
     - **A-proof:** only the proof brings it in.
     - **A-stmt:** the statement mentions a choice-dependent discrete library definition: core
       `ℚ`, derived `Fintype`, `ZMod p` as a field, `Nat.minFac`, elliptic-curve points over ℚ.
4. **Runs.** All runs used the capped `systemd-run` wrapper (command under *Reproduce*).
   - The closures of the BSD/RVZ audit headlines are large: 20–300 s each. The 876 Audit/RVZ
     headlines took two parallel runs of about 25 min each, at a peak of 6.6 GB each.
   - The rest took about 30 min.
   - The SCAN took 9 min.

## Counts

**By group (3,923):**

| Group | Count | Subgroups |
|---|---|---|
| A, incidental | 746 | A-proof 471, A-stmt 275 |
| B, analysis | 2,248 | B-stmt 1,151, B-bridge 868, B-arith 219, B-proof 10 |
| C, classical statement | 929 | C-piecewise 649, C-piecewise+choiceop 246, C-logical 14, C-card 12, C-choiceop 4, C-piecewise+card 4 |

**By area:**

| Area | Total | A | B | C |
|---|---|---|---|---|
| Spectral | 1,862 | 112 | 831 | 919 |
| Millennium (Audit: BSD/RVZ/YM/Millennium bridges) | 839 | 18 | 821 | 0 |
| Millennium | 185 | 86 | 99 | 0 |
| Symbols | 148 | 83 | 65 | 0 |
| NumberTheory | 139 | 60 | 78 | 1 |
| Foundations | 117 | 27 | 89 | 1 |
| ARC | 106 | 103 | 3 | 0 |
| Geometry | 86 | 36 | 50 | 0 |
| AIML | 85 | 45 | 40 | 0 |
| Biology | 56 | 55 | 1 | 0 |
| Synthesis | 55 | 13 | 41 | 1 |
| Spectral (Audit: Cx/Zeta/RH/Xi/DH bridges) | 47 | 0 | 46 | 1 |
| Category | 38 | 24 | 12 | 2 |
| Complexity | 38 | 17 | 20 | 1 |
| PNT | 33 | 0 | 32 | 1 |
| Experiments | 25 | 18 | 7 | 0 |
| Packages | 24 | 13 | 9 | 2 |
| Core | 18 | 18 | 0 | 0 |
| Physics | 11 | 8 | 3 | 0 |
| Cascade | 10 | 10 | 0 | 0 |
| Audit (other) | 1 | 0 | 1 | 0 |

**Where Spectral's 1,862 headlines sit, by topic** (module-name heuristic):

| Topic | Headlines |
|---|---|
| ζ/ξ/θ/Γ, functional equation, continuation | 536 |
| PNT/Chebyshev/Mertens/Selberg/explicit formula | 367 |
| Hadamard products and zero enumeration | 277 |
| Dirichlet L-functions and characters | 235 |
| zero location and counting | 198 |
| complex-analysis toolkit | 157 |
| Fourier | 29 |
| operator/Hilbert–Pólya | 38 |
| other | 25 |

Together they span about 300 source files.

**Group A by what it needs** (entry-point families):

| Tier | Count | What it needs |
|---|---|---|
| A1 | 321 | tooling only: orders, tactics, core List/Nat/Int, explicit `classical`, the normed-ℤ path |
| A2 | 125 | A1 plus Fintype/Finset/ZMod |
| A3 | 93 | A2 plus ℚ or fields |
| A4 | 207 | other: mathlib algebra 146, primes/factorisation 106, polynomials 88, matrices 46, elliptic curves 40 (overlapping) |

A1 by area: ARC 84, Symbols 47, Biology 39, AIML 35, Category 22, NumberTheory 16, Spectral 15,
Complexity 12, others below 10. The median A headline has 2 entry points.

## Entry points

**Families** (headlines that reach at least one member; per group):

| Family | All | A | B | C |
|---|---|---|---|---|
| mathlib ℝ (`Real`, `Real.instZero`, ...) | 3,086 | 0 | 2,168 | 918 |
| order/lattice/ordered-ring instances | 3,018 | 282 | 1,873 | 863 |
| tactics (linarith/norm_num/simp lemmas) | 2,965 | 185 | 1,906 | 874 |
| normed-instance path (`Int.instNormedCommRing` → `NormedCommRing.toNonUnitalNormedCommRing`) | 2,896 | 135 | 1,846 | 915 |
| fields/division | 2,803 | 145 | 1,804 | 854 |
| mathlib ℂ | 2,590 | 0 | 1,681 | 909 |
| core List/Nat/Int lemmas (`List.nodup_range`, ...) | 2,567 | 327 | 1,465 | 775 |
| special functions | 2,472 | 0 | 1,574 | 898 |
| topology/filters/limits | 2,453 | 0 | 1,579 | 874 |
| Fintype/Finset/Multiset | 2,330 | 234 | 1,387 | 709 |
| calculus/integration/measure | 2,152 | 0 | 1,345 | 807 |
| ℚ (core `Rat.instAdd/Mul/Div/Sub`, mathlib `Rat.*`) | 1,675 | 125 | 1,090 | 460 |
| number theory (primes, `Nat.minFac`, factorisation) | 1,420 | 106 | 1,056 | 258 |
| explicit `Classical.*` | 1,102 | 145 | 490 | 467 |
| ZMod/CharP/CRT | 1,073 | 140 | 885 | 48 |
| polynomials | 928 | 88 | 731 | 109 |
| elliptic curves | 788 | 40 | 748 | 0 |

**Top single entry points in group A:**

| Entry point | Headlines |
|---|---|
| `IsStrictOrderedRing.toIsOrderedRing` | 148 |
| `instDistribLatticeOfLinearOrder` | 127 |
| `List.nodup_range` (core) | 118 |
| `Classical.propDecidable` | 117 |
| `NormedCommRing.toNonUnitalNormedCommRing` / `NonUnitalNormedCommRing.toNonUnitalCommRing` (through `Int.instNormedCommRing`, 92) | 110 |
| `NormNum.isNat_lt_true` | 107 |
| `Rat.instDiv` (core) | 100 |
| `Rat.instCharZero` | 87 |
| `Int.instIsStrictOrderedRing` | 86 |
| `ZMod.fintype` | 83 |
| `Rat.instField` | 83 |
| `Linarith.add_lt_of_neg_of_le` | 83 |
| `Rat.instAdd` / `Rat.instSub` | 82 / 80 |

Overall, the top entries are all mathlib ℝ: `Real` reaches 3,086 headlines and `Real.instZero`
2,916. The next is the normed-ℤ path at 2,770.

**Direct `Classical.*` uses in TDLean code** (headlines whose closure reaches them):

| Constant | Headlines |
|---|---|
| `propDecidable` | 705 |
| `choose` / `choose_spec` | 578 / 575 |
| `byContradiction` | 240 |
| `strongIndefiniteDescription` | 100 |
| `not_not` (and simp forms) | about 140 |
| `or_iff_not_imp_left` | 21 |
| `decEq` | 17 |
| `em` | 3 |

**TDLean definitions that put choice into statements** (SCAN; definitions only, excluding
lemmas):

| Count | What | Definitions |
|---|---|---|
| 23 | `if` on `x < y` over ℝ (`Real.decidableLT`) | `CoqReals.ln` (`ln x := if 0 < x then Real.log x else 0`), `RiemannPsi.Psi`, `XiProdFactor.sig`, `ZetaFn.zF`, `ZetaDeriv.zDF`, `CLHolo1.LFun`, `ImproperCv0.rint01`, `SelbergSignedConc.ilo/ihi`, ... |
| 22 | `if` on `x ≤ y` over ℝ | `RiemannInt.RiemannInt_SF`, `CCauchyAnalytic.clampw`, `CGoursat.nextT`, `ScaleMeasure.ind_ge`, `XiZeroEnum.modLe`, `FourierLocalizeGauss.q`, ... |
| 19 | `if` on `z = w` over ℂ | `PeriodPair.uniformization` and 6 more, `RVZGal.QA/QC/castHom`, `XiMultiplicity.beqC`, `XiGreedyEnum.unsat`, `CRemovableExt.rphi`, ... |
| 17 | `Classical.choose` | `CZeta.zetaC`, `ZetaEM.Hsum`, `XiZeroEnum.Stage.next/block`, `XiGreedyEnum.nextz`, `GaussDerivValue.Lg`, `BridgeBSDp5.tr`, ... |
| 8 | `Classical.dec` | `Ceq_dec`-style deciders in `CRemovableExt`, `CZetaRegular`, `XiCountData`, `XiLexCount`, ... |
| 5 | `limUnder` | `RiemannInt.RiemannInt`, `BridgeCx.toReal`, `CLContinue.LCont`, `CharTailBound.Lc`, `NewmanTail.gN` |
| 5 | `Exists.choose` | `XiHadamardLocal.Pinf`, `XiTMHolo.TM`, `SAT3.locate`, ... |

The C rows come from a small set of definitions. `CoqReals.ln` matters most: `CexpFull.Cpw c w :=
Cexpf (w * ln c)`, i.e. `c^w`, is used in every Dirichlet-series term, so `ln` makes most ζ/L
statements C-piecewise. Of the 296 source files with C rows, 316 matches of a grep for
`ln`/`Cpw`/`CoqReals` fall in them. That grep is coarse; it is an indication, not a count.

## Spot checks and confidence

I checked the statements of 4–6 random rows per subgroup by reading the source, plus all rows that
looked borderline.

- **A-proof, high.** Examples: ARC grid facts, `Core` counting, `Biology` tables; choice comes from
  `decide` over a derived `Fintype`, `norm_num`, `linarith`, `omega`-free order lemmas.
  - Reading the A rows whose proofs use LEM/DNE turned up 6 headlines that are really C-logical.
    They are now overrides, e.g. `Complexity.CoqCover1.verified_iff_no_obstruction` (`Verified φ ↔
    ∀ i, ¬¬φ i i`) and `Synthesis.Tower.observer_exists_unique` (least element of an arbitrary
    ℕ-predicate).
  - The other LEM uses read take the needed decidability as a hypothesis (`complement_involutive`
    has `hem`) or are constructively fine.
- **A-stmt, medium-high.** Statements over `ℚ` (core `Rat` arithmetic uses choice), `ZMod p` as a
  field, derived `Fintype`, elliptic-curve points over ℚ (`Millennium.BSD.Q17`). These are discrete
  but need a restatement or a choice-free replacement library, so the cost is higher than A-proof.
- **B-proof (10), medium.** Discrete statements, e.g. `Q17.P12_indep`, `setOf_prime_and_eq_mod_infinite`
  (Dirichlet), whose proofs go through analysis. Dirichlet's theorem really needs analysis; the
  Q17 ones probably do not (height bounds over ℚ).
- **B-arith, medium.** Basic inequalities stated over ℝ (`RInt.interval_bounded_by_1`,
  `GodelianSpace.delta_facts`). Restating them over `Constructive.R` or ℚ is mechanical.
  - Probable misclassification: `Spectral.ClosedSystems.terminalCS_isTerminal` is a category-theory
    statement; its ℝ comes in through the definitions it uses (not traced further).
- **B-stmt, high** that ℝ/ℂ is needed in the statement; no claim on how hard each port is.
- **B-bridge, high.** The Audit bridges state constructive or certificate results in mathlib
  terms (`WeierstrassCurve ℤ`, `riemannZeta`, `analyticOrderAt`, `toReal`). They cannot be
  choice-free while mathlib's ℝ is classical; that is their purpose. The 64 Audit rows whose only
  choice operator is the `limUnder` inside `toReal`/`toC` are counted here, not in C.
- **C-piecewise, medium-high** that the cause is a totalised Coq-style definition rather than the
  mathematics. Adding a domain hypothesis (`0 < c`, `x ≠ 0`) or splitting the definition removes
  the `if`, but the row stays B (still mathlib ℝ).
- **C-choiceop, high.** `RiemannInt`, `limUnder`, `Classical.choose`-defined ζ variants and zero
  enumerations.
  - The Hadamard and zero-enumeration ones (`XiZeroEnum`, `XiGreedyEnum`, `grho`) need an
    effective zero enumeration to restate. That is research, not translation.
- **C-logical (14), high.** Examples:
  - `bh_zones`: real trichotomy, i.e. LPO.
  - `U_empty_or_univ`: an LEM dichotomy.
  - `alpha_eq_max_filter`: limsup.
  - `rmin_eq_sInf`.
  - the unconditional Hadamard existence statements.
  - the 6 Prop-logic rows above.

  Each has a rewording note in the TSV.
- **Not C:** `Classical.propDecidable` and `byContradiction` in statements (they come from `if`s
  with a decidable test or proofs inside definitions), `Nat.card` of a finite type, `¬ ∀`, and
  `Set.Infinite`.

The area/group split is mechanical; expect a few percent misclassified at the A/B border. The C
subgroups follow the SCAN list and are reliable as to cause.

The October LEDGER measurement (§ "Where `Classical.choice` enters") counted 4,350 choice users
out of 4,528 headlines, 3,807 analytic and 543 discrete. That figure is not directly comparable
to this one:
- this triage starts from the guards' recorded axiom lists, not from re-running every headline;
- it counts the normed-ℤ instance path as non-analytic, which moves some rows from analytic to A
  (not measured separately).

## How far `Constructive/` and `PureReal/` reach

Both towers are choice-free by audit policy.
- **Constructive** (~3,120 files) guards allow at most `propext` and `Quot.sound`. 4 of its files
  import Mathlib, for the `ring` tactic and two elliptic-curve helpers.
- **PureReal** (~1,330 files) imports no Mathlib and its guards allow no axiom at all.

About 1,640 Constructive files and about 580 PureReal files are generated certificates; the rest
is theory. PureReal is an axiom-free port of the part of Constructive that the height-308 chain
needs (`PureReal/C*` files are ports of `Constructive/Cx*`); `PureReal/Bridge` connects the two.
Sources: `TDLean/Constructive/README.md`, `TDLean/PureReal/README.md`, `lean/LEDGER.md` §3.7,
`docs/rh_status.md` §4 and §8. Theorem names below were checked to exist.

| Need | Status | Where (examples) |
|---|---|---|
| ℚ with decidable `=`/`≤`/`<` | yes (not normalised) | `Constructive/Rat` (`Q`), `PureReal/Rat` |
| reals: `+ − ×`, `1/x` from a positivity witness, `\|x\|`, `≤`, `<` and apartness as data, cotransitivity | yes | `Constructive/Real`, `Order`, `Deriv` (`R`, `R.inv`, `R.Lt.cotrans`) |
| real `max`/`min`, `sup`/`inf` of a totally bounded set, max of a continuous function on `[a,b]` | **absent** (only rational clamps) | `CxClamp`, `PureReal/Clamp` |
| `√x` and `x^y` for `x ≥ 0` | **absent** (only `sqrt2`, `R.sqrtP` with a positive lower bound, `rpowNeg`) | `ArcSin`, `DirichletTerm` |
| limits and series with a modulus, uniform continuity with a modulus | yes | `Complete` (`CauchySeq.lim`), `Series`, `Continuous` (`UCFun`) |
| exp, log (positive argument), sin, cos, π, arctan, arcsin | yes | `Exp`, `Log`, `Trig`, `Pi`, `Arctan*`, `ArcSin` |
| ℂ: arithmetic, ℓ¹ norm, exp, log on a half-plane, `n^{-s}` | yes | `Complex` (`Cx`), `ComplexLog`, `npow` |
| Γ, Stirling | yes | `CxGamma*`, `CxStirling` |
| ζ: Dirichlet series, continuation to `Re s > 0`, Euler–Maclaurin, Riemann–Siegel, functional equation, ξ, Hardy Z | yes | `CxZeta`, `CxZetaCont`, `CxEM*`, `CxRS*`, `CxFE1–4`, `CxXi`, `CxHardyZ` |
| zero location (sign changes, exact IVT), zero counting (argument principle, Rouché, Turing, Backlund), RH to height 308 with exact count 286 | yes | `CxXiIVT`, `CxExactIVT`, `CxWind*`, `CxRouche`, `Cx.rh_upto_308T` (also in `PureReal/CRH308308`) |
| zero-free region c/log t, PNT with error, Mertens, π − Li | yes (Constructive; not ported to PureReal) | `CxZFUnc`, `CxPNT`, `CxPNTPi`, `psi_sqrt`, `CxPiLi`, `CxMertens*` |
| Hardy (infinitely many zeros on the line), Selberg (positive proportion) | yes | `hardy_inf`, `selberg_positive` |
| Riemann integral with modulus, FTC, Fubini on rectangles, contour integrals | yes | `FTC`, `Integral`, `CxFubini`, `CxCircle`, `CxRectInt` |
| Goursat, Cauchy formula, Taylor, identity theorem on a disc, max modulus, Phragmén–Lindelöf, Jensen, Borel–Carathéodory, Hurwitz, FTA | yes | `CxRectCauchy`, `CxCauchy*`, `CxIdentThm`, `max_mod_rect`, `CxJensen*`, `CxBorel*`, `CxHurwitz`, `CxFTA` |
| holomorphy on general domains, analytic continuation as a framework | **absent** (discs and rectangles only) | — |
| Hadamard/Weierstrass products, an enumeration of all zeros of ξ | **absent** (classical only: `Spectral/XiHadamard*`, `XiProdFactor`) | — |
| measure theory, Lᵖ, probability | **absent** | — |
| linear algebra over `R`/`Cx` (determinants, spectral theorem, inner-product spaces) | **absent** beyond certified finite instances | `CxZDet`, `CxGramCert` |
| metric/normed/compactness abstractions | **absent** (moduli threaded by hand) | — |
| transfer to mathlib (`toReal`, `toC`) | yes, by hand, for exp, Γ, integrals, holomorphy, RH; uses choice by design | `Audit/BridgeCx*` |

**Assessment.**
- The constructive towers already cover most of the *analytic number theory* that Spectral and
  PNT state classically: ζ and its continuation, zero counting, zero-free region, PNT, Hardy,
  Selberg.
- They do not cover four things the classical Spectral files use:
  - Hadamard products and the enumeration of zeros;
  - general-domain holomorphy;
  - measure and Lᵖ theory;
  - real sup/max and `√`/`x^y`.
- There is no generic transfer: each correspondence with mathlib is proved by hand.

## Plan (ordered, costed)

Estimates in agent-hours (AH, one agent working) and build-hours (BH, capped builds of the
touched files and their dependents). They are based on the October tier A run: 42 tooling-only
headlines in about 4 AH. **Translation** means the mathematics is known and constructive.
**Research** means it is not yet clear how to state or prove it constructively.

| # | Step | Headlines | Kind | AH | BH |
|---|---|---|---|---|---|
| 1 | **A1 tooling.** Replace `decide`-over-derived-`Fintype` with `Core/ListDecide`, `norm_num`/`linarith` on ℕ/ℤ with `omega`/`decide`, drop `classical`, avoid the normed-ℤ path (`Int.instNormedCommRing` comes in through `abs`/`‖·‖` lemmas; use `Int.natAbs` lemmas). Start with ARC 84, Symbols 47, Biology 39, AIML 35, Category 22. Re-record guards with `scripts/refresh_guards.py`. | 321 | translation | 30–45 | 10–20 |
| 2 | **C-logical rewordings.** One statement each: decidability hypothesis, `¬¬`, approximate splitting. The analytic ones among them (bh_zones, limsup, `sInf`, Hadamard existence) also need B work. | 14 | translation (6) / research (8) | 4–8 | 1–2 |
| 3 | **A2: Fintype/ZMod.** Extend `NumberTheory/ZModChoiceFree` (Fermat in `ZMod p`, CRT); explicit enumerations instead of derived `Fintype`. | 125 | translation | 20–35 | 6–12 |
| 4 | **A3 and A-stmt over ℚ.** Core `Rat` arithmetic uses choice, so every statement over `ℚ` keeps it. Either restate over `Constructive.Q` with a transfer lemma, or build a choice-free normalised ℚ (one-off, then reuse). Choose first: a restatement changes the published statements. | 93 (+ part of A-stmt) | translation, with a design decision | 25–50 | 8–15 |
| 5 | **A4.** Primes/`minFac` (about 20 lemmas), polynomials, matrices, number fields, elliptic curves over ℚ (`BSD.Q17`). Case by case; some (EC group law over ℚ, `Polynomial`) need a choice-free replacement library. | 207 | translation; library-sized for polynomials/EC | 60–120 | 20–40 |
| 6 | **Remove the `if`s from the C-piecewise definitions** (`CoqReals.ln` → `log` with a positivity domain, `Cpw` for `0 < c`, `sinc`, indicators, `RiemannInt_SF`). About 70 definitions. This turns most C-piecewise rows into B. It does **not** remove choice by itself, since the rows are still over mathlib ℝ. Do it only together with step 8. | ~650 (C→B) | translation | 15–30 | 10–20 |
| 7 | **B-arith outside Spectral.** Restate over `Constructive.R`/`Cx` or ℚ: NumberTheory 74, Symbols 27, AIML 22, Millennium 20, Foundations 18. | 219 | translation | 25–45 | 8–15 |
| 8 | **Spectral and PNT B/C: supersede, do not port.** For each of the ~300 source files, map the headline to its existing constructive counterpart (`Cx*`, `PureReal/C*`) and mark the classical file as superseded. Port only the gaps. Expect a large share of ζ, zero counting, PNT and Selberg to be covered; this needs to be measured file by file first (about 10–20 AH for the mapping alone). | ~1,750 | mostly translation and mapping | 150–400 | 60–150 |
| 9 | **Audit bridges: keep, by policy.** They are mathlib-facing by design. Mark them as a quarantined classical interface (an allow-list in the guard checker) instead of porting them. | 868 B-bridge (+ 18 A) | policy | 2–4 | 0 |
| 10 | **Research items:** an effective enumeration of ξ's zeros and Hadamard products (277 Hadamard/enumeration headlines depend on it); holomorphy on general domains; measure/Lᵖ (Fourier, Perron integrals); real sup/max, `√`, `x^y`; limsup/liminf (`Selberg*Extremes`); constructive linear algebra. | blocks part of step 8 | research | weeks each; not estimated | — |

**First steps.**
1. Step 1 on ARC and Symbols (131 A1 headlines, about 12–18 AH).
2. The 6 translation-only C-logical rewordings.
3. In parallel, the step 8 mapping pass. Spectral is 1,862 of the 3,923 rows, and the mapping
   decides how much of it is already done in Constructive.

**What "all of TDLean constructive" means.**
- Steps 1–5, 7 and 9 make every non-Spectral, non-bridge row choice-free or quarantined: about
  1,000 headlines for roughly 160–300 AH.
- Spectral and PNT (steps 6, 8, 10) are the bulk and contain the research items.
- As long as Spectral states its results over mathlib ℝ/ℂ, choice there cannot be removed; it can
  only be superseded by constructive statements.

## Step 1 progress

Step 1 (A1 tooling) for ARC, Symbols, Biology, AIML and Category, 2026-12-14. Proof-only
changes: statements are the same. Guards were re-recorded with `scripts/refresh_guards.py`, and no
guard gained an axiom. Every fixed headline now records one of `[]`, `[propext]`, `[Quot.sound]` or
`[propext, Quot.sound]`.

| Area | A1 | fixed | reclassified | remaining |
|---|---|---|---|---|
| ARC | 84 | 69 | 15 | 0 |
| Symbols | 47 | 41 | 6 | 0 |
| Biology | 39 | 39 | 0 | 0 |
| AIML | 35 | 24 | 11 | 0 |
| Category | 20 | 17 | 3 | 0 |
| **these five** | **225** | **190** | **35** | **0** |
| other areas | 96 | see Part 2 below | | |

Eight more guarded results dropped choice as a side effect: 7 in `Biology.Helix` and
`Packages.GHS.inverseZero_iff`. They are marked `fixed` in the TSV, which therefore has 198
`fixed` rows. Category has 20 A1 rows when recomputed, not 22.

**Reclassified** (the reason is in the TSV's `step1` column):
- **B-stmt (15).** The choice is in the statement:
  - `Fintype.card`, `Finset.univ` or `∑` over a derived `Fintype`: `ARC.Grammar` ×2,
    `HigherCounts.axis_equiv`, `CoqCover60.sym9_tables`.
  - The `open Classical` `taskEqb := decide (t₁ = t₂)` on tasks that contain functions:
    `ARC.Fredholm` ×8 and `ARC.CoqCover4.FR` ×3.
- **C (18).** Genuinely classical:
  - The statement asks for an informative truth oracle or LEM: `AgentsProofLimits` ×9,
    `Fredholm.classifier_exists`, and `godelSystem_nonempty` together with the three
    `TheoryTower` results that need a `GodelSystem`.
  - `vanishingUnit_one` has LEM in its statement.
  - Classical De Morgan or `¬∀ → ∃¬`: `Category.CoqCover2.chi_algebra`, `goal_facts`.
  - `negation_has_gap` needs stable equality on an arbitrary type.
- **A-lib (2).** Every mathlib lemma about `Nat.log` (`AIMO.bitLength_eq_log`) and about
  `Nat.sqrt` (`Codec.decode_roundtrip`) uses choice. These two need a small choice-free
  `Nat.log`/`Nat.sqrt` library, after which they are tooling.

**What worked** (for the remaining 96 A1 rows and for A2):
- `decide` over derived `Fintype`. Add `attribute [local instance high]
  TDLean.Core.ListDecide.decForall TDLean.Core.ListDecide.decExists` and a private
  `Enum T := ⟨T.enumList, fun x => List.mem_of_getElem? (T.enumList_getElem?_ctorIdx_eq x)⟩`. This
  costs `propext`.
  - Caveat: the attribute also catches `∀ i : Fin n` goals, which were axiom-free before, so
    scope it with `section`. See `Symbols/CoqCover11.lean`.
  - `Function.Injective f` by `decide` goes through `Fintype` regardless. Use
    `intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)`.
- `simp` and `omega` leaks.
  - `omega` on `↔`, `∧` or `∃` goals leaks. Split first: `constructor <;> intro <;> omega`.
  - `simp` lemmas that leak: `Nat.right_eq_add`, `not_lt`, `BEq.rfl`/`beq_self_eq_true` via
    `instLawfulBCmpCompare_mathlib`, `le_add_iff_nonneg_left`, `nonpos_iff_eq_zero`,
    `zero_ne_one` on ℤ, and `min`/`max` lattice lemmas.
  - Replace with `simp only` plus core lemmas: `Nat.not_lt`, `beq_iff_eq.2 rfl`,
    `Nat.le_max_left`, `Nat.zero_min`, `List.getD_eq_getElem?_getD`.
- Mathlib lemmas that leak: `List.getD_eq_getElem`/`getD_eq_default`, `List.prod_eq_zero_iff`
  on ℤ, `pow_ne_zero`, `le_of_not_gt`, `Nat.pow_lt_pow_right`, `Nat.prime_three`.
  - For small primes use `(TDLean.Factor.primeB_iff _).1 (by decide +kernel)`.
- `linarith`, `nlinarith` and `positivity` on ℤ leak. `ring` and `linear_combination` are clean.
  Write the inequality as `Int.mul_nonneg`/`Int.add_nonneg` of a `ring` identity.
- `interval_cases` leaks. Use `rcases n with _ | _ | _ | n`.
- `tauto` and `by_contra` leak. Write the intuitionistic proof out. Two such cases turned out
  to be constructive: `rice_theorem_for_trust_iff` and `lemma2_trust_wall_counterexample`.

### Part 1: choice-free `Nat.log` / `Nat.sqrt`

`TDLean/Core/NatLogSqrt.lean` (guards in `Audit/ConstructiveNatLogSqrt.lean`, 47 results, none
uses choice) reproves the needed facts about core `Nat.sqrt` (via `Nat.sqrt.iter`) and mathlib
`Nat.log` (via its `Nat.log.go` loop): `sqrt_le`, `lt_succ_sqrt`, `sqrt_eq_iff`, `sqrt_eq`,
`log_eq_iff`, `pow_log_le_self`, `lt_pow_succ_log_self`, `pow_le_iff_le_log`, `log_pow`,
monotonicity, and small values. Five headlines then lost choice:

| Area | fixed | reclassified | remaining |
|---|---|---|---|
| ARC | 1 (`AIMO.bitLength_eq_log`) | 0 | 0 |
| AIML | 1 (`Codec.decode_roundtrip`) | 0 | 0 |
| Complexity | 1 (`CoqCover3.triadicComplexity_all`) | 0 | 0 |
| NumberTheory | 2 (`CoqCover4.sqrt_sq`, `sqrt_3step_correct_false`) | 0 | 0 |

The two A-lib rows above are now `fixed` in the TSV. The Complexity and NumberTheory rows are
also among the 96 rows of Part 2 and are counted in its table too.

### Part 2: the other 96 A1 rows

| Area | A1 | fixed | reclassified | remaining |
|---|---|---|---|---|
| Cascade | 4 | 4 | 0 | 0 |
| Complexity | 11 | 10 | 1 | 0 |
| Core | 6 | 6 | 0 | 0 |
| Experiments | 3 | 2 | 1 | 0 |
| Foundations | 9 | 8 | 1 | 0 |
| Geometry | 7 | 7 | 0 | 0 |
| Millennium | 6 | 5 | 1 | 0 |
| NumberTheory | 15 | 14 | 1 | 0 |
| Packages | 8 | 2 | 6 | 0 |
| Physics | 5 | 5 | 0 | 0 |
| Spectral | 14 | 12 | 2 | 0 |
| Synthesis | 8 | 5 | 3 | 0 |
| **total** | **96** | **80** | **16** | **0** |

Millennium includes the two `Audit/` rows (`RVZGap.lamX_zero_cube`,
`BridgeBSDCubeR1Split.beta_split`). Packages' 2 fixed include `GHS.inverseZero_iff`, which had
already dropped choice in the first batch.

**Reclassified** (reason in the TSV):
- **C (12).** `Complexity.CoqCover4.stratification`, `Foundations.CoqCover7.the_contradiction`
  (DNE), `Millennium.PvsNP.P_ne_NP_iff` (`¬∀ → ∃¬`), `NumberTheory.CoqCover2.QInt.q_union_complement`
  (LEM on sets), `Packages.CoqCover2.find_common`, `qc_conflict_implies_equivocation`,
  `Packages.DIM.signature_axioms_degenerate`, `Packages.Stratum.complete_system`,
  `stratum_basics`, `Synthesis.CoqCover5.Lotus.lotus_CIC_structural_equivalence`,
  `Synthesis.CoqCover6.SearchVerify.search_narrows`, and
  `Spectral.four_fundamental_forces.has_mass_gap_min` (implies LPO).
- **B-stmt (4).** `Fintype.card`/`Finset.univ` over a derived `Fintype`:
  `Experiments.PLDDT.kd_facts`, `Packages.GHS.fibre_cards`, `Synthesis.CoqCover2.level7_table`.
  And `Spectral.CEisensteinSupp2.toQA_ompow`: `QuadraticAlgebra.omega` and `^` on
  `QuadraticAlgebra ℤ (-1) (-1)` take their ring structure from `Int.instNormedCommRing`, so the
  statement type itself contains choice. (`toQA_eone`, `toQA_eom` and `toQA_ezero` have the
  same problem. `qceq_cemb_iff` avoided it by doing the arithmetic in `Eis` and never passing
  through `toQA`.)

**New patterns** (in addition to the list above):
- Core `List.decidablePerm` / `List.isPerm_iff` use choice. Build the `Perm` by hand from
  `List.Perm.cons` and `List.Perm.swap`, which are axiom-free.
- `Nat.Prime.dvd_mul` and `Nat.Prime.dvd_choose_self` leak. Go through
  `TDLean.Factor.EuclidLoop.IsPrime` and `TDLean.Factor.Pure.euclid_lemma`.
  `Nat.succ_mul_choose_eq`, `Nat.Prime.two_le` and `Nat.Prime.eq_one_or_self_of_dvd` cost only
  `propext`.
- `omega` leaks whenever an `∃` hypothesis is in the local context, even when the goal is
  plain arithmetic. Move the arithmetic into a private helper lemma with a clean context, or
  `clear` the hypothesis.
- Table lookups (`f 3 = 7`) by `simp [f]` leak. Use `show`/`rfl`, `rw [Nat.compare_eq_eq.2 rfl]`
  or `decide`.
- For the `Enum`/`ListDecide` trick on a type from another namespace, declare the private
  `Enum` instance in the using file with the type's full name.
- `mul_zero`, `dvd_sub`, `simp` on `ZW`-style structures go through mathlib ring classes that
  are instantiated via the normed ring on ℤ. Use `Int.mul_zero`, `Int.dvd_sub` and
  `ext <;> simp only [re_mul, …]` instead. `linarith` → `linear_combination`.
- `Nat.max_eq_zero_iff`, `Nat.lt_of_mul_lt_mul_left`, `Nat.lt_mul_div_succ` and
  `mul_self_eq_zero` leak. Short private replacements are enough.

## Reproduce

From `lean/`. Inputs go to a scratch directory `D`.

```sh
python3 -I scripts/classical_triage.py collect D          # D/h.txt, D/m.txt, D/guards.json
# compile the meta program (interpreted it is far too slow); always through the memory cap:
flock /var/tmp/td-build.lock systemd-run --user --unit=td-triage --collect --wait \
  -p MemoryMax=20G -p MemorySwapMax=0 --working-directory=$PWD bash -c '
  export PATH=/var/lib/devbox/home/.elan/bin:$PATH
  lake env lean -c D/triage.c scripts/ClassicalTriage.lean &&
  leanc -O3 -rdynamic D/triage.c -o D/triage &&           # -rdynamic: imported [init] decls
  HEADLINES=D/h.txt MODULES=D/m.txt OUT=D/out.txt lake env D/triage'
python3 -I scripts/classical_triage.py classify D         # -> ../docs/constructive/classical_triage.tsv
```

Optional environment variables:
- `OPAQUE=TDLean.Constructive,TDLean.PureReal` skips the choice-free towers. Output is unchanged,
  and the run is about 20% faster.
- `SCAN=1` adds the `S` records (definitions using undecidable tests or choice operators).

Split `h.txt` (Audit/RVZ headlines apart from the rest) into several `out*.txt` runs: the BSD/RVZ
closures need about 6.6 GB and 25 min per half.

## Step 2 (C rewordings) progress

Step 2, 2026-12-14. For each result whose *statement* is classical, a constructive counterpart
was added **next to** the original. No original was edited, renamed or removed. Per-row outcomes
are in `docs/constructive/step2_C.tsv`, with columns `original`, `counterpart`, `method`,
`implies_principle` and `notes`.

**Rows.** The list has 63 rows, not the 65 expected:
- the 14 C-logical rows;
- the 49 rows whose `step1` column starts with `reclassified:` (30 C and 19 B-stmt).

The two A-lib rows of the first batch (`bitLength_eq_log`, `decode_roundtrip`) were later
fixed by the `Nat.log`/`Nat.sqrt` library, so they are now `fixed`.

**New modules.** Each area has a module `TDLean/<Area>/ConstructiveReword.lean`:
AIML, ARC, Category, Complexity, Experiments, Foundations, Millennium, NumberTheory, Packages,
Spectral, Symbols and Synthesis. Two more modules support them:
- `TDLean/Core/ConstructiveRewordEnum.lean`: bridges from an explicit list back to
  `Fintype.card`, `Finset.univ.filter` and `∑`;
- `TDLean/Audit/ConstructiveReword.lean`: 136 guards.

Every counterpart, and every lemma showing that a principle is necessary, is within
`[propext, Quot.sound]`. The 20 bridge lemmas back to the original statements use
`Classical.choice`, as the originals do. Their names are `…_of_…`, `…_eq_…` and
`ConstructiveRewordEnum.*`.

**Methods.** The method names are those of the task, plus one more:
- `dec-hyp`: a decidability hypothesis.
- `double-neg`: a `¬¬` or `¬ ∀` form.
- `principle-hyp`: the principle (LEM, LPO, `¬¬ Nonempty GodelSystem`, a decision procedure)
  is a hypothesis.
- `explicit-data`: an explicit duplicate-free list replaces a derived `Fintype`.
- `same-stmt` (new): the original statement itself has a choice-free proof.

| Area | rows | dec-hyp | double-neg | principle-hyp | explicit-data | same-stmt | skipped (B) |
|---|---|---|---|---|---|---|---|
| AIML | 10 | 8 | 1 | 1 | 0 | 0 | 0 |
| ARC | 14 | 11 | 0 | 1 | 2 | 0 | 0 |
| Category | 5 | 4 | 0 | 0 | 0 | 1 | 0 |
| Complexity | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| Experiments | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| Foundations | 2 | 0 | 1 | 0 | 0 | 0 | 1 |
| Millennium | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| NumberTheory | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| Packages | 6 | 3 | 0 | 1 | 1 | 1 | 0 |
| Spectral | 10 | 1 | 0 | 1 | 1 | 0 | 7 |
| Symbols | 6 | 0 | 1 | 3 | 2 | 0 | 0 |
| Synthesis | 4 | 2 | 1 | 0 | 1 | 0 | 0 |
| **total** | **63** | **33** | **5** | **7** | **8** | **2** | **8** |

**The principle is necessary in 26 rows.** In each of these the original statement, taken for
all instances, is shown to imply the principle (lemmas `…_implies_…`):
- **LEM (excluded middle):** `lemma2_trust_wall_false`, `in_P_all`, `P_equals_NP_holds`,
  `p_eq_np_is_collapse`, `godelSystem_nonempty`, `q_union_complement`, `nat_pred_algebra`,
  `find_common`, `bounded_has_max`, `search_narrows`, `observer_exists_unique`,
  `lotus_CIC_structural_equivalence`, `complete_system`. For `complete_system` the reason is
  that a `GodelSystem` decides every proposition.
- **DNE (double-negation elimination):** `lawvere_diag_facts`, `verified_iff_no_obstruction`,
  `the_contradiction`, `signature_axioms_degenerate`.
- **Weak LEM (`¬R ∨ ¬¬R`):** `chi_algebra`, `goal_facts`, `TOPOS_PROVER_MASTER`.
- **LPO:**
  - `has_mass_gap_min` is *equivalent* to LPO.
  - `vanishingUnit_one` implies LPO, and also DNE.
- **WLPO:** `taskEqb_iff`. A Boolean equality test on tasks implies WLPO, so the
  `[DecidableEq Task]` hypothesis of the 11 ARC queue rows is not free.
- **`¬¬ Nonempty GodelSystem`:** the three `TheoryTower` refutations are each equivalent to
  it, and so imply `¬¬ LEM`.

**Findings.**
- `negation_has_gap` and `stratum_basics` are constructive as stated. The step 1
  reclassification of these two rows was too pessimistic.
  - `negation_has_gap`: use a different gap space.
  - `stratum_basics`: the `GodelSystem` record itself decides every `Prop`, since
    `P ↔ encode P = encode True`; this costs only `propext`.
- In `Fredholm.index_changes_by_one`, mathlib's `|·|` on `ℤ` also puts choice into the
  statement, so the counterpart writes it as `-1 ≤ x ∧ x ≤ 1`.
- Three counterparts are only weak forms:
  - `goal_facts` and `TOPOS_PROVER_MASTER` without a hypothesis: even `¬¬ ∃ ¬` would need a
    double-negation shift, so only `¬ goalProved ↔ ¬ ∀` remains (`goal_facts_weak`). The
    `dec-hyp` versions need a decidable `chi` and an explicit list of the tokens.
  - `P_ne_NP_iff`: `¬¬ P_ne_NP ↔ ¬ P_eq_NP` needs `InP` to be stable under `¬¬`.
- `classifier_exists` takes a rule finder as its hypothesis. That hypothesis is not shown to be
  necessary.

**Skipped: analytic, needs B work first (8 rows).** These are not attempted here. They are
listed in the TSV with method `none`.
- `Foundations.CoqCover4.SpaceFromLight.bh_zones`: trichotomy on ℝ.
- `Spectral.SelbergSignedExtremes.alpha_eq_max_filter`: limsup/liminf.
- `Spectral.CIdentityPropDom.U_empty_or_univ`: clopen subsets of ℂ.
- `Spectral.XiProdFactor.xi_hadamard_exists`: Hadamard product.
- `Spectral.XiRmin.rmin_eq_sInf`: `sInf`.
- `Spectral.XiHadamardUncond.xi_hadamard_unconditional_strong`: Hadamard product.
- `Spectral.XiHadamardUncond.xi_hadamard_unconditional_FE`: Hadamard product.
- `Spectral.XiLogDerivUncond.xi_logderiv_const`: limits over ℂ.

## Step 3 (A2) progress

Step 3 (A2: tooling plus Fintype/Finset/ZMod) for all areas, 2026-12-14. Proof-only changes:
statements are the same. Per-row outcomes are in `docs/constructive/step3_A2.tsv` (`decl`,
`outcome`: `fixed`, `reclassified: <class>: <reason>` or `remaining: <reason>`); the triage TSV
is unchanged. Guards were re-recorded with `scripts/refresh_guards.py` over the 50 Audit files
in the reverse import closure of the changed modules; no guard gained an axiom, and every fixed
headline now records `[propext]`, `[Quot.sound]` or `[propext, Quot.sound]`.

**The A2 list.** Recomputed by running `ClassicalTriage` on the 418 group-A rows with an empty
`step1` column and applying the tier rule of `classical_triage.py` (entry-point families within
A1 ∪ {Fintype/Finset/Multiset, ZMod/CharP/CRT}): **118 rows** (the 125 of the original count
minus rows that step 1 fixed as side effects). 56 are A-proof, 62 A-stmt.

| Area | A2 | fixed | reclassified | remaining |
|---|---|---|---|---|
| AIML | 4 | 2 | 2 | 0 |
| ARC | 16 | 15 | 1 | 0 |
| Biology | 5 | 0 | 4 | 1 |
| Category | 2 | 1 | 1 | 0 |
| Complexity | 3 | 2 | 1 | 0 |
| Core | 2 | 1 | 1 | 0 |
| Experiments | 15 | 0 | 15 | 0 |
| Foundations | 2 | 0 | 0 | 2 |
| Geometry | 9 | 8 | 0 | 1 |
| Millennium | 26 | 5 | 20 | 1 |
| Packages | 2 | 1 | 1 | 0 |
| Physics | 2 | 2 | 0 | 0 |
| Spectral | 4 | 2 | 1 | 1 |
| Symbols | 22 | 7 | 15 | 0 |
| Synthesis | 4 | 4 | 0 | 0 |
| **total** | **118** | **50** | **62** | **6** |

**Reclassified (62, all B-stmt in the sense of step 1: the choice is in the statement).** Every
A-stmt row of the A2 list reaches choice from its statement, through a library definition that
cannot change without changing the statement:
- `Finset.range` (its `Nodup` proof is `List.nodup_range`): the `gsum` lemmas and `PLDDT`
  (Experiments 15), `LearningDiamond` ×2, `BioCategory.isoInvariant` (`ordPos`), `BSDHasse`
  `countY_eq`/`countXY_eq`.
- `Finset.univ`/`Fintype.card` over a derived `Fintype` (`ZMod.fintype`, `Fin.fintype`,
  `instFintypeProd`, `Pi.instFintype`, `instFintypeOption`, a TDLean `deriving Fintype`):
  `BSD.ap`/`pointCount` and everything stated with them (`ap11_*`, `ptN_eq`, `cntW_eq`,
  `apZ_eq`, ...), `Symbols.CoqCover10` fibre counts, `Square.prism_fiber_card`,
  `GeneticCode` counts, `Lawvere.bihom_count`, `ThreeSAT.clause_card_seven`,
  `Core.Bridge.card_point`, `Kleisli.carriers_distinct`, `CoqCover62.pyramid_tables`, ...
- `Nat.chineseRemainder` (a subtype whose proof uses choice): `Symbols.Triangle.Composition`
  ×2, `Symbols.CoqCover40` ×2. These would become choice-free if restated with
  `CRTChoiceFree.exists_crt`.
- `Finset.image`, `\` (`Finset.instSDiff`), `×ˢ`, `Finset.Icc` (`LocallyFiniteOrder` on ℕ/ℤ):
  `HigherTables` ×2, `DIM.quorum_honest_overlap`, `BSD.thetaCoeff_eq_finset`,
  `SelfPowerFixedCount.nfix_eq_card_zmod`.

**Remaining (6).**
- `Millennium.BSD.onCurve_iff`: a one-line fix (`ZModChoiceFree.natCast_eq_natCast_iff'`), not
  applied because `Millennium/BSDHasse` has 128 downstream modules (BSD/RVZ bridges) to rebuild.
- `Spectral.CEisensteinInertFermat.freshman_eis`: needs a choice-free binomial theorem in a
  commutative ring (mathlib's `add_pow`, `add_pow_prime_eq'` sum over `Finset.range`).
- `Biology.BioCategory.signFlip_not_iso`: its proof counts `ordPos`, a `Finset.range` filter; a
  `List.countP` count and its invariance under isomorphisms would be needed.
- `Foundations.Tables.not_injective_of_finite_hash`, `Geometry.CoqCover11.not_injective_of_infinite`
  (generic `[Infinite α] [Finite β]`) and `Foundations.Diagonal.not_surjective_to_prod_self`
  (generic `[Fintype X]` without `DecidableEq`): constructively true (the conclusion is a
  negation), but they need a `¬¬` argument that a type injecting into `Fin n` is finite.

**New modules.**
- `Core/ListDecideFun`: `Enum` instances for `Bool`, `Option α` and `Fin n → α` (built with
  `Fin.cons`), for `decide` over colourings and assignments (`ThreeSAT.fano_not_two_colourable`,
  `SAT3.instDecidableSatisfiable`).
- `Core/PigeonholeChoiceFree`: pigeonhole on `ℕ` by induction with core bounded search
  (`exists_lt_eq_of_lt`, the surjective form `not_forall_exists_lt`,
  `lt_of_forall_exists_lt`, and `exists_lt_eq_of_finite` for maps `ℕ → β` with `[Finite β]`).
- `NumberTheory/CRTChoiceFree`: `exists_crt`, a CRT solution `t < m n` from the Bézout
  coefficients (`Nat.gcd_eq_gcd_ab`) and core `Int` lemmas.
- Guards for the three: `Audit/ConstructiveA2.lean` (6 results, `[propext, Quot.sound]`).

**New patterns** (in addition to step 1's):
- `LawfulBEq (Fin n)` found by instance search is `Std.LawfulBEqOrd.lawfulBEq` (through mathlib's
  `Fin.instLinearOrder`) and uses choice. It is behind `beq_iff_eq` on `Fin`/products and
  `List` membership in `decide`. `attribute [local instance high] instLawfulBEq` (core's
  instance for `instBEqOfDecidableEq`) fixes it, file-wide.
- `decide` on `∀ s ∈ l, P s` with `s` of a finite type is decided through `Fintype` (the
  bounded quantifier is a `∀` over the type). Use the `ListDecide` section there too.
- `DecidableEq (Fin n → ℤ)` defaults to the `Fintype` one; a private high-priority instance via
  `decidable_of_iff` and `ListDecide.decForall` (coordinatewise) removes it (`OctonionTable`).
- `Function.Bijective` by `decide`, `fin_cases`, `revert x; decide` over `ZMod n` with mathlib's
  `ZMod.fintype`: write the cases out (`rcases n with _ | _ | ...`, `| some ⟨0, _⟩ => rfl`) or use
  `ZModChoiceFree`'s `Enum (ZMod (n + 1))`.
- `Finite (Fin n)` resolves to `Finite.of_fintype` (choice); `Finite.intro (Equiv.refl _)` as a
  local instance is clean, and so is `Finite.intro BitVec.equivFin.toEquiv`.
- Leaking library lemmas: `Nat.modEq_iff_dvd'` (use `ZModChoiceFree.modEq_iff_dvd_sub`),
  `Nat.chineseRemainder`, `Nat.div_lt_of_lt_mul`, `Multiset.filter_add_not`,
  `Finset.card_union_add_card_inter`, `Finset.union_subset`, `∪` on `Finset` itself
  (`Finset.instUnion`), `Finset.erase`, `Finset.image`, `Finset.card_image_of_injOn`,
  `Finset.card_le_card_of_injOn`. Clean: `Finset.filter`, `∩`, `Finset.card_le_card`,
  `Finset.mem_filter`, `Finset.ext`, `Nat.gcd_eq_gcd_ab`, the `Int.emod` lemmas,
  `List.filter_cons_of_pos/neg`, `List.cons.inj`.
- Counting with `Finset`: split by `filter` instead of `∪`/`\`, and prove the length identity
  on the underlying list (`rintro ⟨⟨l⟩, _⟩`) (`DIM.quorum_intersection`).
- A `Decidable` instance proved by `decidable_of_iff _ h` over a `Fintype`-decided `∃` can be
  rebuilt with `@decidable_of_iff _ _ h (ListDecide.decExists _)` (`SAT3`); the instance's type
  is unchanged.

## Step 4 (finite counting)

Step 4, 2026-12-14. The 62 rows that step 3 reclassified `B-stmt` (their *statements* reach
`Classical.choice` through `Finset.range`, `Finset.univ`/`Fintype.card` over derived instances,
`Finset.image`, `\`, `×ˢ`, `Finset.Icc` or `Nat.chineseRemainder`) now each have a constructive
counterpart, stated with a new Mathlib-free counting library. As in step 2, no original was
edited, renamed or removed; per-row records are in `docs/constructive/step4_count.tsv`
(`original`, `counterpart`, `bridge`, `notes`).

**The core library** (L0; `scripts/check_core.py` lists all four modules as clean, no Mathlib in
their import closure; every declaration within `[propext, Quot.sound]`):
- `Core/FiniteList`: list-level facts re-proved by induction, because several core `List` lemmas
  use choice (`List.nodup_range`, `List.pairwise_lt_range`, `List.length_erase_of_mem`,
  `List.mem_erase_of_ne`): duplicate-freeness of `range`, `range'`, `finRange`, `map`,
  `append`, `flatMap`; injective counting `length_le_length_of_injOn`; filter counts
  (complement, inclusion–exclusion, monotonicity, positivity); list sums over a `SumLaws` type
  (`Nat`, `Int`, or any type given the three laws), with `eq_single`/`eq_add_of_two` and the
  `ℤ` order lemmas.
- `Core/FiniteEnum`: `Enumeration α` (a duplicate-free complete list, as data) with instances
  for `Fin n`, `Unit`, `Bool`, `×`, `⊕`, `Option`, subtypes by a decidable predicate, and
  `α → β` for `[DecidableEq α]` (maps built by updating partial maps over `elems α`);
  `card`, `count`, `sum`; `card_prod/sum/option/pi/subtype`, `count_add_count_not`,
  `count_or_add_count_and`, `count_le_count_of_injOn`, `card_le_card_of_injective`,
  `count_eq_count_of_bijection`, `count_eq_length`, `count_prod`, `sum_prod`, `sum_ite_one`;
  `decForall`/`decExists`/`decEqPi` (opt-in instances) and `toEnum` for `ListDecide`.
- `Core/FiniteRange`: `sumRange`, `countRange`, `Ico`/`Icc`/`sumIco`/`sumIcc`/`countIcc` on
  `ℕ`, `IccInt`/`sumIccInt` on `ℤ`; `sumRange_succ`, `sumRange_add`, `sumIco_split`,
  `sumRange_split`, `sumRange_eq_single`, `sumRange_eq_add_of_two`, `sum_fin_eq_sumRange`;
  `findBelow` (bounded search) with its specification.
- `Core/CountingFinite`: the points of a `Collection` are enumerated and `card = count`
  (counterpart of `Core.Bridge.card_point`, itself Mathlib-free).

Not done: a binomial theorem over `ℤ` (it would need a core `choose` and Pascal's rule on
`sumRange`; left for later).

**The bridge** (L4, `Core/FiniteBridge`, imports Mathlib, guarded with `Classical.choice`):
`card_eq_fintype_card`, `count_eq_card_filter`, `sum_eq_finset_sum` (for any `Fintype`
instance), `sumRange_eq_sum_range`, `countRange_eq_card_filter_range`,
`countIcc_eq_card_filter_Icc`, `sumIcc_eq_sum_Icc`, `sumIccInt_eq_sum_Icc`, and
`finset_card_eq_length`/`finset_sum_eq_list_sum` for a `Finset` with the members of a
duplicate-free list. `NumberTheory/ZModEnumeration` gives `Enumeration (ZMod p)` for
`[NeZero p]` (choice-free, through `ZModChoiceFree`) with `sum_zmod_eq_sumRange`.

**Counterparts.** One module per area, `TDLean/<Area>/ConstructiveCount.lean` (AIML, ARC,
Biology, Category, Complexity, Core, Experiments, Millennium, Packages, Spectral, Symbols).
Each row has a `…_constructive` counterpart within `[propext, Quot.sound]` and an
`…_of_constructive` lemma that recovers the original statement through the bridge (these use
choice, as the originals do).

| Area | rows | how |
|---|---|---|
| AIML | 2 | `countRange` over `List.range 6` |
| ARC | 1 | core `card` of `Unit × Unit`, `Option Unit` |
| Biology | 4 | codon counts over the `Nucleotide³` enumeration; `isoInvariant` by injective counting on `ordCount` |
| Category | 1 | enumeration of `TVal → TVal` |
| Complexity | 1 | enumeration of `Fin 3 → Bool` |
| Core | 1 | `card_point_constructive` (Mathlib-free module) |
| Experiments | 15 | `gsum` = `sumRange`; `radiusC`, `stabilityC`, `IsOrderedC`, `specC` with `Int.natAbs` for `\|·\|` |
| Millennium | 20 | `pointCountC`/`apC`/`apkC`/`shortCountC`/`cntZC` with the core count over `ZMod p`; `CF.cntW`/`CF.apZ`/`CF.apkZ` equal them choice-free; theta coefficients as an iterated `sumIccInt` |
| Packages | 1 | quorums as duplicate-free lists, explicit honest witness |
| Spectral | 1 | `countIcc` |
| Symbols | 15 | fibre counts over the `ZMod 2` enumeration; symbol-type enumerations; list image sums; CRT by `reconstructC` (`findBelow` + `CRTChoiceFree.exists_crt`) |
| **total** | **62** | |

The four `Nat.chineseRemainder` rows (`Triangle.Composition.crt_correctness`,
`COMPOSITION_IS_CRT`, `CoqCover40.composition_conjuncts`, `axis_projection_invertible`) are
stated for `reconstructC`/`composeLearnersC`; `reconstruct_eq_reconstructC` shows that the two
agree on coprime moduli and reduced residues.

**Statement changes in counterparts.** Primality hypotheses in the BSD counterparts
(`ap_sq_le_cf`, `ap_W17'`, `ap_W41'`, `ap_W800'`) are `EuclidLoop.IsPrime p`, as in the `CF`
theorems they come from (`Nat.Prime` is linked by the classical `EuclidBridge.isPrime_iff`).
`PLDDT` uses `Int.natAbs` for `|·|`. `quorum_honest_overlap` and `sum_image_involution` are
over duplicate-free lists instead of `Finset`. `thetaCoeff_eq_finset` is an iterated interval sum
instead of a sum over `Icc ×ˢ Icc`. Everything else is the original statement with the core
`count`/`card`/`sum` in place of mathlib's.

**Guards.** `Audit/CoreFinite.lean` (core library), `Audit/CoreFiniteBridge.lean` (bridge,
`ZModEnumeration`), `Audit/ConstructiveCount.lean` (counterparts and bridges).

**New patterns.**
- To count over a finite inductive type, give `Enumeration.ofList [..] (by decide)
  (fun x => by cases x <;> decide)` and use `attribute [local instance high]
  TDLean.Core.Finite.decForall` for `∀` inside the counted predicate.
- Equality of maps out of an enumerated type: `TDLean.Core.Finite.decEqPi` as a local instance
  (mathlib's `DecidableEq (Fin n → β)` goes through `Fintype`).
- A bridge whose `Finset.filter` carries a different `Decidable` instance than the core count:
  `(count_congr fun _ => Iff.rfl).trans h`.
- `(u : ZMod p) = 0 ↔ (p : ℤ) ∣ u` without choice: `Millennium.ConstructiveCount.intCast_eq_zero_iff`.
- With the analysis imports, `Zero ℤ` is found through `Int.instNormedCommRing` (choice), so
  a statement with `sumRange`/`sumIccInt` over `ℤ` leaks it; a section-local
  `instance (priority := high) : Zero ℤ := ⟨(0 : ℤ)⟩` fixes it (bridge with `exact`, not `rw`).
- `rw` that closes an `≤` goal by `rfl` uses mathlib's `le_refl` through `instLatticeInt`
  (choice); finish with `Int.le_of_eq`/`Nat.le_of_eq` instead.
- A two-step recursion (`| k + 2 => … f 1 … f (k + 1) … f k`) compiles to well-founded
  recursion whose decreasing proofs use choice, and so does a theorem proved by the same
  pattern; recurse on pairs (`apkPairC`) and induct on a conjunction.
- Several core `List` lemmas use choice (`List.nodup_range` and friends; see `Core/FiniteList`),
  and `omega` closing an `↔` does too: split the `↔` and call `omega` on each side.

## Step 5 (A3 rationals)

Step 5, 2026-12-17. Core `Rat` arithmetic uses choice (`Rat.normalize`, hence `Rat.add`, `mul`,
`sub`, `div`, and the order lemmas `Rat.le_refl`, `le_trans`, `le_total`, …), so every A3 row
whose statement mentions a rational literal or a sum/product of rationals keeps
`Classical.choice` whatever its proof. The design decision of plan item 4 went to a new
choice-free normalised rational type rather than a restatement over `Constructive.Q`: the
new type has the same fields as core `Rat`, so `toRat`/`ofRat` are field copies and the
bridges are cheap. As in steps 2 and 4, no original was edited, renamed or removed; per-row
records are in `docs/constructive/step5_A3.tsv` (`decl`, `outcome`, `new_decl`, `note`).

**The type** (L0, `Core/QRat`, imports only `Core/Ring`; `scripts/check_core.py` lists it as
clean; all 259 declarations within `[propext, Quot.sound]` — 31 use no axiom, about 40 only
`propext`). `QRat` is `num : ℤ`, `den : ℕ`, `den_nz`, `reduced : num.natAbs.Coprime den`,
with derived `DecidableEq`. Every operation goes through an unreduced fraction layer
(`QRat.Frac`, cross-multiplication relation `Frac.R`) and a choice-free `normalize`
(`Nat.gcd` lemmas from core; `Int.natAbs_ediv`, which uses choice, is re-proved as
`natAbs_ediv_of_dvd`). `norm` respects `R`, so each law reduces to an integer identity closed
by `iring`. Contents: field operations (`+ − * ⁻¹ /`, `^ ℕ`, `abs`, `max`, `min`, `floor`,
`ceil`), the commutative-ring and field laws, decidable `≤`/`<` (cross-multiplication) with the
linear-order and ordered-field lemmas, `abs` (triangle inequality, `abs_mul`), casts from `ℕ`
and `ℤ` (additive, multiplicative, order-reflecting), Archimedean lemmas (`exists_nat_gt`,
`exists_nat_one_div_lt`), and the tactic `qring` (unfold to fractions, cross-multiply, `iring`)
for rational identities with variables. Closed facts are decided by the kernel (`decide`);
`#eval` prints `5/6`.

**The bridge** (L4, `NumberTheory/QRatBridge`, imports Mathlib; guarded with
`Classical.choice`): `toRat`, `ofRat` (mutually inverse by `rfl`), `toRat_injective`,
`ringEquiv : QRat ≃+* ℚ`, `orderIso : QRat ≃o ℚ`, `simp` lemmas `toRat_add/mul/neg/sub/inv/div/pow/
abs/max/min/le/lt/intCast/natCast/ofNat`, `toRat_floor` and the `ofRat_*` counterparts, and the
tactic `qrat_transfer h` (moves a `QRat` hypothesis to `ℚ` and closes the goal).

**Counterparts.** One module per area, `TDLean/<Area>/ConstructiveQ.lean` (AIML, ARC,
Biology, Complexity, Foundations, Geometry, Millennium, NumberTheory, Packages, Symbols). Each
row has a `…_constructive` counterpart within `[propext, Quot.sound]` and an
`…_of_constructive` lemma that recovers the original statement through the bridge (these use
choice, as the originals do). The definitions the statements use (`Depth`, `tower`,
`Q_midpoint`, `bisect`, `OnGrid`, `IsDyadic`, `identifyTarget`, …) are restated over `QRat`
with `…Q` names, and an `…_ofQ`/`…_ofRat` lemma shows that the original is the image of the
restated one.

| Area | rows | outcome | how |
|---|---|---|---|
| AIML | 5 | counterpart + bridge | literals by `decide`; `max` bound; `OnGridQ` (identity by `qring` after `T·T⁻¹ = 1`; the negative row compares denominators); Archimedean |
| ARC | 1 | counterpart + bridge | `coordsQ`, `Pairwise` by `decide`; `List.pairwise_map` |
| Biology | 2 | counterpart + bridge | `identifyTarget` compares with `(1/2 : ℚ)`, which is `Rat.div`; `runPipelineQ` is the same code over `QRat` |
| Complexity | 3 | counterpart + bridge | `DepthQ`, `discPointQ`, `InEffectZoneQ`; `TowerConstruction` conjuncts were already axiom-free |
| Foundations | 4 | counterpart + bridge | `revealsAssumptionQ` |
| Geometry | 16 | counterpart + bridge | tower depths, diamond reflections, chart bounds, `MC.classify` (bridge `classify_ofQ`), tower charts |
| Millennium | 1 | counterpart + bridge | `eulerZeta_facts` |
| NumberTheory | 25 | 23 counterpart + bridge, 2 re-proved | `QInterval.v`; `BinarySearchOfMath.v` (dyadic intervals by `qring`); IEEE rows; `one_tenth_not_dyadic` (`5 ∤ 2^n`). `q_interval_equiv`/`q_interval_eq` only use core `Rat`'s order, which is choice-free: re-proved with `Rat.not_le`, same statement |
| Packages | 2 | 1 counterpart + bridge, 1 re-proved | `triple_depths` over `DepthQ`/`towerQ`/`TripleQ`; `zone_partition` re-proved with the decidable order and `Rat.not_le` |
| Symbols | 11 | counterpart + bridge | half-step and reflection facts over `QRat` |
| Millennium (`BSD.W32_model`) | 1 | skipped | statement about Mathlib `WeierstrassCurve ℚ` (`IsModelOf`, `baseChange`); needs elliptic curves over `QRat` |
| Spectral (interval certificates) | 14 | skipped | `IntervalGint`, `FirstZero*`, `ZetaCertHalf2`, `ThetaEnclose`, `ThirdZeroCheap`, `FourthZero`: kernel-checked interval certificates over `ℚ` with `ℚ → ℝ` casts; needs the interval library ported to `QRat` |
| Spectral (`ZMod p` proofs) | 9 | skipped | `CEisenstein*`, `SelfPowerFixedCount`: the choice comes from the `ZMod p` field (`field_simp`, inverses), not from `ℚ`; a rational type does not help |
| **total** | **93** | 67 counterpart + bridge, 3 re-proved, 23 skipped | |

`ieee_add_not_associative` is proved by contradiction in the original. Its counterpart finds the
witness: with `e = fl (1/10) − 1/10` and `N = e.den`, only the `2N` instances
`(0, 1/10, k·e − 1/10)` and `(k·e, 0, 0)`, `k < N`, matter; their equalities are decidable, so
either one fails (a witness) or `fl` is `e`-periodic on `0, e, …, N·e = e.num`, which
contradicts `fl (e.num) = e.num ≠ 0 = fl 0`.

**Guards.** `Audit/CoreQRat.lean` (the type: `#eval` and `decide` tests, `qring` examples, 259
guards), `Audit/CoreQRatBridge.lean` (bridge), `Audit/ConstructiveQ.lean` (counterparts,
restated definitions and bridges).

**New patterns.**
- A `QRat` literal is `OfNat.ofNat n` (`ofInt n`); `simp` lemmas about it need `no_index`
  (`toRat_ofNat`, `ofRat_ofNat`, `ofNat_num`).
- Mathlib's `simp` turns `1 / 2` into `2⁻¹`; to move `1/2` across the bridge rewrite with
  `ofRat_div, ofRat_one, ofRat_ofNat` instead.
- `decide` needs a `Decidable` instance: a predicate defined with `def` has none, so `show`
  the unfolded form (e.g. `(1/2 : QRat) = 1 - 1/2`), and give restated structures
  `deriving DecidableEq`.
- A `match` over `Fin n` with `(key _ _ (by decide) …)` inside fails ("expected type must not
  contain free variables"): prove the closed inequalities as `have`s before the `match`.
- Two definitions that differ only in their `if` condition (`runPipeline`/`runPipelineQ`)
  compile to different `match` auxiliaries; after rewriting the condition,
  `generalize … = t; cases t <;> rfl`.

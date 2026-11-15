# Audit stage E: hygiene (2026-11-15)

Plan: `docs/audit_plan.md`, stage E. Input: the proof database `lean/.lake/proofdb/proofdb.sqlite` (commit
`7d7888f`, validated: 23,038 of 23,038 guards agree), the sources at `3bd5cca`, the `.olean` files under
`lean/.lake/build/lib/lean/TDLean/`, and the build logs under `/home/dev/pureport/`. Nothing was built and no
file other than this one was changed. Hygiene findings do not touch the trust base: **nothing below affects a
headline claim.**

## Summary

| # | Finding | Size | Proposed action | Value / effort |
|---|---|---|---|---|
| E4.1 | The W758/W759 tile covers (`CxBand<n>`, `CxBand<n>T<k>`, `CxBandZ*`, `CxPoleZ*`) are superseded by W760 for the same boxes, and 87 of their 141 tile modules are **the same file under another box number** | 180 modules, 205,862 constants, **8.40 GB of 25.9 GB `.olean`**, about 11.5 h of logged module time | retire from the default build (keep in git history; keep the measured numbers in `rh_status.md` §6.1 with "modules retired at commit …") | very high / low |
| E1.1 | The proof database's statement hashes are **32-bit**, not 64-bit as the README says; 22 of the 937 "duplicate" groups are hash collisions between different statements | 22 groups | fix the README; use a wider hash in `Extract.lean` (e.g. mix `Expr.hash` with a second structural hash, or SHA-256 of a printed form) | high (correctness of the tool) / low |
| E5 | Stale documents: `lean/README.md` (opening describes the 2025 mathlib scaffold, says green build = tier L1 *with* `Classical.choice`), `rh_routes.md` ("every result in this repository is consistent with a zero at 0.6 + 100i"), `PLAN308.md` table (families marked "to do" that are done), `Zeta/CriticalLine.lean` and `Zeta/RayIdentity.lean` (functional equation "not proved"/"unbuilt", it is), `docs/README.md` (date, no audit docs) | 21 statements | one-line fixes listed in section 5 | high / low |
| E1.2 | Real duplicate theorems: 915 groups, 1,430 theorems beyond the first of each group, two thirds of them small ring identities re-proved under local names | 0.3 % of the 489,217 tower theorems; 696 modules touched | do not consolidate wholesale; delete the byte-identical table `PureReal/CFar344Tab` (108 duplicates in one file) and add shared `CxAlg`/`CAlg` lemma modules for new code | low–medium / medium |
| E6 | 12 committed generators need files outside the repository (`/home/dev/pureport/gen/conv_em.py`, `wipC/pc.sh`, `work/compile.lock`, `rsswatch.sh`, `FULLBUILD`, output dirs), and 10 hard-code `/shared/repos/theory` | 12 + 2 scripts | move `conv_em.py`, `pc.sh`, `rsswatch.sh` into `lean/scripts/`, make paths relative to the script, outputs to an argument | high (stage D) / low |
| E2 | Every tower module is reachable from some guard; from the identifiers cited in `rh_status.md` only 62 % of Constructive and 34 % of PureReal constants are reachable. The unreachable rest is measurement families, the paused 308 port, and about 75 small modules of superseded routes | 1,217 tower modules | label, do not delete (except E4.1); one uncompiled file `Omega/Schonhage.lean`; 274 mathlib-area modules have no guard and no citation | medium / low |
| E3 | Name hazards: theorem `Spectral.SpectralTripleRH_closed.RIEMANN_HYPOTHESIS` (vacuous, guarded in `Audit.lean`); four unrelated `RiemannHypothesis` definitions; 130 + 87 lemmas in shadow namespaces `Cx.R`/`Cx.Q`/`C.R`/`C.Q`; 33 root/`Cx` and 7 root/`C` same-name pairs with different statements; 42 case-only name pairs | — | rename the vacuous theorem; say in `rh_status.md` §3 which `RiemannHypothesis` is meant and that the others are not linked | medium / low |

Numbers behind the build-cost claims are in section 4. Methods, at the end.

---

## 1. Duplicate theorems

### 1.1 Method, and a defect in the hash

Theorems of the three towers (Constructive, PureReal, Factor) grouped by `type_hash`, excluding generated
names (`._`, `.eq_`, `.proof_`, `.injEq`, `congr_simp`, `.match_`): 489,217 theorems, **937 groups with 1,452
theorems beyond the first**. For every member the statement was then read from the source (the text between
`theorem NAME` and `:=`).

**The statement hash is 32 bits wide.** The stored values are all below 2^32 (for example
`Cx.Pw_hasDeriv` and `Cx.tc11125_119` both have `type_hash = 3064917734`). Lean's `Expr.hash` returns a
`UInt64` but carries only the 32-bit hash kept in `Expr.Data`; `fullHash` mixes 64-bit values only for numerals
`≥ 2^64`. `lean/scripts/proofdb/README.md` ("64-bit structural `Expr.hash`") and the comment at
`Extract.lean:15` are therefore wrong. With 489,217 theorems the birthday bound predicts about 28 colliding
pairs; the comparison of the statements found **22 collision groups** (22 theorems), all between different
statements, for example:

| collision | statements |
|---|---|
| `Cx.Pw_hasDeriv` / `Cx.tc11125_119` | `HasDerivOnD (Ball S) …` vs `tchk (invSucc 1) t11125 119 … = true` |
| `PPZH2015.tc_335` / `Cx.expE_low` | a term check vs `R.Le (R.ofQ (invSucc 3)) (norm (exp …))` |
| `PZE308P33.tk_507` / `Cx.zline130_box` | `TC.TermOK …` vs `InZB (zLine …) zb130` |
| `PPZH1785.tc_177` / `PPZH21425.tc_374` | the same text, but `tau`, `ds`, `bs` are different constants of two modules |

Consequences: the `dupes` query over-reports slightly; the earlier figures in `docs/audit_2026-11.md` finding 4
(523 and 392 groups) include such collisions. For change detection (`tree_hash`, `diff`) a change that keeps
a 32-bit statement or body hash would go unnoticed; the chance per change is 2^-32, so the risk is small, but the
README should say so. **Fix:** in `Extract.lean`, hash a printed or serialised form with SHA-256, or combine
`Expr.hash` with a second, independent structural hash; then rebuild the database.

### 1.2 Real duplicates: counts

After removing the collisions: **915 groups, 1,430 theorems beyond the first** (Constructive 514 groups / 870;
PureReal 388 / 540; Factor 2 / 2; cross-tower 11 / 18). For 373 groups the source statements are identical
character for character; the rest differ only in binder names or parenthesisation. A random sample of 16
groups was checked by hand; all are genuinely the same statement (examples below).

| class | groups | theorems beyond first | what they are |
|---|---|---|---|
| (a) small algebraic identities and basic facts re-proved under local names | 534 | 964 | `Eqv ((a + b) + -(a + c)) (b + -c)` under 20 names in 20 modules; `R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b))` as `ofQ_sqR'`, `fq_mul`, `ofQ_mulE`; `Q.Eqv (-(-a)) a` as `qneg_neg2`, `neg_neg_q` |
| (b) the same lemma in two towers | 11 | 18 | only statements over `Nat` can coincide across towers (the towers have different `Q`, `R`): `Factor.Pure.pow_add'` = `PureReal.C.npow_add`, `Cx.ex_of_not_all` = `C.ex_of_not_all` |
| (c) generated certificate pieces | 156 | 156 | 108 in `PureReal/CFar308Tab` vs `PureReal/CFar344Tab`: **the two files are identical except for the number 308/344** (both 46,705 bytes, `diff` after `s/344/308/` is empty); the far table does not depend on the height. The rest: identical numeric re-statements such as `x_re11`/`x_re12` |
| (d) other | 214 | 292 | 129 small order/norm facts (`Q.Le 0 x` from `0 < x.num`, triangle steps); 14 congruence lemmas (`inv_respects`/`inv_resp`, even in the same module `PureReal/CZetaMisc`); 21 pairs `band_tilesN`/`band_tilesSN`, `rhTest_tilesN`/`rhTest_tilesSN` in `CxBandN` vs `CxBandSN` (the same box proved twice, see 4.2); `CSideBox308` vs `CSideBoxL` (4); aliases: `Cx.xid_rho15_lb := rho15_simple` (a cited headline re-exported under a second name), `Cx.sbox_hX`/`sbox_norm` |

Nothing surprising in the sense of risk. Two items worth a look: the alias `xid_rho15_lb` of the cited theorem
`rho15_simple` (harmless, but two names for one headline), and the 22 groups with two members **in the same
module** (e.g. 14 copies of one subtraction identity inside PureReal's `C` namespace across 13 modules, and
`cj_inv`/`inv_conj` both in `CZetaConj308`).

Largest groups (theorems in group, modules):

| statement shape | names (first few) | size |
|---|---|---|
| `a + b + -b ≈ a` style subtraction cancel (Constructive) | `cx_sub_alg`, `zh_alg`, `csub_alg`, `addsub_alg`, `addneg_cancel`, `uh_alg` | 20 in 20 modules |
| the same (PureReal) | `csub_alg`, `d2sh_alg`, `addsub_alg`, `uh_alg`, `sub_top_alg` | 14 in 13 modules |
| `x*y - x*z ≈ x*(y - z)` | `tl_diff`, `ip_ps_alg`, `scale_sub_alg`, `dsubw_alg`, `cmul_sub_alg` | 12 |
| 4-term rearrangement | `tl_add_sub`, `ds_alg`, `ab4_alg`, `sub4_alg`, `stk_alg` | 12 |
| associativity | `ke_alg`, `bc_assoc2`, `geo_ring1.mul_assoc'`, `fe_assoc_alg`, `mul_assoc3` | 12 |
| splitting `a - c ≈ (a - b) + (b - c)` | `split_yx`, `tay_split_alg`, `split_rep_alg`, `ab_alg`, `ghL_alg` | 12 |
| `1 * z ≈ z` | `one_mul_alg`, `bl_1m`, `efone_alg`, `emt_b1`, `one_mul_eqv`, `lf_1m` | 10 |

The port itself duplicates far more than any of this, by design: 7,551 Constructive names have a PureReal twin
(`Cx.X` ↔ `C.X`), 5,763 of them theorems from 332 Constructive modules. The hashes cannot see these (different
types), and they are not a hygiene problem.

### 1.3 What consolidation would save

- Removing every duplicate: 1,430 theorems (0.3 % of tower theorems), edits in **696 modules** (499
  Constructive, 189 PureReal, 8 Factor). The removed lemmas are one-liners (`ring`-tactic proofs); the build-time
  gain is negligible and the churn would invalidate the database's tree hashes and many guards' modules.
- The top 50 groups of class (a) cover 314 of the 964 class-(a) duplicates. A shared module of about 50 named
  identities per tower (`CxAlg`, `CAlg`) would stop the growth; existing uses need not move.
- One cheap, clean win: drop `PureReal/CFar344Tab` (144 theorems, 360 constants) and let `CFar344` use the
  lemmas of `CFar308Tab` (rename the table to a height-free name). One module and its guards change.

**Recommendation:** no bulk consolidation. Do the `CFar344Tab` merge, add the shared identity modules for new
code, and fix the hash (1.1) before using `dupes` again.

---

## 2. Unreachable code

### 2.1 Method

Reachability over the `edges` table restricted to TDLean constants (11.6 M edges), from two seed sets:
(G) all 23,038 guarded names; (C) the 174 identifiers of `docs/rh_status.md` that resolve to constants (claims
table), plus `Cx.RiemannHypothesis`, `RiemannHypothesisU`, `RiemannHypothesisUD`, which `rh_status.md` cites
but the claims resolver misses (it only resolves suffixes of *guarded* names, so unguarded definitions stay
unresolved; worth fixing in `build_db.py`).

### 2.2 Results

| area | modules | unreachable from guards (G) | unreachable from cited claims (C) |
|---|---|---|---|
| Constructive | 2,622 | **0** | 612 modules, 322,302 constants (of 864,152; 62 % reachable) |
| PureReal | 988 | **0** | 601 modules, 193,809 constants (of 294,657; 34 % reachable) |
| Factor | 21 | 0 | 4 modules, 240 constants |
| Spectral (mathlib) | 989 | 224 modules, 8,331 constants | all |
| NumberTheory (mathlib) | 23 | 17 modules, 1,667 constants | 22 |
| other mathlib areas (IO, Inference, Omega, Operator, Float, …) | 81 | 33 modules, 1,013 constants | all |

Guards cover every module of the three towers, so reachability from guards cannot separate live from dead code
there. The informative cut is (C). One source file is not compiled at all: `lean/TDLean/Omega/Schonhage.lean`
(216 lines, "NOT imported by TDLean.lean" in its header, commit `f2baaf3`); its theorem `omega_lt_schonhage` is
therefore unchecked by any build.

### 2.3 What the unreachable tower code is (read from module headers)

Constructive, unreachable from the cited claims:

| category | modules | constants | `.olean` | logged time | status |
|---|---|---|---|---|---|
| W758/W759 tile covers: `CxBand0–22`, `CxBand*T*`, `CxBandZ*`, `CxPoleZ*`, `CxRHTile*` | 182 | 206,029 | 8.40 GB | 11.5 h | measurement, **superseded** by W760 for boxes 0–31 (`rh_status.md` §6.1 rows W758, W759); `CxRHTile`, `CxRHTile4` (167 constants) are infrastructure that the W762/W763 covers import |
| W760 shared-expansion covers: `CxBandS0–31`, `CxZExp*m*_*` | 150 | 62,181 | 0.09 GB | 7.1 h | measurement kept on purpose (§6.1 row W760) |
| W762/W763 strip covers: `CxBandC*`, `CxZExpD*`, `CxRHStrip` | 205 | 51,396 | 1.64 GB | 4.8 h | measurement kept on purpose (§6.1 rows W762, W763) |
| Turing constants and side bounds not used by `count_exact_W308` (W611–W738): `CxTuringLogT/Far/At/Dec/Bound`, `CxZetaLogJ` (478), `CxZetaJensen(B)`, `CxLogIntBd`, `CxFELeft*`, `CxEM(Bits/Half/Holo)`, `CxZetaEHolo(R)`, Poisson–Jensen (`CxPJ*`, `CxBlaschkeLow`, `CxSchwarzD`, `CxOuterInt`, `CxSegPoisson`), `CxZSide*`, `CxZNum`, `CxZDomH`, `CxPhiBd`, `CxLogScale`, `CxThetaLink`, `CxIntMono`, `CxSideSplitL`, … | 46 | 1,824 | 0.05 GB | 0.1 h | constant-ledger history: real theorems (Turing's criterion with sharper constants), not on the path of the cited count. Keep; cite in the constant ledger |
| earlier routes and uncited tools: Newman pieces (`CxNewmanBd/Bound/Kernel/Split`), theta windows `CxWindow`, `CxWindow14`, `CxWindow25` (W282), `CxTuring` + `CxZeroBrackets` + `CxGram647` (W594–W595 discrete Turing, superseded by the theoretical route), `CxEFSharpPsi` (header: "replaced"), `CxPrimorial` (Nicolas's criterion), `CxNTUncond`, `CxNTLogT`, `CxPrimePowers`, `CxXiDerivLow` (data for Conjecture A2), `Continuous`, `ExpInj`, `CxTrig`, `CxWeier`, `CxTailSum/Term`, `CxTruncBound`, `CxThetaHolo`, `CxThetaMom`, `CxJensenCount`, `CxCIFHolo`, `CxGamRealLow`, `CxEFBlocks2` | 29 | 872 | 0.02 GB | 0.1 h | mixed: `CxEFSharpPsi`, `CxTuring`/`CxGram647`/`CxZeroBrackets`, `CxWindow*` are abandoned or superseded experiments; `CxPrimorial`, `Continuous`, `CxXiDerivLow` are results kept on purpose but not cited |

PureReal, unreachable from the cited claims (only `rh_upto_15`/`rho15_simple` are cited for PureReal):

| category | modules | constants | `.olean` | logged time | status |
|---|---|---|---|---|---|
| 308-port certificate families: `PZH*` (197 of 201), `ZE344P*`/`ZE344P*D`, `ZE344fP0`, `PPH*` (201), `CSide*P*`, `CFar*P*`, `CFar344Tab` | 559 | 192,598 | 3.86 GB | 18.1 h | the paused port (PLAN308), kept on purpose |
| 308-port analytic modules (`C*308`, `CSide344`, `CFar344`, `ZLine344`) | 32 | 918 | 0.01 GB | — | the paused port, kept on purpose |
| bridges and side results: `Bridge`, `OneBridge`, `UncountableBridge`, `Uncountable`, `One`, `SignClosed`, `LogBits`, `LogNatural` | 8 | 270 | — | — | results kept on purpose ("three ones", Cantor, sign variation) |
| `RingBench`, `CThetaMom` | 2 | 23 | — | — | `RingBench` is a benchmark (header); candidate to leave the default build |

Factor: `PureStage`, `Flow`, `PureFlow`, `PureRatBridge` (240 constants) — the factor-graph results, kept on
purpose, not cited in `rh_status.md`.

Mathlib areas with no guard and no citation: the largest are `Spectral.FanoSelfAdjoint` (326),
`TriadicSpectral` (229), `SpectralEvent` (210), `KroneckerSelfAdjoint` (190), `CichonPoset` (183),
`NumberTheory.TriadicPrimes` (232), `DirectedAdic` (209), `PadicCollapse` (191), `IO.HongKung` (191). These are
the Rocq cross-verification and exploration areas; they are outside the three towers and outside the RH claims.

**Proposed actions:** (1) retire the W758/W759 family from the default build, except the shared infrastructure `CxRHTile`, `CxRHTile4` (section 4.2); (2) add one line to
the header of each superseded module ("superseded by …, not used by any cited result") — about 15 modules;
(3) keep the rest, and let `rh_status.md` §11 say that the cited claims reach 62 % of the Constructive tower and
that the rest is measurement, the paused port, and history; (4) either import `Omega/Schonhage.lean` or move it
out of `TDLean/`.

---

## 3. Name collisions and near-duplicates

Full names cannot collide (everything is imported together), so the hazards are short names that resolve
differently depending on `namespace`/`open`.

| hazard | count | examples | risk |
|---|---|---|---|
| a vacuous theorem named like the problem | 1 (+1) | `TDLean.Spectral.SpectralTripleRH_closed.RIEMANN_HYPOTHESIS` and `…_iff_true`, guarded in `lean/TDLean/Audit.lean:4325–4333`; its own header says it is "VACUOUS/TRIVIAL" | a grep or an automated status reader sees a checked theorem `RIEMANN_HYPOTHESIS`. Rename to `RIEMANN_HYPOTHESIS_vacuous` (and the guard) |
| several `RiemannHypothesis` definitions, not linked | 4 | `Constructive.Cx.RiemannHypothesis` (`CxRH.lean`, the one `rh_status.md` means), `Zeta.RiemannHypothesis` (`Zeta/CriticalLine.lean:58`, mathlib `ℂ`), `Spectral.RiemannHypothesisXi.RiemannHypothesis`, `Spectral.SpectralReflectionBridge.RiemannHypothesis` (restated) | no theorem relates the Constructive statement to the mathlib ones; `Spectral/RiemannHypothesisXi.lean:20` calls `Zeta.RiemannHypothesis` "the repository's statement". Say in `rh_status.md` §3 which one is meant and that the others are unrelated transcriptions |
| shadow namespaces `Cx.R`, `Cx.Q` (Constructive) and `C.R`, `C.Q` (PureReal) | 99 + 31 + 62 + 25 constants, in 44 + 10 + 34 + 12 modules | `Cx.R.pt_le`, `Cx.R.abs_sub_comm'`, `C.R.neg_neg_eqv` | none collides with a real `R.*`/`Q.*` name today, but inside `namespace Cx` the name `R.foo` silently prefers `Cx.R.foo`, and `#check R.foo` outside `Cx` fails. Move to `R`/`Q` when touched |
| same name in the root namespace and in `Cx`/`C`, different statements | 26 Constructive (+1 identical), 7 PureReal | root `pt_zero` (`FTC`) vs `Cx.pt_zero` (`CxExpLog`); `quad_to_lin` (`Deriv`) vs `Cx.quad_to_lin` (`CxZetaPole`); PureReal `pt_le`, `pt_succ`, `pt_zero` (`Integral` vs `CExpLogD308`) | inside `namespace Cx` the local one wins; confusing when reading |
| primed variants | Constructive 262 primed theorems, 160 with an unprimed twin (89 in another module, **27 with the same statement**); PureReal 121 / 62 / 30 / **14** | `one_nonneg'` (`Pi`) = `one_nonneg` (`Exp`); `conj_add'` (`CDirMisc308`) = `conj_add` (`Complex`) | the 41 same-statement pairs are pure duplicates (counted in section 1) |
| case-only differences | 38 Constructive, 4 PureReal | `Cx.qb_gen`/`Cx.QB_gen`, `Cx.pw_bd`/`Cx.Pw_bd`, `Cx.ivMul_alg`/`Cx.ivmul_alg`, `C.ball_respects`/`C.Ball_respects` | easy to mistype; no file-name collisions (checked: no two `.lean` files differ only in case) |
| misplaced namespace | a few | `Constructive.R.swap_eqv` states a fact about `Q` | cosmetic |
| structure fields with common names | most of the 363 Constructive short names used more than once (`K`, `c`, `mono`, `hlo`, `elim`, `inj`) | `Cx.ZFC.K`, `Cx.ZT.K`, `R.PosBound.K` | expected; no action |

In PureReal, 1,424 short names are used more than once, almost all generated per-module data (`tau`, `ds`,
`bs`, `tc_29` in each of 201 `PPZH*` modules) — by design.

---

## 4. Build-cost hotspots

### 4.1 Overall

| tower | modules | constants | `.olean` | source | logged module time (modules timed) |
|---|---|---|---|---|---|
| Constructive | 2,622 | 864,152 | 19.94 GB | 320 MB | 89.4 h (1,968) |
| PureReal | 990 | 294,657 | 5.36 GB | 98 MB | 18.6 h (555) |
| Audit | 1,161 | 7 | 0.02 GB | 5 MB | 2.3 h (613) |
| Spectral | 989 | 32,180 | 0.49 GB | 10 MB | — |
| all TDLean | | | **25.85 GB** | 434 MB | |

The "logged module time" is the latest `Built X (t)` line for each module in the 1,784 logs under
`/home/dev/pureport/` (3,155 modules have one). The logs come from different builds, mostly parallel ones,
so the times include contention; use them for ranking, not as a serial total. No log contains a complete
fresh build with times (the `wipM/*/full.log` files are incremental: 2 `Built`, about 1,586 `Replayed`).

### 4.2 The W758/W759 tile family: 8.4 GB for a superseded measurement

The 140 modules `CxBand<n>T<k>` hold the tile data of boxes 0–22 of W758/W759: 195,364 constants and
**8.32 GB of `.olean` (32 % of the whole library)**, about 11.2 h of logged module time; each of the largest is
76 MB of `.olean` from 0.9 MB of source (2,971 constants, about 8 minutes). Boxes are nested regions from height
0, so box n re-covers the region of the boxes below it, and the generator wrote the same tiles again under the
new box number: after replacing the box label, **the 141 tile files have only 54 distinct contents**
(`CxBand16T3` = `CxBand17T3` = … = `CxBand22T3`; `CxBand8T0` = … = `CxBand15T0`). Building each distinct file
once would save 5.66 GB. W760 (`CxBandS*`, shared expansions `CxZExp*`) proves the same `BandBound n` for the
same boxes 0–22 (the duplicate pairs `band_tilesN`/`band_tilesSN` of section 1), plus boxes 23–31, in 0.09 GB.

**Proposal:** drop `CxBand<n>`, `CxBand<n>T<k>`, `CxBandZ*`, `CxPoleZ*` and their audit files from `TDLean.lean`
(180 modules plus guards). **Keep `CxRHTile` and `CxRHTile4`:** they are the tile infrastructure, and the
W762/W763 modules `CxBandC*` import them (119 dependent modules each); keep them in git history and keep the W758/W759 rows in `rh_status.md` §6.1 as
historical measurements with the commit that retired them. No cited claim uses them (section 2). Expected
effect: `.olean` from 25.9 GB to about 17.5 GB, and roughly 10 h less module time per fresh build.

### 4.3 Largest families (Constructive and PureReal)

| family | modules | constants | `.olean` | logged time | reached by cited claims |
|---|---|---|---|---|---|
| `CxBand#T#` (W758/W759 tiles) | 140 | 195,364 | 8.32 GB | 11.2 h | no |
| `CxZetaSeg#P#` (Re ζ ≥ ½ on the sides at 308/344, W739) | 253 | 229,363 | 3.99 GB | **28.4 h** | yes |
| `PureReal.PZH#` (ζ(½+it) boxes, port H250) | 201 | 116,147 | 2.37 GB | 10.1 h | 4 of 201 |
| `CxZetaHalf#` (ζ(½+it) boxes, zero lists) | 201 | 117,535 | 2.07 GB | 12.0 h | yes |
| `CxZExpD#m#_#` (W762/W763 expansions) | 118 | 26,907 | 1.60 GB | 1.8 h | no |
| `PureReal.ZE#P#D` (pure EM term checks at 344) | 52 | 73,060 | 1.45 GB | 6.8 h | no |
| `PureReal.ZE#P#` (pure EM pieces) | 105 | 67,148 | 1.34 GB | 0.6 h | 53 of 105 |
| `CxZetaSeg#fP#` | 50 | 49,180 | 0.81 GB | 6.1 h | yes |
| `CxZExpDL_R#` (ξ′/ξ expansions) | 35 | 2,250 | 0.69 GB | 0.2 h | yes |
| `CxRSH#` (Riemann–Siegel signs, 235–344) | 132 | 67,253 | 0.49 GB | **13.5 h** | yes |
| `CxZExp#m#_#` (W760 expansions) | 118 | 50,375 | 0.07 GB | 6.6 h | no |
| `CxBandC#_#` (W762/W763 strip covers) | 86 | 24,484 | 0.04 GB | 3.0 h | no |

Generated certificate modules dominate the bytes: in Constructive, 773 modules flagged generated hold
11.3 GB of 19.9 GB; with the families that the flag misses (below) it is over 18 GB. **The `generated` flag of
the database is unreliable:** it looks for "generated by/from" in the header, and misses `CxZetaSeg*`,
`CxZetaHalf*`, `CxRSH*` (flagged as hand-written).

### 4.4 Top 30 modules by logged build time

| s | module | constants | `.olean` MB | log |
|---|---|---|---|---|
| 2188 | Constructive.CxSide344 | 345 | 1.2 | work/full30.log |
| 1087 | Constructive.CxXiCert1 | 1,395 | 2.9 | work/full26.log |
| 1076 | Constructive.CxSide308 | 359 | 1.2 | work/full30.log |
| 1075 | Constructive.CxXiCert2 | 1,439 | 3.0 | work/full26.log |
| 976 | Constructive.CxXiCert3 | 1,461 | 3.0 | work/full26.log |
| 955 | Constructive.CxRS9995 | 894 | 7.1 | work/full27.log |
| 943 | Constructive.CxRS1000 | 947 | 7.1 | work/full27.log |
| 907 | Constructive.CxXiMin0 | 9 | 0.2 | work/full26.log |
| 875 | Constructive.CxBandC10_40 | 843 | 1.3 | work/w763/batch27.log |
| 843 | Constructive.CxZetaSeg344P49 | 1,411 | 24.2 | work/full30.log |
| 835 | Constructive.CxZetaSeg344P46 | 1,411 | 24.9 | work/full30.log |
| 835 | Constructive.CxZetaSeg344fP0 | 1,410 | 23.7 | work/full30.log |
| 834 | Constructive.CxZetaSeg344fP7 | 1,411 | 23.2 | work/full30.log |
| 832 | Constructive.CxZetaSeg344fP1 | 1,410 | 23.5 | work/full30.log |
| 825 | Constructive.CxZetaSeg344P50 | 1,409 | 23.9 | work/full30.log |
| 820 | Constructive.CxZetaSeg344fP2 | 1,411 | 23.4 | work/full30.log |
| 815 | Constructive.CxZetaSeg344P48 | 1,411 | 24.5 | work/full30.log |
| 804 | Constructive.CxZetaSeg344fP6 | 1,410 | 23.2 | work/full30.log |
| 790 | Constructive.CxZetaSeg344fP4 | 1,410 | 23.3 | work/full30.log |
| 789 | Constructive.CxZetaSeg344fP5 | 1,410 | 23.2 | work/full30.log |
| 782 | Constructive.CxZetaSeg344P33 | 1,419 | 23.5 | work/full27.log |
| 779 | Constructive.CxZetaSeg344P47 | 1,411 | 24.7 | work/full28.log |
| 779 | Constructive.CxZetaSeg344P51 | 1,409 | 23.9 | work/full28.log |
| 779 | Constructive.CxZetaSeg344P37 | 1,417 | 23.5 | work/full27.log |
| 779 | Constructive.CxZetaSeg344P35 | 1,417 | 23.5 | work/full27.log |
| 778 | Constructive.CxZetaSeg344P34 | 1,418 | 23.3 | work/full27.log |
| 772 | Constructive.CxZetaSeg344P32 | 1,419 | 23.5 | work/full27.log |
| 772 | Constructive.CxZetaSeg344P31 | 1,419 | 23.5 | work/full27.log |
| 770 | Constructive.CxZetaSeg344P36 | 1,419 | 23.5 | work/full27.log |
| 770 | Constructive.CxZetaSeg344P30 | 1,419 | 23.5 | work/full27.log |

Critical-path candidates: `CxSide344` (36 min for 345 constants) and `CxSide308` (18 min) are single modules on
the path of the cited count, and `CxXiMin0` spends 15 min on 9 constants (one large kernel call). Splitting
`CxSide344`/`CxSide308` per piece, as was done for the PureReal side pieces (`CSide344P*`), would shorten the
critical path of a fresh build. The `CxZetaSeg344*` modules (about 13 min each, 24 MB of `.olean` each) are the
bulk of the cited certificates and are already split.

**Ranked actions:** (1) retire W758/W759 (4.2): −8.4 GB, −10 h; (2) split `CxSide308/344`; (3) move
`RingBench` and other benchmarks out of the default target; (4) fix the `generated` flag (header pattern plus a
list of known certificate families) so that future cost queries are right.

---

## 5. Stale documents

Reference: `docs/rh_status.md` (status date 2026-11-14, commit `a55c78d`).

| file:line | statement | why stale / contradiction | proposed one-line fix |
|---|---|---|---|
| `lean/README.md:3` | "An **independent re-verification**, in Lean 4 + mathlib, of results already machine-checked in Rocq" | the main content today is the choice-free Constructive tower and the axiom-free PureReal tower (RH to 308, to 15), which re-verify nothing from Rocq | "TDLean: Lean 4 developments: the choice-free Constructive tower, the axiom-free PureReal tower, the Factor graphs, and (older) mathlib-based cross-verifications of the Rocq development. Status: `docs/rh_status.md`." |
| `lean/README.md:20–22` | "holds all 947 Coq sources … Build Coq in the main checkout at `/Users/tushar/workspace/td-theory`" | macOS path of an earlier machine; the repository is now built on Linux at `/shared/repos/theory` | "Do not run `make` here; build Rocq separately (see the top-level README)." |
| `lean/README.md:29` | ``./scripts/check_sorry.sh` and `python3 scripts/trusted_base.py`` | broken backticks inside a shell block | split into two command lines |
| `lean/README.md:32–35` | "`Audit.lean` wraps every headline … a green build asserts that every audited theorem sits at tier L1 (`[propext, Classical.choice, Quot.sound]`)" | the guards are now in 1,160 files under `Audit/`, and for the towers they assert `[propext, Quot.sound]`, `[propext]` or no axioms, never `Classical.choice` | "`TDLean/Audit/` (1,160 files) wraps every checked theorem in `#guard_msgs in #print axioms`; tower guards assert no axioms, `[propext]` or `[propext, Quot.sound]`; see `docs/audit/trust_ledger.md`." |
| `lean/README.md:63–73` | disk protocol with `df -h /Users/tushar`, ".lake alone is 6.8 GB" | `.lake/build` is 26 GB of TDLean `.olean` alone (section 4) | "Disk: a full build needs about 30 GB under `.lake/` (26 GB of TDLean `.olean`)." |
| `lean/README.md:75–90` | Layout lists Basic, FE, MonoidAlgebra, Newman, Symbols, Core, Constructive ("choice-free rationals, Bishop reals, continuity, limits, e"), Audit.lean | omits PureReal, Factor, Spectral, NumberTheory, Dual, Emerge, Zeta, `Audit/`; Constructive now holds RH to 308 | add rows for the missing directories; "Constructive/: choice-free analysis up to RH verified to height 308" |
| `lean/README.md:93–96` | "Scaffold complete … Four bricks landed, all tier L1" | describes the first week of the Lean side | "Status: see `docs/rh_status.md`; this section records the original mathlib bricks (C1–C9)." |
| `docs/rh_routes.md:8–9` | "Nine zeros of `Xi` have been certified on the critical line." | true of the Rocq development only; the Lean towers have 143 zeros above the axis, counted exactly | "In the Rocq development, nine zeros of `Xi` have been certified …" |
| `docs/rh_routes.md:327–328` | "every result in this repository is consistent with a zero at `0.6 + 100i`" | false for the repository: `Cx.rh_upto_308T` excludes such a zero | "every result of the Rocq development is consistent with a zero at `0.6 + 100i` (the Lean towers exclude it: RH holds to height 308)." |
| `docs/rh_routes.md:337` | "Completing Route A at height 49 would give a machine-checked 'RH up to height 49'." | Route A is completed in Lean to 308 | add: "(done in Lean to height 308, `rh_status.md` §4)" |
| `docs/rh_routes.md:48` | "no theorem anywhere has it as a conclusion" | still true, but "anywhere" invites confusion with `Cx.RiemannHypothesis` | "… and no theorem in Rocq or Lean has RH as a conclusion." |
| `docs/README.md:9` | "as of 2026-11-13" | `rh_status.md` is dated 2026-11-14 | "as of its status date" (avoid a second date) |
| `docs/README.md:6–25` | "Start here" lists no audit document | `audit_plan.md`, `audit_2026-11.md`, `audit/` exist | add "`audit_2026-11.md` — the November 2026 audit of the Lean towers (plan, ledgers, findings)." |
| `lean/TDLean/PureReal/PLAN308.md:43` | `CxZetaSeg344P*` … "to do (F11 generator at t = 344)" | ported: `ZE344P0–51` with `ZE344P*D` (104 modules) | "done (ZE344P0–51, ZE344P*D)" |
| `PLAN308.md:42, 44` | `CxZetaSeg308fP*`, `CxZetaSeg344fP*` "to do" | one pure module each exists (`ZE308fP0`, `ZE344fP0` + `D`) | "started (ZE308fP0, ZE344fP0)" — and say whether one pure piece replaces the ten |
| `PLAN308.md:45–46` | `CxZetaHalf*` and `CxPhaseHalf*` "to do" | ported as `PZH*` (201, H250) and `PPH*` (202, H234), as the same file says at lines 63–65 and 86 | "done (PZH*, H250)" / "done (PPH, H234)" |
| `PLAN308.md:61` | "## Status (2026-11-13)" | body says "Committed through H250 (2026-11-14)" | "## Status (2026-11-14)" |
| `PLAN308.md:100–102` | "Next in order: rest of CxWinding …, then CxRectCIF, … Rouché" | done in H149–H161 (same file, line 71) | prefix the 2026-11-07 section with "(historical)" or delete the "Next" bullet |
| `lean/TDLean/Zeta/CriticalLine.lean:16`, `:79–80`, `:96–98` | "`z ↦ 1−z` — **not proved.** This is exactly the functional equation, i.e. cluster A"; "it is not proved here"; "the strip waits on cluster A" | the functional equation is proved in the mathlib area: `FE/Mellin/FunctionalEquation.lean:38` `completedZeta_symm`, and `FE/Strip.lean` uses it | "proved in `FE.Mellin.completedZeta_symm`; not yet transferred to `zetaCont` here" (and prove `FunctionalEquationSymmetry` from it, or say why not) |
| `lean/TDLean/Zeta/RayIdentity.lean:23` | "cluster A (theta transformation → Mellin → `Ξ`), which is unbuilt" | built (`FE/Theta`, `FE/Mellin`, `FE/Xi.lean`) | "cluster A, now built in `TDLean/FE`" |
| `lean/TDLean/Spectral/RiemannHypothesisXi.lean:20` | "`TDLean.Zeta.RiemannHypothesis` (the repository's statement)" | `rh_status.md` uses `Cx.RiemannHypothesis` | "(the mathlib-side statement; the towers use `Constructive.Cx.RiemannHypothesis`, not linked to this one)" |

Smaller items in the same spirit: `rh_status.md:51,111,234,923` still give "9,647 jobs" and "23,269 guards in
1,158 audit files"; the audit counted 23,295 checks in 1,160 files at `63a5acd`, and the last build log shows
9,651 jobs. Several `PureReal/ZE344P*.lean` headers say "guards are added when the family is integrated", but
the family is guarded. `PLAN308.md` and `docs/audit_2026-11.md` finding 4 should take the corrected duplicate
counts of section 1.

---

## 6. External dependencies of committed scripts

`git grep -n "/home/dev\|/tmp/claude" -- lean/scripts docs` finds 12 generators and one document; a second grep
(`/shared/repos`) finds absolute repository paths in 10 scripts. No script refers to `/tmp/claude`.

| script | needs from outside the repo | to move it in |
|---|---|---|
| `genband.py` (W758) | `/home/dev/pureport/work/compile.lock`, `work/FULLBUILD` (build-in-progress flag), `work/rsswatch.sh` (8 GB watchdog); output default `/home/dev/pureport/wipC/band`; repo default `/shared/repos/theory/lean` (env `GENBAND_REPO`); `~/.elan/bin` | commit `rsswatch.sh` as `lean/scripts/rsswatch.sh`; lock and flag files under `lean/.lake/` (ignored); output and repo from the script's own location |
| `genband4.py` (W760), `genband5.py` (W762/W763) | imports `genband` (so the same lock/flag/watchdog); output defaults `/home/dev/pureport/wipC/band4`, `band5` | as above; make `--out` required or default to `lean/.lake/gen/` |
| `gentile.py` (W757) | `/home/dev/pureport/wipC/pc.sh` (env `GENTILE_PC`): compiles a file with `lake env lean` under the lock with the watchdog; output default `/home/dev/pureport/wipC` | commit `pc.sh` (16 lines; it hard-codes `/shared/repos/theory/lean` and `/home/dev/pureport/work/*`, which must become relative) |
| `genlogd.py` (W775–W785) | output fixed to `/home/dev/pureport/wipC/logd`; `sys.path` `/shared/repos/theory/lean/scripts` | output from an argument; `sys.path` from `__file__` |
| `genlogd_asm.py` | imports `genlogd` **from `/home/dev/pureport/wipC/logd`, not from the repository** (today the two copies are identical, checked with `diff`); reads `_roots.json` there | import the repository copy; take the `_roots.json` path as an argument (and commit it, or document how it is produced) |
| `genem_pure.py` (PureReal ZE families) | `sys.path` `/home/dev/pureport/gen` for `conv_em.py` (66 lines: `piece`, `plit`, `split_top`, `qval`, `parse_list`, `strip_br`); reads `/shared/repos/theory/lean/TDLean/Constructive/CxZetaSeg*` | commit `conv_em.py` as `lean/scripts/conv_em.py` |
| `genph_pure.py` (PPH), `genzh_pure.py` (PZH) | `conv_em.py` from `/home/dev/pureport/gen`; absolute source paths | same |
| `genfar_pure.py` (CFar) | writes to `/home/dev/pureport/wip/far/`; `mpmath`; absolute `L=/shared/repos/theory/lean/TDLean`. An identical copy lives in `/home/dev/pureport/gen/` | output from an argument; record `mpmath` (version) as a requirement; delete the out-of-repo copy |
| `genside_pure.py`, `genside_pure2.py` (CSide) | write to `/home/dev/pureport/wip/` and `wip/s344b/`; absolute source paths | output from an argument; the two scripts differ in 15 changed lines (output directory and the `CSideBoxL` variant): merge into one with a flag |
| `conv_xicert_pure.py`, `gen_tabm_pure.py` (not in the 12) | absolute `/shared/repos/theory/lean/TDLean` | paths from `__file__` |
| `docs/rh_status.md:961–966` | names the tooling in `/home/dev/pureport/wipM`, `wipE` (`cc.sh`), `wipC/logd`, `pwave.py`, `mkrow.py`, `check.sh`, `work/full4.sh`, `work/rsswatch.sh` | after the move, point to `lean/scripts/`; the wave tooling (`wave.py`, `commit_waves.py`, `install.sh`, `full.sh`) is process tooling and can stay outside if the note says so |

Not committed at all but used for committed certificate families: `/home/dev/pureport/gen/{genem.py,
gen_fartab.py, genph.py, conv_xicert.py, cxalg.py}` (Constructive-side generators of `CxZetaSeg*`,
`CZetaFarTab`, `CxPhaseHalf*`). Stage D should decide whether these are needed to regenerate committed files.

**Total effort:** commit three helper files (`conv_em.py`, `pc.sh`, `rsswatch.sh`), replace about 25 absolute
paths by paths relative to `__file__` or arguments, put lock and output directories under `lean/.lake/`.
About two hours; it is a precondition for stage D.

---

## Method (for repeating this stage)

All queries ran read-only against the database (`sqlite3.connect('file:…?mode=ro', uri=True)`), in plain
Python without numpy (none is installed), under 6 GB:

1. Load the 1,198,457 TDLean constants (`decls` where the tower is not mathlib/core/dependencies) and the edges
   with both ends in TDLean (11,601,464 of 37.7 M; one pass over `edges`, about 60 s).
2. Duplicates: group `kind = 'thm'` of the three towers by `type_hash`; read each member's statement from
   `lean/<module path>.lean` (text between `theorem NAME` and `:=`); flag groups whose conclusions have different
   head symbols, confirm by eye (22 collisions); classify the rest by name and module pattern; check a random
   sample of 16 groups by hand.
3. Reachability: depth-first search over the TDLean edges from the guard names, and separately from the
   resolved claims plus the three `RiemannHypothesis*` definitions; aggregate per module; read module headers.
4. Names: group by last name component; compare `Cx.R.*`/`C.Q.*` with `R.*`/`Q.*`, root with `Cx.*`/`C.*`,
   primed with unprimed, lower-cased names.
5. Cost: `.olean` and source sizes from the file system; build times from every `Built X (t)` line in
   `/home/dev/pureport/**/*.log`, latest per module; tile-file identity by MD5 after replacing the box label.
6. Documents and scripts: read in full; `git grep` as stated.

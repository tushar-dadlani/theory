# Audit of `lean/TDLean/Millennium/`, December 2026: findings

Scope: `lean/TDLean/Millennium/README.md` (tables and prose), the statement modules (`RH`, `BSD`, `PvsNP`,
`NavierStokes`, `Hodge`, `YangMills`, `Poincare`), the classical bridges `lean/TDLean/Audit/Bridge*.lean`, the
guard files `Audit/Millennium*.lean`, and the route-C conditional results (`V5Assembly`, `V5BirchSum`,
`HeckeC5*`). Commit audited: `cc9ac027`. Same four principles as `docs/audit_plan.md`: (1) the kernel accepts it
with only the claimed axioms; (2) the statement means what the docs say; (3) hypotheses are as stated and
neither vacuous nor false; (4) rebuildable.

Nothing was built. Stage A is `lean/scripts/audit_millennium.py` (new; adapted from `audit_trust.py`), whose
output is `docs/audit/millennium_trust_ledger_2026-12.md`. To repeat it, from `lean/`:
`python3 scripts/audit_millennium.py --mathlib <path to mathlib source> > ../docs/audit/millennium_trust_ledger_2026-12.md`
(about 2 minutes; the mathlib path defaults to `lean/.lake/packages/mathlib`). Stages B and C are by reading
source: every statement quoted below was read in the `.lean` file.

The Riemann hypothesis and BSD are open. Nothing below says otherwise, and the audit found no place where the
repository says otherwise.

## Summary, ranked by risk to the headline claims

**No defect in the headline theorems.** The kernel guards, the statements of `BSDAt`/`BirchSwinnertonDyer`,
the bridges to mathlib's curves, and the quantifiers of the "every prime" claims all check out. The defects are
in how two conditional results and several older table rows are described.

| # | Severity | Finding | Fix |
|---|---|---|---|
| M1 | **medium** (mislabel of a conditional result) | `HeckeC5Assembly.sixteen_dvd_Sp` concludes `16 ∣ S` for an **arbitrary integer `S`** and an **arbitrary `κ : ℕ → CxQ`** that satisfy (S) and (K′). Nothing ties `κ` to the modular symbols `κ(4a/p)` or `S` to Birch's sum `K41.S p`. The README says "`16 ∣ S_p` from analytic hypotheses only", which reads as a statement about `S_p`. The link to the true `S_p` is a further hypothesis (instantiate `κ`, use `V5BirchSum.S_im_zero`), and no theorem in the repository makes it | README wording (W1). Optional Lean: a corollary with `S := (K41.S p).1` and `κ a := ` the image of `K41.kappa` in `CxQ`, the remaining hypotheses kept |
| M2 | **medium** (non-vacuity not shown) | `sixteen_dvd_Sp` takes `Ob : ℕ → ℕ → InvOrbit CxQ`: a periodic doubling orbit with explicit inverses at **every** label, `(0, 0)` and labels `≥ p` included. The repository builds no term of type `InvOrbit CxQ` (only `shift1`/`mapM` transformers), and no model of the hypotheses (S), (K′), (Dist), `2e(0,0) = 1 + i`, cocycle and `[i]`-action. The hypotheses are not visibly contradictory: at `a = 0`, (K′) + (Dist) + `2e(0,0) = 1+i` force `κ(0) = 1`, consistently. Nor do they assume the conclusion. But joint satisfiability is not machine-checked. The true label `(0,0)` is the origin (`x = ∞`), so it must be filled with a dummy orbit, which the hypotheses allow (cocycle and `[i]`-action are only imposed at nonzero labels) | Lean: a witness `InvOrbit CxQ` (for example the 3-torsion fixed point, `x² = 1 + 2/√3`), and state in the README that the hypotheses are not shown jointly satisfiable |
| M3 | low (understatement, stale) | Several BSD table rows still say "open" / "not yet" / "in progress" for things that later rows prove: row `CxBSDpDefs…` ("uniform-in-`p` analytic side in progress"), row `CxBSDpQ1–2…` ("`LatPoissonP p s` for general `p` in progress"), row `BSDnGenocchi…` ("**Not yet `BSDAt`**…"), row `BSDnCoeff…` ("Open: `ThetaFEPQ` … and Birch's formula for `pq`"), row `BSDnFour…` ("Open: Birch's formula for `pq`"), row `V5Assembly` ("Open: the hypothesis (C5-out) itself"; `c5_out` now derives it from the analytic hypotheses) | README wording (W3–W8) |
| M4 | low (mislabel) | Top table: "rank `E_p = 1` for every prime `p ≡ 5 (mod 8)` with a rational point". Every `E_p` has the rational points `(0,0)`, `(±p, 0)`. The theorem (`rank_Ep5`) needs a point with `y ≠ 0`, that is, of infinite order. The detailed row says `y ≠ 0` correctly | README wording (W2) |
| M5 | low (wording) | "even `n = 2p`, `2pq` (`p, q ≡ 5 mod 8`) below 500": the theorems bound `p < 500` (`BSD_E2p_small`, so `n < 1000`) and `pq < 500` (`BSD_E2pq_small`, `n < 1000`), not `n` | README wording (W9) |
| M6 | low (trust hygiene) | 8 cited theorems have no guard of their own: `L_analyticOnNhd`, `tendsto_toC_HInt`, `Wp_minimal`, `mem_pairsLt1000`, `rank_Ep5`, `BSD_E13_of_deriv` (all in `Audit/`, classical tier), `QRChoiceFree.leg_gauss`, `CxEllProd.ell_prod`. Each one is used by a guarded theorem (`BSD_E800_of`, `toC_Lam41_one`, `BSD_Ep`, `BSD_Epq_small`, `rank_eq_one`, `BSD_E13`, `qr`, `ell_P1`/`ell_P3`), so it is kernel-checked and its footprint is bounded by that theorem's. Only the per-name pin is missing | Lean: add the 8 guards (optional) |
| M7 | low (policy, disclosed) | The stated rule "classical only in `TDLean/Audit/`" holds for the `Bridge*` files, but about 30 Millennium modules are classical tier inside `Millennium/`. These are the statement modules, and `BSDCountBridge`, `BSDSeriesBridge`, `BSDThetaCoeffBridge`, `BSD800CoeffBridge`, `BSD17CoeffBridge`, `BSD41CoeffBridge`, `BSD*RankBridge`, `BSD800Curve`, `BSD17Curve`/`Quad`/`Arith`, `BSD41Curve`, `BSDTheta`, `BSDLOne*`, `BSD32`, `BSD41Eichler`/`Cusp`/`Birch`/`Lambda`, `BSDEuler`, `BSDHasse`, `BSDConv`. The README labels every one of them classical, either in its row or by "is itself classical" | none needed. The README already says it; the tier table could say "bridges in `Audit/` or in `Millennium/*Bridge*.lean`" |
| M8 | low (two ban lists disagree) | `Millennium/BSD.lean` and `BSDTheta.lean` import `Mathlib.NumberTheory.LSeries.Basic`. The gate (`scripts/check_sorry.sh`) bans only `LSeries.{RiemannZeta, HurwitzZeta, Nonvanishing, AbstractFuncEq}`, so the build passes. `scripts/trusted_base.py` bans `^Mathlib.NumberTheory.LSeries.` and would report 2 violations. `LSeries.Basic` only defines the series (it is how `BSD.L` is written) and discharges no headline. The transitive closure of every Millennium module contains no other module on either list (checked against the mathlib source) | make the two lists agree. Either add `LSeries.Basic` as an allowed exception in `trusted_base.py`, or note it in `lean/LEDGER.md` |
| M9 | low (rebuildability of generators) | The committed `.lean` certificates check themselves, so the build needs no generator. To regenerate: `scripts/bsdp5/README.md` points to `mk_v2.py` and `split_b.py` ("come with the p = 300..500 batch"), which are not in the repository; the per-`p` arguments `(a, b, e0, k, N0, T, …)` used for `p ≤ 293` are not recorded (only recoverable from the generated files); the GRH generators `gen_grhp3B.py`, `gen_grhp3C.py` read hand-written tile specs `W/tiles_B<i>.in`, `W/tiles_C.in` that are not committed. No generator for Millennium certificates has an absolute path. The only absolute-path literals in `scripts/` are 6 exploration scripts in `scripts/explore/l4/`, which point to `/shared/repos/theory/scripts/explore` | commit the tile specs and a parameter table (`scripts/bsdp5/params.json`), or remove the reference to `mk_v2.py` |
| M10 | info | `Audit/BridgeDH.lean` is not compiled (not imported by `TDLean.lean`). It is not a Millennium file (Davenport–Heilbronn, RH side), but it matches the `Bridge*` pattern. `Audit/CrossCheckBSDTheta.lean` is not compiled on purpose (banned imports; the README says "not in the build") | `BridgeDH`: import it or document it |
| M11 | info | `LemniscateOddTorsion` declares the top-level namespace `LemniscateOddTorsion`, not `TDLean.Millennium.…` (its guards print `'LemniscateOddTorsion.lemnA_v_x'`) | hygiene only |

## Stage A: trust base

| Check | Result |
|---|---|
| Every Millennium module is compiled (in the import closure of `TDLean.lean`) | yes: 409 of 409 |
| Every `Audit/Millennium*`, `Audit/Bridge*` file is compiled | 112 of 114; the two exceptions are `CrossCheckBSDTheta` (by design) and `BridgeDH` (not Millennium; M10) |
| Every expected-message block is paired with `#guard_msgs` and a `#print axioms` of the same name, in `Audit/`, `Millennium/` and `Constructive/Cx*` (in-file guards included) | yes, 0 unpaired. No file has a `#print axioms` without an expected message |
| Cited identifiers in the README | 674. Of these, 614 resolve to guarded names, 8 are theorems without their own guard (M6), and the rest are definitions, module names or notation (`a_p`, `E_p`, `S_p`, `B_m`, …). `millennium_defs_trivial` and `phase_mul_not_assoc` are guarded in `TDLean/Audit.lean` (`Spectral/` names, outside the scan) |
| Footprints of the cited choice-free names | `[propext, Quot.sound]` or less (`[propext]`, none) throughout. No `Classical.choice` on any name the README places in the choice-free column |
| Footprints of the bridges | `[propext, Classical.choice, Quot.sound]`, as stated: every `BSD_E*`, `BSD_Ep`, `BSD_Epq_*`, `BSD_Ek_*`, `BSD_E2p*`, `rank_*` |
| `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `@[extern]`, `ofReduceBool`, `trustCompiler`, `skipKernelTC`, `syntax`/`macro_rules`/`elab` in `Millennium/` and the Millennium/Bridge audit files (comments removed) | none |
| `Classical.*` in source | 2 occurrences, both in `Audit/BridgeBSDp5Trip.lean` (a classical bridge; allowed) |
| `set_option maxRecDepth` | 776, in certificate files (benign; raises a recursion limit of the elaborator, not a kernel setting) |
| Banned imports (gate list) outside `Audit/` | none, direct or transitive. Stricter `trusted_base.py` list: `LSeries.Basic` in 2 modules (M8) |
| Theorem modules importing an audit file | none |

## Stage B: statement fidelity

| Problem | Lean | Verdict |
|---|---|---|
| RH | `Millennium.RH := Constructive.Cx.RiemannHypothesis`; `Audit.MillenniumWave1.rh_iff_mathlib : RH ↔ _root_.RiemannHypothesis` | faithful (covered by the November audit; the equivalence to mathlib's statement is kernel-checked) |
| BSD | `BSD.BSDAt W E := ∃ F, Differentiable ℂ F ∧ (∀ s, 3/2 < s.re → F s = L W s) ∧ ∃ r : ℕ, Module.rank ℤ E.toAffine.Point = r ∧ analyticOrderAt F 1 = r`; `BirchSwinnertonDyer := ∀ E, E.IsElliptic → ∃ W, IsMinimalModel W E ∧ BSDAt W E` | **faithful to the Clay rank statement.** Checked: (i) `a_p = p + 1 − #Ẽ(𝔽_p)` counting the singular point gives the standard 1/−1/0 at bad primes; (ii) `apk` recursion with `1_{good}` gives the right Euler factors at the minimal model, where `p ∣ Δ_min` is exactly bad reduction; (iii) `L` is mathlib's `LSeries`, which is `0` off its domain of convergence, but `BSDConv.L_summable_of_model` shows absolute convergence on `Re s > 3/2` at every model, so the condition "`F = L` on `Re s > 3/2`" is not vacuous and determines `F` by the identity theorem; (iv) `analyticOrderAt F 1 = (r : ℕ∞)` excludes `F ≡ 0`; (v) rank is `Module.rank ℤ` of mathlib's affine point group of the **rational** curve `E`; (vi) `IsMinimalModel` is minimality at every prime among integral models, and since it sits under an `∃`, an error would make the statement false, not vacuous. The refined formula (leading coefficient) is not stated, and the README says so |
| `BSD_Ep` | `∀ p, IsPrime p → p % 8 = 3 → ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`, `Ep p = ⟨0, 0, 0, −p², 0⟩ : WeierstrassCurve ℚ`, `IsPrime p := 2 ≤ p ∧ ∀ d ∣ p, d = 1 ∨ d = p` | faithful; really universally quantified (no range) |
| GRH for `L(E_3, s)` | `E3_grh_strip_upto94G : |Im w| ≤ 47/5 → LamP 3 … w ≈ 0 → Re w ≈ 1` (tower `Cx`, zeros of the completed `Λ`, so trivial zeros of `L` are excluded, as usual) | faithful as a statement about `Λ_3 = LamP 3`. Its identification with `L(E_3, s)` is `L_Wp_cf` (tower: entire, FE, `Λ = (√288/2π)^w Γ(w) Σ aₙ n^{−w}` on a half-plane) with `cP_eq_aN`/`BridgeBSDpL.FP_eq_L` (classical, `BSD.L` of the minimal model). There is no classical restatement of the GRH theorem itself; the README marks the bridge column "—", which is accurate |
| `L(E_p, s)` zero-free off the strip | `LamWp_ne_gt : Re w ≥ 3/2 + 1/(n+1) → LamP p … w ≈ 0 → False` (every odd prime `p`, every `n`), `LamWp_ne_lt` (`Re w ≤ 1/2 − 1/(n+1)`) | faithful ("off the strip" = `Re w ∉ [1/2, 3/2]`) |
| P vs NP | `InP`/`InNP` on mathlib's `TM2ComputableInPolyTime`, binary alphabet, NP by polynomial-time verifiers over `Option Bool` with polynomial-length certificates; `P_ne_NP := ∃ L, InNP L ∧ ¬ InP L` | faithful (standard verifier definition of NP) |
| Navier–Stokes | `Millennium := StatementA ∨ B ∨ C ∨ D` | faithful to Fefferman (A)–(D): Schwartz data, smoothness of `u` and `p` on `ℝ³ × [0, ∞)`, energy bound with explicit integrability, force decay through iterated derivatives. The PDE is imposed for `t > 0`, which is equivalent given smoothness on the closed half-space |
| Hodge, Yang–Mills | as the README says: **partial** (linear-algebra core; OS mass-gap condition) | correctly labelled partial; no `True` placeholders here. The `True` placeholders live in `Spectral/SpectralEvent.lean` (`millennium_defs_trivial`), which the README disclaims |
| Poincaré | mathlib's `proof_wanted` statement as a `Prop` | faithful |

Bridges. `BridgeBSDpRank.Ep_rank` translates the choice-free integer-point classification `CF.curve_pointsP` into
`Module.rank ℤ (Ep p)(ℚ) = 0` on mathlib's point group. `BridgeBSDpL` builds `FP` from the tower `Λ_p`, shows it
entire and equal to `BSD.L (CF.Wp p)` on `Re s > 3/2` (`FP_eq_L`, via `cP_eq_an`: tower coefficients equal
`BSD.an`), and transfers order of vanishing. The rank-1 bridges (`BSD_Ep5_of_point_deriv`) get order exactly 1
from `Λ_p(1) = 0` (root number −1) and the tower derivative certificate `Re Λ_p′(1) ≥ 1/(k+1)`. So the bridges
connect the choice-free results to the statement as claimed.

## Stage C: claim ledger (headline and conditional claims)

Labels: **proved** (unconditional theorem); **finite** (finite verification or finite family, kernel-checked);
**conditional** (hypotheses not discharged); **reformulation**. Axioms: CF = `[propext, Quot.sound]`, Cl =
`[propext, Classical.choice, Quot.sound]`. The full per-identifier coverage is in
`millennium_trust_ledger_2026-12.md`.

| Claim (README) | Lean name | Statement (as read in source) | Axioms | Label | README label OK? |
|---|---|---|---|---|---|
| BSD for `y² = x³ − x` (rank 0) | `BSD.BSD_E32`; `BSD_W32_cf` | `∃ W, IsMinimalModel W E32 ∧ BSDAt W E32`; tower version | Cl; CF | proved (instance) | yes |
| BSD for `y² = x³ − 25x` (rank 1) | `BridgeBSD800.BSD_E800` | `∃ W, IsMinimalModel W E800 ∧ BSDAt W E800` | Cl | proved (instance) | yes |
| BSD for `y² = x³ − 1681x` (rank 2) | `BridgeBSD41Final.BSD_E41` | same shape | Cl | proved (instance) | yes |
| BSD for every prime `p ≡ 3 (8)` | `BridgeBSDpFinal.BSD_Ep` | `∀ p, IsPrime p → p % 8 = 3 → ∃ W, …` | Cl | proved (infinite family) | yes |
| BSD for `n = pq`, `pq < 1000` | `BridgeBSDnFinal.BSD_Epq_small` | `∀ p q prime, ≡ 3 (8), p < q, pq < 1000 → …`; completeness `mem_pairsLt1000` (23 pairs; independently recounted: 23) | Cl | finite | yes |
| BSD for `pq` given `S_pq ≠ 0` | `BSD_Epq_of_S` | `p ≠ q`, both `≡ 3 (8)`, `KN.SN p q ≠ (0,0) → …` | Cl | conditional (on a computable sum) | yes |
| Iskra, any number of primes, `S_n ≠ 0` | `BridgeBSDkFinal.BSD_Ek_of_S` | `CF.Iskra ps → ps ≠ [] → MCx.SK ps ≠ (0,0) → …` | Cl | conditional | yes |
| Iskra triples `pqr < 10000` | `BSD_Ek_triple_lt10000` | `CF.Iskra [p,q,r] → pqr < 10000 → …` (17 lists; independently recounted: 17) | Cl | finite | yes |
| `2p`, `p ≡ 5 (8)` | `BridgeBSDeFinal.BSD_E2p_small` | `IsPrime p → p % 8 = 5 → p < 500 → …` for `Ep (2p)` | Cl | finite (24 primes) | wording (M5) |
| `2pq` | `BSD_E2pq_small` | `p < q`, `≡ 5 (8)`, `pq < 500` | Cl | finite (7 pairs) | wording (M5) |
| rank 1, every prime `p ≡ 5 (8)` below 300 | `BSD_E800` (p = 5) and `BSD_E13`, `E29`, `E37`, `E53`, `E61`, `E101`, `E109`, `E149`, `E157`, `E173`, `E181`, `E197`, `E229`, `E269`, `E277`, `E293` | 17 separate instances `∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`. Independently: the primes `≡ 5 (8)` below 300 are exactly these 17. Certificate bounds `Re Λ′(1) ≥ 16, 14, 20, 40, 20, 10, 40, 80, 200, 200, 100, 100, 200, 200, 100` match the source (`mq k + mq k`) | Cl | finite (no single `∀ p < 300` theorem; the list is complete by enumeration) | yes |
| rank `E_p = 1` given a point | `BridgeBSDp5Final.rank_Ep5` | `IsPrime p → p % 8 = 5 → y² = x³ − p²x → y ≠ 0 → rank = 1` | Cl (via guarded `rank_eq_one`) | proved (conditional on a point) | top table wording (M4) |
| BSD for `E_p`, `p ≡ 5 (8)`, given point + certificate | `BSD_Ep5_of_point_deriv` | point with `y ≠ 0` and `Re LamPD p … 1 ≥ 1/(k+1)` → BSD | Cl | conditional | yes |
| `Λ_p(1) ≠ 0`, `p ≡ 3 (8)` | `KM8.LamP_one_ne_p3` | every prime `p ≡ 3 (8)` | CF | proved | yes |
| `Λ_p(1) ≠ 0` from C1 | `V2.LamP_one_ne_of_C1`, `…_lt20000` | `C1 p → h(−4p) ≡ 4 (8) → …`; below 20000 only `C1 p` (Barrucand–Cohn by `bc_lt_20000`) | CF | conditional on conjecture C1 | yes ("Open: C1 itself") |
| GRH `E_3` to height 9.4 | `E3_grh_strip_upto94G` (box `E3_grh_upto94G`) | `|Im w| ≤ 47/5`, `Λ_3(w) ≈ 0` → `Re w ≈ 1` | CF | finite verification | yes |
| zeros on the line | `E3_zeros_lineG` | seven sign-change zeros on `Re s = 1` | CF | finite verification | yes |
| zero-free off the strip | `LamWp_ne_gt`, `LamWp_ne_lt` | every odd prime `p` | CF | proved | yes |
| entire continuation + FE for `L(E_p,s)` | `L_Wp_cf` | every odd prime `p`, unconditional | CF | proved | yes |
| Birch formula | `LamP_one_zero_iff` | `Λ_p(1) ≈ 0 ↔ S_p = 0`, root number `+1` | CF | proved | yes |
| Birch sum vanishes `n ≡ 5, 7 (8)` | `SK_fricke_zero` | any product of odd primes | CF | proved | yes |
| V5: `16 ∣ s` from (C5-out) | `V5Assembly.sixteen_dvd_cxq`, `V5BirchSum.sixteen_dvd_S` | `Tower`, `z ∈ B_m`, `N` odd, `N·s = (1+i)⁷·z ⇒ 16 ∣ s`; `sixteen_dvd_S` is about the true `K41.S p` | CF | conditional on (C5-out) | yes; "Open: (C5-out)" stale (M3) |
| C5: `16 ∣ S_p` from analytic inputs | `HeckeC5Assembly.sixteen_dvd_Sp` | see below | CF | conditional; **abstract `S`, `κ`** | **no** (M1, M2) |
| MSW refuted | `PvsNP.MSW.msw_incomplete` (+ `msw_incomplete_instance`, non-vacuity) | MSW-SOLVE returns UNSAT on a satisfiable 3-CNF | CF | proved | yes |
| YM ℤ/2 lattice | `reflection_positivity`, `wilson_decay`, … | finite lattices | CF / none | proved (finite model) | yes ("no continuum") |
| RH | `rh_iff_mathlib`; numerics per `docs/rh_status.md` | — | — | reformulation / finite | covered by the November audit |

### The hypotheses of `sixteen_dvd_Sp`

`theorem sixteen_dvd_Sp {p} (hp : IsPrime p) (h8 : p % 8 = 1) {a₀ b₀ : ℤ} … : 16 ∣ S`. Each hypothesis:

| Hypothesis | Content | Satisfiable? | Non-vacuous / not the conclusion? |
|---|---|---|---|
| `hp`, `h8` | `p` prime, `p ≡ 1 (8)` | yes | — |
| `hsum`, `hb2`, `hprim` | `p = a₀² + b₀²`, `b₀` even, `a₀ + b₀ ≡ 1 (4)` (primary `π`) | yes (Fermat; e.g. `17 = 1 + 16`, `a₀ = 1, b₀ = 4`) | — |
| `hrp`, `hr` | `r < p`, `p ∣ r² + 1` | yes | — |
| `hc` | `p ∣ c − 2a₀` | yes | — |
| `hζ` | `ζ^p = 1` in `CxQ` | yes. Note that `ζ = 1` is allowed: (K′) then gives `κ ≡ 1` on `a < p` and `S = 0`. The theorem is stated more generally than needed, which is harmless | — |
| `κ`, `S`, `e`, `Ev`, `Y`, `Ob` | **free variables**; nothing identifies `κ` with `κ(4a/p)` or `S` with `K41.S p` | — | M1: the README should not call `S` "S_p" without that link |
| `hS` (S) | `(S : CxQ) = Σ_{a<p} (a/p)·κ a` | defines `S` from `κ` | not the conclusion |
| `hK` (K′) | `p·κ a = (1 − i) Σ_{u,v<p} ζ^{a(u²+v²)} e(φ(u,v))`, `a < p` | analytic input (C1–C3) | not the conclusion |
| `hDpb`, `hDp` (Dist) | `Σ_y e(x,y) = π̄·e(cx mod p, 0)`, `Σ_x e(x,y) = π·e(0, cy mod p)` | analytic input. Consistency check: summing gives `Σ e = p·e(0,0)` both ways; with `h2e` and (K′) at `a = 0`, `κ(0) = 1`. No contradiction found | not the conclusion. Note that `e ≡ (1+i)/2 · δ₀₀` violates (Dist) (it would force `π̄ = 1`), so the trivial model is excluded |
| `h2e` | `2e(0,0) = 1 + i` | yes | — |
| `hcoc`, `hEσ`, `hXσ`, `hYσ` | cocycle at `u₂` and `[i]`-action at nonzero labels | analytic input | not the conclusion |
| `Ob` | `InvOrbit CxQ` at every label, including `(0,0)` and labels `≥ p` | needs at least one constructive periodic doubling orbit with `x`, `x² − 1` invertible. True mathematically (3-torsion: `x² = 1 + 2/√3`), **not constructed in Lean** | M2 |

Verdict: correctly conditional, choice-free (guard `[propext, Quot.sound]`), no hypothesis assumes `16 ∣ S`. Two gaps
in the description: `S`/`κ` are abstract (M1), and joint satisfiability is not machine-checked (M2). The README does
say the inputs are "owed by C1–C3".

## Stage D: rebuildability

* The Lean certificates (`BSDp5E*a/b`, `GRHp3*`, `SN_ne_lt1000`, `SK_ne_lt10000`, `bc_lt_20000`, …) are committed
  and check themselves under `decide +kernel`, so rebuilding needs no generator.
* Generators: `scripts/bsdp5/*.py`, `lean/scripts/gen_grhp3*.py`, `scripts/explore/heegner_ep.py`,
  `ep_points.py`. None has an absolute path; all write relative to the script directory or to an `outdir`
  argument. What is missing to regenerate is listed in M9.

## Proposed README fixes (old → new), `lean/TDLean/Millennium/README.md`

W1 (row `HeckeC5NT, HeckeC5Orbit, HeckeC5CRT, HeckeC5Assembly`):
old: `and **`sixteen_dvd_Sp`: `16 ∣ S_p` from analytic hypotheses only** ((S), (K′) in CRT form, (Dist), `E(u₂) = (1+i)/2`, the cocycle at `u₂`, the [i]-action on E/X/Y, and `InvOrbit` data), owed by C1–C3`
new: `and **`sixteen_dvd_Sp`: `16 ∣ S` for every integer `S` and data `κ, e, E, Y, Ob` satisfying** (S) `S = Σ (a/p)κ(a)`, (K′) in CRT form, (Dist), `E(u₂) = (1+i)/2`, the cocycle at `u₂`, the [i]-action on E/X/Y, and `InvOrbit` data at every label, all owed by C1–C3. Conditional: `κ` is not yet identified with the modular symbols `κ(4a/p)` (so `S` with Birch's sum `S_p`), and joint satisfiability of the hypotheses is not machine-checked`

W2 (top table, BSD row):
old: `and rank `E_p = 1` for every prime `p ≡ 5 (mod 8)` with a rational point`
new: `and rank `E_p = 1` for every prime `p ≡ 5 (mod 8)` with a rational point of infinite order (`y ≠ 0`)`

W3 (row `CxBSDpDefs, BSDpRecip, …`, bridge column):
old: `uniform-in-`p` analytic side in progress`
new: `uniform-in-`p` analytic side: `L_Wp_cf` (below)`

W4 (row `CxBSDpQ1–2, …`, bridge column):
old: ``LatPoissonP p s` for general `p` in progress`
new: ``LatPoissonP p s` for general `p`: `Cx.LatP_transform` (below)`

W5 (row `BSDnGenocchi, BSDnBirchSum`):
old: `**Not yet `BSDAt`**: needs the analytic tower (continuation, FE, Birch formula) for composite modulus and a uniform `S_pq ≠ 0``
new: `(The analytic tower for `pq` and `BSDAt` came later: `BSD_Epq_of_S`, `BSD_Epq_small` below. Open: a uniform `S_pq ≠ 0`)`

W6 (row `BSDnCoeff, BSDnCont`):
old: `Open: `ThetaFEPQ` (the 2-D Fourier transform mod `4pq`) and Birch's formula for `pq``
new: `(`ThetaFEPQ` and Birch's formula for `pq` were proved later: `ThetaFEPQ_holds`, `birchPQ` below)`

W7 (row `CxBSDnFour1–3, BSDnTheta1–3`):
old: `Open: Birch's formula for `pq``
new: `(Birch's formula for `pq`: `birchPQ`, next row)`

W8 (row `V5Assembly, V5BirchSum`):
old: `Open: the hypothesis (C5-out) itself, see `docs/c5_scoping.md``
new: `(C5-out) is derived from the analytic hypotheses of C5 by `HeckeC5Assembly.c5_out` (below); those hypotheses are open, see `docs/c5_scoping.md``

W9 (top table, BSD row):
old: `even `n = 2p`, `2pq` (`p, q ≡ 5 mod 8`) below 500`
new: `even `n = 2p` (`p ≡ 5 mod 8`, `p < 500`) and `n = 2pq` (`p, q ≡ 5 mod 8`, `pq < 500`)`

W10 (top table, BSD row, optional precision):
old: `rank 1: `y² = x³ − p²x` for **every prime `p ≡ 5 (mod 8)` below 300**`
new: `rank 1: `y² = x³ − p²x` for **every prime `p ≡ 5 (mod 8)` below 300** (17 separate instances)`

## Proposed Lean changes (none required for correctness)

1. `sixteen_dvd_Sp` (M1): a corollary stated with `S := (K41.S p).1` and `κ a :=` the image of `K41.kappa (4a) p`
   in `CxQ`, so that the conditional result is about Birch's sum itself.
2. Non-vacuity (M2): a term of type `InvOrbit CxQ`, and ideally a model of (S), (K′), (Dist), `h2e` at `p = 17`, or
   a remark in the docstring that none exists yet.
3. Guards for the 8 unguarded cited theorems (M6).
4. `trusted_base.py`/`check_sorry.sh` agreement on `LSeries.Basic` (M8); `BridgeDH` imported or documented (M10).

## Follow-ups (2026-12-05)

- **M1: addressed.** `HeckeC5Birch.sixteen_dvd_birch` instantiates `sixteen_dvd_Sp` with `κ := K41.kappa` (cast into `CxQ`) and `S := (K41.S p).1`, discharging (S) (`birch_rsum`, `birch_hS`); the conclusion is `16 ∣ Re S_p ∧ Im S_p = 0`. The remaining hypotheses are still open (C1–C3).
- **M2: reduced, not closed.** `HeckeC5NonVacuity`: `InvOrbit CxQ` is inhabited (`orb3`, `invOrbit_nonempty`); `coc_even` (necessary condition) and `hyps_of_rho` / `sixteen_dvd_Sp_reduced` (sufficiency, with `ζ = 1`, `S = 0`, `Ev = Y = 0`) reduce joint satisfiability to a labelling `X` by odd-order torsion x-coordinates, odd under `σ`, whose `ρ = (X+i)/(X−i)` satisfies (Dist). The analytic labels at `p = 17` satisfy this to about `10⁻¹³` (`scripts/explore/audit/rho_true.py`); a Lean model needs 17-torsion values in `CxQ`. Small-torsion labellings (3-torsion, `(2±i)`-torsion) fail row 0 (`r0_search.py`). Note: since `ζ` is only required to satisfy `ζ^p = 1`, `ζ = 1` is allowed, which makes (S)/(K′) trivially satisfiable with `S = 0` in `sixteen_dvd_Sp`; this is why the Birch corollary, not `sixteen_dvd_Sp` itself, is the meaningful statement.
- **M6: closed.** `Audit/MillenniumAuditGuards` pins the 8 footprints (6 classical, 2 choice-free).

## Progress update (2026-12-05, commit `11c314d9`)

### Stage A re-run

`lean/scripts/audit_millennium.py` re-run at `11c314d9`; the ledger `docs/audit/millennium_trust_ledger_2026-12.md`
is replaced by its output.

| Check | `cc9ac027` (first run) | `11c314d9` (now) |
|---|---|---|
| Millennium modules compiled | 409 / 409 | 411 / 411 |
| Millennium/Bridge/CrossCheck audit files compiled | 112 / 114 | 113 / 115 (same two exceptions: `BridgeDH`, `CrossCheckBSDTheta`) |
| Guard blocks / unpaired | 135,048 / 0 | 135,195 / 0 |
| README identifiers cited | 674 | 729 |
| Cited theorems without a guard (M6) | 8 | **0** |
| "Not found" | 20 (notation: `a_p`, `E_p`, `S_p`, …) | 22: the same, plus `hDp`, `hDpb` (hypothesis names, not declarations) |
| Classical name in `Millennium/` with a row that does not say classical | 33 (M7) | 33 (unchanged; M7) |

Every identifier added to the README today resolves to a guarded name of the stated tier. All of today's route-C
modules live in `Constructive/` or `Millennium/` with guards `[propext, Quot.sound]`; none uses `Classical.choice`.
`check_sorry.sh` is clean on 7,927 files; the last full build is 11,743 jobs.

### Route C: what was added today (all choice-free, all registered)

| Modules | Result | Label |
|---|---|---|
| `CxEllTheta`, `CxEllProd` | complex-argument θ₁–θ₄; P1, P3; **T1** for all complex `a, b` | proved |
| `CxEllSym`, `CxEllDeriv`, `CxEllWr` | parity, half periods, quasi-periods; termwise derivatives of every order; **A4** (`ell_A4m`, multiplied ζ-addition), **A5** (`ell_A5`, Wronskian) | proved |
| `CxEllSpecial` | `θ₂(0) = θ₄(0)` (`ell_eps`), `π θ₃″(0) = −θ₃(0)` (`ell_kappa`) | proved |
| `CxEllFejU`, `CxEllCoef`, `CxEllCore`, `CxEllLiouville` | **elliptic Liouville** `ell_liouville` (entire + `ℤ[i]`-periodic ⇒ constant), `ell_liouville_odd` | proved |
| `CxSplitH`, `CxSplitH2` | split series `Hs` off `ℤ[i]`; uniform second-order remainder `Hs_rem` | proved (holomorphy itself open: `hsB = −π`) |
| `CxDist1`–`4` | `dist_t`, `dist_lim`: distribution relations for the class sums and class limits | proved |
| `CxDistLabel` | `dist_Dp`, `dist_Dpb`: (Dist) in the exact shape of `hDp`/`hDpb`, over `Cx` | proved (`Cx`, not `CxQ`) |
| `CxC1Cls`, `CxKg` | `c1_classes` (C1 class regrouping); `kg_of_c1`, `kg_phi`, `kg_of_lattice`: (Kg) | **conditional** on the lattice form of C1 (C1b open); the README says so |
| `HeckeC5Birch`, `HeckeC5NonVacuity` | `sixteen_dvd_birch`; `invOrbit_nonempty`, `coc_even`, `hyps_of_rho`, `sixteen_dvd_Sp_reduced` | M1, M2 follow-ups (above) |
| `Audit/MillenniumAuditGuards` | the 8 missing guards | M6 closed |

### Status of the hypotheses of `sixteen_dvd_birch` (the meaningful form of `sixteen_dvd_Sp`)

| Hypothesis | Status at `11c314d9` |
|---|---|
| (S) `S = Σ (a/p)κ(a)` | **discharged** for Birch's sum (`birch_hS`) |
| (K′) `p·κ(a) = (1−i)Σ ζ^{a(u²+v²)} e(φ1, φ2)` | **(Kg) proved outright over `Cx`** (`kg_c1b`, `CxC1Shell`/`CxC1b`, merged after `11c314d9`); open: the normalisation `κ ↔ (1−i)/p, Φ̂` and the `Cx → CxQ` transfer (C3) |
| (Dist) `hDp`, `hDpb` | **proved over `Cx`** in the exact shape (`dist_Dp`, `dist_Dpb`) for `e = LgG ∘ β`; open: the `Cx → CxQ` identification (C3) |
| `2e(0,0) = 1 + i` | open (C3 normalisation) |
| cocycle at `u₂`, the `[i]`-action on `E`, `X`, `Y` | open (C3-5/C3-6: X identities, ID4) |
| `InvOrbit` data at every label | type inhabited (`orb3`); the analytic orbits are C3-7 |

C3 progress toward these: C3-0, C3-1, C3-2 and the special values done; C3-4's Liouville lemma done; C3-3 has the
remainder bound, with `hsB = −π` (theta transformation at real shifts), the local form at 0, symmetries and the
link to C2 open; C3-5 to C3-8 not started.

### New findings

| # | Severity | Finding | Fix |
|---|---|---|---|
| M12 | low (documentation) | The `HeckeC5Assembly` docstring describes `r` as "`r ≡ i mod π`" (`p ∣ a₀ + b₀r`). Under that convention the analytic table satisfies (Dist) with `π` and `π̄` exchanged (`dist_Dp_conj`, `dist_Dpb_conj`), not `hDp`/`hDpb` as written. Not a defect in the theorem: `sign_choice` shows `p ∣ a₀ − b₀r` or `p ∣ a₀ + b₀r`, and the other hypotheses are invariant under `b₀ ↦ −b₀`, so choosing the sign of `b₀` puts the data in the form `hDp`/`hDpb` expect | change the docstring to `r ≡ i mod π̄` (`p ∣ a₀ − b₀r`), or state both conventions |
| M13 | info | `sixteen_dvd_Sp` allows `ζ = 1` (only `ζ^p = 1` is required), which makes (S)/(K′) satisfiable with `S = 0`; recorded in the M2 follow-up. `sixteen_dvd_birch` fixes `κ`, so it is unaffected | none needed; optionally require `ζ ≠ 1` (primitive root) |

No defect in any headline claim. Remaining open items from the first run: M7, M8, M9, M10, M11 (unchanged).

### Update (2026-12-05, later): `sixteen_dvd_birch_analytic`

`HeckeC3Transfer`, `HeckeC3Norm` make ζ, κ and e concrete (`ζ = e(1/p)`, `κ = κ(4a/p)`, `e = eT = cN·LgG∘β`) and
discharge (S), (K′), (Dist) and `2e(0,0) = 1 + i`. `sixteen_dvd_birch_analytic` (guarded, `[propext, Quot.sound]`)
concludes `16 ∣ Re S_p ∧ Im S_p = 0` for every prime `p ≡ 1 (mod 8)`, with remaining hypotheses only `hcoc`, `hEσ`,
`hXσ`, `hYσ`, `Ob`, all about the concrete table `eT` (C3-5 to C3-8). M13 no longer applies to this form (ζ is fixed
to `e(1/p)`). Label: **conditional**; the README says so. The result `16 ∣ S_p` is a lower bound and gives no
`S_p ≠ 0` by itself (`docs/hecke_scoping.md`).

## Progress update (2026-12-05, evening, commit `3d1ce5a4`)

### Stage A re-run

| Check | `11c314d9` (noon) | `3d1ce5a4` (now) |
|---|---|---|
| Millennium modules compiled | 411 / 411 | 438 / 438 |
| Millennium/Bridge/CrossCheck audit files compiled | 113 / 115 | 117 / 119 (same two exceptions: `BridgeDH`, `CrossCheckBSDTheta`) |
| Guard blocks / unpaired | 135,195 / 0 | 135,425 / 0 |
| README identifiers cited | 729 | 801 |
| Cited theorems without a guard | 0 | 0 |
| "Not found" | 22 | 24: notation, plus hypothesis names (`hDp`, `hDpb`, `hcoc`) and a file-name fragment (`S13`) |
| Classical name in `Millennium/` with a row that does not say classical (M7) | 33 | 33 |

Every identifier added since noon resolves to a guarded name of the tier the README states: the new choice-free
results (`curve_pointsP1`, `zhao_iff_lt20000`, `cTT_mod8_prime`, `LamP_one_ne_of_Tunnell`, `kg_c1b`, `zH_hasDeriv`,
`sixteen_dvd_birch_analytic`, …) are `[propext, Quot.sound]` or less; the new BSD statements (`rank_Ep1`,
`BSD_Ep17`, `BSD_Ep1_lt5000`, `BSD_Ep1_of_Tunnell`, …) are classical bridges in `Audit/`. Full build 11,783 jobs;
`check_sorry.sh` clean on 7,967 files. The kernel range checks use `decide +kernel`, never `native_decide`.

### New headline claims since noon, ledger

| Claim | Lean name | Label | Hypotheses (checked in source) |
|---|---|---|---|
| Only 2-torsion rational points on `y² = x³ − p²x`, every prime `p ≡ 1 (8)` with `(−4)^((p−1)/8) ≢ 1 (p)` | `P1.curve_pointsP1` | **proved**, uniform in `p` | `IsPrime p`, `p % 8 = 1`, `P1.Zhao p` |
| rank `E_p(ℚ) = 0` on that family | `rank_Ep1` | **proved** (classical bridge) | same |
| BSD for `E_17` | `BSD_Ep17` | **proved**, unconditional | none |
| `P1.Zhao p ↔ p ≠ x² + 32y²` for `p < 20000` | `zhao_iff_lt20000` | **finite verification** (sound + complete checker, kernel) | `p < 20000`, prime, `p ≡ 1 (8)` |
| BSD for every prime `p ≡ 1 (8)`, `p < 5000`, `p ≠ x² + 32y²` (80 curves) | `BSD_Ep1_lt5000`, `BSD_Ep1_lt5000Q` | **proved**, unconditional (finite verification of `S_p ≠ 0` plus the uniform descent) | `p < 5000`; completeness of the 80-prime list is kernel-checked (`mem_zhaoL5000`) |
| BSD on the whole family from `S_p ≠ 0` | `BSD_Ep1_of_S` | **conditional** on `S_p ≠ 0` | — |
| `Λ_p(1) ≠ 0`, and BSD, for every prime `p ≡ 1 (8)`, `p ≠ x² + 32y²` | `LamP_one_ne_of_Tunnell`, `BSD_Ep1_of_Tunnell` | **conditional** on Tunnell's identity `TunO.Tunnell p : S_p = c(p)²` (a published theorem, Tunnell 1983 via Waldspurger; assumed, not axiomatised) and, for BSD, on both `P1.Zhao p` and `p ≠ x² + 32y²` (equivalent by Barrucand–Cohn; proved only below 20000) | stated as hypotheses; the README says so |
| (Kg) outright | `kg_c1b` | **proved** (over `Cx`) | `p ≡ 1 (4)`, `p ∣ r² + 1` |
| `16 ∣ Re S_p ∧ Im S_p = 0`, every prime `p ≡ 1 (8)` | `sixteen_dvd_birch_analytic` | **conditional** on `hcoc`, `hEσ`, `hXσ`, `hYσ`, `Ob` for the concrete table (C3-5..8) | a lower bound; gives no `S_p ≠ 0` |

**Non-vacuity of the Tunnell hypothesis.** `TunO.Tunnell p` is stated with exact counts over ℤ³ (no square-root
fuel), and is shown equal to the repo's older `Th3h.predS` form for `p < 2⁶⁴` (`Tunnell_of_predS`, `isqrtN_ok`).
It is consistent with the kernel-computed Birch sums as far as checked here: the 80 values `S_p ∈ {16, 144}` below
5000 are squares of integers `≡ 4 (mod 8)`, as `cTT_mod8_prime` predicts (the individual `c(p)` were not compared in
Lean except `cTT 17 = −4`, `S_17 = 16`); `docs/conjectures.md` records `S_p = c²` numerically for the first 300 primes. The hypothesis is a theorem in the literature, not a conjecture.

**Literature caveat.** The identification of the descent family with Razar's / Bastien's criterion, and Barrucand–
Cohn itself, were seen in secondary sources only (`docs/rank0_p1mod8_scoping.md`); the Lean results do not depend
on them (the family is defined by `P1.Zhao`, and the equivalence with `p ≠ x² + 32y²` is kernel-checked where used).

### Off-Lean findings recorded today

- C3′ (`docs/c3prime_scoping.md`): proved on paper, equivalent to Barrucand–Cohn; the orbit count gives
  `c ≡ 4(1 + e) (mod 8)` without class numbers (now in Lean as `cTT_mod8_prime`, one direction).
- New tested conjecture M16 (`docs/conjectures.md`): `S_p ≡ (h + 8[p ≠ x² + 64y²])² (mod 128)`.

### Findings

| # | Severity | Finding | Fix |
|---|---|---|---|
| M14 | low (stale summary, understating) | The README's top summary row for BSD did not mention the `p ≡ 1 (mod 8)` results | **fixed** in this commit |
| M15 | info | `BSD_Ep1_of_Tunnell` takes both quartic hypotheses (`P1.Zhao p`, `p ≠ x² + 32y²`); they are equivalent, but the equivalence is formalised only below 20000 | a uniform Barrucand–Cohn proof is in progress |

No defect in any headline claim. Open from earlier: M7–M11 (unchanged), M12 (docstring convention, unchanged).

### Update (2026-12-05, late): M15 closed

`BSDp1BC*` prove Barrucand–Cohn's quartic step uniformly (`BC.zhao_iff`: `P1.Zhao p ↔ p ≠ x² + 32y²` for every
prime `p ≡ 1 (mod 8)`, `[propext, Quot.sound]`). `Audit/BridgeBSDp1BC` restates the rank-0 and Tunnell-conditional
BSD results with the single hypothesis `p ≠ x² + 32y²` (`rank_Ep1_ne`, `BSD_Ep1_of_Tunnell_ne`). **M15 closed.**
The only hypothesis left for BSD on the whole family is Tunnell's identity at `p` (a published theorem, taken as a
hypothesis).

### Update (2026-12-05, night): three merges

All three verified by the merge routine (guard footprints counted on the branch diff, no sorry / axiom /
native_decide, full capped build green, `check_sorry` clean).

1. **C3-5, X identities** (`CxEllX`, `CxEllX2`, `CxEllX3`, `CxEllDup`; 48 guards, all `[propext, Quot.sound]`).
   `X = θ₃(πz)²/θ₁(πz)²` is handled as a numerator/denominator pair, so nothing divides and no apartness is used.
   Unconditional: evenness, `ℤ[i]`-periodicity, `X(v₀) = 0`, `ε = X(½) = 1`, the duplication formula
   `ellX_dup` (`X(2z)·4X(X²−1) = (X²+1)²`), the doubling recursion `ellX_rec`, orbit closure `ellPhi_hom` /
   `ellPhi_rev`. **Conditional:** ID2 (`ellX_ID2m`, `X(iz) = −X(z)`) and ID3 (`ellX_ID3m`) take the θ
   transformation laws `EllCM`, `EllDist` as explicit hypotheses (checked numerically to ~69 digits, not in Lean).
   κ = 0 and `℘ = ϖ_θ²X` are not done.
2. **C3-4, link groundwork** (`CxEllLinkD`, `CxEllLinkB`, `CxEllPer`; 18 guards, all choice-free). `D` is defined
   off the lattice with `lnkD_eq`, its symmetries (antiperiodic, `i`-shift factor, even), holomorphy and uniform
   continuity bounds, and periodic-integral lemmas. **The link itself (`D ≡ 0`) is not proved**; the planned route is
   Fourier analysis on horizontal strips.
3. **Fast κ** (`BSDp1FastS`, `BSDp1FastS1`–`S14`, `BSDp1FastSAll`, `Audit/BridgeBSDp1Fast`). `fastNe_sound` and
   `S_ne_lt20000` are `[propext, Quot.sound]`; the soundness argument is that `S_p ≢ 0 (mod 2⁶⁴ + 1)` implies
   `S_p ≠ 0`, via the ring map `ℤ[i] → ℤ/(2⁶⁴+1)`, `i ↦ 2³²`. `BSD_Ep1_lt20000` (classical bridge,
   `[propext, Classical.choice, Quot.sound]`): **unconditional BSD for all 285 primes `p ≡ 1 (mod 8)` below 20000 with
   `p ≠ x² + 32y²`** (80 before). Completeness of the prime list is kernel-checked (`mem_zhaoL20000F`).

**Status of the family `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`:** rank 0 for all `p`; BSD unconditional for `p < 20000`;
BSD for all `p` conditional only on Tunnell's identity at `p`.

**Route C:** the honest status is unchanged in kind. Open: the link (`D ≡ 0`), `EllCM` / `EllDist`, C3-6 (ID4), C3-7
(apartness / `InvOrbit` data), C3-8 (setoid-to-ring transfer). Even when complete, route C gives only `16 ∣ S_p`, not
`S_p ≠ 0`.

No new findings; no defect in any headline claim.

### Update (2026-12-05, later): theta transformation laws and the link

Both merges verified by the merge routine (guard footprints counted on the branch diff, no sorry / axiom /
native_decide, full capped build green, `check_sorry` clean).

1. **`EllCM`, `EllDist` proved** (`CxEllUniq`, `CxEllThInt`, `CxEllCM`, `CxEllDist`; `16ec532e`; 46 guards, 45 at
   `[propext, Quot.sound]` and `eu_floor` at `[propext]`). The engine is a uniqueness theorem `eu_zero` (an entire
   `G` with `G(z+1) = G(z)`, `G(z+i) = w·e^{−2πiz}·G(z)`, `∫₀¹ G = 0` vanishes) plus `∫₀¹ θ₃(πu) du = 1`. For
   `EllDist`, `e^{−π(1+i)w²/2}·θ₂θ₄(πuw)` has θ₃'s multipliers; invertibility of the constant uses
   `θ₃(0)⁴ = 2θ₂(0)²θ₄(0)²` and the new bound `1 ≤ Re θ₃(0)`. **ID2 and ID3 of C3-5 are now unconditional**
   (`ellX_ID2m_uncond`, `ellX_ID3m_uncond`). The earlier numerical-only status of these laws is superseded.
2. **The link proved** (`CxEllLinkF/N/J/K/V`, `CxEllLink`; `ed622762`; 44 guards, all `[propext, Quot.sound]`).
   `ell_link`: `θ₁(πz)·(Hs(z) − 2πi·Im z) = π·θ₁′(πz)` for every `z` off `ℤ[i]` (rate-`k` hypothesis `LA k z`), via
   `lnkD_zero`. The proof is Fourier analysis on horizontal strips (coefficient constancy, `i`-shift recursion,
   reflection, no jump across `y = 0` using a bound on `D` near the lattice, Fejér at rational points, then lattice
   shifts and uniform continuity). It avoids deciding whether a rational is an integer.

**Minor finding.**

| # | Severity | Finding | Fix |
|---|---|---|---|
| M17 | low (maintainability) | `CxEllCore` (hence `CxEllLiouville`) and the `CxEllX` chain both define `Cx.elK`, so they cannot be imported together; `CxEllUniq` duplicates the needed Liouville helpers under `eu_*` names | rename one `elK` and dedupe; not urgent, no soundness impact |

**Route C, current status.** Proved: C3-3 theta identities, C3-4 the link, C3-5 apart from `℘ = ϖ_θ²X`
(κ = 0 is `ell_kappa`; the assembly is in progress). In progress: C3-6 (ID4, route γ, apartness taken as hypotheses),
C3-7 (θ₁ lower bounds and `InvOrbit` data at `p`-torsion). Open: C3-8 (setoid-to-ring transfer into `CxQ`). The
caveat stands: even complete, route C gives `16 ∣ S_p`, not `S_p ≠ 0`.

**BSD family `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`:** unchanged since the night update (rank 0 for all `p`;
BSD unconditional below 20000, 285 curves; BSD for all `p` conditional only on Tunnell's identity).

No defect in any headline claim.

### Update (2026-12-05, latest): C3-5 complete

Merged and verified by the merge routine (`52aae459`; guard footprints counted on the branch diff, no sorry / axiom /
native_decide, full capped build green with 11830 jobs, `check_sorry` clean on 8014 files).

- **`℘ = ϖ_θ²X` with `κ = 0`** (`CxEllWp`; 8 guards, all `[propext, Quot.sound]`). `ell_wp`:
  `θ₃(0)²·(−ζ_H′(z))·θ₁(πz)² = (π·θ₁′(0))²·θ₃(πz)²` for `z` off `ℤ[i]`, where `ζ_H′` is `hsA`, the derivative from
  `zH_hasDeriv`; value form `ell_wp_val` given inverses of `θ₃(0)` and of `θ₁(πz)²`. The proof differentiates the
  link (`ewp_dlink`), then applies the existing Wronskian `ell_A5` and `ell_kappa` (`π·θ₃″(0) = −θ₃(0)`). New
  supporting lemmas: `ewp_hsA_rate` (`ζ_H′` does not depend on the convergence rate) and `ewp_unique` (derivative
  uniqueness on general sets). `κ = 0` is built into `ell_wp`; there is no separate statement `℘ − ϖ_θ²X ≈ 0`.

**Route C, current status.**

| Step | Status |
|---|---|
| C3-3 theta identities | proved |
| C3-4 the link (`ell_link`) | proved |
| C3-5 X identities, ID2, ID3, DUP, orbit closure, `℘ = ϖ_θ²X` | **proved, all unconditional** |
| C3-6 ID4 (route γ) | in progress, apartness taken as hypotheses |
| C3-7 θ₁ lower bounds, `InvOrbit` data at `p`-torsion | in progress |
| C3-8 transfer from `Cx` to `CxQ`, discharge of `hXσ` | in progress |

The caveat stands: even complete, route C gives `16 ∣ S_p`, not `S_p ≠ 0`. BSD status for the family
`p ≡ 1 (mod 8)`, `p ≠ x² + 32y²` is unchanged. Open findings: M7–M12 and M17 (unchanged). No new findings; no defect in
any headline claim.

### Update (2026-12-05, end of day): C3-6, C3-7, C3-8 merged; name clashes

All merges verified by the merge routine (guard footprints counted on the branch diff, no sorry / axiom /
native_decide, full capped build green, `check_sorry` clean; last build 11848 jobs, 8032 files).

1. **C3-6, ID4 by route (γ)** (`CxEllID4`, `CxEllID4b`; 16 guards, all `[propext, Quot.sound]`). (E2) `ell_E2m` /
   `ell_E2`; `S(v₀) = −2h`, `S(½) = 2ih`; `ell_ID0` (`X(z₂) = i`, `d = −4ih`, `z₂ = (1−i)/4`); **`ell_ID4`**
   `(S(w) + S(iw))(x² + 1) = 4h(x² − 1)`; **`ell_ORB`**, the C5 form `ORB/ϖ = 2(1+i)(x² − 1)s`. Non-vanishing enters
   only as explicit inverse data.
2. **C3-7, apartness and orbit data** (`CxEllApart`, `CxEllApart2`, `CxEllApart3`, `CxEllOrbit`; 46 guards, all
   choice-free). `ap_th1_box`: `‖θ₁(π(A+Bi)/(N+1))‖ ≥ (1/48)(|A|+|B|)/(N+1)`; inverses of `θ₁(πw)`, `θ₁(πw)²` at every
   rational point off `ℤ[i]`, and of `XN`, `X ∓ 1` at `p`-torsion; `apOrbit`, a Cx-level `InvOrbit` with period `k`
   (`2ᵏ ≡ ±1 mod p`, a hypothesis).
3. **C3-8, transfer to `CxQ`** (`HeckeC3Cx*`; 66 guards, 65 at `[propext, Quot.sound]`, `mulmod_ne` at `[propext]`).
   Generic `Cx → CxQ` transfer; torsion points `wpt` with `wpt_sig` (the label action is `w ↦ iw` mod `ℤ[i]`; the
   naive point `(x + yi)/p` is wrong); assembly through `sixteen_dvd_Sp_of_orb` (the (ORB) route needs no cocycle,
   `Ev` or `Y`); `hXsig_torOrbit` (the transferred `hXσ` for C3-7's orbits, given the period).

**Finding M18 (medium, latent): declaration-name clashes are not checked by the build.** The lakefile builds every
module by glob and never compiles the root `TDLean.lean` (it maps more than the memory cap), so two modules defining
the same name are only caught when some file imports both. Route C hit three (`Cx.cmW`, `Cx.ellHD`, `Cx.elK`), which
forced C3-8 to split its assembly across three import worlds.
- **Fixed for route C** (`a0305854`): renamed to `cmQW` (`CxEllThInt`, `CxEllCM`, `CxEllDist`), `ellHDr` (`CxEllWr`),
  `elKc` (`CxEllCore`). A test file importing all 16 route-C modules together (the C5 targets, all `HeckeC3Cx*`, the
  orbit, ID4, `℘`, link and Liouville modules) compiles cleanly. M17 is closed by the same commit.
- **Still latent elsewhere:** a textual scan finds 71 duplicate fully-qualified names. 58 are the intentional copies in
  `Audit/CrossCheckBSDTheta` of `BSDTheta`; about 13 are scattered (`Cx.gq`, `Cx.hsB`, `Cx.lamI`, `Cx.BT`,
  `Cx.exp_ge_one`, `Cx.qfin`, `Cx.rint_sub_right2`, `BSD.CF.sq_inj`, `BSD.MCx.TP_bd`, `PureReal.C.n1_one_le`,
  `PureReal.C.zetaC_strip`, `PureReal.Q.mul_pos`, `PureReal.Q.one_nonneg`). No soundness impact; they only block
  future joint imports. Suggested fix: rename, and add the scan to CI.

**Route C, current status.**

| Step | Status |
|---|---|
| C3-3 theta identities, C3-4 link, C3-5 X identities / `℘ = ϖ_θ²X` | proved, unconditional |
| C3-6 ID4 | proved, with non-vanishing as hypotheses |
| C3-7 apartness, orbit data | proved; inverses of `X² + 1` and `h` in progress |
| C3-8 transfer, (ORB)-route assembly | proved, modulo the items below |

**Open for a complete route C:**
- **`heH`**: the identification `e(v) = H(z₂ + w_v)/ϖ` of C2's `L_g` table with C3's `H`. It is not proved anywhere and
  was not one of the scoped C3 steps; scoping is in progress (including whether C5 can take the `H`-table directly).
- Inverses of `h` and of `θ₁(π·)²` at `z₂`, `v₀`, `½`; apartness of `z₂ + w_v` from the lattice; the period
  `2ᵏ ≡ ±1 (mod p)`.

The caveat stands: even complete, route C gives `16 ∣ S_p`, not `S_p ≠ 0`. BSD status for the family
`p ≡ 1 (mod 8)`, `p ≠ x² + 32y²` is unchanged. Open findings: M7–M12, M18 (partly fixed). No defect in any headline
claim.

### Update (2026-12-05, night 2): heH finding, C3-7 complete, route C reduced to heH′

All merges verified by the merge routine (guard footprints counted on the branch diff, no sorry / axiom /
native_decide, full capped build green, `check_sorry` clean; last build 11856 jobs, 8040 files).

**Finding M19 (high for route C, caught before any claim depended on it): the identification heH as first
stated is false.** C3-8's assembly took `e(v) = H(z₂ + wpt v)/ϖ` as its remaining hypothesis. The heH scoping
(`docs/heH_scoping.md`, `56877a7a`) found it fails numerically by an amount of order `p` (17.8 at `p = 17`, 104 at
`p = 97`, 60-digit arithmetic), for two reasons: C2's class sums produce `conj(H)`, not `H`; and the class of `β` sits
at `β/g`, `g = (2+2i)p`, not at `β/p`. **Corrected identity heH′:** `e(v) = H(z₂ + w′_v)/ϖ` with
`z₂ + w′_v = conj(β_v)/g` exactly. *Numerical:* ≥ 56 digits at all labels, `p = 17, 41, 73, 89, 97`, both `r`
(≈ 49,000 checks); (ORB) holds with `X(w′_v)` to 10⁻⁵⁷. *Paper proof* L1–L5, each step checked against the Lean
definitions. No theorem in main asserted the false form (it was only ever a hypothesis), so no headline claim was
affected; the `wpt`-based concrete instance (`torData`, `orbShape_W`, `HvW`) is superseded by the `wB` versions below.
Route (b) (feeding H-values to C5 directly) does not avoid heH′: the table reaches `S_p` only through (K′).

1. **C3-7 complete** (`CxEllHInv`, `CxEllApart4`, `CxEllOrbTors`; `002b89f0`; 36 guards, all `[propext, Quot.sound]`).
   `id4h_inv` (inverse of `h` via the link at `z₂` and a one-variable theta series, `‖M⁻¹G‖ ≥ 1/3`; the route through
   `ell_ID0` was circular and avoided); `ell_ID0_uncond` (`X(z₂) = i`); inverses of `X ∓ i`, `X² + 1`; `z₂ ± w`,
   `z₂ ± iw` off the lattice; **`ell_ORB_tors`**, **`ell_ID4_tors`** at every `w = (A+Bi)/p`, `p` odd,
   `¬(p ∣ A ∧ p ∣ B)`, with every non-vanishing hypothesis discharged.
2. **heH′ step S5** (`HeckeC3CxB`, `HeckeC3CxBW`, `HeckeC3CxBFinal`; `31311088`; 39 guards: 36 at
   `[propext, Quot.sound]`, `per2_of_cast` at `[propext]`, `wbA`/`wbB` axiom-free). Corrected points `wB` with
   `wB_conj` (`z₂ + w′ = conj(β)/g`), σ acting by `−i`, `orbShapeB_W` with no remaining analytic hypotheses; the
   period is discharged (`two_pow_half` from `CF.euler_leg`, `P1.leg_two_p1`). **`sixteen_dvd_birch_heH`:
   `16 ∣ Re S_p` and `Im S_p = 0` for every prime `p ≡ 1 (mod 8)`, conditional only on heH′** (plus the global data
   `a₀, b₀, r, c` that every route-C assembly takes).

**Route C, current status.** Every analytic step C3-3 … C3-8 is proved. The single remaining hypothesis is heH′, the
identification of C2's `L_g` table with C3's `H` at `w′_v`: steps S1–S3 (class sum = `(1/M)·conj(Hs)`, the
`(1+i)`-isogeny, `Hs(z̄) = conj Hs(z)`) are in progress, and S4 (assembly, est. 0.25–0.4 kloc) follows. The caveat
stands: route C gives `16 ∣ S_p`, not `S_p ≠ 0`.

BSD status for the family `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²` is unchanged. Open findings: M7–M12, M18 (partly fixed).
M19 is resolved in the sense that the false form is no longer used; heH′ itself is open. No defect in any headline
claim.

### Update (2026-12-05, final): route C closed

`HeckeC3HeH` (S4 of `docs/heH_scoping.md`; 11 guards, all `[propext, Quot.sound]`; full build green, 11861 jobs,
`check_sorry` clean on 8045 files) proves heH′ (`heHB`) and closes route C:

**`HeckeC3Cx.sixteen_dvd_birch_uncond`**: for every prime `p ≡ 1 (mod 8)` and any `a₀, b₀, r, c` with
`p = a₀² + b₀²`, `b₀` even, `a₀ + b₀ ≡ 1 (mod 4)`, `p ∣ r² + 1`, `p ∣ c − 2a₀`:
`16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0`. Choice-free.

- **Statement check (principle 2).** The conclusion is about the real Birch sum `K41.S p` (this resolves M1's concern
  for the final result: `κ` and `S` are no longer free). The inputs always exist for such `p` (two squares, a square
  root of `−1`); they are taken as data, not constructed. Consistent with the kernel evaluations: `S_41 = 0`,
  `S_17 = 16`, and `S_p ∈ {16, 144}` for the 80 family primes below 5000.
- **Non-vacuity (M2).** The orbit data are now built (`apOrbit`, `torOrbitB`), and every analytic hypothesis of the
  C5 assembly is discharged, so M2 is closed for the route actually used.
- **What it is not.** A divisibility, not `S_p ≠ 0`; it proves BSD for no new curve. It is a machine-checked,
  choice-free proof of known mathematics (the Hecke-character route to `16 ∣ S_p`).

Open findings: M7–M12, M18 (partly fixed). M1 and M2 closed for the final route. No defect in any headline claim.

### Update (2026-12-06): uniform S_p ≠ 0 reduced to one statement; Poincaré pilots

All Lean merges verified by the merge routine (guard footprints counted on the branch diff, no sorry / axiom /
native_decide, full capped build green, `check_sorry` clean; last build 11880 jobs, 8064 files).

**BSD, uniform `S_p ≠ 0` for `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`.**
- **Scoping** (`docs/sp_nonzero_scoping.md`, `94b3c664`). Verdict: not reachable with mathematics identified so far.
  The gap is one 2-adic digit beyond route C (`S_p ≢ 0 mod 32`). *Exact computation* with the Lean κ recursion (no
  Tunnell assumed), all 2384 primes `p ≡ 1 (mod 8)` below 10⁵: `16 ∣ S_p`, `Im S_p = 0` everywhere; on the family
  `S_p ≡ 16 (mod 128)` with `S_p/16` an odd square; for `p = x² + 32y²`, `S_p ≡ 0 (mod 64)`. No local refinement of
  route C's orbit count can give the digit (the decomposition group at 2 is not contained in the relevant subgroup);
  it is a global trace congruence. The only known Waldspurger-free proof is Zhao 2001 (MPCPS 131), step 4, which is
  paywalled and has not been read here.
- **`HeckeC3Digit`** (`ef59e525`; 10 guards `[propext, Quot.sound]`; bridge `BridgeBSDp1Digit` classical). The
  digit lemma `mod32_of_step4`; the named condition `ZhaoStep4 p` on route C's quantity `z = τ_p·W`;
  `birch_mod32_of_zhao`, `S_ne_of_zhao`, `LamP_one_ne_of_zhao`; `BSD_Ep1_of_ZhaoStep4`. **Uniform BSD for the family
  now rests on exactly one named, unproved statement.** It is stated on `z` rather than `W` because `τ_p² = p` in
  `CxQ` is not formalised. It cannot be kernel-checked even at `p = 17` (`z` is built from limits).
- A probe of whether the `(1+i)`-distribution relation across 2-power torsion forces the digit is running.

**Poincaré (scoping and two choice-free pilots).**
- **Scoping** (`docs/poincare_scoping.md`, `5de81bcb`). The combinatorial statement is Π⁰₂ (Π⁰₁ with Mijatović's
  bound), so choice and excluded middle are removable in principle (Shoenfield; Friedman/Dragalin), assuming
  Perelman's proof formalises in second-order arithmetic (plausible, unchecked). In practice the breaking point is
  nested compactness-and-contradiction arguments (Cheeger–Gromov, κ-solutions, canonical neighbourhoods), which need
  dependent choice; our tier excludes even countable choice. Full choice-free Perelman: a research programme
  (10⁵–10⁶ lines), not a project. Bridge to `Poincare3`: 60–170 kloc (Moise), *uncertain*.
- **2-D pilot** (`Topology2D/`, `b88961fb`; 33 guards, 25 `[propext, Quot.sound]`, 8 axiom-free; ~3.1 kloc).
  `sphere_of_chi`: a closed connected combinatorial surface with χ = 2 is move-equivalent to ∂Δ³; `chi_of_acyc`
  (H₁(F₂) = 0 ⇒ χ = 2), `chi_le_two`. "Simply connected" is replaced by H₁(F₂) = 0; the π₁ version needs a
  Hurewicz-type lemma. Move-equivalence is not proved equal to PL-homeomorphism (Pachner's theorem, cited only).
- **M2, 3-manifold kernel** (`Topology3D/`, `3d1b76e1`; 165 guards, all ≤ `[propext, Quot.sound]`, 18 axiom-free;
  ~2.1 kloc, Lean core only). The statement `PoincareComb` and `PoincareCombUpTo N`; simple connectivity by witness,
  sound and complete for the word problem; ℤ/2 homology; Pachner moves; kernel checks on ∂Δ⁴, a 13-tetrahedron
  subdivision, S²×S¹. **Not proved:** relabelling invariance, agreement of the two Betti computations, Pachner moves
  preserving closedness; the vertex-link condition ("closed surface with χ = 2") is not yet connected to
  `sphere_of_chi`.
- **Lesson.** Combinatorial topology fits the choice-free tier; every leak came from library conveniences
  (`beq_self_eq_true`, list `erase` lemmas, `simp` on length mismatches, `omega` on ¬/↔/∨ goals), never from the
  mathematics.

**Finding M20 (low, build hygiene).** New top-level directories are invisible to the build until a lakefile glob is
added (the root `TDLean.lean` is not compiled; see M18). `Topology2D` and `Topology3D` globs were added at merge.

**Process note (info).** A worktree hook blocks shell commands containing the substring `git`; the module name
`HeckeC3Digit` tripped it, and the agent ran its capped builds through a scratchpad script instead (inspected: it
only runs `lake build` on its own modules). No git command was run through it.

Open findings: M7–M12, M18 (partly fixed), M20. No defect in any headline claim. BSD status: unconditional for 285
curves below 20000; for the rest of the family conditional on Tunnell's identity, or on `ZhaoStep4`.

### Update (2026-12-06 evening – 2026-12-08): uniform S_p ≠ 0 proved; BSD split; quartic and sextic twists

All Lean merges verified by the merge routine (guard footprints counted on the branch diff, no sorry / axiom /
native_decide, grep for the known choice leaks, full capped build green, `check_sorry` clean; last build 12013 jobs,
8194 files, `c25ebe2d`).

**Correction to the 2026-12-06 status line.** That update said uniform BSD on the family rests on `ZhaoStep4`. Later
the same day route C+ was re-reduced, first to `PlaceAt2` (`320a5be8`, `HeckeC3PlaceFinal`), then to the weaker
consumer interface `PairCong` (`2474d5d7`, `pairCong_of_placeAt2`, `S_ne_of_pairCong`), which needs no map out of
`CxQ`. `ZhaoStep4` and `PlaceAt2` are no longer on the critical path; both remain as stated alternatives.

**BSD, uniform `S_p ≠ 0` for `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`: proved.**
- **Consolidation scoping** (`docs/paircong_consolidation.md`, `c4bbdcf2`): route C's `x₀` is ramified at 2 (B1),
  so the existing `TorBridge.localWit_of_torAct` cannot be applied (see M21). Plan: base ring ℤ₍₂₎[i], algebra
  A = R[T]/F_off, generator u = (1 − Dx₀²)/4, extension B′ = A[1/u][S]/(S² − (1−4T)/D); Frobenius σ_{1+i}u ≡ u²
  gives separability, decidability and reducedness.
- **Built** (`5ffaa6ec` … `7452376c`; 21 modules `HeckeC3*`, 221 guards counted at the registration commits, all
  `[propext, Quot.sound]` or smaller): `edsRoot` (ψ_p vanishes at route C's p-torsion, via the θ₁ EDS relation), L0/L1 (ℤ₍₂₎[i], R[T]/F,
  Frobenius lemmas, pseudo-division), L2 (`psiU_root`, `FOffData`, `rootPoly_route`: `RootPoly` from primality alone,
  a, b from Fermat's two-squares theorem), L3 (`torAct_u`, `routeCHyp_nonempty`, `localPC_eI` at inertia,
  `HeckeC3WLab`: labels are units 1 + (1+i)y), **`localWit_of_torAct_u`** (`den_can` replaces the unsatisfiable
  `hden`), **`pairCong_family : IsPrime p → p % 8 = 1 → PairCong p`** (no further hypothesis), **`S_ne_family`**.
- **Bridge** `Audit/BridgeBSDp1Family.BSD_Ep1_family` (classical): `∃ W, IsMinimalModel W E_p ∧ BSDAt W E_p` for
  every prime p ≡ 1 (mod 8) with p ≠ x² + 32y². Supersedes `BSD_Ep1_lt20000` and the Tunnell- and `ZhaoStep4`-
  conditional forms.

**BSD, rank-1 family p ≡ 5 (mod 8).** `BSDp5E317 … E461` (`7053fcaf`, `75e830ec`, `cf9ab48e`): unconditional BSD for
every prime p ≡ 5 (mod 8) below 500 (24 curves, one certificate each: Re Λ′(1) ≥ 100 and a Heegner point). Still
prime by prime; no uniform statement.

**The Clay statement split, and the CM class** (`Audit/BSDHyp`, `BSDCM`, `BSDLedger`, `0e9a61f5`; 15 guards,
classical). `BSD_iff_hyps : BirchSwinnertonDyer ↔ ∀ E elliptic, ContinuationHyp E ∧ BSDRankHyp E` (exact;
`L_eq_of_minimal`: global minimal models differ by an integral change with u = ±1 and give the same `L`; uniqueness
of the continuation by the identity theorem). `IsCMoverQ E := E.j ∈ cmJ13` (the 13 CM j-invariants),
`BirchSwinnertonDyerCM`, sanity `Ep_CM`, `E11_not_CM`. Ledger: both hypotheses for y² = x³ − x, every p ≡ 3 (mod 8),
the p ≡ 1 family, p = 41, the 24 primes p ≡ 5 (mod 8) below 500 (`ledger_p5_complete`); `ledger_nonvacuous`
(infinitely many CM curves, via Dirichlet). Not shown: that either hypothesis is non-trivial (only satisfiability).

**CM continuation scoping** (`docs/cm_continuation_scoping.md`, `c0c49c51`; scripts `scripts/explore/cm/`). The 13
j-invariants tabulated with orders, base curves, minimal models, conductors, root numbers and Hecke characters,
checked numerically (a_p for p < 1500, aₙ for n ≤ 400; labels without * are cited, unchecked). The theta/Mellin side
is uniform over the class-number-1 fields; the arithmetic step a_p = Tr ψ(𝔭) is elementary for j = 0, 1728 and their
isogenous orders, plausibly elementary but high-risk for d = −7, −8, and needs Deuring's theorem for d = −11, −19,
−43, −67, −163. Correction to the brief recorded there: j = −3375 is the maximal order of ℚ(√−7).

**Quartic twists y² = x³ − Dx (j = 1728): `ContinuationHyp` for every fourth-power-free D.**
- Arithmetic (`BSDQFrob/Gauss/Jac/Recip/Ap/Char/Hecke`, `93f0d82b`; 25 guards CF): quartic reciprocity against
  rational primes and the supplements at −1, 2 (only what a_p needs); `ap_WD`; **`aN_WD`: aₙ(y² = x³ − Dx) = Hecke
  coefficients of ψ_D = conj((D/·)₄)·id, every D ≠ 0**.
- Continuation (`BSDQTheta1/Mellin/Table/Cont`, `81f53b37`; 13 guards CF): theta transformation for any bounded
  table in two-table form (no Gauss sum), **`L_WD_cont`**. `Audit/BSDQMinimal.WD_minimal`, `Audit/BridgeBSDQuartic`:
  **`ledger_quartic_cont`: `ContinuationHyp` for every quartic twist, D fourth-power-free**.
- Functional equation, first part (`BSDQGauss1–4`, `BSDQEps`, `c25ebe2d`; 14 guards CF): the family-wide Gauss-sum
  identity `gaussD`; explicit `ND`, `epsD`, `epsD_pm`, kernel-checked against the classical table for all 38 D with
  |D| ≤ 20. **`LamD_feq` is not proved yet**: `ND`/`epsD` are not yet tied to Λ_D (agent running).

**Sextic twists y² = x³ + D (j = 0), first part** (`BSDSRing/Chi/Jac/Ap/ApZ`, `Audit/BSDSMinimal`, `89d9579c`; 23
guards CF + 1 classical). Choice-free ℤ[ω], sextic residue symbol, Jacobi sum J = π; **`ap_ED`: a_p = Tr(−conj((4D/π)₆)·π)**
at good p ≡ 1 (mod 3) (congruence with C(3n, 2n)·Dⁿ, Hasse pin; no cubic reciprocity needed), a_p = 0 elsewhere;
`WS_minimal` (y² = x³ + D, or y² + y = x³ + (D − 16)/64 when D ≡ 16 mod 64). Open: ψ_D on all ideals (needs cubic
reciprocity), aₙ = Hecke coefficients, continuation, bridge (agent running).

**Finding M21 (high for route C, caught before any claim depended on it).** `TorBridge.localWit_of_torAct`
(merged 2026-12-06, `587681f3`) assumes `hden: D_h(T)` a unit in A and `hF: F(T) = 0` in the x₀-coordinate. Both are
unsatisfiable at 2 (v₂ D_h(x₀) = 2d + 3/2 > 0; x₀ is ramified), so the bridge was vacuous for route C. It is
superseded by `TorBridgeU.localWit_of_torAct_u` (`den_can`, t := S ∈ B′). No headline theorem used the old bridge.
Lesson: a bridge's hypotheses need a satisfiability check on the intended instance before merge, not only after.

**Finding M22 (low, process).** `omega` closing a *conjunction* goal can pull in `Classical.choice` (found in
`BSDSAp`, `p7_of`); added to the leak list (split into separate `omega` calls). Also `exact_mod_cast` is not always a
leak (`BSDQGauss4.LD_W1` uses it and its guard reads `[propext, Quot.sound]`); the guards, not the tactic list, are
authoritative.

**Finding M23 (low, generator).** The p ≡ 5 generator predicted the guard text `[propext]` for `tU461__all`; the real
footprint is `[propext, Quot.sound]`. One guard comment corrected at merge; still choice-free. Generators should
read footprints from a build rather than predict them.

**Process note (info).** On 2026-12-06 two agents copied the full 34 GB build cache into worktrees on /shared and
filled the NFS disk; the main build then failed with empty `.setup.json` files. Agents now copy only the import
closure to local disk (`/var/tmp`). No source was affected.

Open findings: M7–M12, M18 (partly fixed), M20, M22, M23. M21 resolved by supersession. No defect in any headline
claim. **BSD status:** unconditional for every prime p ≡ 3 (mod 8), every prime p ≡ 1 (mod 8) with p ≠ x² + 32y², the
24 primes p ≡ 5 (mod 8) below 500, and the curves n = 1, 5, 41; `ContinuationHyp` (the modularity half) for every
quartic twist of j = 1728. Open on the family: p ≡ 5 (mod 8) uniformly, p ≡ 7 (mod 8), p = x² + 32y²; open in
general: `BSDRankHyp`, and `ContinuationHyp` outside the CM class (modularity).

### Update (2026-12-08, later): quartic FE, sextic continuation for every D, cube sums, BSD for x³ + y³ = 5

All Lean merges verified by the merge routine (guard footprints counted on the branch diff, no sorry / axiom /
native_decide / opaque / unsafe, grep for the known choice leaks, full capped build green, `check_sorry` clean; last
build 12050 jobs, 8231 files, `d93684a4`). Every Millennium file listed below has guards reading `[propext,
Quot.sound]` or smaller; `Classical.choice` appears only in the named `Audit/` bridges.

**Quartic twists y² = x³ − Dx: functional equation for every fourth-power-free D** (`BSDQFE1–4`, `0c287e66`; 17
guards CF + 3 classical). `thetaFE_self_D` (self-dual theta transformation, ε = ε_D), `LamD_feq`, `scD_ND` (scale
matches the conductor `ND`). Bridge `Audit/BridgeBSDQuarticFE.quartic_FE`: ∃ entire Λ, Λ(2 − s) = ε_D Λ(s),
Λ(s) = (√N_D/2π)^s Γ(s) L(W_D, s) on Re s > 3/2. Supersedes the "LamD_feq not proved yet" line of the previous update.

**Sextic twists y² = x³ + D: `ContinuationHyp` for every D ≠ 0.**
- Continuation (`BSDSGauss/Local/Recip/Char`, `BSDSLat/Hecke/Theta1/Theta2/Mellin/Table/Cont`, `09830cb1`; 27 + 3
  guards): ψ_D on all ideals, **`aN_ED`: aₙ(y² = x³ + D) = Hecke coefficients of ψ_D**, two-table theta transform for
  u² + 3v² (no Gauss sum), **`L_ED_cont`**. `Audit/BridgeBSDSextic`: `contAt_ED` for every D ≠ 0;
  `ledger_sextic_cont` for sixth-power-free D ≢ 16 (mod 64).
- Gap D ≡ 16 (mod 64) closed (`BSDSXChar/Table/Hecke/Cont`, `4002c46e`; 17 + 5 guards). There the minimal model
  y² + y = x³ + k is good at 2, so its L differs from L(y² = x³ + D) by 1 + 2^{1−2s} and the continuation does not
  transfer. A character χ̃ unramified at 2 (`chiX_eq_chiD` on odd norms, `chiX_neg2`) gives
  **`thetaX_eq_aN`: Hecke coefficients = 2aₙ(y² + y = x³ + k)** and `L_WX_cont`. `Audit/BridgeBSDSexticGap`:
  `ledger_sextic_cont_all` (every sixth-power-free D), **`ledger_sextic_cont_every` (every D ≠ 0)**,
  **`ledger_cubesum_cont`: `ContinuationHyp (EQ (−432N²))` for x³ + y³ = N, every N ≠ 0** (incl. N = 1729).
- Correction recorded: an earlier brief claimed L(WX((D − 16)/64)) = L(E_D); false (Euler factor at 2). Caught by the
  agent before any Lean depended on it. A second guess, that cube sums avoid the gap class, was also false: for every
  odd N the sixth-power-free part of −432N² is ≡ 16 (mod 64).
- No functional equation for general sextic twists yet.

**Cube sums x³ + y³ = p** (scoping `docs/cubesum_scoping.md`, `dd44c367`).
- **Rank 0 (A1)** (`BSDCubeEuclid`, `BSDCubeSPL`, `c5568f6c`; 17 + 5 guards). Sylvester–Pépin–Lucas, choice-free:
  ℤ[ω] norm-Euclidean (`zw_bezout`), coprime factors of a cube are cubes (`zw_cube`), descent with mod-9 / mod-27
  obstructions; **`spl_int`: x³ + y³ = p z³ forces z = 0 or (p = 2, x = y = z)** for every prime p ≡ 2, 5 (mod 9).
  No cubic characters mod p were needed (only p ∤ x² − xy + y² for coprime x, y). Mathlib's
  `Int.eq_one_or_neg_one_of_mul_eq_one'` leaks choice and was replaced. `Audit/BridgeBSDCubeRank`: `Ecs_rank`,
  `Ecs_minimal` (y² + y = x³ − (27p² + 1)/4), `rank_Ecs`, **`bsdRank_Ecs_iff`: the rank half of BSD for x³ + y³ = p is
  exactly "continuation of L at 1 is ≠ 0"**.
- **Functional equation (A2) for every prime p ≡ 5 (mod 9)** (`BSDCubeChar/Table`, `BSDCubeGauss1–3`, `BSDCubeFE1–4`;
  `736f580a`, `9dd32a71`, `d93684a4`; 7 + 14 + 13 guards CF). Local Gauss sum over ℤ[ω] (`dftW_one`, root number +1
  `dftW_lamC`), closed form of the dual table (`Uh_TC`), dual coefficients (`cUK_VC`), collapse to 128·Φ_θ (`PhiKC`),
  **`thetaFE_C`, `LamC_feq`, `scC_N : 32e^{2ℓ} = 27p²`**. Bridge `Audit/BridgeBSDCubeFE.cube_FE`: ∃ entire Λ,
  Λ(2 − s) = Λ(s), Λ = (√(27p²)/2π)^s Γ(s) L(W_p, s) on Re s > 3/2. Numerics for all classes (N_p = 9p² / 27p²,
  ε_p) in `scripts/explore/cubesum/cube_fe.py`; p ≡ 2 (mod 9) (κ = √−3) and p ≡ 1 (mod 3) are not formalised.
- **BSD for x³ + y³ = 5, unconditional** (`BSDCube5Cert`, `Audit/BridgeBSDCube5`, `Audit/BridgeBSDCubeFE`;
  `b367cf0e`, `d93684a4`). `BSD_E5_iff` (BSD ⟺ Λ₅(1) ≠ 0); certificate **`LamA5_one_re`: Re Λ₅(1) ≥ 3** (head a₁…a₃₁ by
  `decide +kernel`, tail |aₙ| ≤ 4n); **`BSD_E5 : ∃ W, IsMinimalModel W (Ecs 5) ∧ BSDAt W (Ecs 5)`** with no
  hypotheses, `ledger_E5`. First cube-sum curve with BSD in the repo (conductor 675, rank 0).

**Finding M24 (info, method).** A per-prime L(1) certificate needs the *self-dual* functional equation, not just the
continuation. With the two-table (non-self-dual) continuation, Λ₅(1) needed about 4·10⁶ head terms, and bounding the
dual side needed the very Gauss-sum evaluation that gives the FE (`scripts/explore/cubesum/cube5_split.py`). With the
FE the head was 31 terms. Continuation without a Gauss sum is therefore enough for `ContinuationHyp`, but every
`BSDRankHyp` instance at rank 0 goes through the FE.

**Finding M25 (low, process).** Partial agent deliveries (A3 reduction, A2 parts 1–2) were merged as clean,
guard-checked steps with the open remainder recorded in the README row. This kept main green between steps; each
README row states what is still open.

Open findings: M7–M12, M18 (partly fixed), M20, M22, M23. No defect in any headline claim. **BSD status:**
unconditional for every prime p ≡ 3 (mod 8), every prime p ≡ 1 (mod 8) with p ≠ x² + 32y², the 24 primes p ≡ 5 (mod 8)
below 500, the curves n = 1, 5, 41, and **x³ + y³ = 5**. **`ContinuationHyp`:** every quartic twist of j = 1728 (with
FE) and every sextic twist of j = 0 (FE for x³ + y³ = p, p ≡ 5 mod 9), hence every cube sum x³ + y³ = N. Open: further
cube-sum primes (agent running: certificates for p ≡ 5 mod 9), p ≡ 2 (mod 9), uniform L(E_p, 1) ≠ 0 (research-scale,
§2.2 of the scoping note), x³ + y³ = 1729 (needs exact Λ(1) = 0), the other CM j-invariants (Deuring), and outside the
CM class `ContinuationHyp` (modularity) and `BSDRankHyp` in general.

### Update (2026-12-09): finite-adelic FE layer, every sextic twist and cube sum, BSD certificates, rank-1 BSD

Covers `d93684a4..e3d4d38c`. This update is docs-only: statements were read in the `.lean` files and footprints
taken from the in-file guards; nothing was rebuilt for it. **Tier:** every `Millennium/` module named below
(`BSDCube2*`, `BSDCube11Cert`, `BSDAdel*`, `BSDCubeCert*`, `BSDCubeCertM*`, `BSDCube2Cert*`, `BSDCubeDer*`) has
guards reading `[propext, Quot.sound]` or smaller. Every `Audit/Bridge*` named below is classical
(`Classical.choice` in its guards); this includes all the BSD summaries and the whole Mordell–Weil / rank-1 chain.

**Functional equation for x³ + y³ = p, every prime p ≡ 2 (mod 9)** (`BSDCube2Gauss1–2`, `BSDCube2FE1–4`,
`c8bb0318`; CF). Gauss sums at κ = 1 + 2ω (`dftW_lamK`), dual coefficients `cUK_VK`, **`thetaFE_CK` (ε = +1),
`LamCK_feq`, `scK_N : 32e^{2ℓ} = 9p²`**. Bridge `Audit/BridgeBSDCube2FE.cube_FE2` (p prime, p % 9 = 2, p ≠ 2):
∃ entire Λ, Λ(2 − s) = Λ(s), Λ = (√(9p²)/2π)^s Γ(s) L(WX(−(27p² + 1)/4), s) on Re s > 3/2. Closes the
"p ≡ 2 (mod 9) not formalised" line of the previous update.

**Finite-adelic layer over ℤ[ω]** (`docs/adelic_scoping.md`; all CF).
- Stage 1 (`BSDAdelGlue`, `BSDAdelFE1–4`, `BSDAdelCube`): `crt_dftW`, `BoxD`/`LocD`, **glue with cross terms
  W = ∏ τ_ℓ λ_ℓ(f/f_ℓ)**, `SelfDual`; generic `thetaFE_L` (κ = 1), `thetaFE_LK` (κ = 1 + 2ω) for any box modulus and
  root number; acceptance `thetaFE_C'`, `thetaFE_CK'` re-derive the two cube-sum FEs.
- Stage 2 (`BSDAdelTame1–3`, `BSDAdelChi1`): **`dftW_tame`: τ_ℓ = ℓ at every tame place ℓ ≥ 5**;
  **`lamD_regroup`: λ_D = λ₂ · λ₃ · ∏_{ℓ≥5} λ_ℓ**, `lamX_regroup`.
- Place 3 (`BSDAdelThree1–4`): 9 classes, `loc3 D`, `loc3X E` with q = 3^{e3}, `loc3_W : W = s3 · conj f`,
  s3 = ±1; all 36 classes covered.
- Place 2 (`BSDAdelTwo1–4`): 12 classes, `loc2 D` with q = 2^{e2}, κ = 1, `loc2_W : W = conj f`; exception
  e₂(D) = 0, where `lam2 D` is principal mod 2 (`lam2_good`, `e2_sixteen`, `e2_cube`).
- Glue F2 (`BSDAdelSextic1–5`): `glue_sextic`, `glue_sexticX`; **`box_real`: if W = u · conj f with u a unit, λ
  conjugation-equivariant and λ(−1) = −1, then u = ±1**; `thetaFE_X`, `thetaFE_Dfull`. Bridge
  `Audit/BridgeBSDSexticFE.sextic_FE` (e₂ D ≠ 0, Q ≥ 6, no ℓ⁶ ∣ D), `sextic_FE_X'`; acceptance `cube_FE_of_sextic`,
  `cube_FE2_of_sextic`.
- Every D (`BSDAdelScale1`, CF; `Audit/BridgeBSDSexticAll`, classical): theta FE at a bare real scale, dilation by 2
  (`thetaFER_sp2`), `thetaFE_X2` with no bound on Q. **`sextic_FE_all`: ∀ D ≠ 0, D = u⁶D₀ with D₀ sixth-power-free,
  `WS D₀` a global minimal model of y² = x³ + D, ∃ ε ∈ {1, −1}, Λ entire, Λ(2 − s) = εΛ(s),
  Λ = (√NS(D₀)/2π)^s Γ(s) L(WS D₀, s) on Re s > 3/2**; `sextic_FE_every_min`; **`ledger_sextic_FE_every :
  ∀ D ≠ 0, ContFEHyp (EQ D)`**. ε is not explicit in this summary (only in `sextic_FE`, `sextic_FE_X2`).

**Every cube sum x³ + y³ = N: FE with explicit root number and conductor** (`BSDAdelCubeAll1–2`, CF;
`Audit/BridgeBSDCubeAll`, classical; `e1e4facb`). `lamTm_Ec_kap` (the p ≡ 2 (mod 9) step), `lam3c_int`. For
N = 2^a 3^j m: **`rootCS a j m`** (= s₃ · χ₋₃(2^{[a>0]} tcond m)) and **`condCS a j m`** (3^{e₃}-and-tame part
squared, times 4 if a > 0, times 3 in one place-3 class). **`cube_FE_all`** (N > 0 cube-free): N = 2^a 3^j m with
a, j ≤ 2, gcd(m, 6) = 1, a global minimal model W of y² = x³ − 432N², ε ∈ {1, −1}, ε = `rootCS a j m`,
`FEAt W (condCS a j m) ε`. **`cube_FE_every`**: the same for every N ≠ 0 via the cube-free part.
`ledger_cubesum_FE : ContFEHyp (EQ (−432N²))`. `rootCS_prime`: ε = +1 iff p ≡ 1, 2, 5 (mod 9). `cube_FE2_eps`
re-derives `cube_FE2` with ε = +1 from local data. Numerics: `scripts/explore/cubesum/root_numbers.py`, 0 mismatches.

**BSD (rank part), rank 0, x³ + y³ = p** (certificates CF, bridges classical).
- p ≡ 5 (mod 9), every prime below 400 (`BSDCubeCert*`, `Audit/BridgeBSDCubeE.BSD_cube_proved`, 14 primes), then
  **every prime below 1400** (`BSDCubeCertM1–4` + 25 per-prime files; `Audit/BridgeBSDCubeEM.BSD_cube_provedM`,
  `ledger_cube_provedM`, 38 primes, an explicit disjunction p = 5 ∨ … ∨ p = 1373). The M certificates are **about 34×
  cheaper** (p = 383: 36.5 min → 65 s): cubic symbol mod p, coprime multiplicativity (`aN_copM`), theta checked only at
  prime powers ≡ 1 (mod 3), Braun-tree tables, row-wise theta, strict head pass `sumGoF` (N0 > 6000 overflowed the
  stack).
- p ≡ 2 (mod 9), **every prime below 400** (`BSDCube2Cert`, `BSDCube2Cert{29 … 389}`, `BSDCube11Cert`;
  `Audit/BridgeBSDCube2E.BSD_cube2_proved`, `ledger_cube2_proved`, 14 primes, p = 11 via `BridgeBSDCube11.BSD_E11`).
- Each conclusion is `∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`, no hypotheses.

**BSD (rank part), rank 1, x³ + y³ = p, unconditional: every prime p ≡ 4, 7, 8 (mod 9) below 100** (12 primes).
- Analytic half (`BSDCubeDer1–3`, `BSDCubeDer{7 … 97}`, CF): Λ′ at an arbitrary scale (`LamPED_one : Λ′(1) = 2I′(1)`),
  theta FE with ε = −1 (`thetaFE_derC/K`), **per-prime Λ′_p(1) ≠ 0 certificates** `LamD<p>_der_apart`.
  `Audit/BridgeBSDCubeR1An` (classical): `order_one_theta` (analytic order exactly 1), `BSD_E<p>_of_rank_one`.
- Algebraic half (`Audit/BridgeBSDCubeR1Low/Group/Kum/Trip/Alg/Img`, classical): rank ≥ 1 from explicit points
  (2-adic doubling), 3-isogeny descent (`cls_add`, `cls_zero_trip`), `img_inert` (p ≡ 2 mod 3).
- **Mordell–Weil proved directly for these curves** (`Audit/BridgeBSDCubeMWDesc/MWHt/MWTrip/MW`): `fg_of_descent`
  (finite A/3A cover + finite height balls + height inequalities ⇒ FG), `ht_add_le`, `ht_trip` (two resultant
  certificates). **`fg_Ecs`: p prime, p ≠ 2, p % 3 = 2 ⇒ `AddGroup.FG E(ℚ)`**, generic in p. Split p:
  `Audit/BridgeBSDCubeR1Split/R1SplitImg/R1S`: `beta_split`, `img_split`, **`fg_split`** (p % 3 = 1, given
  `SplitData p` and one point whose Kummer class is ξ; supplied per prime).
- Summaries: **`BridgeBSDCubeR1.BSD_cube_rank1_proved`** (p ∈ {17, 53, 71, 89}, inert) and
  **`BridgeBSDCubeR1S.BSD_cube_rank1_split_proved`** (p ∈ {7, 13, 31, 43, 61, 67, 79, 97}, split), both
  `∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)` with no hypotheses; per-prime `rank_one_E<p>_uncond`.
  Together these are all primes p ≡ 4, 7, 8 (mod 9) below 100 (checked against the list of primes). Not uniform in p:
  the Λ′(1) certificates and the split data are per prime.

**Finding M26 (medium, recorded error in the plan).** "ε = ∏ ε_v" is false for the table data unless the cross terms
are included. The per-place Gauss sums τ_ℓ are not the local root numbers; the global constant is
W = ∏ τ_ℓ λ_ℓ(f/f_ℓ) = ε · conj f, with cross terms λ_ℓ(f/f_ℓ) from the CRT multipliers (quartic D = 5: box factors
i and i, only the product −1 is right). The layer states the glue with cross terms (`BSDAdelGlue`) and never
"ε = ∏ ε_v". Caught at scoping (`docs/adelic_scoping.md` §2.3, §7), before any Lean depended on it.

**Finding M27 (info, method).** The root number is ±1 from conjugation symmetry alone (`box_real`): no explicit
evaluation of local root numbers is needed to get a self-dual FE. Explicit ε needs the local data
(`rootCS`, `epsX_CS`, `epsD_CS`), which is why `sextic_FE_all` states only ε = ±1.

**Finding M28 (info).** The place-2 exception class e₂(D) = 0 (lam2 principal mod 2) coincides, for sixth-power-free
D, with the WX class D ≡ 16 (mod 64) that the continuation already had to treat separately: `e2_sixteen`
(D = 16E, E ≡ 1 mod 4 ⇒ e₂ = 0) and `e2_ne_of_sf` (D ≢ 16 mod 64 ⇒ e₂ ≠ 0). So the y² = x³ + D route and the WX route
split the D exactly, and every odd cube sum lies in the WX class (`e2_cube`).

**Finding M29 (low, recorded error).** The self-dual scale `ScaleE` needs N ≥ 32. The two conductor-27 curves
y² + y = x³ (D = 16) and y² + y = x³ − 7 (D = −432, x³ + y³ = 1), the only sixth-power-free D with Q < 6, have
ℓ = ½ log(27/32) < 0 and fell outside `sextic_FE`. They needed the dilation by 2 (`thetaFER_sp2`, `FE_of_theta2`:
Σ c₂(n) n^{−s} = 2^{−s} L(W, s)), which gives a valid scale for every Q ≥ 3.

**Finding M30 (low, tier).** The rank-0 and rank-1 BSD results rest on choice-free certificates, but every
statement of the form `BSDAt W (Ecs p)` is in `Audit/` and classical, as are `fg_Ecs`/`fg_split` and
`sextic_FE_all` (guards read `[propext, Classical.choice, Quot.sound]`). The Millennium layer itself proves only the analytic facts
(FE, Λ(1) or Λ′(1) apart from 0).

Open findings: M7–M12, M18 (partly fixed), M20, M22, M23. M26, M29 resolved before merge; M27, M28, M30 info. No
defect in any headline claim. **BSD status:** unconditional for every prime p ≡ 3 (mod 8), every prime p ≡ 1 (mod 8)
with p ≠ x² + 32y², the 24 primes p ≡ 5 (mod 8) below 500, the curves n = 1, 5, 41; and for x³ + y³ = p at **every
prime p ≡ 5 (mod 9) below 1400 and p ≡ 2 (mod 9) below 400 (rank 0)** and **every prime p ≡ 4, 7, 8 (mod 9) below
100 (rank 1)**. **FE (`ContFEHyp`):** every quartic twist of j = 1728, every sextic twist of j = 0 (ε = ±1), every
cube sum x³ + y³ = N (explicit ε = `rootCS`, N = `condCS`). Open: cube-sum primes beyond these bounds (tail bound
|aₙ| ≤ 4n sets N0), p ≡ 1 (mod 9), uniform L(E_p, 1) ≠ 0 or Λ′(1) ≠ 0, x³ + y³ = 1729 (needs exact Λ(1) = 0), the
other CM j-invariants (Deuring), and outside the CM class `ContinuationHyp` (modularity) and `BSDRankHyp` in general.

### Update (2026-12-10): status line corrected; frontier model

The status line of the 2026-12-09 update understated two bounds that were already on main. **BSD status
(rank part), x³ + y³ = p, unconditional:** rank 0 for every prime p ≡ 5 (mod 9) below 1400 and every prime
p ≡ 2 (mod 9) with 11 ≤ p ≤ 2153 (`BSDCube2CertM*`, 55 primes); rank 1 for every prime p ≡ 4, 7, 8 (mod 9)
below 500 (`BSD_cube_rank1_all`, 45 primes); rank 2 at p = 19, 37, 127, 163, 271, 379, 397, 433
(`BSD_cube_rank2_proved`, route T). `docs/bsd_cube_frontier_model.md` records the error/cost model for
these certificates and the predicted frontier per family (no Lean changes). No new findings.

### Update (2026-12-10, later): uniform BSD for x³ + y³ = p, p ≡ 5 (mod 9); route T gap

- **`RVZInert.BSD_cube5_all`** (`Audit/RVZInert1–5`, `Millennium/BSDCube5Hecke`): rank-part BSD for x³ + y³ = p at
  **every** prime p ≡ 5 (mod 9), one unconditional theorem (hypotheses only `IsPrime p`, `p % 9 = 5`; checked by `#print`
  on main: the witness is `WX (−(27p²+1)/4)`, axioms `[propext, Classical.choice, Quot.sound]`). Proof: route T at an
  inert prime plus the mod-3 argument of S. Zhang / Kezuka–Li. Supersedes the per-prime certificates for this class.
- **`RVZGap.lam_cube_gap`**: for every prime p ≡ 1 (mod 9), Λ_p(1) = 0 or |Λ_p(1)| ≥ 3/8; **`RVZCertLen.LZero_iff_head`**:
  a head of length ≤ p(2 log p + 5) + 1 decides L(E_p, 1) = 0.

BSD status for x³ + y³ = p: rank 0 at every prime p ≡ 5 (mod 9) and every prime p ≡ 2 (mod 9) below 3000; rank 1 at
every prime p ≡ 4, 7, 8 (mod 9) below 1100 except 661, 1039, 1061; rank 2 at p = 19, 37, 127, 163, 271, 379, 397, 433.
No new findings.

### Update (2026-12-11): uniform BSD for x³ + y³ = p, p ≡ 2 (mod 9)

- **`RVZInert.BSD_cube2_all`** and **`RVZInert.BSD_cube25_all`** (`Audit/RVZInert6–8`, `Millennium/BSDRVZG1`,
  `BSDCube2Hecke`): rank-part BSD for x³ + y³ = p at every prime p ≡ 2 or 5 (mod 9), p ≠ 2, one unconditional theorem
  (checked by `#check`/`#print axioms` on main: hypotheses `IsPrime p`, `p % 9 = 2 ∨ p % 9 = 5`, `p ≠ 2`; axioms
  `[propext, Classical.choice, Quot.sound]`). The Hecke-trick reduction is now proved at any scale (`t1aTargetR`,
  choice-free).

BSD status for x³ + y³ = p: rank 0 at every prime p ≡ 2, 5 (mod 9) (p ≠ 2); rank 1 at every prime p ≡ 4, 7, 8 (mod 9)
below 1100 except 661, 1039, 1061; rank 2 at p = 19, 37, 127, 163, 271, 379, 397, 433. No new findings.

## Update (2026-12-12): rank-part BSD for x³ + y³ = p at every prime p ≡ 4, 7, 8 (mod 9) below 1500, except 1129 and 1489

- **`TDLean.Audit.BridgeBSDCubeR1Z.BSD_cube_rank1_below`**: for all p with `IsPrime p`, `p % 9 ∈ {4, 7, 8}`, `p < 1500`, `p ≠ 1129` and `p ≠ 1489`, there is W with `IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`.
  - The axioms are `[propext, Classical.choice, Quot.sound]`.
  - The case split is a single kernel check, `okZ_all`.
- **`BSD_cube_rank1_below1129`**: the same statement for p < 1129, with no exceptions. This closes the earlier gaps at 661, 1039 and 1061.
- **Points:** Heegner points from PARI (`points_heegner.py`, cypari2 in `/var/tmp/pari-venv`) are used only as an **untrusted oracle**. Lean checks each point: it lies on the curve, has infinite order (`R1Low.rank_ge_one_of`) and has class ξ (`ClsX`).
- **Analytic side:** 28 new choice-free certificates `BSDCubeDerF<p>`, assembled in `Audit/BridgeBSDCubeR1An4`.
  - A kernel stack overflow at head length N0 ≈ 6500 is avoided by staged evaluation (`BSDCubeDerStage.stage_ok`).
- **Exceptions:** 1129 and 1489 have small L′(1). The integer certificate's loss floor is negative there (−0.012 and −0.158, even at k = 10¹⁰). Closing them needs a sharper tail (telescoping) bound; see `docs/bsd_cube_frontier_model.md` §9.7.
- **Verified on main:** the build passes (5236 jobs), `#check` and `#print axioms` confirm the statements above, and `check_sorry.sh` passed on the agent branch (8949 files clean).

## Update (2026-12-12): rank 1 for x³ + y³ = p at every prime p ≡ 4, 7, 8 (mod 9) below 1500, no exceptions

- **`TDLean.Audit.BridgeBSDCubeR1Z2.BSD_cube_rank1_below1500`**: for every p with `IsPrime p`, `p % 9 ∈ {4, 7, 8}` and `p < 1500`, there is a W with `IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`.
  - The axioms are `[propext, Classical.choice, Quot.sound]`.
  - Verified on main: the build passes (5252 jobs), and `#check` and `#print axioms` confirm the statement.
- **The new bound.** `Millennium/BSDCubeApFast3` (choice-free) replaces the first-order Riemann telescoping in the L′ certificate with a second-order bound:
  - upper: e^{−a} − e^{−b} ≤ (b−a)(¾e^{−a} + ¼e^{−b});
  - lower: e^{−a} − e^{−b} ≥ e^{−b}((b−a) + ¼(b−a)²).
- **Effect on the loss floors:** 1129 goes from −0.014 to +0.376, and 1489 from −0.160 to +0.270. Both primes are now certified, with points from PARI Heegner points used as an untrusted oracle.
- **Still open:**
  - 4153 needs a stronger (trapezoid) bound; its floor is −0.300.
  - The rank-2 floors at 1657 and 1801 become only marginally positive.
  - See `docs/bsd_cube_frontier_model.md` §9.8.

## Update (2026-12-12): uniform rank-part BSD for x³ + y³ = p², every prime p ≡ 2, 5 (mod 9)

- **`RVZInert.BSD_cube_sq25_all`**: for every p with `IsPrime p`, `p % 9 ∈ {2, 5}` and `p ≠ 2`, there is a W with `IsMinimalModel W (Ecs (p^2)) ∧ BSDAt W (Ecs (p^2))`.
- **`L_cube_sq25_ne`**: under the same hypotheses, L(E, 1) ≠ 0 for every analytic continuation F.
- **Axioms:** both theorems depend on `[propext, Classical.choice, Quot.sound]`. The Hecke-trick core (`RVZ.hecke_trick_sq2_aN`, `RVZ.hecke_trick_sq5_aN`) and the descent (`CS.curve_pointsSq`) depend only on `[propext, Quot.sound]`.
- **Verification:** checked on main. The build passes (5196 jobs), and `#check` and `#print axioms` confirm the statements above.
- **Proof:** the proof for x³ + y³ = p carries over with χ ↦ χ², where χ² = conj χ on primary elements.
  - The mod-3 collapse identities (36·T and 144·T) are now proved once for an abstract character, in `Audit/RVZCollapse`.
  - Relative to x³ + y³ = p the twist classes swap: p ≡ 2 uses the 36 identity and p ≡ 5 the 144 identity.
  - The case p ≡ 5 reuses the generic `thetaFE_X` at conductor 9p², so the `BSDCube2FE1–4` chain did not have to be copied.
- **Size:** 2050 new lines. The descent `spl_intSq` (x³ + y³ = p²z³ forces z = 0) is new.
- **Probe:** `docs/cube_family_probe.md`. The companion family x³ + y³ = 2p (p ≡ 5) stays open; it needs a second 3-adic digit and a new descent.

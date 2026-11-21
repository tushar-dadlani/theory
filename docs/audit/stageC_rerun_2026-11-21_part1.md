# Stage C (re-run), part 1: claim ledger for Constructive W809–W994 and PureReal H347–H479

Audit date 2026-11-21, HEAD `172758c0`. Scope: Constructive README rows W809–W994 (moves 6e, 7, 8, 9, 10, 11;
there are no rows W995–W1009: the README jumps from W994 to W1010, and no `ConstructiveWave995…1009` guard file
exists), PureReal README rows H347–H479, and the claims of `docs/rh_status.md` about these moves (sections 1.1,
1.3, 6e, moves 7–11). Read-only: no repository file changed, no build, no repo module compiled. The proof database
predates the range and was not needed; statements were read in the sources. Done in four parts (A: W809–W852,
B: W860–W933, C: W934–W994, D: PureReal, guards, status note); the full per-part ledgers follow the table.
The Riemann hypothesis is open; nothing in this range claims otherwise.

## Summary

- Rows checked: 140 Constructive README rows (all of W809–W994) and 66 PureReal rows (H347–H479); about 180
  headline declarations read in full, the remaining rows sampled by statement or by name and guard; the status
  note's sections on moves 6e–11.
- Guards: every README wave in range has its `Audit/ConstructiveWaveN.lean` / `PureRealWaveN.lean`; every listed
  theorem name is guarded except a README typo (`pF_sum`) and three inductive data types (`WCert`, `WCertX`,
  `WCertY`). Constructive guards print `[propext, Quot.sound]`, `[propext]` or none; all 2,197 PureReal checks of
  the range print no axioms. No `Classical.choice`.
- Hypotheses: none found contradictory or vacuous. `PWL a` is inhabited (`hat15`, `hat15_pos` discharges the
  sorted-knot hypothesis); `2a ≤ log 2` / `log 3` hold at each rung and are checked inside the certificates;
  `WSide` good heights exist at every level (`zside_exists`); `AdmW` is inhabited; `zcertChk`, `wcut_sound` and the
  checker soundness lemmas conclude real statements (an actual zero of ξ; `ε·∫H ≤ 2·Re W` with `W` four genuine
  line integrals), not tautologies. Certified values re-checked with mpmath from the integral definitions (`wPsi`,
  `wPole`, `WArith`, γ): all inside the certified intervals.
- Labels: every "unconditional", "consequence of RH" (`rh_weil_nonneg`, `rh_xi_online`, …) and "reformulation"
  (`rh_iff_zcut`, `rh_iff_zcert`, `qladder_half_iff_rh`, …) label is correct.
- Findings: **0 defects, 0 mislabels, 12 imprecise wording, 20 nits.** The most substantive: B2 (the zero side of
  Weil's formula is proved only for a given certified zero list, which presupposes simple zeros in the rectangle),
  B1 (`WArith` = π·W(g), but the status note calls it W(g)), C3 (`Re W ≥ 0` written as `W ≥ 0`), D5/D6 (Θ ≤ 1 and
  the ladder anchors described as done but not stated in Lean).
- RH honesty: no statement or document in the range claims RH is proved.

## Findings

| # | Row | File:line | Issue | Severity | Suggested fix |
|---|---|---|---|---|---|
| B2 | W907, W926, W933; status | `Constructive/README.md:967`; `docs/rh_status.md:1056–1057, 1065` | "By `weil_explicit` this equals π·Σ h(γ) over the zeros" / "π·Σ H_F(γ) over the zeros tends to it": proved only as `zerosW_pi`, `weil_gram2_zeros`, `weil_gram3_zeros_closed`, i.e. **given** a certified zero list at a good height (zeros separated by 1/(A+1), count = winding number, `BdLowF`). Such lists exist only where the zeros in the rectangle are simple (known to 308, open in general; same risk as `GoodHeights` in the 2026-11-15 audit). | imprecise wording | "at every good height where the zeros in the rectangle are given as a certified list (separated, count = winding number), π·Σ h(γ) over the list is within C/(n′+1) of WArith; such lists exist where the zeros are simple". |
| B1 | W907; status | `docs/rh_status.md:1055` (also 1036–1054) | Line 1021 defines W(g) by Σ h(γ) = W(g), but line 1055 says "Re W(g) ∈ [0.00106…]". In Lean `WArith = π·W(g)` (`zerosW_pi`); classical W(g) ≈ 3.379·10⁻⁴. | imprecise wording | "Re WArith (= π·W(g)) ∈ …", and state once that `WArith`, `gWArith A`, `qG2`, `qG3` are π times the classical functional. |
| B3 | W870 | `Constructive/README.md:945` | `‖π·Σ tfW(zᵢ) − WArith‖ ≤ C/(n+1)`: the bound is in the precision `n′` (`kW n′ ≤ k`), `n` is the list length. | imprecise wording | `C/(n′+1)` for `k ≥ kW n′`. |
| C3 | W949, W953; status | `Constructive/README.md:1004, 1008`; `docs/rh_status.md:1190, 1205` | "W(f∗f̃) ≥ 0": Lean gives `0 ≤ Re W`; no theorem shows `Im W = 0` for PWL weights. | imprecise wording | "Re W(f∗f̃) ≥ 0", or prove `Im gWArith = 0` for `PWL.spec`. |
| C1 | W955 | `Constructive/README.md:1010`; `CxWeilP14.lean:24` | "639 digamma terms, 12 exponential atoms": `p14X` has 10 atoms; K = 639 gives 640 terms. | imprecise wording | "640 terms (K = 639), 10 atoms". |
| C2 | W935 | `Constructive/README.md:995`; `CxPWUp.lean:609` | `pw_res` "for 0 < Im ζ < 1": proved only for ζ = i·y on the imaginary axis. | imprecise wording | "for ζ = i·y, 0 < y < 1". |
| A1 | W841 | `CxIharaSig.lean:347`, `CxIharaZeta.lean:119`; README 908 | `ihs_iff` / `ihara_sig_iff` need `0 ≤ ρ ≤ 1/q` (σ ≥ ½); README says any rational ρ. | imprecise wording | Add the side condition. |
| A2 | W847, W848, W850, W851; status | `CxIharaK4.lean:128`, `CxIharaQCert.lean:180`, `CxIharaInst.lean:155,187`, `CxIharaPal13D.lean:57`; README 914–918; status 1128, 1134 | "every nontrivial pole has \|u\|² = 1/q" is in Lean about zeros of the named nontrivial factor (`k4NT`, `palNT`, …) of 1/Z = triv·NT; constructively a zero of a product need not be a zero of a factor. | imprecise wording | "every zero of the nontrivial factor `palNT` of 1/Z (`pal_fac`)". |
| A3 | W835; status | `CxQuasiZetaInv.lean:30`; README 906; status 1093 | `ZetaInvRung` is on θ ≤ Re s ≤ 2; README says Re s ≥ θ. | imprecise wording | "on θ ≤ Re s ≤ 2". |
| D5 | status 6e (a) | `docs/rh_status.md:965–968` | "bounded: ¬L(1)" (Θ ≤ 1) listed among the cut's properties; no theorem states it for the untruncated `ZCut` (it follows from `theta_bracket` at the zero's height). | imprecise wording | Mark it as not stated, or add `zcut_half : ¬ ZCut (1/2)`. |
| D6 | status Move 8 | `docs/rh_status.md:1086–1095` | Stage (5), the unconditional anchors on the ladder, is not in Lean, but the status says "done" and lists only the transfer maps as not done. | imprecise wording | Add stage (5) to "Not done". |
| D7 | status 1.3 | `docs/rh_status.md:73–87` | Moves table "Status on 2026-11-13": move 3 "not started" (done 2026-11-16); moves 7–17 missing. | imprecise wording | Refresh the table. |
| A4 | W831 | `CxQuasiMono.lean:29`; README 902 | `MonoFrom` uses rational shifts only. | nit | "under rational shifts". |
| A5 | W811 | README 890 | "Completeness … not yet proved": stale (W814). | nit | "(proved in W814)". |
| A6 | W821 | README 900 | "Still to do: line integral, shift, transform": stale (W822–W825). | nit | "(done in W822–W825)". |
| A7 | W843; status | README 910; status 1120–1121 | "Ihara–Bass not formalised" vs W847 per-instance checks. | nit | "general identity open; instances checked in W847". |
| A8 | W848 | `CxIharaQCert.lean:180` | `c5_rh` is the degenerate q = 1 case (every 2-regular graph is Ramanujan). | nit | Optionally say so. |
| B4 | W862 | `Constructive/README.md:926` | Name column lists `pF_sum`; the declaration is `wpF_sum` (guarded). | nit | Fix the typo. |
| B5 | W881 | `Constructive/README.md:928` | "wPsi not yet enclosed": stale (W906). | nit | "(enclosed at W906)". |
| B6 | W921 | `Constructive/README.md:981` | "link to W(F∗F̃) over the zeros is the next step": stale (W926, W931, W933). | nit | Add "(done …)". |
| B7 | W876 | `Constructive/README.md:956` | `xi_modelW` polynomial is monic in a rescaled variable, not in w. | nit | Say so. |
| C4 | W949–W994; status | `Constructive/README.md:1004, 1008, 1012, 1020, 1027`; `rh_status.md:1205` | "every PWL f" / "all of PWL(q)": every theorem and `WPos` also assume `hpos` (sorted knots); a true normalisation but no reordering lemma. | nit | "(knots in increasing order)", or prove a sorting lemma. |
| C5 | W978, W994 | `Constructive/README.md:1020, 1027` | "the frontier cut contains 3/10 / 7/20": the theorems are about `WCutX` / `WCutY`, not `WCut`. | nit | Name the cut. |
| C6 | W949 | `Constructive/README.md:1004` | "first formal proof" unhedged (status: "first we know of"). | nit | Hedge. |
| C7 | W962 | `Constructive/README.md:1013`; `CxWeilOsc.lean:189` | `wb_pos3` hypotheses (2a ≤ log 2, sorted knots, 0 ≤ a) omitted. | nit | Add them. |
| C8 | W953, W966, W982 | `Audit/ConstructiveWave953/966/982.lean` | `WCert`, `WCertX`, `WCertY` unguarded (data types; no risk). | nit | Optional guard. |
| C9 | W942 vs W955 | `Constructive/README.md:1002, 1010` | Term counts use two conventions (K = 79 as 80, K = 639 as 639). | nit | Count K + 1 everywhere (with C1). |
| D1 | H357 | `PureReal/README.md:391`; `CPigeon308.lean:4–5` | Cites `C.exists_not_mem`, `C.qround_far`, `C.height_pigeon`, which are not PureReal declarations (Constructive names); the port uses `pg_kill`, `pgFind_spec`, `dpig_spec`. | nit | Use the PureReal names. |
| D2 | H400 | `PureReal/README.md:412`; `PRamanujan.lean:12` | `Ram.qf_build` does not exist; it is `Ram.qf_ramM`. | nit | Rename. |
| D3 | H443 | `PureReal/README.md:421`; `PRamGrowth.lean:7` | `Ram.uP_inv` does not exist; it is `Ram.uP_sum`. | nit | Rename. |
| D8 | status 6e (c), (d) | `docs/rh_status.md:982–995` | Sketch bullets still give c/log T for T ≥ 15 and the winding route; the proved forms are `theta_bracket` (δ(2T), T ≥ 8) and Hurwitz certificates (correction paragraph at 960 says so). | nit | Mark the bullets "sketch, superseded". |
| D9 | status Move 9 | `docs/rh_status.md:1106–1109` | "every real vector v … M = 4qI − A² + ((q+1)²−4q)/n·J": Lean uses rational v with Σv = 0 and `cJ + 4qI − AᵀA`, any integer c (classically equivalent; the PureReal README is exact). | nit | Align the wording. |
| — | stage D | headers of `CxWeilP14/P310/P720` and all their block files | Generators cited at `/home/dev/pureport/port308/weil/…`, outside the repo. | out of scope | Commit under `lean/scripts/`. |

---

# Part A

Audit date 2026-11-21, HEAD `172758c0`. Scope: `lean/TDLean/Constructive/README.md` lines 888–923 (W809–W825,
W830–W835, W840–W852; there are no rows W826–W829, W836–W839), plus the matching sentences of `docs/rh_status.md`
(6e status lines 936–950, Move 8 lines 1075–1095, Move 9 lines 1097–1136). Method: read each headline
declaration in the source; compared quantifiers, coordinates (`w = s/2`), side conditions and labels with the
README and status wording; checked hypotheses for satisfiability; parsed every `Audit/ConstructiveWaveN.lean`
of the range (36 files, all imported by `TDLean.lean`/`Audit.lean`) for the README-listed names and their
printed axiom sets (script `scratch/guards.py`). No build; no Lean run was needed. RH is open; no statement or
document in this range claims otherwise.

## Summary

- Rows checked: 36 README rows (W809–W825, W830–W835, W840–W852); about 75 headline declarations read in source;
  all README-listed names guarded (0 missing; `qladder_iff_*` checked by hand: 7 + `qladder_iff_zetaInv`).
- Axioms: every guard in the range prints `[propext, Quot.sound]`, `[propext]` or none. No `Classical.choice`,
  no `sorry`, no missing guard file.
- Findings: **0 defects, 0 mislabels, 3 imprecise wording, 5 nits.**
- Labels: `rh_iff_zcut`, `rh_iff_zcert`, `zcut_sigma01`, `qladder_half_iff_rh`, `qladder_iff_*` are correctly
  called reformulations / maps between approaches; `theta_bracket`, `theta_bracket_log` are unconditional
  (no hypothesis beyond `T ≥ 8`); the Ihara instances (`k4_rh`, `c5_rh`, `k33_rh`, `pet_rh`, `pal_rh`) are
  unconditional kernel-checked instances, correctly labelled "nothing new about ζ".
- Non-vacuity: `ZCut`/`ZCutT` need an actual zero of ξ (inhabited by ρ₁, `zcut_quarter`); `zcertChk` is a real
  computable test (ball, approximant `‖ξ(z₀)‖` lower bound, rational window, Hurwitz `closeB`) and its soundness
  concludes `ZCut q`, so it cannot be trivially true; `zcert_complete` is proved (W814), making the Σ⁰₁ claim
  exact. Ladder side conditions `½ ≤ σ < 1` are satisfiable; the Ihara hypotheses are polynomial-zero
  hypotheses, satisfiable.

## Findings

| # | Row | File:line | Issue | Severity | Suggested fix |
|---|---|---|---|---|---|
| A1 | W841 | `CxIharaSig.lean:347`; README 908 | `ihs_iff` (and `ihara_sig_iff`, `CxIharaZeta.lean:119`) needs `0 ≤ ρ` and `qρ ≤ 1` (i.e. σ ≥ ½); the README states the equivalence for any rational ρ. The side condition is necessary (for qρ > 1 the zero-side statement is not equivalent). | imprecise wording | Add "for `0 ≤ ρ ≤ 1/q` (σ ≥ ½)". |
| A2 | W851, W847, W850, W848 | `CxIharaPal13D.lean:57`, `CxIharaK4.lean:128`, `CxIharaInst.lean:155,187`, `CxIharaQCert.lean:180`; README 914–918, status 1128, 1134 | "every nontrivial pole has `|u|² = 1/q`" is, in Lean, "every zero of the named factor `palNT` (`k4NT`, `k33NT`, `petNT`, the quartic) has …", with `1/Z = triv · NT` by a `zpEq` check. Constructively a zero of the product need not be a zero of a factor, so the Lean result is about zeros of the nontrivial factor, not about poles of Z in general. The module docstrings say this correctly. | imprecise wording | README: "every zero of the nontrivial factor `palNT` of `1/Z` (`1/Z = (trivial part)·palNT`, `pal_fac`)". |
| A3 | W835 | `CxQuasiZetaInv.lean:30`; README 906, status 1093 | `ZetaInvRung` is stated on `θ ≤ Re s ≤ 2`, `|Im s| ≤ T`, as `|s−1|² ≤ C·2^{⌊log₂(T+7)⌋/(n+1)}·|(s−1)ζ(s)|²`; the README says "on `Re s ≥ θ`". Equivalent in content (Re s > 2 is trivial), but the strip bound is not stated. | imprecise wording | "on `θ ≤ Re s ≤ 2`". |
| A4 | W831 | `CxQuasiMono.lean:29`; README 902 | `MonoFrom σ` compares `ξ(w − γ)` and `ξ(w)` for **rational** shifts `γ > 0` only (as `XiMono`, finding 3 of the 2026-11-15 audit). | nit | "non-decreasing under rational shifts to the right". |
| A5 | W811 | README 890 | "Completeness … is not yet proved" is stale: `zcert_complete` is W814 (row 893). | nit | Append "(proved in W814)". |
| A6 | W821 | README 900 | "Still to do: the line integral itself, the contour shift, and the transform …" is stale: done in W822–W825 (`shift_gen`, `J_pos`/`J_neg`, `spline_ft`, `JK4`). | nit | Append "(done in W822–W825)". |
| A7 | W843 | README 910; status 1120–1121 | "the Ihara–Bass identity … **not** formalised / open" vs W847 "per-instance Ihara–Bass identity kernel-checked". Both are true (the general identity is open, instances are checked) but the two sentences read as contradictory. | nit | W843: "the general Ihara–Bass identity is not formalised (per-instance checks: W847)". |
| A8 | W848 | `CxIharaQCert.lean:180`; README 915 | `c5_rh`: the 5-cycle is 2-regular, `q = 1`, so "RH" means `|u|² = 1` and Ramanujan (`λ² ≤ 4`) holds for every 2-regular graph; a degenerate instance. Correct as stated; it only tests the irrational-eigenvalue path. | nit | Optionally say "`q = 1`, degenerate; tests the quadratic-irrational path". |

## Rows checked

| Row | Module | Headline(s) read | Verdict |
|---|---|---|---|
| W809 | `CxThetaCut` | `ZCut` (∃ w, ξ(w)=0 ∧ ∃k, q+1/(k+1) ≤ Re w), `zcut_down`, `zcut_open`, `zcut_quarter`, `rh_iff_zcut : RH ↔ ∀ q > 1/4, ¬ZCut q` | OK (reformulation) |
| W810 | `CxThetaBracket` | `ZCutT` (adds `|Im w| ≤ T`), `zcutT_quarter` (T ≥ 8), `zcutT_upper` (q ≥ ½ − ½nδ(2T)), `theta_bracket` | OK (unconditional; `nδ` = product of positive rationals) |
| W811 | `CxZCert` | `ZData`, `zcertChk`, `zcert_sound : zcertChk q d = true → ZCut q`, `closeB_true/false` | OK; A5 |
| W812 | `CxZCertPig` | `pig_kill`, `hur_cand` (guards only, sampled) | OK |
| W813 | `CxZCertStep` | `xiHur`, `zc_xstep`, `zc_chain` (guards, sampled) | OK |
| W814 | `CxZCertComp` | `zcert_complete`, `zcut_sigma01`, `rh_iff_zcert : RH ↔ ∀ q d, q > 1/4 → zcertChk q d = false` | OK (reformulation) |
| W815 | `CxThetaLog` | `tl_zeta_zero` (FD 3 S kk w = Re w ≥ ¼, bounded, apart from ½; plus Re w ≤ 1, |Im w| ≤ T), `zcutT_upper_log`, `theta_bracket_log` (disjunction = max) | OK |
| W816 | `CxWindWeight` | `windh_exact` (zeros listed, pairwise apart, completeness via winding = 2πi·n, boundary lower bound `BdLowF`) | OK |
| W817 | `CxTestFn` | `tfH = tfS²`, `tfH_nonneg` (real x), `tfW = tfH(wC·w+wD)`, `tfW_line_nonneg`, `windh_tfW` | OK |
| W818 | `CxTestDecay` | `tfS_closed : z²f̂ + e^{iz} + e^{−iz} = 2`, `tfH_decay` (ℓ¹ norm, `(1+x²)²`, `e^{2|y|}`) | OK |
| W819 | `CxRectExact` | `rint_exact`, `rint_K2/3/4` (guards) | OK |
| W820 | `CxResid4` | `resid4 : ∮ e^{cz}K⁴ = 2πi·c³·(1/6)` (clamped kernel) | OK |
| W821 | `CxLineK4` | `lineK4_tdecay` (guards) | OK; A6 |
| W822 | `CxShiftGen` | `shift_gen` (UC on rectangles, ∮ = V, vertical sides ≤ C/(N+1)) | OK |
| W823 | `CxShiftK4` | `J_pos` (= 0, m ≥ 0), `J_neg` (= −k4V m = 2π(−m³/6), m ≤ 0) | OK (matches −2πi(im)³/6) |
| W824 | `CxSplineFT` | `spline_ft : ∫ h(x+i)e^{iu(x+i)} = 2π·gSpl u` with five sign hypotheses; `gSpl` as truncated-power sum | OK (normalisation f̂ = ∫f e^{−itz}, 2π·(f∗f̃)) |
| W825 | `CxLineK4UC` | guards | OK |
| W830 | `CxQuasiZFH` | `zfh_local`, `zfhp_zfhpU` (½ ≤ σ < 1) | OK |
| W831 | `CxQuasiMono` | `MonoFrom`, `monoFrom_half_of_mono`, `monoFrom_nozero` | OK; A4 |
| W832 | `CxQuasiTheta` | `ThetaLe σ := ∀ q > σ/2, ¬ZCut q`, `NoZeroQ`, `zfh_thetaLe`, `mono_thetaLe`, `thetaLe_nozero` | OK |
| W833 | `CxQuasiNZ` | `nzQ_zfhpU` | OK |
| W834 | `CxQuasiLadder` | `QLadder` (7 fields), `CertRung`, `MertensRung`, `PSRung`, `qladder_iff_{zfhpU,zfhp,nozero,theta,cert,mertens,ps}`, `qladder_of_mono` (one direction), `qladder_mono`, `qladder_half_iff_rh` | OK (map between approaches) |
| W835 | `CxQuasiZetaInv` | `ZetaInvRung`, `zfhpU_zetaInv`, `zetaInv_zfhp`, `qladder_iff_zetaInv` | OK; A3 |
| W840 | `CxIharaQuad` | `ihF = 1 − λu + (g+1)u²`, `ihRH`, `ihRam (λ² ≤ 4q)`, `ih_rh_iff_ram` | OK |
| W841 | `CxIharaSig` | `ihSig`, `ihRamS`, `ihs_iff` | A1 |
| W842 | `CxSymReal` | `sr_eig_real` (symmetric A, eigen-pair given, ‖a+ib‖² ≥ 1/(m+1) ⇒ t = 0) | OK |
| W843 | `CxIharaZeta` | `ihZinv`, `IharaRH`, `IharaRam`, `ihara_rh_iff_ram`, `ihara_sig_iff`, `ihara_sig_half` | OK; A7 |
| W844 | `CxIharaProd` | `IharaRHz`, `ihp_main`, `ihara_rhz_iff_ram` | OK |
| W845 | `CxZPoly` | `zpEv_eq_of_chk` | OK |
| W846 | `CxZDet` | definitions (guards) | OK |
| W847 | `CxIharaK4` | `k4_char_factor`, `k4_bass`, `k4_split`, `k4_zinv`, `k4_rh` | OK; A2 |
| W848 | `CxIharaQCert` | `qc_ram`, `c5_rh` | OK; A2, A8 |
| W849 | `CxTraceZeta` | `tzN = tr(Bᵐ)`, `tzChk`, `tz_newton` (Newton identities for all m ≥ 1 from a Bool check) | OK |
| W850 | `CxIharaInst` | `gNB` (consistent with `gBm` on K₄, `k4_nb`), `k4_trace`, `k33_cert/fac/rh`, `pet_cert/fac/rh` | OK; A2 |
| W851 | `CxIharaPal13D` | `pal_fac`, `pal_spec`, `pal_ram`, `pal_rh` | OK; A2 |
| W852 | `CxIharaPal13` | `pal_zeta` (Newton identities for `palP` with `N_m` of `gNB gPal13`) | OK ("1/Z" in the formal-power-series sense) |

Status note (`docs/rh_status.md`): 6e (a)–(d) and W815 lines 936–950 OK; Move 8 status 1091–1095 OK (A3
applies to "1/ζ ≪ T^ε"); Move 9 status 1118–1136 OK apart from A2 and A7. No claim that RH is proved.

# Part B

Audit date 2026-11-21, HEAD `172758c0`. Scope: `lean/TDLean/Constructive/README.md` lines 924–993 (move 7 stages
3–4: the Weil contour, `weil_explicit` W873, `rh_weil_nonneg` W879; move 10: γ, ψ, digamma constants, Gram
certificates W880–W933) and the paragraphs of `docs/rh_status.md` that describe them (lines 1034–1069). The Riemann
hypothesis is open; nothing in this range claims otherwise, and every RH-dependent row is labelled as a consequence.

## Method

1. For each row I read the Lean source of the headline names at HEAD (statements, the structures `WSide`, `ZSide`,
   `AdmW`, `Spec`, and the definitions `WArith`, `gWArith`, `wPole`, `wLogPi`, `wPsi`, `wPrimeT`, `tfW`, `qG2`,
   `qG3`, `admF`, `admF3`, the interval constants).
2. Guards: a script (`/home/dev/pureport/port308/audit2/tools/guards.py`) matches every name in column 2 of each row
   against the `#print axioms` messages of `Audit/ConstructiveWaveN.lean` for the guard files named in the row. Every
   guard file of the range exists (W860–W933 contiguous apart from the numbering gaps 886–889, which have no rows).
3. Independent numerics (mpmath 40 digits, `/home/dev/pureport/port308/audit2/tools/*.py`), computed **from the
   integral definitions**, not from the repository's closed forms:
   - `wPsi = ∫ tfW(3/4+it)·ψ(3/4+it) dt` by oscillatory quadrature: −2.44975058113956 (error about 10⁻¹³); the closed
     form of W902 evaluated independently: −2.449750581138750. Certified interval `wPsi_in'`
     [−2.449750581138950, −2.449750581138549]: contains both. OK.
   - `wPole = π(h(i/2)+h(−i/2)) = 6.549949046000730` (quadrature agrees to 10⁻¹²); `wInt0 = 2π/3`.
   - `WArith = wPole − (2π/3)log π + wPsi − 2Σ_{n≤7} π Λ(n) g(log n)/√n = 0.001061508665758`, inside
     `WArith_in` [0.001061508662758, 0.001061508668759]. OK.
   - `eulerGamma_in` [0.57721566490153259, 0.57721566490153291] contains γ = 0.577215664901532860…. OK.
   - Cross entry `W₁` (weight cos z·h, primes n ≤ 19) and half entry `W_H` (weight cos(z/2)·h): see the note at the
     end (result of the 32-digit run).
   - The 3×3 Gram matrix `gram3 = W − 5·10⁻⁴ I` with the certified centres (5.615·10⁻⁴, 2.837·10⁻⁴, −2.503·10⁻⁴):
     eigenvalues ≈ 8.1·10⁻⁴, ≈ 8.6·10⁻⁴ and ≈ 1.6·10⁻⁵ > 0, so the certificate is genuinely tight but consistent.
4. No Lean was run: every check needed was readable from the source.

## Summary

- Rows checked: 70 (all rows W860–W933 of the README; headline statements read in full for 31 rows, the rest
  sampled by statement or by name and guard).
- Names guard-checked: 296 listed names; 295 have a guard (all `[propext, Quot.sound]`
  except 10 certificate/arith names with `[]` or `[propext]`); no `Classical.choice`.
- Findings: **0 defects, 0 mislabels, 3 imprecise wording, 4 nits.**
- Confirmed: `weil_explicit` (W873) is unconditional with no hypothesis, and its good-height structure `WSide` is
  inhabited at every level by `zside_exists`; `rh_weil_nonneg` (W879) has exactly the hypothesis `RiemannHypothesis`
  and concludes `0 ≤ Re WArith` (not a vacuous `R.Le 0 0`: `WArith` is the four-term arithmetic side and is
  certified ≈ 1.06·10⁻³); `weil_nonneg_of` quantifies its positivity hypothesis over all `WSide`, which RH supplies
  via `rh_windW_pos`; `AdmW` is nonempty (`Spec.adm S0`, `S1`, `SH`); `gram_psd_cx` transfers a PureReal certificate
  soundly (interval box, any real vector of length k); `qG2`, `qG3` are exactly the Gram forms of the weights
  `admF`, `admF3`, which W931–W932 identify pointwise with `|F̂|²·tfH` for `F` in the stated spans.

## Findings

| # | Row | File:line | Issue | Severity | Suggested fix |
|---|---|---|---|---|---|
| B1 | W907 / status note | `docs/rh_status.md:1055` (also 1036–1054 "W(g)") | Normalisation: line 1021 defines W(g) by Σ h(γ) = W(g), but line 1055 says "`WArith_in`: Re W(g) ∈ [0.00106…]". In Lean `π·Σ tfW(zᵢ) → WArith` (`zerosW_pi`), i.e. **WArith = π·W(g)**; the classical W(g) is ≈ 3.379·10⁻⁴. Sign and positivity unaffected. | imprecise wording | Write "Re WArith (= π·W(g)) ∈ [0.001061508662758, 0.001061508668759]", and say once that the tower's arithmetic sides `WArith`, `gWArith A`, `qG2`, `qG3` are π times the classical Weil functional. |
| B2 | W907, W926, W933 / status note | `Constructive/README.md:967` ("By `weil_explicit` this equals π·Σ h(γ) over the zeros"); `docs/rh_status.md:1056–1057`, `1065` ("π·Σ H_F(γ) over the zeros tends to it") | The zero side is proved only in the form `zerosW_pi` / `weil_gram2_zeros` / `weil_gram3_zeros_closed`: **given** a certified zero list in a rectangle at a good height (zeros exactly 0, pairwise separated by 1/(A+1), number = winding number, `BdLowF`), the sum is within C/(n′+1). No theorem says such lists exist at unbounded heights; with the separation hypothesis they exist only where the zeros in the rectangle are simple (known to height 308, open in general — the same risk as `GoodHeights` in the 2026-11-15 audit). `weil_explicit` itself is a statement about the contour, not about Σ h(γ). So "equals π·Σ h(γ) over the zeros" and "tends to it" are stronger than proved. | imprecise wording | "By `weil_explicit` and `zerosW_pi`, at every good height where the zeros in the rectangle are given as a certified list (separated, count = winding number), π·Σ h(γ) over that list is within C/(n+1) of WArith; such lists are available where the zeros are simple." Same for W926/W933 and status line 1065. |
| B3 | W870 | `Constructive/README.md:945` | "`‖π·Σ tfW(zᵢ) − WArith‖ ≤ C/(n+1)`": in `zerosW_pi` the bound is in the precision `n′` (with `kW n′ ≤ k`), while `n` is the number of listed zeros. As written, the bound seems to improve with the number of zeros. Also the list hypotheses are as in B2. | imprecise wording | Write `C/(n′+1)` for `k ≥ kW n′`, `n` the length of the list. |
| B4 | W862 | `Constructive/README.md:926` | Column 2 lists `pF_sum`; the Lean name is `Cx.wpF_sum` (`CxWeilPrimeSum.lean:114`, guarded in `ConstructiveWave862`). | nit | Rename to `wpF_sum` in the README. |
| B5 | W881 | `Constructive/README.md:928` | "The digamma term `wPsi` is not yet enclosed" is stale (enclosed at W906). Historical row, but it reads as a current statement. | nit | Add "(enclosed at W906)". |
| B6 | W921 | `Constructive/README.md:981` | "the link to `W(F∗F̃)` over the zeros is the next step" is stale (done in W926/W931/W933). | nit | Add "(done: W926, W931, W933)". |
| B7 | W876 | `Constructive/README.md:956` | "a monic polynomial within 1/(A+1) of ξ": `xi_modelW` gives `Hp c (1/(K+1)) p`, a monic polynomial in the rescaled variable (w − c)·(K+1)⁻¹-type coordinate, not monic in `w`. Harmless for the use (roots are what matter). | nit | "a polynomial (monic in a rescaled variable) within 1/(A+1) of ξ". |

## Rows checked

Statement read in full (headline names): W860 `windh_sym`, W861 `prime_line`, W862 `prime_sum` (hU/hD are the
integrability witnesses of `LInt`, not extra assumptions), W863 `xi_split` (needs only `Apart0 (Xi (rE t))`, true on
Re s = 3/2), W867 `wPole_h`, W868 `WArith` (= `wPole + wLogPi + wPsi − 2·Σ_{m≤6} wPrimeT m`, `wPrimeT m` = term of
n = m+1, matches "n ≤ 7"), W869 `WSide` (y ∈ [k+1, k+2); bottom side bounds, top by symmetry), `windW_lim`,
`windW_lim_ex`, W870 `zerosW_pi` (B2, B3), W871 `windW_lim_z`, W873 `zside_exists`, **`weil_explicit`** (OK: no
hypothesis; `cI·WArith + cI·WArith` = 2i·WArith; the 1/(2πi) normalisation in the README text checked term by term:
wPole/π = h(i/2)+h(−i/2), wLogPi/π = −(2/3) log π, wPrimeT/π = Λ(n)g(log n)/√n), W874 `rh_xi_off`, `tfW_near`,
W876 `xi_modelW` (B7), W877 `box_xi`, W878 `rh_read_pos`, W879 `count_le`, `rh_windW_small`, `rh_windW_pos`,
`weil_nonneg_of`, **`rh_weil_nonneg`** (OK, conditional, label correct), W880 `gram_psd_cx`, W885 `eulerGamma_in`,
W890 `psi_one` (Apart0 of Γ(1) is a satisfiable data argument), W892 `psi_weier`, W902 `wPsi_val`, W906 `wPsi_in'`
(values match README and status note), W907 `WArith_real`, `WArith_in`, `weil_pos_hat` (values match; B1, B2),
W909 `AdmW`, `Spec.adm`, W913 `gWArith` (prime part is the line integral `gwLam`, finite by `gwLam_sum` when terms
vanish), W920/W925/W929 interval constants (`wFL/wFU`, `wZL/wZU`, `crossQ = 10⁻¹⁰`, `wHL/wHU` match the README),
W921 `weil_gram2`, `weil_gram2'`, `weil_gram2_pd` (g2Min = 8.1·10⁻⁴; eigenvalues W₀ ± W₁ OK), W922
`gweil_explicit` (unconditional, OK), W926 `qG2`/`admF`/`weil_gram2_strict`/`weil_gram2_meaning`/`weil_gram2_zeros`
(B2), W930 `qG3`/`admF3`/`gWArith_F3`/`weil_gram3_strict`/`weil_gram3_meaning` (g3m = 5·10⁻⁴, OK), W933
`weil_gram3_zeros_closed` (B2).

Sampled by name and guard, OK: W864, W865, W866, W872, W875, W882, W883, W884, W891, W893, W894, W895, W896, W897,
W898, W899, W900, W901, W903, W904, W905, W908, W910, W911, W912, W914, W915, W916, W917, W918, W919, W923, W924,
W927, W928, W931, W932.

Guards (item 4): present for every row; every listed name guarded except the README typo B4; axiom sets
`[propext, Quot.sound]`, or `[]`/`[propext]` for `tqsum`, `TSer`, `tele_up`, `tele_lo`, `LBw`, `QBw`, `pyk`,
`hIns`, `g2_cert`, `g3_cert` (Boolean certificates and arithmetic). The README rows of this range make no explicit
axiom claim beyond "no choice", which holds.

RH honesty (item 5): every row that mentions RH says "RH stays open" or labels the result a consequence of RH
(W874, W878, W879) or a proved instance (W907, W921, W926, W930, W933). No overclaim of RH found.

# Part C

Audit date 2026-11-21, HEAD `172758c0`. Scope: `lean/TDLean/Constructive/README.md` lines 994–1027 (34 rows,
61 waves W934–W994: the PWL class, Paley–Wiener lemma, the dual-certificate form, checker generations 1–4, the rungs
1/5, 1/4, 3/10, 7/20, the cuts `WCut`/`WCutX`/`WCutY`, the prime channel), and `docs/rh_status.md` lines 1188–1232
(move 11). The Riemann hypothesis is open; nothing in this range says otherwise.

Method: read the Lean sources at HEAD (statements, structure fields, checker definitions, certificate data); the
proof database predates this range and was not used. Guards: every `Audit/ConstructiveWave934…994.lean` exists, is
imported by the roll-call, and was scanned for the README names and printed axiom sets. No Lean was run (the
statements were read in source; nothing needed `#print` beyond that). Notation: `W := gWArith f.spec.adm`
(`CxGWTerms.lean:409`), `wfI0 f = ∫_ℝ H` (`CxWeilFourier.lean:253`) with `H = spH f.spec.L`; `PWL.z4` gives
`x⁴H(x) = |E₊(x)|² = |x²f̂(x)|²`, so `H = |f̂|²` on ℝ; `adW A w = H(−2i·w + i/2)` so a zero `w = ¼ + iγ/2` is read at
`H(γ)`, and `gweil_explicit` gives `W = π·Σ_ρ H(γ)` (limit along good heights), as README W949 says.

## Summary

- Rows checked: 34 README rows (all headline theorems read in full: `PWL`, `pwl_m2`, `PWL.z4`, `PWL.freq`,
  `PWL.re_nonneg`, `pw_zero`, `pw_res`, `ps_int0`, `wf_lam_zero`, `wf_I0_nn`, `wb_main`, `wb_pos`, `wb_pos3`,
  `wb_pos3P`, `px/py/pz/ps/fk_cert_sound` and their checkers, `WPos`, `WCut(X/Y)` with `_iff/_down/_sound/_wpos`,
  `weil_pos_P15/P14/P310/P720`, `weil_nonneg_*`, `hat15`, `wcut_15/14`, `wcutX_310`, `wcutY_720`), plus the move-11
  section of `rh_status.md`.
- **Defects: 0. Mislabels: 0.** Imprecise wording: 3. Nits: 6. Out-of-scope note: 1 (stage D).
- Hypotheses: none contradictory. `PWL a` is inhabited by nonzero members (`hat15 : PWL (1/5)`, lifted to every
  larger support by `PWL.liftW`), and `hat15_pos` discharges the sorted-knot hypothesis `hpos`; `0 ≤ a` and
  `2a ≤ log 2` (`R.lnat 1` = log 2, since `R.lg x = R.lnat (x−1)`) resp. `2a ≤ log 3` (`R.lnat 2`) hold at every rung
  and are checked inside the certificates (`pxHbB`, `wpHb3B`). `hpos` is only a normalisation: `pwlPr` lists
  `x_l − x_k` for `k` before `l`, and each pair enters `H` through `e^{iλz} + e^{−iλz}`, so the weight does not depend
  on the order (no Lean lemma states this; finding 4).
- Not vacuous / not weaker than claimed: `W` is a sum of four genuine line integrals (`gwPole + gwLogPi + gwPsi −
  2·gwLam`), not a definitional 0; the margin statements `ε·∫H ≤ 2·Re W` are exact as written in the README and the
  status note; `WPos` is a real universal statement; `wcut_sound` really goes through the checker soundness lemmas,
  which conclude the explicit inequality about `W` (not a Boolean tautology). Every checker (`pxCertChk`, `pyCertChk`,
  `pzCertChk`, `psCertChk`, `fkCertChk`) checks `a = q`, `ε > 0`, the Taylor enclosure of `e^a`, `log π ≤ lpiU`
  (`lpi_hi`), γ (`eulerGamma_le`), the support bound, the near-zero test, all intervals and the tail; no trusted
  constant enters unchecked.
- Labels: `weil_pos_P*`/`weil_nonneg_P*` take only `f` and `hpos`: unconditional, correctly labelled. Completeness of
  the cut and Weil's criterion are stated as "not proved" (W953, W966): correct. RH honesty: every row and the status
  note say "RH stays open".
- Guards: all 61 guard files present and imported; every README theorem/def name in the range is guarded with
  `[propext, Quot.sound]` (certificate data `p15C`, `p14D`… with `[propext]` or none); no `Classical.choice`. The only
  unguarded README names are the inductive types `WCert`, `WCertX`, `WCertY` (finding 8).
- Certificate data recounted: P15 `K = 79` (80 Weierstrass terms), 7 atoms, ε = 1/100 ✓; P14 244 blocks / 6560
  intervals ✓, ε = 1/250 ✓, but 10 atoms and 640 terms (finding 1); P310 4 atoms, 29 pairs, 227 blocks, 1694
  intervals, ε = 1/1000 ✓; P720 6 atoms, 83 pairs, 494 blocks, 8779 intervals, ε = 1/10000, prime n = 2 ✓;
  `wpK = 2Λ(2)·2^{−½}` with enclosure `[1077805226963, 1077805226968]/2^40` ≈ √2·log 2 ✓; supports `p15a = 1/5`,
  `p14a = 1/4`, `p310a = 3/10`, `p720a = 7/20` ✓ (7/20 > log 2/2 ≈ 0.3466 ✓). Timings and peak memory are
  measurements, not re-checked.

## Findings

| # | Row | File:line | Issue | Severity | Suggested fix |
|---|---|---|---|---|---|
| 1 | W955 | `Constructive/README.md:1010`; data `CxWeilP14.lean:24` | README says "639 digamma terms, 12 exponential atoms". `p14X` has **10** atoms (the module header also says 10), and `K = 639` gives `dsum … 639` = Σ_{k≤639}, i.e. **640** terms (the P15 row counts `K = 79` as 80, so the convention is inconsistent). | imprecise wording | "640 digamma terms (`K = 639`), 10 exponential atoms". |
| 2 | W935 | `README.md:995`; `CxPWUp.lean:609` | README: `= 2πi·H(ζ)e^{ibζ}` "for `0 < Im ζ < 1`". `pw_res` is proved only for `ζ = i·py` on the imaginary axis, with margins `1/(E+1) < py < 1 − 1/(E+1)` (`pw_zero` does allow a general `ζ = px + i·py`). | imprecise wording | "for `ζ = i·y`, `0 < y < 1`". |
| 3 | W949, W953; status | `README.md:1004, 1008`; `rh_status.md:1190, 1205` | "so `W(f∗f̃) ≥ 0`", "`P(a) := W(f∗f̃) ≥ 0`": the Lean statements (`weil_nonneg_P*`, `WPos`) give `0 ≤ Re W`. No theorem in the range shows `Im W = 0` for PWL weights (classically true). | imprecise wording | Write "`Re W(f∗f̃) ≥ 0`" (or prove `Im gWArith = 0` for `PWL.spec`). |
| 4 | W949–W994; status | `README.md:1004, 1008, 1012, 1020, 1027`; `rh_status.md:1205` | "every piecewise-linear test function" / "`WPos q` = positivity on all of `PWL(q)`": every theorem also assumes `hpos` (sorted knots). Correctly called a normalisation in W949/W950 and true (H is order-independent), but `WPos` is literally restricted to sorted knot lists and no Lean lemma reorders a list. W953's `wcut_sound` row also omits "sorted". | nit | Add "(knots in increasing order)" to the W953 row and the status line, or prove a sorting lemma `PWL q → sorted PWL q` with the same `spec` weight. |
| 5 | W978, W994 | `README.md:1020, 1027` | "the frontier cut contains 3/10 / 7/20": the theorems are `wcutX_310 : WCutX` and `wcutY_720 : WCutY`, the extended cuts, not W953's `WCut`. | nit | "the cut `WCutX` (resp. `WCutY`) contains …". |
| 6 | W949 | `README.md:1004` | "first formal proof here" is unhedged; the status note (`rh_status.md:1210`) says "the first formal one we know of". | nit | Use the hedged wording. |
| 7 | W962 | `README.md:1013`; `CxWeilOsc.lean:189` | The row states `ε ≤ Φ ⇒ ε·∫|f̂|² ≤ 2·Re W` without the hypotheses of `wb_pos3`: `2a ≤ log 2`, sorted knots, `0 ≤ a`. | nit | Add "(for `f ∈ PWL(a)` sorted, `2a ≤ log 2`)". |
| 8 | W953, W966, W982 | `Audit/ConstructiveWave953/966/982.lean` | `WCert`, `WCertX`, `WCertY` are listed as row names but have no guard (they are inductive types of finite data; no risk). | nit | None needed; optionally add `#print axioms` for uniformity. |
| 9 | W955 | `README.md:1010` vs W942 | The W942 row says "80 digamma terms" for `K = 79`; W955 says "639" for `K = 639`. (Same as finding 1; listed so the integrator fixes both styles consistently.) | nit | Count `K + 1` everywhere. |
| — | (stage D) | headers of `CxWeilP14.lean`, `CxWeilP310.lean`, `CxWeilP720.lean`, all `CxWeilP15C*`, `P14B*`, `P310B*`, `P720B*` | Generators cited at `/home/dev/pureport/port308/weil/…`, outside the repository; these certificate families cannot be regenerated from a clone. | out of scope | Commit the generators under `lean/scripts/` (stage D). |

## Rows checked

| Row | Names | Verdict |
|---|---|---|
| W934 `CxPWLClass` | `PWL` (`:258`), `pwlPr`, `pwl_m2`, `PWL.spec`, `PWL.z4`, `PWL.freq`, `PWL.re_nonneg` | OK (class = knot lists with Σa = Σax = 0, knots in [−a, a]; inhabited) |
| W935 `CxPWUp` | `pw_zero`, `pw_res`, `pw_main` | OK except finding 2 |
| W936 `CxPsiCrit` | `ps_int0` (`2·gwInt0 = ∫_ℝ H`) | OK |
| W937 `CxWeilFourier` | `wf_LInt_re_nonneg`, `PWL.im_zero`, `wf_lam_zero` (needs `hpos`, `2a ≤ log 2`), `wf_pole`, `wf_psi_lb` | OK |
| W938 `CxWeilFourierB` | `wb_main` (an inequality), `wb_pos` (`hpos`, `hb : 2a ≤ log 2`, `0 ≤ a`) | OK |
| W939 `CxPhiExpl` | `px_expl`, `px_even` | OK (guarded) |
| W940 `CxPhiChk` | `px_core`, `px_int` | OK (soundness feeds `px_cert_sound`) |
| W941 `CxPhiCover` | `px_cover`, `px_zero`, `px_tail`, `px_all` | OK |
| W942 `CxWeilP15` | `p15a = 1/5`, `p15D` (K = 79, 7 atoms, ε = 1/100), `p15lpi`, `p15eL/H` | OK |
| W943–W948 `CxWeilP15C1–6` | `p15ck0…177` (178 chunks) | OK (measurement figures not re-run) |
| W949 `CxWeilP15Fin` | `weil_pos_P15`, `weil_nonneg_P15`, `p15_cover`, `p15_hb` | OK; findings 3, 4, 6 |
| W950 `CxWeilP15Ex` | `hat15`, `hat15_pos`, `weil_nonneg_hat15` | OK (non-vacuity witness) |
| W951 `CxWeilCert` | `PxCert`, `pxGoodB`, `px_goodB`, `pxCertChk`, `PWL.liftW`, `px_cert_sound` | OK |
| W952 `CxPhiFast` | `PyCert`, `pyCertChk`, `py_cert_sound`, `py_all` | OK (speed-ups are measurements) |
| W953 `CxWeilCut` | `WPos`, `wpos_down`, `WCert`, `WCut`, `wcut_down`, `wcut_sound`, `wcut_wpos` | OK; findings 3, 4, 8 |
| W954 `CxWeilCut15` | `p15C`, `p15_chk`, `wcut_15`, `wpos_15` | OK |
| W955 `CxWeilP14` | `p14a = 1/4`, `p14D`, `p14G`, `p14X` | finding 1 |
| W956–W960 `CxWeilP14B1–5` | `p14b*` (244 blocks, 6560 intervals recounted) | OK |
| W961 `CxWeilP14Fin` | `p14C`, `p14_chk`, `wcut_14`, `weil_pos_P14` (ε = 1/250), `weil_nonneg_P14` | OK |
| W962 `CxWeilOsc` | `WbY`, `wb_main3`, `wb_pos3` | OK; finding 7 |
| W963 `CxPhiOsc` | `pzR`, `pz_expl`, `pz_even`, `pz_ungrp` | OK |
| W964 `CxPhiG3` | `PzCert`, `pzCertChk`, `pz_cert_sound`, `pz_all` | OK |
| W965 `CxPhiSlope` | `PsCert`, `psCertChk`, `ps_cert_sound`, `ps_all` | OK |
| W966 `CxWeilCutX` | `WCertX`, `wcChkX`, `WCutX`, `wcutX_iff`, `wcutX_down`, `wcutX_sound`, `wcutX_wpos` | OK |
| W967 `CxWeilP310` | `p310a = 3/10`, `p310D` (ε = 1/1000), `p310X` (4), `p310Y` (29) | OK |
| W968–W977 `CxWeilP310B1–10` | `p310o*` (227 blocks), `p310c*` (1694 intervals) | OK |
| W978 `CxWeilP310Fin` | `p310C`, `p310_chk`, `wcutX_310`, `weil_pos_P310`, `weil_nonneg_P310` | OK; finding 5 |
| W979 `CxFixPt` | `fkq`, `fkq_dn`, `fkq_up`, `FkQ`, `fk_w` | OK (guarded) |
| W980 `CxPhiFk` | `fk_xs`, `fk_ws`, `fk_pole`, `fk_trig`, `fk_prime`, `fk_int`, `fk_all` | OK |
| W981 `CxWeilPrimeW` | `wpK = 2Λ(2)e^{−log 2/2}`, `wp_K_enc`, `wp_lnat1_enc`, `wpHb3B` (2a ≤ log 3 = `R.lnat 2`), `wb_pos3P` | OK |
| W982 `CxWeilCutY` | `FkCert`, `fkCertChk` (prime channel or `pxHbB` with zero prime coefficient), `fk_cert_sound`, `WCertY`, `WCutY`, `wcutY_iff`, `wcutY_down`, `wcutY_sound`, `wcutY_wpos` | OK |
| W983 `CxWeilP720` | `p720a = 7/20`, `p720D` (ε = 1/10000), `p720X` (6), `p720Y` (83), `p720F` (prime on) | OK |
| W984–W993 `CxWeilP720B1–10` | `p720o*` (494 blocks), `p720c*` (8779 intervals) | OK |
| W994 `CxWeilP720Fin` | `p720_chk`, `wcutY_720`, `weil_pos_P720`, `weil_nonneg_P720` | OK; finding 5 |
| status, move 11 | `rh_status.md:1188–1232` | OK as labelled (phases, frontier 7/20, "RH stays open", numerics marked numeric); findings 3, 4 |

# Part D

Audit date 2026-11-21, HEAD `172758c0`. Scope: `lean/TDLean/PureReal/README.md` lines 381–446 (H347–H368,
H380–H388, H400–H448, H460–H479; no rows H369–H379, H389–H399, H433–H439, H449–H459), the name columns of the
Constructive rows W809–W994, and the claims of `docs/rh_status.md` about moves 6e–11 (lines 37–88, 932–1232).
Method: read headline statements in the source; scripted checks (`/home/dev/pureport/port308/audit2/tools/`):
`guardcheck.py` (README names vs the `#print axioms` lines of the cited guard files), `docnames2.py` (every
backticked identifier in a README/status range vs an index of all 460,211 declaration names in the Constructive
and PureReal towers and all 118,322 guarded names). No build, no Lean run.

## Guards

All 65 PureReal guard files of the range exist (PureRealWave447–468, 480–488, 500–505, 540–548, 560–579); every
one of their 2,197 `#print axioms` lines is paired with `#guard_msgs` and expects "does not depend on any axioms".
Headline names checked present: `C.xi_online_iff_zcut`, `C.zcut_down/open` (447), `C.rh_xi_online`, `C.rh_zcut`
(448), `C.zcut_quarter` (449), `C.zcertChk`, `C.zcert_sound` (464), `C.zcert_complete` (467),
`C.rh_iff_xi_online`, `C.rh_iff_zcut`, `C.rh_iff_zcert`, `C.xi_online_rh` (468), `C.theta_bracket` (488),
`C.theta308_cut` (345), `Ram.a5b_ram` (571), `Ram.gram_psd_of_cert` (578), `Ram.PRamWeilDemo_cert/_psd` (579),
`NB.tail_thm`, `NB.tailConj_false` (569). Constructive W809–W994: one guard file per README wave, all present.

## Findings

| # | Row | File:line | Issue | Severity | Suggested fix |
|---|---|---|---|---|---|
| D1 | H357 | `PureReal/README.md:391`; `PureReal/CPigeon308.lean:4–5` | Cites `C.exists_not_mem`, `C.qround_far`, `C.height_pigeon`; none is declared in the PureReal tower (they are Constructive names, `CxPigeon.lean:63,88`). The port uses `C.pg_kill`, `C.pgFind_spec`, `C.dpig_spec`. | nit | Replace with the PureReal names (README and module docstring). |
| D2 | H400 | `PureReal/README.md:412`; `PRamanujan.lean:12` | Cites `Ram.qf_build`; the lemma is `Ram.qf_ramM` (`PRamanujan.lean:535`). | nit | Rename in the text. |
| D3 | H443 | `PureReal/README.md:421`; `PRamGrowth.lean:7` | Cites `Ram.uP_inv`; the lemma is `Ram.uP_sum` (`PRamGrowth.lean:127`). | nit | Rename in the text. |
| D5 | status 6e (a) | `docs/rh_status.md:965–968` | The sketch bullet lists "bounded: ¬L(1)" (Θ ≤ 1) among the properties of the cut; no theorem states it for the untruncated `ZCut` (the status line 936 correctly lists only `ZCut`, `zcut_down`, `zcut_open`, `zcut_quarter`, `rh_iff_zcut`). It follows in a few lines from `theta_bracket` at the height of the zero, but is not a named result. | imprecise wording | Mark the bullet "(not stated as a theorem; follows from `theta_bracket`)", or add `zcut_half : ¬ ZCut (1/2)`. |
| D6 | status Move 8 | `docs/rh_status.md:1086–1095` | Stage (5) "the unconditional anchors (Θ ≤ 1, Θ_T ≤ 1 − δ(T), the √log error terms) recorded on the ladder" is not done in Lean (no `CxQuasi*` declaration mentions them; `ThetaLe` is only proved from hypotheses), but the status says "done (W830–W835)" and lists only the data-valued transfer maps as not done. | imprecise wording | Add "and stage (5), the anchors" to "Not done". |
| D7 | status 1.3 | `docs/rh_status.md:73–87` | The moves table is "Status on 2026-11-13": move 3 is "not started" (done 2026-11-16, line 753) and moves 7–17 are missing. | imprecise wording | Refresh the table (status date, move 3 done, rows for 7–11 with their labels). |
| D8 | status 6e (c), (d) | `docs/rh_status.md:982–995` | The sketch bullets still state (c) as "½ ≤ Θ_T ≤ 1 − c/log T" for T ≥ 15 and (d) via winding rectangles; the proved forms are `theta_bracket` (Θ_{2T} ≤ 1 − δ(2T), T ≥ 8) and the Hurwitz-certificate route. The correction paragraph (line 960) says so, but the bullets are unmarked. | nit | Prefix the bullets with "Sketch (superseded, see status):". |
| D9 | status Move 9 | `docs/rh_status.md:1106–1109` | "Ramanujan as a quadratic form: for every real vector v orthogonal to the trivial eigenvectors … M = 4qI − A² + (((q+1)² − 4q)/n)·J". `Ram.Ramanujan` quantifies over rational vectors with Σv = 0 and the checker uses `c·J + 4q·I − AᵀA` with any integer c (`PRamanujan.lean:522`, `qf_ramM`). Classically equivalent (density; the J term vanishes on Σv = 0); the PureReal README states it exactly. | nit | "every rational vector with Σv = 0; M = cJ + 4qI − AᵀA". |

No defect and no mislabel in this part.

## Rows checked (PureReal)

| Row | Module | Checked | Verdict |
|---|---|---|---|
| H347 | `CThetaCut308` | `ZCut` (same as `Cx.ZCut`), `zcut_down`, `zcut_open`, `XiOnLine`, `xi_online_iff_zcut` | OK (reformulation) |
| H348 | `CRHXi308` | `RiemannHypothesis` (token-for-token transcription of `Cx.RiemannHypothesis`, `n1` = norm, `qn` = `mq`), `rh_xi_online`, `rh_zcut` | OK (consequence of RH) |
| H349 | `CThetaQuarter308` | `zcut_quarter k : ZCut (1/4 − 1/(k+1))` by ρ₁ | OK |
| H350–H363 | Hurwitz chain ports | guards sampled; `hurwitz_zero`, `holo_pt`, `pg_kill` present and guarded | OK; D1 |
| H364 | `CZCert308` | `zcertChk`, `zcert_sound : zcertChk q d = true → ZCut q` (concludes an actual zero, not trivially true) | OK |
| H365, H366 | `CZCertPig308`, `CZCertStep308` | guards sampled | OK |
| H367 | `CZCertComp308` | `zcert_complete`, `zcut_sigma01 : ZCut q ↔ ∃ d, zcertChk q d = true` | OK (reformulation) |
| H368 | `CXiOnRH308` | `xi_online_rh`, `rh_iff_xi_online`, `rh_iff_zcut`, `rh_iff_zcert` | OK (reformulations, labelled) |
| H380–H387 | support ports | guards present, axiom-free | OK |
| H388 | `CThetaBracket308` | `theta_bracket` identical to the Constructive statement (T ≥ 8, ½ − ½nδ(2T)) | OK (unconditional) |
| H400 | `PRamanujan` | `Ramanujan` (rational v, Σv = 0, ‖Av‖² ≤ 4q‖v‖²), `ramChk_sound`; bipartite remark correct | OK; D2 |
| H401 | `PRamPaley` | `paley13_ram : Ramanujan (paley 13) 5` etc., q = (p−1)/2 − 1 | OK |
| H402–H404 | Cayley closure, A₅, packing | `a5_ram : Ramanujan (cayley a5Gens 30) 2` | OK |
| H405–H432 | PSL(2,7) | `psl27_ram : Ramanujan (cayley psl27Gens 50) 2`; guards in 505 | OK |
| H440 | `PRamMoment` | `moment_even` (symmetric, (q+1)-row sums, n > 0): (q+1)^{2m} ≤ tr A^{2m} ≤ (q+1)^{2m} + (n−1)(4q)^m | OK |
| H441 | `PRamSpec` | `spectrum_ram`: list `lams` with Σ(λ²)^m = tr A^{2m} − (q+1)^{2m} for all m ⇒ λ² ≤ 4q (satisfiable by a true spectrum) | OK |
| H442 | `PRamMomInst` | instances; `_spec` keep the spectrum as hypothesis, as the README says | OK |
| H443 | `PRamGrowth` | energy identity | OK; D3 |
| H444 | `PRamNbTrace` | `nb_trace`: bound 2(n−1)(m+3)q^h for m+2 ≤ 2h, matches README and status | OK |
| H445, H446 | bridge, instances | sampled | OK |
| H447, H448 | `PRamPrime(Inst)` | `nb_prime`, `main_even/odd`, `prime_even/odd`; main term q^m + q (q²) differs from the classical q^m + 1 + n(q−1) (even m) by a constant inside the error, as the status note says | OK |
| H460–H468 | walk / dart / tail parts | `Good` = simple, symmetric, (q+1)-regular; `goodChk_sound`, `tailChk_sound` | OK |
| H469 | `PNbTailThm308` | `tail_thm` (Good, NoLoop, q ≥ 1, m ≥ 1); `tailConj_false` shows the hypothesis-free form false | OK |
| H470 | `PRamNotRam` | `notRam_of_witness`, `cube_notRam`, `k4k4_notRam`, `c20_notRam`, `a5bad_notRam` | OK |
| H471 | `PRamA5b` | `a5b_ram` | OK |
| H472–H477 | interval checkers | `box_psd`, `box_psd_real`, `boxG_psd`, `boxG_psd_realv`; `boxChkG` checks dimensions | OK |
| H478 | `PRamGram` | `gram_psd_of_cert` (cert ⇒ every real W in the box is PSD on real c) | OK |
| H479 | `PRamWeilDemo` | `PRamWeilDemo_cert` (one `decide +kernel`), `_psd`; "nothing about ζ is claimed" is accurate | OK |

## Status note (moves 6e–11)

RH honesty: no sentence in the range of either README or in `rh_status.md` claims RH is proved; every RH ⇔ row
is labelled a reformulation and every RH ⇒ row a consequence of RH (12 Constructive and 3 PureReal rows carry
"RH stays open"/"reformulation"/"consequence of RH"). Names cited in lines 932–1232 all exist and are guarded
(script; the uppercase predicates `QLadder`, `MonoFrom`, `ZCut`, `WCut`, `WCutX`, `WCutY`, `WArith`, `XiMono`,
`Ramanujan` checked by hand). Findings D5–D9 above; the move-7/10/11 wording is covered by parts B and C.

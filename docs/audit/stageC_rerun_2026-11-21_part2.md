# Stage C re-run, part 2: claim ledger for W1010–W1159 and H480–H498 (moves 12–17)

Audit date 2026-11-21, HEAD `172758c0`. Read-only: no repo edits, no `lake build`, no repo module compiled.
Method as in `docs/audit/stageC_part2.md`. For each README row and each `docs/rh_status.md` claim about moves 12–17,
I found the declaration in `lean/TDLean/{Constructive,PureReal}`, read the exact statement, read the guard in
`lean/TDLean/Audit/`, and compared hypotheses, conclusion and label with the text. The proof database predates this
range, so it was not used. One scratch file outside the repo (`scratch2/Inst.lean`, `ulimit -v 8000000`, flock on
`/home/dev/pureport/work/compile.lock`, 32 s) built concrete class members and applied the rung theorems to them.
RH is open. Nothing below says or implies otherwise.

## Summary

- Checked: 67 Constructive README rows (W1010–W1159), 19 PureReal rows (H480–H498), `rh_status.md` moves 12–17
  plus §1.3, §5 and the header. Headline statements read in full: 24. Guard files: 140 Constructive (1010–1159)
  and 19 PureReal (580–598), all present and imported in `TDLean.lean`.
- Guards: all 296 identifiers named in the Constructive rows have a `#print axioms` guard. All named PureReal
  identifiers have guards. In range, every Constructive guard is `[propext]` or `[propext, Quot.sound]`; every
  PureReal guard (580–598) is "does not depend on any axioms". No `Classical.choice`, no `sorryAx`.
- The RH side of every headline equivalence or implication is the tower's `RiemannHypothesis` (`CxRH.lean:39`).
- Findings: **0 defects**, **0 mislabels**, **5 imprecise wordings**, **6 nits**.

## Findings

| # | Severity | Row / place | file:line | Issue | Suggested fix |
|---|---|---|---|---|---|
| 1 | imprecise wording | README W1158; rh_status Move 17 (Idea and Status); commit 172758c0 message | `Constructive/README.md:1093`; `docs/rh_status.md:1467–1479` | The text says vectors are "finite combinations of real shifts of the B-spline g", the pairing is `W(F ∗ F̃′)`, and `⟨T(u)g, g⟩ = q(u)`. In the source (`CxWFlow.lean:8–12`), `WV` stands for `Σ c_j f(· − x_j)` with **f the hat**. The weight `Σ c_j b_k cos((x_j−y_k)z)·ĝ` with ĝ = f̂² is the weight of `F ∗ F̃′` for **hat** shifts. For B-spline shifts, `W(F ∗ F̃′)` would carry ĝ², not ĝ. With hat shifts, `⟨T(u)f, f⟩ = W(g(·−u)) = q(u)`, which is consistent. The Lean is coherent; only the prose names the wrong generator. | Say "real shifts of the hat f (so that f ∗ f̃ = g, the B-spline)" and `⟨T(u)f, f⟩ = q(u)`. Alternatively keep g, but then define the pairing as `⟨g(·−x), g(·−y)⟩ := q(x−y)` and drop "W(F ∗ F̃′)". |
| 2 | imprecise wording | README W1129, W1146–W1157; rh_status Move 16 H1 ("every certifiable rung follows from RH to height 308") | `README.md:1089,1092`; `CxMeshPSD.lean:15`; `docs/rh_status.md` Move 16 H1 bullet | The text says "implied by RH to height 308" as a fact. The tower has no such theorem. For W1146–1157, the source itself (`CxOddP1125Fin.lean:11`) says "heuristically". For the infinite class PWLz(11/25), f̂ can concentrate at heights above 308, so this is not even a routine tail estimate. For the fixed 3×3 and 4×4 forms it is plausible through an explicit tail bound, but that bound is not proved. | Write "expected (not proved) to follow from RH to height 308 plus a tail bound", or drop the phrase. Keep "does not bear on RH". |
| 3 | imprecise wording | rh_status §5 "Equivalent forms and conditional theorems"; §1.3 move table; header | `docs/rh_status.md:3, 73–87, 254–290` | §5 claims to list the RH equivalences and conditionals, but it lacks the new ones: `rh_iff_li`, `li_rh`, `rh_li_nonneg`, `jensen_rh`, `rh_iff_qshift`/`qshift_rh`, `rh_qshift_le`, `grh_weil_nonneg`, `rh_mesh_psd`, `rh_iff_wflow_pos`. The §1.3 table stops at move 6 (move 3 is still "not started" there). The header says "Status date: 2026-11-14 … wave 805". | Add §5 rows with their labels (reformulation / consequence of RH). Extend §1.3 to moves 7–17. Refresh the header. |
| 4 | imprecise wording | README H498 and rh_status Move 12 (`hasse_rh`) | `PureReal/README.md:465`; `PHasse.lean:146–147` | The text says "every zero of 1 − a_pT + pT²". The theorem is about `RHquad (dist (ptN p a b) (p+1)) (p−1)`, i.e. the polynomial `1 − |a_p|T + pT²`. The moduli of the roots agree (T ↦ −T), and the `PHasseZeta` docstring says so, but the README does not. | Add "(stated for \|a_p\|; the sign does not change the moduli)". |
| 5 | imprecise wording | rh_status Move 17 Idea: "if RH fails, the off-line zeros are exactly the negative directions (a Krein space)" | `docs/rh_status.md` Move 17 Idea | This is a mathematical claim stated as fact. It is neither proved in the tower nor labelled "paper" or "heuristic". | Label it "(heuristic / paper, not formalised)". |
| 6 | nit | README W1066–1067 ("`li_small`, in progress"), W1074–1075 ("being discharged"), W1081 ("n = 1 and `JgLC` are open in the tower"), W1084 ("`JgLC` (in progress)"), W1100 ("The converse … is in progress") | `README.md` rows 1066–1067, 1074–1075, 1081, 1084, 1100 | Stale per-wave wording. All five were completed later: W1068, W1078, W1083–W1097, W1097 and W1123. | Append "(done: W…)". |
| 7 | nit | README W1031 | `README.md` W1031 row | It says "xiA (intended: the Taylor coefficients …)" and then that they are the Taylor coefficients by `li_xi_ser`. Redundant. | Drop "(intended: …)". |
| 8 | nit | README W1097 | `README.md` W1097 row | It calls `turan_all` "the tower's first proved infinite family of Jensen-hyperbolicity statements". Hyperbolicity is `jhyp2` (W1098). `turan_all` is the Turán inequality, which implies it given γ > 0. | "…which gives (W1098) the first infinite family…". |
| 9 | nit | Wave numbering | `lean/TDLean/Audit/` | W1087 and W1130–W1139 have no guard file and no README row. W1087 is skipped visibly in the W1085–1090 row. W1130–1139 are skipped silently. Nothing is missing, but the numbering gap is unexplained. | One line in README: "W1130–W1139 unused". |
| 10 | nit | README W1100/W1123 | `CxQShift.lean:9–10` | `qSh = π·q` in Lean units (source docstring). The README writes `q(u) = W(...)` and `qSh` interchangeably. The criterion is scale-invariant, so nothing changes. | Mention "Lean units qSh = π·q" once. |
| 11 | nit | rh_status structure | `docs/rh_status.md:1302–1324` | Moves 12–17 come after "## 12. References", outside §10. The references lack Li (1997), Bombieri–Lagarias, Pólya / GORZ (2019), Csordas–Norfolk–Varga (1986), Yoshida, Manin, Hasse. | Move the move sections into §10 and add the references. |

## Headline checks (all OK)

| Claim | Lean (file:line) | Statement read | Axioms | Label | Verdict |
|---|---|---|---|---|---|
| `RiemannHypothesis` | CxRH:39 | standard tower form: Re s apart from ½ ⇒ (s−1)ζ(s) apart from 0 | — | def | OK (same object in every headline below) |
| `liL` = Li's λ_n | CxLiDef:173–199; CxLiXiSer:276; CxLiIdent:30,50 | `xiA` = Taylor coefficients of ξ at s=1 (`li_xi_ser`: ξ(1+u)=Σ xiA_j uʲ, geometric remainder). `cPhi` is the composition with u = z/(1−z) (checked by hand: c_{k+1} = Σ_j C(k,j) a_{j+1}). `liStep` is exactly (n+1)c_{n+1} = Σ_{j≤n} λ_{j+1}c_{n−j} solved with c₀ = ½. `li_unique` gives uniqueness of that sequence. So liL n is the coefficient of z^{n−1} in φ′/φ, φ(z) = ξ(1/(1−z)) (Li 1997) | P+Q | def + identification | OK |
| `li_pos_100` | CxLiPos:237 | ∀ 1≤n≤100, liLowQ n ≤ liL n ∧ 0 < liLowQ n | P+Q | numeric instance | OK |
| `li_rh` | CxLiRH:586 | (∀ n≥1, 0 ≤ liL n) → RH | P+Q | one direction | OK |
| `rh_li_nonneg` | CxLiSmall:360 | RH → ∀ n≥1, 0 ≤ liL n | P+Q | consequence of RH | OK |
| `rh_iff_li` | CxLiCrit:23 | RH ↔ ∀ n≥1, 0 ≤ liL n | P+Q | reformulation | OK |
| `li_match`, `lb_res` | CxLiMatch:289; CxLiBox:121 | binomial transform of the ξ′/ξ coefficients = liL(n+1); ∮ W_n ξ′/ξ = −2πi λ_n around w=½ (coefficient bound `hA` and box hypotheses only, no RH) | P+Q | tools | OK |
| `jgam` (GORZ) | CxJgDef:43–48 | jb: Xi(¼+h) = Σ b_n h^{2n} (Xi w = ξ(2w)), γ(n) = 8·n!·b_n/4ⁿ, hence 8ξ(½+z) = Σ γ(n)z^{2n}/n!. This matches GORZ, since (4z²−1)Λ(½+z) = 8ξ(½+z) | P+Q | def | OK |
| `JHyp`, `jpoly` | CxJgHyp:28,31 | J^{d,n}(z) = Σ_{j≤d} C(d,j)γ(n+j)zʲ; JHyp: every complex zero has Im = 0 | — | def | OK |
| `jensen_rh` | CxJgPos1:352 | (∀ d≥1, JHyp d 0) → RH (positivity hypotheses of `jensen_rh_of0` discharged by `jg_gam_nonneg`, `jg_gam_all`, `jg_gam0`) | P+Q | one direction (Pólya) | OK |
| `jg_gam_pos`, `jg_gam0` | CxJgPos1:338; CxJgPos0:48 | γ(n+1) ≥ 1/(e+1); γ(0) ≥ 1 | P+Q | unconditional | OK |
| `turan_all`, `jhyp2` | CxJgTuranAll:78; CxJgHyp2:113 | ∀ n≥1 γ(n−1)γ(n+1) ≤ γ(n)² (= `turan_all_of jg_LC`, so `JgLC` is proved); ∀ n, JHyp 2 n | P+Q | unconditional, literature (CNV 1986), not RH | OK |
| `grh_weil_nonneg` | CxGWRH:169 | GLinePos A (Re A.H(t) ≥ 0 on ℝ) → RH → 0 ≤ Re gWArith A | P+Q | consequence of RH | OK |
| `gWArith` has no zeros | CxGWTerms:409 | pole + log π + digamma line integrals − 2·∫ adW·Λ-series on Re s = 3/2 (`lamE`, = prime sum by `gwLam_sum`) | — | def | OK |
| `qSh` | CxQShift:115–118 | Re gWArith of the weight cos(uz)·ĝ, ĝ = f̂², f the hat. That is W((g(·−u)+g(·+u))/2), g = f∗f̃ the cubic B-spline (π·q in Lean units) | — | def | OK (nit 10) |
| `rh_qshift_le` | CxQShift:227 | RH → ∀ u:R, qSh u ≤ qSh 0 | P+Q | consequence of RH | OK |
| `qshift_rh` | CxQShiftW:23 | (∃ C, ∀ u≥0, qSh u ≤ C) → RH (via QsH, `qgr_rh` = `rh_of_nozero ∘ qgr_nozero`) | P+Q | one direction | OK |
| `rh_iff_qshift` | CxQShiftW:31 | RH ↔ ∀ u≥0, qSh u ≤ qSh 0 | P+Q | reformulation | OK |
| `rh_mesh_psd` | CxMeshRH:288 | RH → ∀ N c, 0 ≤ qfC (meshT N) c c, meshT N = [qSh(\|i−j\|)] | P+Q | consequence of RH | OK |
| `mesh_psd3/4` | CxMeshPSD:112,179 | 10⁻⁴·\|c\|² ≤ qf(T₃); 3·10⁻⁵·\|c\|² ≤ qf(T₄) | P+Q | unconditional instances | OK (wording item 2) |
| `wflowP`, `rh_iff_wflow_pos` | CxWFlow:64–80, 324 | WV = List (R×R); wflowP F G = Re gWArith (Σ c_j b_k cos((x_j−y_k)z)·ĝ), no zeros; RH ↔ ∀ F, 0 ≤ wflowP F F (two-point vectors give `rh_iff_qshift`) | P+Q | reformulation | OK (wording item 1) |
| `wflowP_transl`, `wflowP_unit`, `wflowP_pair` | CxWFlow:128,134,287 | translation invariance; ⟨[(u,1)],[(0,1)]⟩ = qSh u; pair = 2(qSh 0 − qSh u) | P+Q | identities | OK |
| `wfv_closed`, `wfv_line`, `wfv_zero2pi`, `wfv_adW` | CxWFlowVis:53,85,121,… | z⁴ĝ = (2−e^{iz}−e^{−iz})²; t⁴ĝ(t) = (2−2cos t)²; ĝ(2π(n+1)) = 0; off-line lower bound on adW | P+Q | identities/bounds | OK |
| `Hasse.hasse` | PHasse:137 | IsPrime p (2 ≤ p ∧ only trivial divisors, Factor.EuclidLoop:180), p ≠ 2, ¬ p ∣ 4a³+27b² → (#E − p − 1)² ≤ 4p in ℕ. #E = literal count of (x,y) ∈ [0,p)² with y² ≡ x³+ax+b, plus 1 (PHasseInst:22–46). The discriminant condition is also correct at p = 3 (it reduces to p ∤ a) | none | unconditional theorem | OK |
| `Hasse.hasse_rh`, `RHquad`, `rh_iff` | PHasse:146; PHasseZeta:39,265 | Lre/Lim are exactly Re/Im of 1 − mT + pT² at T = x+iy; RHquad = zeros satisfy p(x²+y²) = 1; rh_iff: RHquad m j ↔ m² ≤ 4(j+1) (so not trivially true) | none | theorem | OK (item 4) |
| `Manin.step`, `quad_law` | PManinStep:83,161 | hypotheses: discriminant ≠ 0 (`hD`), 2 ≠ 0, Bezout data, biquadratic relation; conclusion d₊ + d₋ = 2d+2 | none | tool | OK |

## Positivity rungs and class hypotheses

- `PWL a` (CxPWLClass:258): knot list (x_k, a_k) (slope jumps) with Σa_k = 0, Σa_k x_k = 0 (compact support) and
  |x_k| ≤ a. `PWL.MZ` (CxOddPWLz:212) is Σ a_k x_k² = 0, i.e. ∫f = 0; odd f qualifies. The side condition
  `hpos : ∀ q ∈ f.spec.L, 0 ≤ q.1` concerns the pairs `pwlPr` (x_l − x_k, k < l), so it says the knots are listed in
  nondecreasing order. Every f can be listed that way, so the condition is not restrictive and not vacuous.
- Members exist and the theorems apply. They were built in the scratch file and compiled clean, with
  `oddF : [propext, Quot.sound]`:
  (i) the hat of half-width 1/5 as `PWL (19/50)`, with `weil_nonneg_P1950` applied;
  (ii) an odd member of `PWL (11/25)`, knots −2/5, −1/5, 0, 1/5, 2/5 with jumps 1, −2, 0, 2, −1, with MZ by
  `pwl_mzB … (by decide)` and `weil_nonneg_z1125` applied.
  `hat15` (CxWeilP15Ex:26) already exists in the repo. The 1/4, 3/10 and 7/20 rungs predate this range; `hat15`
  (support 1/5) is a member of each, because the class only bounds |x_k| from above.
- `weil_pos_P1950` (CxWeilP1950Fin:1333): (1/20000)·Re wfI0 ≤ 2·Re W. `weil_pos_z1125` (CxOddP1125Fin:8080):
  (1/10000)·Re wfI0 ≤ 2·Re W, under MZ. With wfI0 = 2·gwInt0 = 2π‖f‖² (`semi_pos_1950` derivation), this is
  W ≥ ε·π‖f‖², as the README says.
- `wcutZ_iff`/`wcutZ_of_wcutY` (CxOddCut:137,148): WCutZ ⊇ WCutY ✓. `wcutZ_sound` gives a uniform margin ✓.
- `prime2_nec_suff_1950` (CxWeilPrime1950:78): (∀ f, sorted ⇒ W = W_∞ + W₂ ∧ both ≥ (1/20000)·gwInt0) ∧
  (∃ f sorted with gwInt0 ≥ 3/2 ∧ W_∞ ≤ −(1/100)·gwInt0). The norm lower bound makes the negative half
  non-trivial ✓. `lam_1950`: only n = 2 lies in the window (2a = 0.76 < log 3) ✓. For 11/25: 2a = 0.88 < log 3 ✓.
- Negative statements `primes_needed3(H)`, `arch_not_pos_25`, `semi2_not_pos_35`, `semi23_not_pos_910`,
  `arch_not_pos_1950` each give an explicit f with gwInt0 bounded below (1/4, 1/4, 1/4, 3/2), so they are not
  vacuous. Constants match the README (−5 and 5.001 at ‖F‖² = 1, checked: ‖hat − hat(·−1)‖² = 4/3 − 1/3 = 1;
  −3/100, −3/100, −3/20, −1/100). The semi-local index list `[1]` stands for n = 2 and `[1,2,3]` for n = 2, 3, 4 ✓.

## Hypotheses that could be contradictory or vacuous

- `JgLC` (CxJgTur2:29) is proved (`jg_LC`), so `turan_ge2`/`turan_all_of` are now unconditional.
- `QsH` (CxQShiftV) holds under RH (q ≤ q(0)), so it is not contradictory.
- `JHyp d 0` for all d is classically equivalent to RH, so it cannot be refuted inside the tower. `jensen_rh` is
  a genuine one-direction criterion.
- `GLinePos` is satisfied by `wQF_linePos`, `wflowW_linePos`, `qsD_linePos` (concrete weights).
- No theorem in range has a trivially true conclusion. `RHquad` is not trivially true, because `rh_iff` makes it
  equivalent to m² ≤ 4p.

## Rows checked OK (no finding beyond the table above)

Constructive: W1010, W1011, W1012, W1013, W1014, W1015, W1016, W1017, W1018–W1028 (kernel counts and timings not
re-measured), W1029, W1030, W1031 (nit 7), W1032–W1035, W1036 (time not re-measured), W1037–W1041, W1042,
W1043, W1044, W1045, W1046, W1047, W1048, W1049, W1050, W1051, W1052, W1053, W1054, W1055, W1056–W1059,
W1060–W1065, W1066–W1067 (nit 6), W1068, W1069, W1070–W1071, W1072–W1073, W1074–W1075 (nit 6), W1076–W1077,
W1078, W1079–W1080, W1081 (nit 6), W1082–W1083, W1084 (nit 6), W1085–W1090, W1091–W1096, W1097 (nit 8), W1098,
W1099, W1100 (nits 6, 10), W1101, W1102, W1103, W1104–W1106, W1107–W1109, W1110–W1111, W1112–W1114,
W1115–W1119, W1120–W1122, W1123, W1124–W1125, W1126–W1128 (numeric enclosures not re-derived), W1129 (item 2),
W1140–W1143, W1144–W1145, W1146–W1157 (item 2), W1158 (item 1), W1159.

PureReal: H480, H481, H482, H483–H497 (tool rows; guards "no axioms"; statements spot-checked for `Manin.step`,
`quad_law`, `CR.frob`, `Fp.fermat`), H498 (item 4).

rh_status: Move 12 OK (item 4). Move 13 OK. Move 14 OK. Move 15 OK. Move 16 OK except item 2 (H1 bullet).
Move 17: items 1 and 5. §1.3, §5, header, structure: items 3 and 11. "RH stays open" appears in every move.
No document or source in range claims RH is proved. The only "RH holds" phrases are in conditional docstrings
(CxJgRH:188, CxJgPos1:350).

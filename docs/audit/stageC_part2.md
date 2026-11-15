# Stage C, part 2: claim ledger for `docs/rh_status.md` sections 6–12, and the hypothesis audit

Audit date 2026-11-15. Scope A: lines 283–991 of `docs/rh_status.md` (from "## 6." to the end). Scope B: the
named hypotheses and predicates of the conditional results and criteria, and the total-function tricks. The
Riemann hypothesis is open; nothing below says or implies otherwise. Every "RH ⇒ …" row is conditional, every
"RH ⇔ …" row is a reformulation, and no hypothesis below is proved unless the row says so.

## Method

Same as part 1. For every backticked Lean identifier in scope, and for word claims that should match a
theorem, I found the declaration under `lean/TDLean/{Constructive,PureReal}` at HEAD `3bd5cca`, read its exact
statement in the source, read its axiom set from `lean/.lake/proofdb/proofdb.sqlite` (read-only SQL; validated,
23,038 of 23,038 guards agree), and compared hypotheses, conclusion, coordinates and label with the text. No
build, no Lean process was run. Conventions: `invSucc n = 1/(n+1)`; `w = s/2`, critical line `Re w = 1/4`;
`norm` = |Re| + |Im| (L1), `normSq` = Re² + Im²; `R.Le x y` is `∀ n, x_n ≤ y_n + 2/(n+1)` (`Order.lean:23`);
`wLine t = 1/4 + i·t/2` (so `t` is the height in `s`); `RXi t = Re ξ(wLine t)` = Ξ(t),
`RXd t = −½·Im ξ′(wLine t)` = Ξ′(t), `RXdd t = −¼·Re ξ″(wLine t)` = Ξ″(t); `Xid`, `Xidd` = ξ′, ξ″ in `w`;
`zetaCD` = ζ′ (`CxZetaPole.lean:219`); `r515 = [−1/2, 1] × [−103/4, 103/4]` (in `s`: −1 ≤ Re s ≤ 2,
|Im s| ≤ 51.5); `rW308 = [−95/2, 48] × [−154, 154]` (in `s`: |Im s| ≤ 308). "P+Q" = `propext, Quot.sound`;
"none" = no axioms. Every Constructive name in the table has axioms P+Q; no name in scope uses
`Classical.choice`. File:line refer to `lean/TDLean/Constructive/` unless stated.

## Scope A: ledger

| # | Claim (doc line) | Lean name (file:line) | Statement in words | Hypotheses | Axioms | Doc label | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `rhTest n k : Bool`; box n is "Re s ≥ ½ + 1/(2n+2), \|s\| ≤ n" (286–290) | `rhTest` (CxRHTarget:109), `rhTestMS`, `tgt_sound` | mesh test of `apTest` on box `(n, n)`: **Re s ≥ ½ + 1/(n+1)**, `norm s ≤ n` | — | P+Q | definition | **MISMATCH** (item 1) |
| 2 | RH ⇔ ∀n ∃k rhTest n k (294) | `rh_iff_halts` (CxRHTarget:279) | `RiemannHypothesis ↔ ∀ n, ∃ k, rhTest n k = true` | none | P+Q | reformulation | OK |
| 3 | K with all tests passing ⇒ RH (295) | `rh_of_bound` (CxRHTarget:291) | `(K : ℕ→ℕ) (∀ n, rhTest n (K n)) → RH` | K, hK | P+Q | proved (implication) | OK |
| 4 | RH ⇔ ∀n rhTest n (3·modKbox(kbX n)+2), kbX closed form (296) | `rh_iff_pi01X` (CxRHKB:137); `rh_iff_pi01Y` (CxRHMono:95) | X: as stated with `kbX`; Y: same with `kbY n = kbX n + KB₃₀₈ n` | none | P+Q | reformulation | OK (two different sentences; see #5) |
| 5 | "instances n ≤ 302 **of that sentence** hold" (297, 300–301) | `pi01_prefix` (CxRHMono:99) | `∀ n ≤ 302, rhTest n (3·modKbox (kbY n) + 2)` | none | P+Q | proved | **MISMATCH** (item 2): prefix is for the `kbY` sentence; for `kbX` only `pi01X_prefix_of_le` under an unproved comparison |
| 6 | verified rectangle proves the instances inside it (298) | `refl_test` (CxRHReflect:58) | `Verified A N D c T → n+4 ≤ 2T → 3·modKbox(reflKB …)+2 ≤ K → rhTest n K` | `Verified` (instance `verified308`) | P+Q | proved | OK |
| 7 | not monotone in k; passes above an explicit level (305–306) | `mono_complete_ge`, `rhTest_of_band_ge` (CxRHMono) | lower bound / band bound ⇒ pass at every K ≥ 3k₀+2 | bound | P+Q | proved | OK |
| 8 | RH ⇔ every `monoTest γ a b n` passes (310–314, 895–900) | `rh_iff_monoTest` (CxMonoQ:202), `monoTest` (:177), `XiMonoQ` (:42), `mono_of_monoQ` (:144) | test = guard `¬(0<γ ∧ ¼+γ/2 ≤ a)` ∨ (‖ξ(a+ib−γ)‖²)_n ≤ (‖ξ(a+ib)‖²)_n + 2/(n+1), exactly `R.Le` at index n | none | P+Q | reformulation | OK |
| 9 | tile covers, boxes 0–101 (318–331) | `tileSys4_passesS*`, `rhTest_tilesS*` (CxBandC8_*, CxBandC10_*, CxBandS*) | 254 theorems, every box 0…101 has a pass theorem | none | P+Q | proved instances; costs measured | OK (costs not re-measured) |
| 10 | "box n needs distance 1/(2n+2); strip at 1/256 serves boxes ≤ 127" (335–336) | `BandBound` (CxRHModulusBox:42), `rhTest_of_band_ge` | band bound on Re s ≥ ½ + 1/(2m+2), ‖s‖ ≤ S+4 gives the pass | — | P+Q | measurement/caveat | OK (true for the band route; contrast with #1) |
| 11 | Conjecture A pieces: level as data (W740), closed form (W754), RH lower bounds (W742–744), finite-height (W745–746) (343–347) | `rh_rhUD`, `rh_iff_pi01X`, `xi_sharpUnifRH` (CxXiA1All:185), `xi_A2print` (CxA2Print:452) | as described; `xi_A2print` unconditional for \|Im s\| ≤ 50 | hRH where stated | P+Q | proved / open | OK |
| 12 | Conjecture B = `PolyB`; `PolyB ⇒ RH`; "may be strictly stronger than RH" (349–352) | `CertSys.PolyB` (CxRHCert:109), `CertSys.polyB_rh` (:113) | `∃ a b, ∀ n, ∃ c, size c ≤ a(n+1)^b ∧ S.chk n c` for **any** system `S` and **any** `size` | S, size | P+Q | proved (one direction) | **UNCLEAR** (item 3) |
| 13 | L1–L3, SV1–SV4: no axioms (366–367) | PureReal `Log*`, `SignVar`, `SignVarQ`, `SignClosed`, `Descartes` | all 251 declarations of the four SV/Descartes modules and `LogOrder` | — | none | proved | OK |
| 14 | W764: RH ⇔ deficit 0 at every height, conditional on `GoodHeights` (368) | `deficit_iff` (CxDeficit:796), `deficit_zero_iff` (:801) | `(G : GoodHeights) → (RH ↔ ∀ n, Nonempty (SList (G n).r (G n).N))`; zero form with `∃ k S, deficit = 0` | `G : GoodHeights` (data) | P+Q | reformulation, conditional | OK, but see item 4 (GoodHeights contains the simple-zero conjecture) |
| 15 | W765–766: sign changes ≤ zeros; 20 sign changes = 20 zeros "below 51.5" (369) | `SList.le_count`, `sample51_full` (CxSignSample51:493), `sample51_deficit` | V = 20 = `hd51.N` on `r515` | none | P+Q | proved (one instance) | OK; wording item 9 (20 = zeros with \|Im s\| ≤ 51.5, ten above the axis) |
| 16 | R1 Rolle: V ⇒ V − 1 (370) | `SSample.rolle_V` (CxXiRolle:768) | `V(dsigns) = V(signs) − 1` | any sample | P+Q | proved | OK |
| 17 | R2: 19 exact zeros of ξ′ on the line "below 51.5" (371) | `xid_zeros51` (CxRolleCount51:35) | 19 reals γᵢ with Ξ′(γᵢ)=0, ξ′(wLine γᵢ)=0, in `hd51.r`, pairwise apart | none | P+Q | proved | OK; wording item 9 (counts \|t\| ≤ 51.5: t = 0 and nine pairs) |
| 18 | R3: D′ + N = D + 1 + N′ (371) | `SSample.ddeficit_eq` (CxRolleCount:216) | `S.ddeficit D + H.N = S.deficit H + 1 + D.N` | `1 ≤ V(S)` | P+Q | proved | OK (hypothesis V ≥ 1 omitted in the doc; harmless) |
| 19 | R4: 2·Re ζ′/ζ(½+it) = log π − Re ψ(¼+it/2) (372) | `speiser_line_id` (CxSpeiserLine:200) | as stated, with `GamD/Gam` at `wLine t` | `aZ`: ζ(½+it) apart from 0 | P+Q | proved | OK (natural domain hypothesis; item 10) |
| 20 | R4: ≤ −1/3 for t ≥ 100 (372) | `speiser_sign` (CxSpeiserSign:325) | 2·Re ζ′/ζ(½+it) ≤ −1/3 for t ≥ 100 | `aZ` | P+Q | proved | OK (item 10) |
| 21 | R5: box theorems give **N′ = N + 1** (`speiser_box`, `rolle_box`) (373) | `speiser_box` (CxSpeiserBox:188); `rolle_box` (CxRolleBox:202) | speiser_box: Re F′/F ≤ −1/(a+1) on ∂r ⇒ wind F′ = wind F (**N′ = N**); rolle_box: F′/F outward on ∂r ⇒ wind F′ = 2π + wind F (N′ = N+1) | `BdSp`, `BdQd`, holomorphy | P+Q | proved (tools) | **MISMATCH** (item 5) |
| 22 | W775–780: conditions hold at 51.5 from 37 expansions, N′ = 21 (374) | `rq515`, `tq515` (CxRolle515U:120,125), `bdqd515`, `xid_count515U` (:133), `cdXid515U`, `xid_deficit515U` | RQ515, TQ515 proved; winding of ξ′ round ∂r515 = 2πi·21; deficit 2 | none | P+Q | proved | OK |
| 23 | W783–785: complete list; deficit of ξ′ at 51.5 is 0; online, simple (376, 389–400, 536–542) | `zero_listed` (CxCountFull:145), `simple_all` (:197), `xid_full_515` (CxXidFull515:179), `xid_online_515` (:206), `xid_simple_515` (:212) | V(dsample515x) = `cdXid515U.N`; ξ′(w)=0 on r515 ⇒ Re w = ¼; ∃q>0, ‖ξ″‖ ≥ q at those zeros | tools: F entire on big squares (`hB`), `BdLowF`, count = n, n apart zeros; instances: none | P+Q | proved | OK |
| 24 | move 2 reformulations and consequences (377, 553–562, 646–655) | `rh_iff_mono` (CxMonoRH:60), `rh_iff_monoS` (CxMonoRHCons:110), `rh_iff_sign` (:106), `rh_mono` (CxMonoRH:41), `rh_monoS` (:55), `mono_rh` (CxMonoConv:173), `sign_mono` (CxMonoRHCons:76), `mono_sign` (CxMonoSign:53), `rh_sign` (:102), `rh_sign_bd` (:116), `rh_xid_online` (:143) | RH ↔ XiMono ↔ XiMonoS ↔ XiSign; RH ⇒ ξ′(w)=0 ⇒ Re w = ¼ (all w) | hRH where stated | P+Q | reformulations / consequences of RH | OK |
| 25 | `rh_mono`: "for every c > 0 and every s with Re s ≥ (1+c)/2" (555) | `rh_mono`, `XiMono` (CxMonoDef:22) | rational γ > 0, Re w ≥ ¼ + γ/2: ‖ξ(w−γ)‖² ≤ ‖ξ(w)‖² (c = 2γ) | hRH | P+Q | consequence of RH | **MISMATCH (minor)** (item 6): c rational in Lean |
| 26 | `XiMono`, `XiMonoS`, `XiSign` formal statements (657–666) | CxMonoDef:22, CxMonoSDef:27, :36 | exact match: γ, X, κ rational; X ≥ 4 + γ; 2κ(X − ¼ − γ/2) ≤ γ/5 | — | P+Q | definitions | OK |
| 27 | M1 (612–628, 646) | `max_mod_rect` (CxPLMax:407), `strip_pl` (CxPLStrip:267), `strip_three` (CxPLThree:70) | as described, bounds on normSq; growth hyp `normSq F ≤ exp(Ak+B)` for \|Im\| ≤ k | holomorphy, edge bounds, growth | P+Q | proved tools | OK |
| 28 | M2: Re ξ′/ξ ≥ 1/10 for Re s ≥ 8; monotone with rate (647, 672–674) | `xi_far_sign` (CxXiFarSign:145), `xi_far_mono` (CxXiFarMono:242), `xi_far_mono_strict` (:253) | Re w ≥ 4: (1/10)‖ξ‖² ≤ Re(ξ′·conj ξ); 4 ≤ x₁ ≤ x₂ ⇒ e^{(2/10)(x₂−x₁)}‖ξ(x₁+iy)‖² ≤ ‖ξ(x₂+iy)‖² | none | P+Q | proved, unconditional | OK |
| 29 | M3a (648, 675–680) | `xi_strip_upE` (CxXiGrowUp:142), `xi_strip_right_lowE` (CxXiGrowLow:160), `xi_low_RHE` (CxXiGrowRH:162) | upper exp(4k+B(X)); lower on Re w ≥ 1 (Re s ≥ 2); under RH lower on Re w ≥ ¼ + 1/(2d+2) with exp(7k+B); quotient growth 11 = 4 + 7 | hRH in the third | P+Q | 2 tools + 1 consequence of RH | OK |
| 30 | M4 (630–641, 650) | `rh_of_nozero` (CxMonoConvDich:225), `mono_xi_nozero` (CxMonoConvIdent:216) | no exact zero of `zeta1` on Re s ≥ ½ + 1/(m+1) ⇒ RH; XiMono ⇒ no zero on Re w ≥ ¼ + 1/(m+1) | stated hyp | P+Q | one direction | OK |
| 31 | M5 bound c = 2/(20b+95) (652, 684–691) | `monoS_sign_bd` (CxMonoXid:142), `monoS_sign` (:124), `monoS_xid_online` (:202) | (2/(20·bound(Re w)+95))(Re w − ¼)‖ξ‖² ≤ Re(ξ′·conj ξ) | XiMonoS | P+Q | consequence | OK |
| 32 | M6 / R6: RH ⇒ ζ′(s) ≠ 0, 0 < Re s < ½, \|Im s\| ≥ 12 (380, 653, 692–698) | `rh_speiser12` (CxMonoRHCons:152), `speiser12_of_sign` (CxSpeiser12:235), `xi_logd` (CxXiQuot:102) | 1/(j+1) ≤ Re w ≤ ¼ − 1/(2d+2), \|Im w\| ≥ 6, `zetaCD(2w) = 0 → False`; ξ′/ξ = 1/w + 1/(w−½) − log π + ψ(w) + 2ζ′/ζ(2w) | hRH (+XiSign for the second); apartness hyps for `xi_logd` | P+Q | consequence of RH, one direction, part | OK |
| 33 | 6b criterion: sign/convexity on ½ ≤ Re s ≤ 5/2 in a window ⇒ zeros on line (378, 825–830) | `sw_online` (CxSignWindow:154), `conv_online` (CxSignConv:51), `conv_sign` (:41), `chain_of_seg` (CxSignWindow:92) | XiSignW y₁ y₂ (resp. XiConvW) ⇒ every zero with y₁ ≤ Im w ≤ y₂ has Re w = ¼ | XiSignW / XiConvW | P+Q | criterion, no instance | OK |
| 34 | 6a: Laguerre (379, 786–797) | `rh_laguerre` (CxLaguerre:138), `rh_laguerre_t` (CxLaguerreT:95), `rh_xidd_apart` (CxLaguerre:186), `rh_xid_not_two` (CxLaguerreZ:270), `rh_xid_not_two_neg` (:289) | (1/48)‖ξ‖² ≤ Re(ξ″·conj ξ)+‖ξ′‖² on Re w = ¼; Ξ′²−ΞΞ″ ≥ Ξ²/192 (consistent: Ξ′² = ‖ξ′‖²₂/4, −ΞΞ″ = ¼ξξ″); both sign cases of the grid lemma exist | hRH, grid hyps | P+Q | consequences of RH | OK |
| 35 | 1b: `zeros_listed_308`, `zeros_window_308`, `simple_308` (543–547) | CxSimple308:41, :49, :61 | every zero in rW308 is one of 286 listed / in a certified window on Re w = ¼ / ∃q>0 with ‖ξ′‖ ≥ q at every zero | `zeros_listed_308` takes the zero list `Ls` as an argument (instance `lzsW3 : Nonempty …`); the other two none | P+Q | proved | OK |
| 36 | R7 top-edge argument: Ξ(51.5) ≥ 1/(10²¹+1), Im ξ′/ξ ≥ 1/64, Ξ′ = −½·Im(ξ′/ξ)·Ξ (393–398) | `ldIm_515`, `xid_full_515` | identity checked by hand (ξ real on the line); the numeric inputs not re-derived | — | P+Q | proof sketch | OK (not re-derived) |
| 37 | 6b outcome: tools proved, instance fails (857–868) | `hole_conv_line` (CxHoleConv:130), `conv_of_bounds` (:148), `cauchy_step` (CxHoleConvB:74), `holeConvChk` (:166), `HoleCert.conv_line` (:208) | convexity on the right half of an **L1 ball** centred on the line ⇒ zeros of the ball on the line; 2·U₂·U₀ ≤ L² ⇒ convexity (correct for the L1 norm); cauchy_step loses 4·96 = 384 = 24 × (1/r, r = 1/16) | hC / bounds / check | P+Q | tools; no instance | OK; wording item 7 ("disc" is an L1 ball) |
| 38 | Section 8: height 15 done; 308 targets not yet built; `PZH*` 201 modules, `zeta_half` no axioms (421–447) | `PureReal.C.rh_upto_15` (CRH15:140); `PureReal.C.rh_upto_308T`, `…count_exact_W308`: **absent** (as the doc says); 201 `*.zeta_half` in `PZH*` | — | — | none | proved / targets | OK |
| 39 | 9.3 gap 5: "GoodHeights assumes located simple zeros at every height" (481) | `GoodHeights`, `gd_simple` | see scope B | — | P+Q | gap | OK (item 4 suggests stronger wording) |
| 40 | Section 11 census: 1,158 audit files, 23,269 `#print axioms` (51, 111, 923, 950) | — | re-run of the doc's own commands at HEAD: **1,160 files, 23,296** lines; 0 `Classical.choice` in ConstructiveWave*; only PureRealWave8 with axioms | — | — | measurement | **MISMATCH (stale)** (item 8) |
| 41 | 9.1 history (Backlund 79 zeros/200, Hutchinson 138/300, Titchmarsh 1,041, Platt–Trudgian 3·10¹²) (455–460) | — | standard facts, consistent with the literature | — | — | context | OK |
| 42 | Costs, timings, memory (6.1 table, 8, 10) | — | not re-measured (stage D) | — | — | measurement | not checked |

## Scope B: hypotheses and predicates

**B1. `GoodHeights`** (CxRHModulusGood:67) `:= ∀ n, HData n` (a **Type**: data, not a Prop). `HData n`
(:33): a rectangle `r` with `Re w` from ≤ −1/4 to ≥ 1 and `|Im w|` ≥ T + 1/4 with `n + 4 ≤ 2T`; `BdLowF r Xi c`;
winding count `xiCount = 2πi·N`; `N` located zeros, pairwise ≥ 1/(A+1) apart. No on-line condition.
- Not vacuous in principle; one instance at one height exists (`hd51 : HData 46`).
- **Stronger than "located zeros"**: N distinct zeros with winding number N forces every zero in `r` to be one of
  them and simple (`gd_simple` + `zero_listed`/`simple_all`). So `GoodHeights` implies that **all zeros of ξ
  are simple**, an open conjecture that is not known to follow from RH, and in a constructive, explicit form.
  If ξ has a multiple zero, `GoodHeights` is uninhabited and `deficit_iff`, `deficit_zero_iff`,
  `good_pi01`, `rh_of_good` are vacuous. The module docstring of `CxDeficit` says this; the status note says
  "located simple zeros" (481) but not that this is the open simple-zero conjecture.
- Verdict: **OK, RISK low** (wording; item 4).

**B2. `gd_simple`** (CxRHGood:175): from `H : HData n`, each listed zero has `‖ξ′‖ ≥ q > 0`. A theorem, not a
hypothesis. Verdict: OK; it is the formal reason for B1's strength.

**B3. `BdLowF r F c`** (CxWindF): `‖F‖ ≥ 1/(c+1)` at `hp r.y1 r.x1 r.x2 t`, `hp r.y2 …`, `vp r.x1 …`,
`vp r.x2 …` for every real `t`. `hp y a b t = ⟨clampQ a b t, y⟩`, `vp` likewise (CxRectInt:205,208): the clamp
makes "∀ t" range exactly over the four sides, not over whole lines. Satisfiable; instances `lowW308`,
`low515`. Verdict: **OK**.

**B4. `BandBound m S KB`** (CxRHModulusBox:42): `‖(s−1)ζ(s)‖ ≥ 1/(KB+1)` on ½ + 1/(2m+2) ≤ Re s ≤ 5/4,
‖s‖ ≤ S + 4, away from s = 1 by a fixed radius. Implied by RH (`band_of_rh`); proved for m = S = n ≤ 101 by
tiles. Verdict: **OK**.

**B5. Hypotheses of `rh_of_bound` / `rh_iff_halts` / `rhTest`.** `rh_iff_halts` has none; `rh_of_bound` needs
`K` and `∀ n, rhTest n (K n) = true`. Soundness `tgt_sound` is a theorem for all `s` in the box, so no clamp
or default branch can make a pass unsound. Defaults: `tgt_pt` returns `true` when `l > tgt_Nl`, but `tgt_all`
only calls it for `l ≤ tgt_Nl` (unreachable branch); `tgt_w` clamps the mesh point into its strip piece
(`clR`), and soundness is proved for the real box, so the clamp only affects which value is tested.
`apTest` (2/(k+1) ≤ k-th approximant) is a genuine lower-bound test. Verdict: **OK**.

**B6. `XiMono`, `XiMonoS`, `XiSign`** (CxMonoDef:22, CxMonoSDef:27,36): each proved equivalent to RH
(`rh_iff_mono`, `rh_iff_monoS`, `rh_iff_sign`), so none is false unless RH is, and none is vacuous (each has
content off the line; `XiSign` is trivially true only on Re w = ¼). In `XiMonoS`, κ may be negative (the
statement then weakens); harmless. Verdict: **OK** (open, exactly as hard as RH).

**B7. `XiSignW y₁ y₂`, `XiConvW y₁ y₂`** (CxSignWindow:39, CxSignConv:35): sign (resp. Re(ξ″·conj ξ)+‖ξ′‖² ≥ 0)
on ¼ ≤ Re w ≤ 5/4, y₁ ≤ Im w ≤ y₂. `XiSignW` follows from RH (`rh_sign`); `XiConvW ⇒ XiSignW` (`conv_sign`).
Not provably false; for y₁ > y₂ both are trivially true and `sw_online` is then vacuous too (no w in the
window), consistent. No instance is proved; the doc says so. Verdict: **OK**.

**B8. `HData` / `CData`** (CxRHModulusGood:33, CxLineCount:46): data structures with proved fields; instances
`hd51`, `cdXid515U`. `CData` has no zero list, only `BdLowF` and the winding count. Verdict: **OK**.

**B9. `RQ515` / `TQ515`** (CxRolle515:123,127): `QdPt` conditions (‖ξ‖ ≥ 1/(c₀+1), Re resp. Im of ξ′/ξ
≥ 1/64) on the right side Re w = 1, 0 ≤ Im w ≤ 103/4, and the top side ¼ ≤ Re w ≤ 1. **Proved**:
`rq515`, `tq515` (CxRolle515U:120,125), so the W780 results are unconditional, as the doc says. Verdict: **OK**.

**B10. `BdQd`, `BdSp`** (CxRolleBox:158, CxSpeiserBox:170): boundary direction conditions for
`rolle_box`/`speiser_box`. Satisfiable (`bdqd515` is an instance of `BdQd`; `BdSp` holds e.g. for e^{−z}
scaled); no instance of `BdSp` for ζ, as the module says. Verdict: **OK** (but see item 5 on the conclusion).

**B11. `Verified A N D c T`** (CxRHReflect:35): existential package of a height verification (rectangle, edge
bound, count N, N zeros on the line and apart). Instance `verified308`. As the module says, the converse
direction (RH ⇒ verified rectangles of unbounded height) also needs simple zeros. Verdict: **OK**.

**B12. `CertSys.PolyB S size`** (CxRHCert:109): `∃ a b, ∀ n, ∃ c, size c ≤ a(n+1)^b ∧ S.chk n c = true`, for
an arbitrary system and an arbitrary size function. With `size := fun _ => 0` it is just `∀ n, S.Passes n`;
for `S = lvlSys` that is equivalent to RH (`lvlSys_complete`, `CertSys.rh`). So "PolyB" is not one statement:
its strength depends entirely on `(S, size)`, and no `(S, size)` pair is fixed in Lean as "Conjecture B".
Also `RectCert` contains a proof (`ver : Verified …`), which no `size` can measure. Verdict: **UNCLEAR /
RISK** (item 3).

**B13. `HoleCert` and `holeConvChk`** (CxHoleConvB:166): the check requires `H.K = k+1`, `384(j+1) ≤ k+1`,
0 ≤ ρ ≤ `hrho2`, L := `lowPQ ρ P′ − e1Q k` ≥ 0 and 2·(`bndP ρ P″` + `e1Q j`)·(`bndP ρ P` + 1/(k+1)) ≤ L². The
right side is positive, so the check cannot pass with L = 0; it is not trivially true. Soundness
`HoleCert.conv_line` is a proved theorem. No passing instance (the doc reports the failure at ρ₁). Verdict:
**OK**.

**B14. `monoTest`** (CxMonoQ:177): the guard is `!(0<γ && ¼+γ/2 ≤ a) || …`, i.e. the test passes outside the
domain of `XiMonoQ` and compares at index n inside it; this is exactly `R.Le` at index n. Not trivially true
inside the domain. Verdict: **OK**.

**B15. Total-function tricks.**
- `rm_c`, `rm_F` (CxMonoQuot:85,154): Re clamped to [a, X]. `rm_c_fix`/`rm_F_eq` (:90,:165) give agreement on
  the strip; the exported results `rm_mono_strip`, `rm_monoS_strip` (:382,:391) and `rh_mono`/`rh_monoS` are
  stated for ξ itself, with `a ≤ Re z ≤ X`. Verdict: **OK**.
- `clS` (CxRSTheta:37): Re ↦ `rpos`, Im clamped to [0, φ]; agreement on the half-strip by `Hth_on`
  (CxRSThetaHolo:152), `clS_pt` (CxRSVert), `Hth_clS` (CxRSRot:80) via `rpos_of_nonneg`, `clampQ_eqv`. Spot
  check only (Riemann–Siegel is outside scope A). Verdict: **OK (spot check)**.
- `hp`/`vp` (B3), `tgt_w`/`tgt_pt` (B5): OK.

**B16. Other hypothesis-carrying names met in scope A.** `RmStrip` (a Prop of rational bookkeeping, built by
`rm_strip`); `LZ a b` (a Type of located zeros; `zeros_listed_308` takes the list as an argument, instance
`lzsW3`); the `aZ` apartness hypotheses of `speiser_line_id`/`speiser_sign` and `xi_logd` (natural domains of
quotients); `hB` (holomorphy on all squares `bigSq`) in `zero_listed`/`simple_all`, satisfied by ξ and ξ′
(entire). None is vacuous or false. Verdict: **OK**.

## Items

1. **MISMATCH, box n (line 289).** Doc: "Box n is the region Re s ≥ ½ + 1/(2n+2), |s| ≤ n." Lean
   (`rhTest = rhTestMS n n`, `tgt_a m = ½ + 1/(m+1)`, `tgt_sound`): Re s ≥ ½ + **1/(n+1)**, ‖s‖ ≤ n with the norm
   |Re s| + |Im s|. The 1/(2n+2) belongs to the band bound that a certificate must supply (`BandBound n n`:
   Re s ≥ ½ + 1/(2n+2), ‖s‖ ≤ n + 4), which is what line 335 correctly uses. *Fix (doc):* "Box n is the region
   Re s ≥ ½ + 1/(n+1), ‖s‖ ≤ n (‖s‖ = |Re s| + |Im s|); a certificate for box n bounds (s−1)ζ(s) on the larger
   region Re s ≥ ½ + 1/(2n+2), ‖s‖ ≤ n + 4."
2. **MISMATCH, prefix sentence (lines 296–297).** The prefix theorem `pi01_prefix` is for the `kbY` sentence
   (`rh_iff_pi01Y`), not the `kbX` sentence of the row above it. For `kbX` the prefix holds only under the
   unproved comparison `KB₃₀₈ n ≤ kbX n` (`pi01X_prefix_of_le`). *Fix (doc):* split row 296 into the `kbX`
   sentence (W754) and the `kbY` sentence (W755, `kbY n = kbX n + KB₃₀₈ n`), and say in row 297 "of the `kbY`
   sentence; for `kbX` only under a comparison of constants that is not proved". Section 1 line 50 should match.
3. **UNCLEAR / RISK, `PolyB` (lines 349–352; also section 5, line 266).** `CertSys.PolyB S size` quantifies
   over nothing fixed: for `size := fun _ => 0` it is `∀ n, S.Passes n`, which for `lvlSys` is equivalent to RH,
   so "nothing is known in the other direction" and "may be strictly stronger than RH" are false for that
   instance and meaningless without a fixed pair. The module docstring ("open for every system built so far")
   has the same problem. *Fix:* in the doc, name the system and the size (e.g. `tileSys4` with size = number of
   tiles, or the bit length of the certificate data) and state Conjecture B for that pair; in Lean, optionally
   add a named definition `ConjB := tileSys4.PolyB tileSize` so the conjecture is one Prop. Until then label it
   "a schema, conditional on the choice of system and size".
4. **RISK (low), `GoodHeights` wording (lines 368, 481).** `GoodHeights` implies that every zero of ξ is simple
   (B1), an open conjecture not known to follow from RH; if a multiple zero exists, the W764 equivalences are
   vacuous. *Fix (doc):* row 368 "conditional on `GoodHeights`, which includes the (open) simplicity of all
   zeros"; gap 5: "`GoodHeights` assumes … simple zeros at every height, i.e. it contains the simple-zero
   conjecture, which is open and not implied by RH."
5. **MISMATCH, R5 (line 373).** `speiser_box` concludes `wind F′ = wind F` (N′ = N, under Re F′/F ≤ −1/(a+1)
   on the boundary); only `rolle_box` gives N′ = N + 1 (F′/F pointing outwards). *Fix (doc):* "box theorems:
   under sign conditions on the boundary, N′ = N (`speiser_box`, Re F′/F < 0 on the boundary) and N′ = N + 1
   (`rolle_box`, F′/F pointing outwards)."
6. **MISMATCH (minor), `rh_mono` in s (line 555; also line 270 of section 5).** "for every c > 0": Lean has
   rational γ > 0 in w, i.e. c = 2γ rational. Real c would follow by continuity but is not stated. *Fix (doc):*
   "for every rational c > 0".
7. **Wording (minor), "disc" (line 857 and 6b text).** `hole_conv_line` and `HoleCert` use `norm` = |Re|+|Im|,
   so the "disc" is an L1 ball (a square turned by 45°). *Fix (doc):* "ball (in the norm |Re| + |Im|)".
8. **MISMATCH (stale), census (lines 51, 111, 923, 950).** The doc's own commands now give 1,160 audit files and
   23,296 `#print axioms` lines (stage A: 23,295 paired checks; database: 23,038 distinct names). *Fix (doc):*
   update the numbers or date-stamp them as of W805.
9. **Wording (minor), "below 51.5" counts (lines 369, 371).** The 20 zeros of ξ and the 19/21 zeros of ξ′ are
   counted on |Im s| ≤ 51.5 (both half-planes; ξ′ has the zero at t = 0). Line 175 of section 4 says this;
   lines 369/371 do not. *Fix (doc):* "with |Im s| ≤ 51.5 (ten zeros above the axis)".
10. **Wording (minor), R4 (line 372).** `speiser_line_id` and `speiser_sign` assume ζ(½ + it) apart from 0 (the
    quotient is formed). *Fix (doc):* add "where ζ(½ + it) ≠ 0".

No item affects a headline claim of an unconditional result. No conditional theorem in scope was found with a
provably false hypothesis; the only vacuity risks are B1 (`GoodHeights` empty if some zero is multiple) and
B12 (`PolyB` trivial or RH-equivalent for degenerate sizes).

## Summary counts

- Scope A: 42 rows (about 95 Lean names checked). OK 33; MISMATCH 5 (items 1, 2, 5, 6, 8); UNCLEAR 1 (item 3);
  not checked 1 (costs, row 42); rows with wording fixes only: 15, 17, 19, 20, 37 (items 7, 9, 10).
- Axioms: every Constructive name checked has `propext, Quot.sound`; every PureReal name checked (rh_upto_15,
  201 `zeta_half`, SV/Descartes/LogOrder modules) has none; no `Classical.choice`.
- Scope B: 16 entries. OK 14 (one a spot check); RISK low 1 (`GoodHeights`); UNCLEAR/RISK 1 (`PolyB`). No
  Boolean check found trivially true; every clamp agrees with the intended function on the stated domain, and
  the exported theorems are stated without the clamped functions.

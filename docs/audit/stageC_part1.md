# Stage C, part 1: claim ledger for `docs/rh_status.md` sections 1–5

Audit date 2026-11-15. Scope: lines 1–281 of `docs/rh_status.md` (everything before "## 6."). The Riemann
hypothesis is open; nothing below says or implies otherwise. Every "RH ⇒ …" row is conditional and every
"RH ⇔ …" row is a reformulation.

## Method

For every backticked Lean identifier in scope, and for the claims made in words that should match a theorem, I
(1) found the declaration under `lean/TDLean/{Constructive,PureReal,Factor}` and read its exact statement in the
source at HEAD `3bd5cca`; (2) read its axiom set and tree hash from the proof database
`lean/.lake/proofdb/proofdb.sqlite` (built from commit `7d7888f`, validated: 23,038 of 23,038 guards agree),
read-only, with the `claims` table as the list of cited names; (3) compared hypotheses, conclusion, coordinates
(`w = s/2`, critical line `Re w = 1/4`, `norm` = |Re| + |Im|, `normSq` = Re² + Im²) and label with the text;
(4) gave a verdict. I did not build or run Lean. Definitions used for the comparison: `ZStrip j s` is
`1/(j+1) ≤ Re s`; `invSucc n = 1/(n+1)`; `wLine t = 1/4 + i·t/2`; `RXi t = Re ξ(wLine t)` (= Ξ(t));
`zLine t` = ζ(½ + it); `zetaCD` = ζ′; `LZ a b` is a **Type** (data: γ ∈ [a, b] with ζ(½ + iγ) = 0);
`rW308 = [−95/2, 48] × [−154, 154]`; `r515 = [−1/2, 1] × [−103/4, 103/4]`; `r100`, `r200`: Re w ∈ [−1/2, 1],
|Im w| ≤ 50, 100. Axioms: "P+Q" = `propext, Quot.sound`; "none" = no axioms. Tree hashes are the first 12 hex
digits from the database. Every Constructive name below has a guard `[propext, Quot.sound]`, every PureReal and
Factor name a guard with no axioms, and each guard agrees with the database (column "axioms").

## Ledger

| # | Claim (doc line) | Lean name | Statement in words | Hypotheses | Axioms / tree | Label | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | RH is a definition; no theorem concludes it (43, 133–150) | `Cx.RiemannHypothesis` (`CxRH.lean:39`) | def; quoted text matches the source exactly | — | P+Q / a95f66c317ea | definition | OK (the words "|s| ≤ S", "|(s−1)ζ(s)|" use the L1 norm; equivalent) |
| 2 | RH to 308, −95 ≤ Re s ≤ 96 (44, 178) | `rh_upto_308T` | Xi w = 0 on rW308 ⇒ Re w = 1/4 | none | P+Q / 30f567a83fd8 | proved | OK |
| 3 | 143 zeros above axis, 286 counted exactly (44, 178) | `count_exact_W308` | winding count `xiCount rW308_bd cT3 = 2π·286` | none | P+Q / 28b643de6554 | proved | OK |
| 4 | Axiom-free to 15, ρ₁ unique (45, 224) | `PureReal.C.rh_upto_15` (`CRH15.lean:140`) | 0 ≤ Re w ≤ 1/2, |Im w| ≤ 15/2, Xi w = 0 ⇒ Re w = 1/4 ∧ (w = ρ15 ∨ w = conj ρ15) | none | none / 3776ef3031c0 | proved | OK |
| 5 | ρ₁ simple, no axioms (45, 225) | `C.rho15_simple` | ‖ξ′(ρ15)‖ ≥ 1/96000 | none | none / f17a90ec8eda | proved | OK |
| 6 | Every zero to 308 is one of the 286 located zeros (46, 178, 189) | `zeros_listed_308` | for located-zero data `Ls`, Xi w = 0 on rW308 ⇒ ∃ j < 286, w = (zsW3 Ls j).z | `Ls : ∀ i < 143, LZ (azW i) (bzW i)` (data parameter) | P+Q / b32143ca871d | proved | OK, note 1 |
| 7 | Heights in 286 certified windows (178, 190) | `zeros_window_308` | zero on rW308 ⇒ ∃ j < 286, Re w = 1/4 ∧ ivLoW j ≤ Im w ≤ ivHiW j | none | P+Q / 954ea1259da5 | proved | OK |
| 8 | All zeros to 308 simple, one bound (46, 190) | `simple_308` | ∃ q > 0, ∀ zero w on rW308, ‖ξ′(w)‖ ≥ q | none | P+Q / 559107d89394 | proved | OK |
| 9 | ξ′: 21 zeros to 51.5, −1 ≤ Re s ≤ 2 (47, 175) | `xid_count515U` | winding count of ξ′ on r515 = 2π·21 | none | P+Q / e8f2b7c53ad8 | proved | OK |
| 10 | ξ′ zeros on line to 51.5 (47, 175) | `xid_online_515` | ξ′(w) = 0 on r515 ⇒ Re w = 1/4 | none | P+Q / 3597a952ac7d | proved | OK |
| 11 | ξ′ zeros simple to 51.5 (47, 175) | `xid_simple_515` | ∃ q > 0, ∀ zero of ξ′ on r515, ‖ξ″‖ ≥ q | none | P+Q / 22a34313fa51 | proved | OK |
| 12 | 21 sign changes of Ξ′ (175) | `xid_full_515` | `SV.V dsample515x.signs = cdXid515U.N` | none | P+Q / 12f2bff15f3b | proved | OK |
| 13 | RH ⇒ all zeros of ξ′ on the line (47, 274) | `rh_xid_online` | RH, ξ′(w) = 0 ⇒ Re w = 1/4 (every height) | `hRH` | P+Q / 277b2a451ddc | conditional | OK |
| 14 | off the line (274) | `rh_xid_nozero`, `rh_xid_nozero_left` | RH, Re w ≥ 1/4 + 1/(m+1) (resp. ≤ 1/4 − 1/(m+1)) ⇒ ξ′(w) ≠ 0 | `hRH` | P+Q / f3263aae1935, 16afc34325cd | conditional | OK |
| 15 | RH ⇒ simple zero of ξ′ where ξ ≠ 0 (47, 278) | `rh_xidd_apart` | RH, ξ′(¼+iy) = 0, |ξ|² ≥ 1/(k+1) ⇒ Re(ξ″·conj ξ) ≥ 1/(48(k+1)) | `hRH` | P+Q / f9cb4a10e969 | conditional | OK |
| 16 | (278) | `rh_laguerre_crit` | RH, ξ′(¼+iy) = 0 ⇒ |ξ|²/48 ≤ Re(ξ″·conj ξ) | `hRH` | P+Q / 4b0485a544b4 | conditional | OK |
| 17 | RH ⇒ Ξ′ not zero at both ends of a fine grid (47, 279) | `rh_xid_not_two`, `rh_xid_not_two_neg` | RH, grid a + jh (j ≤ N) in [−T, T], h ≤ explicit step, Ξ ≥ 1/(m+1) (resp. −Ξ ≥ …) on the grid, Ξ′(a) = Ξ′(a+Nh) = 0 ⇒ False | `hRH` + grid data | P+Q / cc2671108b6d, 6a05380b67b0 | conditional | OK |
| 18 | RH ⇔ monotonicity (49, 81, 270) | `rh_iff_mono` (`rh_mono`, `mono_rh`) | RH ↔ XiMono; XiMono: ∀ rational γ > 0, Re w ≥ 1/4 + γ/2 ⇒ |ξ(w−γ)|² ≤ |ξ(w)|² | — | P+Q / b09b448066b9 (948a78914500, a4a6b9a8e87a) | reformulation | MISMATCH (minor), item 3 |
| 19 | RH ⇔ monotonicity with rate (49, 271) | `rh_iff_monoS` (`rh_monoS`, `monoS_mono`) | RH ↔ XiMonoS; definition matches line 271 term by term (γ, X, κ rational) | — | P+Q / 94b78381c81e (2c4bd9638304, 6f83e73745fa) | reformulation | OK (γ, κ, X rational; item 3) |
| 20 | RH ⇔ sign (49, 272) | `rh_iff_sign` (`rh_sign`, `sign_mono`) | RH ↔ XiSign; XiSign: Re w ≥ 1/4 ⇒ Re(ξ′(w)·conj ξ(w)) ≥ 0 | — | P+Q / e5da8543e23a (85001e083a4a, 7f51285ae3ce) | reformulation | OK |
| 21 | RH as Π⁰₁ over rational tuples (49, 276) | `rh_iff_monoTest`, `rh_iff_monoQ` | RH ↔ ∀ γ a b : Q, ∀ n, monoTest γ a b n = true; RH ↔ XiMonoQ | — | P+Q / d5d4c927605a, 1f98b826d5e2 | reformulation | OK |
| 22 | Π⁰₁ instances n ≤ 302 proved, from height 308 (50, 61) | `pi01_prefix` | ∀ n ≤ 302, rhTest n (3·modKbox (kbY n) + 2) = true; proof = `mono_prefix_gen lowW308 count_exact_W308` | none | P+Q / 56bbc746bc42 | proved | OK (it is the `kbY` sentence of `rh_iff_pi01Y`) |
| 23 | Build health: 23,269 guards in 1,158 audit files; no sorry / native_decide / axiom; no Constructive guard with choice (51) | — (measurement) | DB: no `axiom` decl, no `sorryAx`/`ofReduceBool` in the three towers; 0 Constructive decls with `Classical.choice`; tree at HEAD: 1,160 audit files, 23,296 `#print axioms` | — | — | measurement | UNCLEAR (minor), item 7 |
| 24 | RH ⇒ ζ′ ≠ 0, 0 < Re s < ½, height ≥ 12 (71, 275) | `rh_speiser12`, `rh_speiser12_apart` | RH, 1/(j+1) ≤ Re w ≤ 1/4 − 1/(2d+2), |Im w| ≥ 6, ζ′(2w) = 0 ⇒ False (resp. ζ′(2w) apart from 0, a def) | `hRH` | P+Q / 3c4cb59ce726, af462f03524b | conditional | OK |
| 25 | Tower table: Constructive never uses choice (108) | — | DB: 0 Constructive decls with `Classical.choice` | — | — | — | OK |
| 26 | Tower table: PureReal "none"; Factor "none in its Pure* part" (109–110) | — | DB: 204 PureReal and 75 Factor.Pure* decls have axioms (bridges, `One`, generated `injEq`/`congr_simp`, ring reifiers with `Classical.choice`) | — | — | — | MISMATCH (wording), item 2 |
| 27 | `Loc n` = RH at height ≤ n (`CxRHModulus.lean:38`) (154) | `Cx.Loc` | def, adds |Im s| ≤ n to RH | — | P+Q / 8ca5aee7018e | definition | OK |
| 28 | RHU, RHUD variants (152–153) | `RiemannHypothesisU` (`CxOpen.lean:61`), `RiemannHypothesisUD` (`CxRHUData3.lean:29`) | rate k depends only on (m, S, j₀); UD gives it as a function (Type) | — | P+Q / de0a923c2671, 3915f6afae42 | definition | OK |
| 29 | Robin stated, nothing proved (158) | `Cx.Robin` (`CxRH.lean:59`) | def; DB: no declaration uses it | — | P+Q / 6df8d716904a | definition | OK |
| 30 | All 4.1, 4.2 entries guard `[propext, Quot.sound]` (166) | all rows 31–58 | every cited name: guard and DB give P+Q | — | — | — | OK |
| 31 | RH to 15 (172) | `Cx.rh_upto_15`, `Cx.rho15_simple` | as row 4–5; simple bound is on `norm (Xid rho15)` | none | P+Q / 5c8e2a61a5b3, 6dfd534117ba | proved | OK |
| 32 | 22.5 and 29.25; 2 and 3 zeros (173) | `rh_upto_22`, `rh_upto_29` | 0 ≤ Re w ≤ 1/2, |Im w| ≤ 45/4 (resp. 117/8), zero ⇒ on line and one of ρ15, ρ22 (, ρ25) or conjugates | none | P+Q / aeac221ab466, 493ec12d5939 | proved | OK |
| 33 | 10 zeros on the line below 50 (174) | `ten_zeros_50` | ten ∃ γ in disjoint rational windows with ζ(½+iγ) = 0 | none | P+Q / 713d70752a75 | proved | OK |
| 34 | RH to 51.5 (174) | `rh_upto_51` | zero of ξ on r515 ⇒ Re w = 1/4 | none | P+Q / 577e559ae7bd | proved | OK |
| 35 | simple to 51.5, 100, 200 (174, 176, 177) | `simple_51`, `simple_100`, `simple_200` | given LZ data for the 10/29/79 windows, ∀ j < 20/58/158, ‖ξ′‖ ≥ some q > 0 at the j-th listed zero | LZ data parameters | P+Q / aad19b9b1bbb, 212ad47b1e57, 79a5e401dcf1 | proved | OK, note 1 (listed zeros only; all zeros covered by `simple_308`) |
| 36 | RH to 100 (176) | `rh_upto_100` | zero on r100 ⇒ Re w = 1/4 | none | P+Q / bfce739a2f6d | proved | OK |
| 37 | count 58 by Turing (176) | `count_exact_W100` | winding count on rW100 = [−95/2, 48] × [−50, 50] = 2π·58 | none | P+Q / 97d99effc5dc | proved | OK |
| 38 | RH to 200, twice (177) | `rh_upto_200`, `rh_upto_200T` | zero on r200 (resp. rW200 = [−95/2, 48] × [−100, 100]) ⇒ Re w = 1/4 | none | P+Q / ff9a46ec5223, 4b94884b888f | proved | OK |
| 39 | count 158 (177) | `count_exact_W200` | winding count on rW200 = 2π·158 | none | P+Q / 0d774da1fb4d | proved | OK |
| 40 | General step (185–188) | `zero_listed`, `simple_all` (module `CxCountFull`) | n located zeros pairwise ≥ 1/(A+1) apart, winding count n, |F| lower bound on the boundary ⇒ every zero is listed / ∃ q > 0 bounding ‖F′‖ at every zero | holomorphy, `hlow`, `hcount` (in statement) | P+Q / cd0919999868, de524386a3ef | proved (tool) | OK |
| 41 | Zero on the line in [999.5, 1000.5] (194) | `zeta_zero_9995_10005` | ∃ γ ∈ [1999/2, 2001/2], ζ(½+iγ) = 0 | none | P+Q / c3d60deed6d8 | proved | OK |
| 42 | Ξ(10000.5) ≤ 0 (194) | `rsSignCxRS10000` | RXi(20001/2) ≤ 0 | none | P+Q / 8a9bad884a16 | proved | OK |
| 43 | Hardy (201) | `hardy_inf` | ∀ T0 ∃ γ ≥ T0, ζ(½+iγ) = 0 | none | P+Q / efa8ecd0f324 | proved | OK |
| 44 | Selberg N₀(T) ≥ cT log T, c ≈ 10⁻²⁷³, k₀ ≈ 2³⁹⁵ (202) | `selberg_positive` (explicit form `selberg_interp`) | ∃ K k0, ∀ k ≥ k0, 2^k ≤ T+1 < 2^(k+1) ⇒ list of zeros γ ∈ [0, T] on the line, δ-separated, with (T+1)·k ≤ K·length | none | P+Q / 7f272dd4d747 (34ad0e309607) | proved | UNCLEAR, item 5 |
| 45 | Zero-free region c/log t (203) | `zero_free_unc` | Re ρ ≥ ½, ‖ρ‖ ≤ S, Re ρ ≤ 2, |Im ρ| ≤ T, (ρ−1)ζ(ρ) = 0 ⇒ Re ρ ≤ 1 − 1/(7·MmL(…, blen(2T+10)) + 6 + …) | none (ρ is the zero) | P+Q / dbebe951000e | proved | OK |
| 46 | ψ(X) = X + O(X e^(−c√log X)) (204) | `psi_sqrt` | 4 ≤ m, 2r ≤ m, X ≍ (h+1)2^r, X ≥ 2^(12·gKdU·(m+1)²) ⇒ |ψ − (X+1)| ≤ (X+1)(48·gKEU·blen(…)² + (m+1)³ + 1)/2^r | parameter relations only | P+Q / e7318ea18aaf | proved | OK |
| 47 | Mertens and π − Li (204) | `mertens_sqrt`, `pi_li_sqrt` | same shape for |M(X)|; |π − Li| ≤ 4·(constant in m) + (n+2)(…)/2^r + 1 | parameter relations only | P+Q / 8fb3c72633d4, 51c9aa109fa6 | proved | OK |
| 48 | Explicit formula, pointwise pieces (205) | `psi1_explicit_L` | ∃ contour data, |2π ψ₁(N) − main − zero sums| ≤ sum of piece bounds | parameter relations | P+Q / f331a0ad61fa | proved | OK (doc already says "not closed form") |
| 49 | No zero-free half-plane / Mertens bound below ½ (206) | `no_zfhp_below_half`, `no_mertens_below_half` | ZeroFreeHalfPlane σ₀ (resp. MertensBound σ₀ C, σ₀ ≥ 0) with σ₀ + 1/(m+1) ≤ ½ ⇒ False | — | P+Q / bd92e09511fe, ac1be5bbbb3b | proved | OK |
| 50 | Turing's criterion, error 3·lg(T+8)+24 (207) | `turing_certify_wideF` | count on the lower half box ≤ Nf | side and far integral bounds `hNB hNT hFB hFT`, boundary lower bounds `hl1 hl2`, winding `hnz`, numeric `hcrit`, many range hyps | P+Q / 58d295647710 | proved (criterion) | MISMATCH (attribution), item 4 |
| 51 | ξ ≥ δ/10⁸⁹ at distance δ below height 50 (208) | `xi_A2print` | 0 ≤ δ ≤ 1/16, |Re w − ¼| ≥ δ, −¼ ≤ Re w ≤ ¾, |Im w| ≤ 25 ⇒ ‖ξ(w)‖ ≥ δ/10⁸⁹ (L1 norm) | none | P+Q / 32807b056a43 | proved | MISMATCH (minor), item 1 |
| 52 | FE for ζ′/ζ; sum ≤ −3/20 for height ≥ 12 (209) | `logd_fe`, `logd_fe_sign12` | Γ′/Γ(w) + 2ζ′/ζ(2w) + same at ½−w = 2 log π; for 1/(j+1) ≤ Re w ≤ ½ − 1/(j+1), |Im w| ≥ 6: 2Re ζ′/ζ(2w) + 2Re ζ′/ζ(1−2w) ≤ −3/10 | domain hyps, `aX : Apart0 (Xi w)` | P+Q / 40f52791a1a6, 30a030e6dcd1 | proved (tool) | OK (ξ ≠ 0 is needed for ζ′/ζ to exist; strictly inside the strip) |
| 53 | Max modulus, PL, three lines (210) | `max_mod_rect`, `strip_pl`, `strip_three` | standard, normalised to bound 1 on the edges, growth normSq ≤ exp(A·k + B) at height k | holomorphy + edge bounds (in statement) | P+Q / 8129f4b81954, 6dc38102af4c, a37adfd19c25 | proved (tool) | OK |
| 54 | ξ strip bounds exp(4k + B(X)), exp(−4k − 10X − 291) (211) | `xi_strip_upE`, `xi_strip_right_lowE` | |Re w| ≤ X, |Im w| ≤ k ⇒ |ξ|² ≤ exp(4k + 4X + 4·lzS X + 6); 1 ≤ Re w ≤ X ⇒ 1 ≤ exp(4k + 10X + 291)·|ξ|² | none | P+Q / 7fd8e4aed7e6, a43f5a0872c3 | proved | OK |
| 55 | Far right Re s ≥ 8 (212) | `xi_far_sign`, `xi_far_mono`, `xi_far_mono_strict` | Re w ≥ 4 ⇒ |ξ|²/10 ≤ Re(ξ′ conj ξ); |ξ|² nondecreasing in Re w on horizontal lines; with factor exp((2/10)(x₂−x₁)) | none | P+Q / 0924ace8bd2f, b53a8f0af764, da4748c8dd09 | proved | OK |
| 56 | N(T) conditional (214) | `N_T` | count n with |2πn − 2Mn r| ≤ explicit | `hlow : BdLowF r Xi c`, `hlowZB`, `hlowZT` (ζ lower bounds) | P+Q / 58f94129837a | conditional | OK |
| 57 | Re ζ(x+308i) ≥ ½ on [½, 33/16], axiom-free (226) | `PZLine308.re_zeta_ge` | sL = 1/2 ≤ x ≤ sR = 33/16 ⇒ Re ζ_E(x + 308i) ≥ 1/2 (ζ_E: EM continuation, fixed order 618) | `a : CApart (s − 1)` (trivially inhabited) | none / a805e86092a4 | proved | OK, note 2 |
| 58 | Turing side terms at 308 and 344, axiom-free (227) | `C.side308`, `C.far308` | |∫ log|ζ| on the side at 308| ≤ 63/100; far term ≤ 39/100 + … | `far308`: Bb choice hyps | none / 6ba8709b8da9, e9312e6e70d4 | proved | MISMATCH (citation), item 6 |
| 59 | Log forced by order (228) | `LogLike.eq_scale_mul` | LogLike L ⇒ L v = scale L · ell v | `hL` | none / f7158a4d422b | proved | OK |
| 60 | Sign-variation calculus (229) | modules `SignVar`, `SignVarQ`, `SignClosed`, `Descartes` | modules, not theorems; 89/35/39/33 decls, all axiom-free (e.g. `Q.descartes`, none / bcb379b873b4) | — | none | proved | OK |
| 61 | det Redheffer = M(N) (230) | `Factor.Pure.redheffer_det` | N ≥ 1 ⇒ (det).1 + M.2 = M.1 + (det).2 (integers as pairs) | — | none / 4655ae361db7 | proved | OK |
| 62 | Section 5 rows all guard `[propext, Quot.sound]` (249) | rows 63–83 | yes, all P+Q | — | — | — | OK |
| 63 | Uniform RH (254) | `rh_iff_rhU`, `hurwitz_zero` | RH ↔ RiemannHypothesisU | — | P+Q / 71666c903d42, 3ae96f94a114 | reformulation | OK |
| 64 | RH with bound as data (255) | `rh_iff_rhUD`, `rh_rhUD` | RH ↔ Nonempty RHUD; def RH → RHUD | — | P+Q / 9a07d44ea4e5, afd7aa81d321 | reformulation | OK |
| 65 | Mertens ½+ε (256) | `mertensHalf_iff` | MertensHalf ↔ RiemannHypothesisU | — | P+Q / d95ad896e705 | reformulation | OK |
| 66 | Power saving (257) | `rh_iff_ps`, `rh_iff_psaving` | RHU (resp. RH) ↔ ∀ m, PNTPowerSaving(½ + 1/(m+1)) | — | P+Q / 9fcb3d5d4a91, eeb0cd4c80f0 | reformulation | OK |
| 67 | RH ⇒ Lindelöf (258) | `rh_lindelof`, `rh_lindelof'` | RHU ⇒ Lindelof; RH ⇒ Lindelof | `h` | P+Q / 70f2bd3df6e9, 3c66a5c78db8 | conditional | OK (`rh_lindelof` takes the uniform form) |
| 68 | RH ⇒ 1/ζ, 1/ξ bounds (259) | `zeta_epsRH`, `xi_sharpUnifRH` | RH ⇒ |s−1|² ≤ C(RH,…)·2^(log₂(T+7)/(n+1))·|(s−1)ζ|² on sLo3 ≤ Re s ≤ 2; RH ⇒ 1 ≤ C·exp(xShT T)·|ξ|² on bands | `hRH` | P+Q / 69c29f32ada3, 5a4a5ec9f61a | conditional | OK |
| 69 | RH at every height (260) | `rh_iff_loc` | RH ↔ ∀ n, Loc n | — | P+Q / 369ef52cc4fa | reformulation | OK |
| 70 | Step form, base `loc7` (261) | `rh_iff_step`, `loc7` | RH ↔ ∀ n, Loc n → Loc (n+1); Loc 7 | — | P+Q / 6c3b05dae438, c9b6cb646915 | reformulation / proved | OK |
| 71 | Windows (262) | `rh_iff_windows` | RH ↔ ∀ n, Win n | — | P+Q / 344de70bfde4 | reformulation | OK |
| 72 | Halting searches, Π⁰₂ (263) | `rh_iff_halts` | RH ↔ ∀ n ∃ k, rhTest n k = true | — | P+Q / d98f4a08b011 | reformulation | OK |
| 73 | One Π⁰₁ sentence (264) | `rh_iff_pi01X`, `rh_iff_pi01Y` | RH ↔ ∀ n, rhTest n (3·modKbox(kbX n / kbY n) + 2) = true | — | P+Q / 232e792c7bbd, 2d0ad193c460 | reformulation | OK |
| 74 | Redheffer (265) | `rh_iff_redheffer` | RH ↔ RedhefferHalf | — | P+Q / 969795f3cb55 | reformulation | OK |
| 75 | Poly certificates ⇒ RH (266) | `CertSys.polyB_rh` | S.PolyB size ⇒ RH | `h : S.PolyB size` | P+Q / 4c8f8ad95dc7 | conditional | OK |
| 76 | Deficit forms, conditional on GoodHeights (267) | `deficit_iff`, `deficit_zero_iff`, `gd_simple` | for G : GoodHeights, RH ↔ ∀ n, Nonempty (SList …) / deficit 0; HData listed zeros are simple | `G : GoodHeights` (data; HData contains `hcount`, so all zeros are listed) | P+Q / cc608d9a44fe, 57dbc696a376, e90b0b240c5a | reformulation, conditional | OK |
| 77 | RH ⇒ ξ lower bound right of line, exp(7k + B) (268) | `xi_low_RHE` | RH, ¼ + 1/(2d+2) ≤ Re w ≤ X, |Im w| ≤ k ⇒ 1 ≤ exp(7k + B(RH, d, X))·|ξ|² | `hRH` | P+Q / c32f26fead75 | conditional | OK |
| 78 | No exact zero right of line ⇒ RH (269) | `rh_of_nozero` | (∀ s, Re s ≥ ½ + 1/(m+1), (s−1)ζ(s) = 0 ⇒ False) ⇒ RH | the negative hypothesis | P+Q / 1d7e2275a5d3 | conditional | OK |
| 79 | RH ⇒ sign with rate, c = 2/(20b + 95) (273) | `rh_sign_bd`, `rh_sign_gap` | RH, Re w ≥ ¼ ⇒ (2/(20·bound(Re w) + 95))·(Re w − ¼)·|ξ|² ≤ Re(ξ′ conj ξ) | `hRH` | P+Q / 05b78fa757d7, 9e407413bafb | conditional | OK |
| 80 | RH ⇒ Laguerre, Ξ²/192 (277) | `rh_laguerre`, `rh_laguerre_t` | in w: |ξ|²/48 ≤ Re(ξ″ conj ξ) + |ξ′|² on Re w = ¼; in t: Ξ²/192 ≤ Ξ′² − ΞΞ″ (consistent: d/dt = (i/2)d/dw gives the factor 4) | `hRH` | P+Q / 3866cef53eeb, 542f4bd43ec5 | conditional | OK |

Count of table rows: 80 (covering 118 cited identifiers, plus the measurement and tower rows).

## MISMATCH and UNCLEAR items

1. **`xi_A2print` (line 208), MISMATCH, minor; change the document.** The note works in `s` (line 123) but the
   statement is in `w`: the hypothesis is `δ ≤ |Re w − ¼|`, i.e. distance 2δ from the line in `s`, and the
   conclusion is `R.Le (R.ofQ (a2p_qA * δ)) (norm (Xi w))` with `a2p_qA = 1/10⁸⁹` and `norm` the L1 norm. So in
   `s`-distance δ the bound is δ/(2·10⁸⁹) for |Re ξ| + |Im ξ| (and ≥ δ/(2√2·10⁸⁹) for the modulus). The document
   also omits the region: `δ ≤ 1/16`, `−¼ ≤ Re w ≤ ¾` (−½ ≤ Re s ≤ 3/2), `|Im w| ≤ 25`. Proposed text: "in
   w = s/2: for 0 ≤ δ ≤ 1/16, |Re w − ¼| ≥ δ, −¼ ≤ Re w ≤ ¾ and |Im w| ≤ 25, |Re ξ(w)| + |Im ξ(w)| ≥ δ/10⁸⁹."

2. **Tower table (lines 109–110), MISMATCH, wording; change the document.** "PureReal: axioms its theorems use:
   none" and "Factor: none in its Pure* part" are not literally true of every declaration. The database lists 204
   PureReal declarations with axioms: the bridge modules `Bridge` (62), `OneBridge` (16), `UncountableBridge` (22)
   (bridges to Constructive, by design); the `One` module (7, the Quot.sound/propext demonstrations of
   "three ones"); compiler-generated `*.injEq` lemmas (`propext`) and `C.findIdx.congr_simp` (`Quot.sound`); and
   the meta-level ring reifiers in `ZRing`, `NatRing`, `PRing` (22 declarations with `Classical.choice`, meta code
   that builds proof terms and never occurs in a theorem's proof). Factor.Pure*: `PureBridge` (37),
   `PureRatBridge` (33), and 5 generated `injEq` lemmas. No cited theorem is affected (stage A: no cited
   PureReal theorem has axioms). Proposed text: "none for its theorems, except the bridge modules
   (`Bridge`, `OneBridge`, `UncountableBridge`), the `One` demonstrations, and compiler-generated `injEq`
   lemmas; the ring tactics' meta code uses `Classical.choice` but does not appear in proofs." Same for Factor.

3. **`XiMono` and `XiMonoS` (lines 270–271), MISMATCH, minor; change the document.** `XiMono` quantifies over
   rational γ only (`∀ γ : Q, Q.Lt 0 γ → …`), so "for c > 0" should read "for rational c > 0" (c = 2γ). The
   coordinate translation itself is right: Re w ≥ ¼ + γ/2 is Re s ≥ (1 + c)/2, and w − γ is s − c. In
   `XiMonoS` γ, X, κ are rational too. (Classically the real-c form follows by continuity, but that is not what is
   proved.)

4. **`turing_certify_wideF` (line 207), MISMATCH, attribution; change the document.** The error term
   3·lg(T+8) + 24 does not occur in this theorem. `turing_certify_wideF` takes the side integrals (`hNB`, `hNT`,
   bounds `BnB`, `BnT`), the far integrals (`hFB`, `hFT`), lower bounds on the side segments (`hl1`, `hl2`), the
   winding identity `hnz`, and the numeric inequality `hcrit` as hypotheses, and concludes `N ≤ Nf` for the
   count. The bound 3·lg(T+8)+24 is in `zeta_logint_atPJ` (`CxZSideInst.lean:213`: |∫ log|ζ|| ≤
   (3·lg2N(T+8) + 24)·|17/10 − 1/2|, for T ≥ 24) and `side_zlow_bd` (`CxSideZLog.lean:111`). Being a
   criterion with its inputs as hypotheses is legitimate under the note's definition of "proved", but the row
   should say so. Proposed text: "Turing's criterion (`turing_certify_wideF`): given bounds for the side and far
   integrals of log|ζ|, the winding identity and one numeric inequality, the count is at most Nf. The side
   integral bound 3·lg(T+8)+24 is `zeta_logint_atPJ`/`side_zlow_bd`. Instances at 100, 200, 308 discharge all
   hypotheses."

5. **`selberg_positive` (line 202), UNCLEAR.** (a) The statement is `∃ K k0 : Nat, …`; the claimed magnitudes
   c ≈ 10⁻²⁷³ and k₀ ≈ 2³⁹⁵ are not in it. The explicit form is `selberg_interp` (`CxSelFin4.lean:66`):
   hypothesis `120·(2⁵²·selG²·cSN) ≤ k`, conclusion `(T+1)·k ≤ 54·2¹²⁰·(2⁵²·selG²·cSN)·(2⁵⁹·selG²·cSN)·ℓ`.
   To settle: evaluate log₂ of `selG` (= `kapG`) and `cSN` (`CxSelFin2.lean:21`) and cite `selberg_interp` next to
   the numbers. (b) "A positive proportion of the zeros" compares N₀(T) with N(T) ≍ T log T; the Lean theorem gives
   only the lower bound N₀(T) ≥ c·T·log T (which the row also states). The matching unconditional upper bound for
   N(T) at all heights is not cited here (`N_T` is conditional). To settle: cite an unconditional N(T) ≪ T log T
   if one exists, or write "N₀(T) ≥ c·T·log T (classically a positive proportion)".

6. **`C.side308`, `C.far308` (line 227), MISMATCH, citation; change the document.** The row says "side terms ...
   at 308 and 344" but cites only the 308 pair. `C.side344` (none / e1c91d9e1a8a) and `C.far344`
   (none / 8f2f796b8693) exist and are axiom-free. Add them to the row.

7. **Build measurements (line 51), UNCLEAR, minor.** "23,269 axiom guards in 1,158 audit files" is for
   `a55c78d`. At HEAD (W807) the tree has 1,160 audit files and 23,296 `#print axioms` lines; stage A counted
   23,295 paired guards; the database holds 23,038 distinct guarded names. The growth (two waves, +2 files) is
   consistent, but I did not recount at `a55c78d` (no git use in this pass). To settle: recount at `a55c78d`, or
   restate the line at the current commit and say what is counted (guard blocks, not distinct names).

Notes (verdict OK, wording could be sharper):

- **Note 1, located-zero data.** `zeros_listed_308`, `simple_51`, `simple_100`, `simple_200` take `LZ` data
  (a Type: the zero γ as a real number with its proof). `zeros_listed_308` says: for *any* such data, every zero is
  one of the listed ones; `lzsW3 : Nonempty (∀ i < 143, LZ …)` (`CxRH308.lean:100`) shows such data exists.
  `simple_51/100/200` only say that the *listed* zeros are simple; simplicity of *all* zeros at those heights
  follows from `simple_308` (rW308 contains r515, r100, r200). The document does not claim more, but line 174–177
  could say "listed zeros".
- **Note 2, `re_zeta_ge`.** ζ here is `C.zetaE` at fixed order 618 (the axiom-free Euler–Maclaurin continuation),
  as the row says; the hypothesis `a : C.CApart (s − 1)` is trivially inhabited at height 308.
- Several 4.2 rows (`max_mod_rect`, `strip_pl`, `strip_three`, `logd_fe`, `zero_listed`/`simple_all`, the
  Turing chain) are general theorems with hypotheses in their statements. This is consistent with the note's
  definition of "proved" (line 93) and with the heading "without hypotheses" only in that sense.

## Summary

- 80 ledger rows (118 cited identifiers, plus definitions, measurements and tower claims).
- OK: 73. MISMATCH: 5 (items 1, 2, 3, 4, 6), all fixes to the document, none to Lean. UNCLEAR: 2 (items 5, 7).
- No cited "proved" theorem has a hidden hypothesis that is unproved, and no conditional or reformulation row is
  mislabelled. Every axiom footprint agrees with the claimed tower (P+Q for Constructive, none for PureReal and
  Factor.Pure). No theorem concludes `RiemannHypothesis` without a hypothesis at least as strong; RH remains open.

# The Riemann hypothesis in this repository: status and next moves

Status date: 2026-11-21. Repository state: commit `172758c0` (latest Constructive wave W1159,
latest PureReal wave H498). Sections 1.1 and 1.3, the move sections 6e–17 and section 5 are current to
that state; the other sections were last revised on 2026-11-14 or 2026-11-16, as noted in them. This note covers the Lean towers under `lean/TDLean/`. The older note `rh_routes.md`
describes the Rocq development.

History of this note. It was written as a review at commit `b2fc008` (wave 782), with the plan of
section 10. The owner then chose moves 1 and 2 of that plan. Both are done: move 1 in waves
783–785, move 2 in waves 786–799. Sections 1, 2, 4, 5, 7, 9, 10, 11 and 12 were updated to match.
Section 10 now also lists proposals for what can follow (move 6). On 2026-11-14 the owner chose
move 0 and the follow-ups 6d and 6a. All three are done: PureReal H250 and Constructive waves
800–803. Sections 1, 2, 4, 5, 7, 8, 9, 10 and 11 were updated again. The owner then chose 6b;
its criterion is proved (waves 804–805), and the certificate is designed but not built (section 10).
From 2026-11-16 to 2026-11-21 the port (move 3) was finished and moves 6e and 7–17 were added (section
10). On 2026-11-21 the stage-C audit was re-run on W809–W1159 and H347–H498 (0 defects, 0 mislabels);
its wording fixes are applied here (`docs/audit_2026-11.md`).

**The Riemann hypothesis (RH) is open. Nothing in this repository proves it, and no line of work
here is, today, a route to a proof.** The repository holds a verified finite range, a set of
classical theorems around RH, and several statements proved equivalent to RH. This note says which
is which, gives an assessment, and proposes the next moves.

Contents

1. [Summary](#1-summary)
2. [How to read this note](#2-how-to-read-this-note)
3. [The statement](#3-the-statement)
4. [What is proved without hypotheses](#4-what-is-proved-without-hypotheses)
5. [Equivalent forms and conditional theorems](#5-equivalent-forms-and-conditional-theorems)
6. [The target: RH as halting searches](#6-the-target-rh-as-halting-searches)
7. [The sign-change programme](#7-the-sign-change-programme)
8. [The axiom-free tower](#8-the-axiom-free-tower)
9. [Assessment](#9-assessment)
10. [Next moves](#10-next-moves)
11. [How this was checked](#11-how-this-was-checked)
12. [References](#12-references)

---

## 1. Summary

### 1.1 Where we stand

| Question | Answer | Evidence |
|---|---|---|
| Is RH proved here? | No. `Cx.RiemannHypothesis` is a definition. No theorem concludes it without a hypothesis that is at least as strong. | `lean/TDLean/Constructive/CxRH.lean:39` |
| Up to what height is RH verified? | 308. Every zero of ξ with −95 ≤ Re s ≤ 96 and height at most 308 has Re s = ½. There are 143 such zeros above the real axis (286 with their conjugates), counted exactly. The proof uses `propext` and `Quot.sound`, and no axiom of choice. | `Cx.rh_upto_308T`, `Cx.count_exact_W308` (W739) |
| And with no axioms at all? | 308, since 2026-11-16: the same statement and the same exact count (286), with no axiom at all. The final module was compiled under a 10.5 GB address cap, an exception the owner allowed for that one module (section 8). Earlier: height 15, where ρ₁ is on the line, simple, and the only zero. | `PureReal.C.rh_upto_308T`, `C.count_exact_W308` (H298); `C.rh_upto_15`, `C.rho15_simple` |
| Are the zeros simple? | Proved up to height 308. Every zero of ξ in that range is one of the 286 located zeros, and all are simple, with one positive lower bound for the modulus of ξ′ at all of them. | `Cx.zeros_listed_308`, `Cx.simple_308` (W784) |
| Where are the zeros of ξ′? | Up to height 51.5 there are exactly 21 with −1 ≤ Re s ≤ 2. All are on the critical line and simple. Above that height nothing is proved without a hypothesis. Under RH every zero of ξ′ is on the critical line, at every height; it is simple wherever ξ ≠ 0; and Ξ′ cannot vanish at both ends of a fine grid on which Ξ stays apart from 0, which with Rolle gives one zero of Ξ′ between consecutive zeros of Ξ (all conditional). | `Cx.xid_online_515`, `Cx.xid_simple_515` (W785); `Cx.rh_xid_online` (W799); `Cx.rh_xidd_apart` (W801); `Cx.rh_xid_not_two` (W803) |
| Which theorems hold at all heights? | Hardy (infinitely many zeros on the line), Selberg (a positive proportion of zeros on the line), the zero-free region of width c/log t, the prime number theorem with error exp(−c√log X), Turing's criterion with explicit constants. | section 4.2 |
| Which equivalent forms are proved? | Mertens with exponent ½ + ε, power saving in the prime number theorem, uniform and local forms, a determinant form, halting searches, and one explicit Π⁰₁ sentence. Since W799 also three forms about the size of ξ to the right of the critical line: its modulus never decreases as one moves to the right (`rh_iff_mono`), the same with a rate (`rh_iff_monoS`), and Re(ξ′·conj ξ) ≥ 0 (`rh_iff_sign`). Since W800 a second Π⁰₁ sentence, over rational tuples and with no level function (`rh_iff_monoTest`). Since W809–W1158 also: Θ ≤ ½ as a lower Dedekind cut (`rh_iff_zcut`, `rh_iff_zcert`), Li's criterion (`rh_iff_li`), the one-parameter Weil function (`rh_iff_qshift`) and the Weil flow (`rh_iff_wflow_pos`). Each form restates RH. None is proved. | sections 5, 6 and 10 |
| How far is the Π⁰₁ sentence verified? | For the `kbY` form of the sentence, its instances n ≤ 302 are proved. They follow from the height-308 theorem. They are not evaluated. For the `kbX` form the same prefix holds only under a comparison of constants that is not proved. | `Cx.pi01_prefix` (W755) |
| Is the code healthy? | The last full build finished without errors (on 2026-11-21, after W1157 and PureReal H498). There are 126,030 axiom checks in 1,647 audit files; most are per-interval guards of the certificate rungs. The three towers contain no `sorry`, no `native_decide` and no `axiom` declaration. No guard of the Constructive tower mentions `Classical.choice`. | section 11 |

### 1.2 Assessment in five points

1. The mathematical state of RH is unchanged by this work, and the repository does not claim any
   result that is new as mathematics.
2. What it adds is certainty and explicitness. RH up to height 308, Hardy's theorem, Selberg's
   theorem, the classical zero-free region and the prime number theorem with error term are
   checked by the Lean kernel, starting from a construction of the real numbers that never uses
   the axiom of choice. Up to height 308 no axiom is used at all (since 2026-11-16; before, up to
   height 15).
3. RH has been restated in several machine-checkable forms. The sharpest is one explicit Π⁰₁
   sentence whose first 303 instances are proved.
4. The three lines of work that go beyond classical material (cheap certificates, the modulus,
   sign changes) are explorations. Each one currently ends at a statement that is equivalent to
   RH or stronger than RH. The monotonicity ladder (move 2, done) is of the same kind: it
   restates RH in three more forms and derives consequences of RH.
5. The weak points today are mostly organisational. The axiom-free port to height 308 is
   finished (2026-11-16, H251–H346). Of Speiser's theorem only
   one direction is proved, and only for height at least 12: RH ⇒ ζ′(s) ≠ 0 for 0 < Re s < ½
   (`rh_speiser12`, W799). The converse is deferred.

### 1.3 Moves and their status

Details, costs and exit criteria are in section 10.

| # | Move | Kind of result | Rough cost | Status on 2026-11-21 |
|---|---|---|---|---|
| 0 | Housekeeping: integrate and commit the `PZH*` family, refresh `PLAN308.md`, ignore `__pycache__` | none (hygiene) | hours | **done** (H250, 2026-11-14): the `PZH*` family at all 201 heights with guards, README row and generator; `PLAN308.md` progress through H250; `__pycache__` ignored |
| 1 | Close the two open ends of the latest waves: all zeros of ξ′ on the line up to height 51.5 (deficit 2 → 0), and `simple_308` | proved, finite height | 3 waves | **done** (W783–W785) |
| 2 | **Monotonicity ladder.** RH ⇔ "the modulus of ξ never decreases as you move away from the critical line". Then: RH ⇒ all zeros of ξ′ are on the line, and one direction of Speiser's theorem | reformulations, consequences of RH, unconditional tools | 14 waves (estimate: 10–15) | **done** (W786–W799). Three reformulations: `rh_iff_mono`, `rh_iff_monoS`, `rh_iff_sign`. Under RH: `rh_xid_online`, `rh_speiser12`. Unconditional tools: the strip principle, the far-right sign, the growth bounds. None of the equivalent statements is proved |
| 3 | Resume the axiom-free port to height 308 | proved, no axioms | large: about 2,700 declarations plus certificates | **done** (2026-11-16, H251–H346): `C.rh_upto_308T`, `C.count_exact_W308` with no axioms |
| 4 | One more measurement for Conjecture B (a strip at distance 1/4096 from the line) | measurement | about a day of kernel time | not started; optional |
| 5 | Speiser's converse, more height, deeper classical theory | varies | large | deferred |
| 6 | Follow-ups to the ladder: (a) the Laguerre inequality on the line, under RH; (b) the sign criterion on one window of heights, as a certificate; (c) a partial-fraction formula for ξ′/ξ; (d) the monotonicity form as a Π⁰₁ sentence | (a) consequence of RH; (b) proved instance and measurement; (c) unconditional tool; (d) reformulation | one or two waves for (d); a few waves each for (a) and (b); large for (c) | (d) **done** (W800); (a) **done** (W801–W803); (b) criteria and hole tools proved (W804–W807); the instance at ρ₁ fails with the current Cauchy constants; stopped (section 10); (c) not started; 6e (Θ as a lower Dedekind cut) **done** (W809–W815, H347–H368, H380–H388) |
| 7 | Weil's positivity criterion: the explicit formula and RH ⇒ positivity | unconditional tool; consequence of RH | 8–15 waves (stage 3) | **done** for stages 1–4 (W816–W879: `weil_explicit` unconditional, `rh_weil_nonneg` a consequence of RH); stage 5 (the converse) not done |
| 8 | The quasi-RH ladder Q(σ) | map between approaches | 5–8 waves | **done** (W830–W835, `qladder_half_iff_rh`); not done: data-valued transfer maps and stage (5), the anchors |
| 9 | The spectral-gap bridge to graphs | proved instances (graphs), nothing about ζ | large | **done** as scoped (W840–W852, H400–H469): Ihara RH ⇔ Ramanujan, certified Ramanujan graphs, the graph prime number theorem with square-root error |
| 10 | Weil positivity on finite spans, by certificates | proved instances | several waves per rung | **done** (W880–W933): the hat (`weil_pos_hat`), 2- and 3-function Gram certificates |
| 11 | Weil positivity for all test functions of small support | proved instances (infinite classes) | 13–15 waves for the first rung | **done** as scoped (W934–W994): proved frontier a*_cert ≥ 7/20 |
| 12 | RH for elliptic curves over prime fields (Hasse) | proved (RH for curves, not for ζ) | — | **done** (H480–H498, no axioms) |
| 13 | The semi-local Weil form, prime by prime | proved instances, negative statements about partial forms | — | **done** as planned (W1010–W1030): `prime2_nec_suff_1950` |
| 14 | Li's criterion | reformulation; numeric instance | 20–30 waves | **done** (W1031–W1069): `rh_iff_li`, `li_pos_100` |
| 15 | Jensen polynomials of Ξ | one direction; unconditional (Turán, literature) | — | **done** as planned (W1070–W1098): `jensen_rh`, `turan_all`; the converse not done |
| 16 | The structural question: one-parameter and fixed-mesh forms | reformulation; consequence of RH; proved instances | — | **done** as scoped (W1099–W1157): `rh_iff_qshift`, `rh_mesh_psd`, `weil_pos_z1125`; H1′ stays a conjecture |
| 17 | The Weil flow | reformulation | 2 waves | **done** (W1158–W1159): `rh_iff_wflow_pos`; the GNS completion is not built |

---

## 2. How to read this note

Every claim carries one of five labels.

- **proved**: a Lean theorem with no hypothesis beyond the ones written in its statement, compiled
  in the full build, with an axiom guard.
- **conditional**: a Lean theorem with a hypothesis that is not proved here. The hypothesis is
  named.
- **reformulation**: a proved equivalence between RH and another statement. It restates the
  problem. It does not reduce it.
- **measurement**: a number observed in runs (time, memory, counts). Not a theorem.
- **open**: not proved here. For RH and several other statements: not proved anywhere.

Conventions used below.

- **Towers.** The code has two towers that matter for RH, plus one small one.

  | Tower | Directory | Axioms its theorems use | Size | Role |
  |---|---|---|---|---|
  | Constructive | `lean/TDLean/Constructive` | `propext`, `Quot.sound`. Never `Classical.choice` | 2,443 files, waves W1–W808 (the W758/W759 tile covers removed on 2026-11-16) | main line. All headline theorems live here, in namespace `TDLean.Constructive.Cx` |
  | PureReal | `lean/TDLean/PureReal` | none for every result. Exceptions, none used by a result: the bridge modules (`Bridge`, `OneBridge`, `UncountableBridge`), the `One` demonstrations, Lean-generated `injEq` lemmas, and the ring tactics' meta code (which uses `Classical.choice` but occurs in no proof) | 990 files, all committed, 0.77 million lines, waves 1–297 | axiom-free rebuild, namespace `TDLean.PureReal.C` |
  | Factor | `lean/TDLean/Factor` | none for the results of its `Pure*` part (the bridges `PureBridge`, `PureRatBridge` and generated `injEq` lemmas excepted) | 21 files | factor graphs. Holds the axiom-free Redheffer determinant |
  | Audit | `lean/TDLean/Audit` | not applicable | 1,161 files | the axiom guards, compiled in every full build |

- **The two towers are bridged only up to exp** (audit, 2026-11-15). A Lean bridge proves that Q, R, the
  orders and exp agree between PureReal and Constructive. Above exp (complex numbers, π, log, Γ, ζ, ξ and the
  RH statements) the two towers have parallel definitions that agree by porting and by separate
  characterisations, not by a proof. A result listed with both versions is two theorems about two sets of
  definitions: read it as "ported", not as "the same theorem".
- **Wave.** One numbered unit of work: a few modules, one audit file, one row in the tower's
  `README.md`. "W739" is Constructive wave 739. PureReal rows are also numbered H1–H250 (the RH
  port), L1–L3 and SV1–SV4.
- **Guard.** A block `#guard_msgs in #print axioms <name>` in an audit file. The audit files are
  imported from `lean/TDLean.lean`, so the build fails if a theorem's axiom footprint changes.
- **ξ, Ξ, height.** ξ is Riemann's entire function, with ξ(s) = ξ(1 − s). Its zeros are the
  zeros of ζ in the critical strip. Ξ(t) = ξ(½ + it) is ξ on the critical line; it is real for
  real t, so it has signs. The height of s is the absolute value of Im s. Counts written N include
  the zeros below the real axis, so N is twice the number of zeros above it.
- **Coordinates.** ξ is evaluated as `Xi w` with `w = s/2`. Rectangles in the code are in `w`.
  This note uses `s`.
- **Older code.** `TDLean/Zeta/CriticalLine.lean`, `TDLean/Spectral/SpectralReflectionBridge.lean`
  and `TDLean/Spectral/RiemannHypothesisXi.lean` each define another `RiemannHypothesis` on top of
  mathlib, with `Classical.choice`. They are not part of the towers above and nothing below refers
  to them.

---

## 3. The statement

`lean/TDLean/Constructive/CxRH.lean`:

```lean
/-- (s−1) ζ(s) = 1 + (s−1) η(s), defined on Re s > 0 including s = 1. -/
def zeta1 (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS

def RiemannHypothesis : Prop :=
  ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
      ∃ k, R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S s hs hS))
```

In words: take any s with Re s ≥ 1/(j+1) and |s| ≤ S. If Re s is at least 1/(m+1) away from ½,
then |(s−1)ζ(s)| ≥ 1/(k+1) for some k. The factor (s−1) removes the pole, so one function covers
the whole half-plane Re s > 0. Classically this says that ζ has no zero off the critical line in
Re s > 0, which is RH. The statement is written positively ("apart from zero") because that is
the form that carries information without the law of the excluded middle.

Variants that are proved equivalent to it (section 5): `RiemannHypothesisU` (the bound k depends
only on the region, not on the point), `RiemannHypothesisUD` (the bound is given as data), and
`∀ n, Loc n` where `Loc n` is the same statement restricted to height at most n
(`CxRHModulus.lean:38`). The finite-height theorems are stated for the entire function ξ: a zero
of `Xi` in a rectangle has real part ½.

`Cx.Robin` (Robin's inequality) is stated in the same file. Nothing is proved about it.
`CxOpen.lean` states further open problems (Lindelöf, twin primes, Goldbach, Legendre, Landau) so
that they have one fixed formal meaning.

---

## 4. What is proved without hypotheses

All entries in 4.1 and 4.2 are in the Constructive tower with guard `[propext, Quot.sound]`.

### 4.1 Finite heights

| Height | Zeros above the real axis | Theorems | Waves | Method |
|---|---|---|---|---|
| 15 | 1 | `rh_upto_15`, `rho15_simple` | W280–W286 | integral model of ξ and one "hole certificate": the zero is on the line, unique and simple |
| 22.5 and 29.25 | 2 and 3 | `rh_upto_22`, `rh_upto_29` | W565–W566 | the same model on a finer grid. The model is exhausted at this height |
| 51.5 | 10 | `ten_zeros_50`, `rh_upto_51`, `simple_51` | W574–W582 | sign changes of Ξ on the line, and the winding number of ξ around the rectangle (count 20) |
| 51.5, zeros of ξ′ | 21 zeros of ξ′ with −1 ≤ Re s ≤ 2: one at height 0 and ten pairs | `xid_count515U`, `xid_full_515`, `xid_online_515`, `xid_simple_515` | W775–W785 | the winding number of ξ′ (count 21, from 37 certified expansions of ξ′/ξ), and 21 sign changes of Ξ′: 19 from Rolle's theorem and 2 from one more certified sign near the top edge (section 7) |
| 100 | 29 | `rh_upto_100`, `simple_100`, `count_exact_W100` (count 58) | W583, W699 | the same. The count was proved a second time by Turing's method |
| 200 | 79 | `rh_upto_200`, `simple_200`, `rh_upto_200T`, `count_exact_W200` (count 158) | W584, W700 | the same. This is the range Backlund reached by hand in 1914 |
| 308 | 143 | `rh_upto_308T`, `count_exact_W308` (count 286), `zeros_listed_308`, `zeros_window_308`, `simple_308` | W739, W784 | Riemann–Siegel sign certificates and Turing's method on heights 308 to 344 |

How the height-308 theorem works, in three steps. Certified signs of Ξ at sample heights give 143
sign changes, so at least 143 zeros on the line. Turing's method bounds the total number of zeros
below 308 from above, using only values on the line up to height 344. The two numbers agree, so
no zero is left for anywhere else in the rectangle.

W783 proves the last step in a general form (`CxCountFull`). If a rectangle holds n located zeros,
pairwise apart, and its winding count is n, then every zero in the rectangle is equal to one of
the located zeros (`zero_listed`), and one positive lower bound for the derivative holds at all of
them (`simple_all`). W784 applies this at height 308: every zero of ξ in the rectangle is a listed
zero (`zeros_listed_308`), its height lies in one of the 286 certified windows
(`zeros_window_308`), and all are simple with one bound (`simple_308`). No new certificate was
needed. W785 applies it to ξ′ at height 51.5.

Two isolated certificates at larger height, not connected to a count: a zero of ζ on the line with
height in [999.5, 1000.5] (`zeta_zero_9995_10005`, W593), and Ξ(10000.5) ≤ 0 (`rsSignCxRS10000`,
W597, about one hour of kernel time).

### 4.2 Theorems at all heights

| Theorem | Name | Waves | Remarks |
|---|---|---|---|
| Hardy: zeros on the critical line beyond every height | `hardy_inf` | W477 | |
| Selberg: a positive proportion of the zeros is on the line, N₀(T) ≥ c·T·log T | `selberg_positive` (an existence statement); the explicit form is `selberg_interp` | W479–W717 | the constants are explicit and very weak: c is about 10⁻²⁷³, and the bound starts at T ≥ 2^k₀ with k₀ about 2³⁹⁵ (these magnitudes are read off `selberg_interp`, not stated in `selberg_positive`). What is proved is the lower bound N₀(T) ≥ c·T·log T; calling it a positive proportion also uses N(T) ≪ T log T, which is classical but not cited here as an unconditional Lean theorem |
| Zero-free region of width c/log t, at every height | `zero_free_unc` | W287–W297 | explicit constants |
| ψ(X) = X + O(X·exp(−c√log X)) | `psi_sqrt` | W365–W375 | also `mertens_sqrt` (W376) and `pi_li_sqrt` for π(X) − Li(X) (W379) |
| Explicit formula for ψ₁ over a Landau contour | `psi1_explicit_L` | W359 | pointwise pieces. Not in closed asymptotic form |
| No zero-free half-plane and no Mertens bound below exponent ½ | `no_zfhp_below_half`, `no_mertens_below_half` | W380, W360 | both follow from the first zero. This is the sense in which ½ is the best possible exponent |
| Turing's criterion: a completeness test for a zero list from values on the line | `turing_certify_wideF` (a criterion: the side and far integral bounds, the winding identity and one numeric inequality are its hypotheses) and its chain; the side bound is `zeta_logint_atPJ`, `side_zlow_bd` | W598–W738 | the error term is 3·lg(T+8) + 24 (after the sharpening of W715–W738). Instances at 100, 200, 308 give the exact counts above |
| Lower bound for ξ near the line at small height. In w = s/2: for 0 ≤ δ ≤ 1/16, abs(Re w − ¼) ≥ δ, −¼ ≤ Re w ≤ ¾ and abs(Im w) ≤ 25, abs(Re ξ(w)) + abs(Im ξ(w)) ≥ δ/10⁸⁹ (in s: distance 2δ from the line, height up to 50) | `xi_A2print` | W746 | far from sharp |
| Functional equation for ζ′/ζ in the strip, and Re ζ′/ζ(s) + Re ζ′/ζ(1−s) ≤ −3/20 for height at least 12 | `logd_fe`, `logd_fe_sign12` | W781–W782 | tools |
| Maximum modulus principle on a rectangle. Phragmén–Lindelöf principle and three-lines theorem on a vertical strip, for growth of exponential type in the height | `max_mod_rect`, `strip_pl`, `strip_three` | W786–W788 | general tools of complex analysis, for any holomorphic function. New in the tower |
| Bounds for ξ on vertical strips at every height, in the coordinate w = s/2: the square of the modulus of ξ is at most exp(4k + B(X)) for abs(Re w) ≤ X and abs(Im w) ≤ k, and at least exp(−4k − 10X − 291) for 1 ≤ Re w ≤ X and abs(Im w) ≤ k | `xi_strip_upE`, `xi_strip_right_lowE` | W789–W790 | crude on purpose: exponential type is all that the strip principle needs. The lower bound lives in Re s ≥ 2, where ζ has no zeros for an elementary reason |
| Far to the right, Re s ≥ 8: Re ξ′/ξ ≥ 1/10 (derivative in w), so on every horizontal line the modulus of ξ increases to the right, at an exponential rate | `xi_far_sign`, `xi_far_mono`, `xi_far_mono_strict` | W794–W795 | no hypothesis; a half-plane with no zeros. Right of the critical line the same monotonicity is a form of RH (section 5) |

One theorem of this family carries hypotheses and is therefore **conditional**: `N_T` (W203), the
Riemann–von Mangoldt count with error O(log T), assumes lower bounds for ξ and ζ on the contour.
The Turing chain replaced it for the exact counts.

### 4.3 The axiom-free results

Guard text: "does not depend on any axioms".

| Result | Name | Where |
|---|---|---|
| RH up to height 308: every zero of ξ in the box with height at most 308 has Re s = ½ | `C.rh_upto_308T` | `PureReal/CRH308308.lean` (H298) |
| The exact count: 286 zeros (143 with their conjugates) up to height 308 | `C.count_exact_W308` | `PureReal/CRH308308.lean` (H298) |
| RH up to height 15; the zero is ρ₁ or its conjugate | `C.rh_upto_15` | `PureReal/CRH15.lean:140` |
| ρ₁ is a simple zero | `C.rho15_simple` | PureReal wave 182 |
| Re ζ(x + 308i) ≥ ½ for x in [½, 33/16], through an axiom-free Euler–Maclaurin continuation | `PZLine308.re_zeta_ge` | PureReal wave 38 and the F1–F11 rows |
| The numeric side terms of Turing's bound at 308 and 344 | `C.side308`, `C.far308`, `C.side344`, `C.far344` | rows H235–H248 |
| The logarithm is forced by order | `LogLike.eq_scale_mul` | rows L1–L3 |
| A finite sign-variation calculus (variation, closure, Descartes) | `SignVar`, `SignVarQ`, `SignClosed`, `Descartes` | rows SV1–SV4 |
| The determinant of the Redheffer matrix equals the Mertens function M(N) | `Factor.Pure.redheffer_det` | Factor wave 20 |

### 4.4 What "proved" rests on

- The declaration is in a module compiled by the last full build (9,473 jobs, exit code 0, on
  2026-11-16, covering W808 and H250).
- An audit file records its axiom footprint, and the build checks that record.
- Certificates are checked by kernel reduction. No `native_decide` is used, so no compiled code is
  trusted.
- The towers contain no `sorry` and declare no axiom.

What this does not cover: whether each Lean statement says what its description says. For this
note the headline statements in sections 3 to 7 were read in the source. The definitions under
them (the reals, ζ, ξ) were not re-audited in this pass.

---

## 5. Equivalent forms and conditional theorems

Every row is a Lean theorem with guard `[propext, Quot.sound]`. An equivalence restates RH. None of
these rows makes RH easier, and none is evidence for it.

| Statement | Theorem | Waves | Label and remarks |
|---|---|---|---|
| Uniform RH: the bound depends only on the region | `rh_iff_rhU` | W433–W442 | reformulation. Uses a constructive Hurwitz theorem (`hurwitz_zero`) and no fan theorem |
| RH with the bound as data | `rh_iff_rhUD`, `rh_rhUD` | W740 | reformulation. The data is extracted from a proof of RH |
| Mertens: M(X) = O(X^(½+ε)) | `mertensHalf_iff` | W381–W420 | reformulation (against uniform RH) |
| Power saving in the prime number theorem | `rh_iff_ps`, `rh_iff_psaving` | W432, W442 | reformulation |
| RH ⇒ Lindelöf | `rh_lindelof`, `rh_lindelof'` | W426, W442 | conditional (one direction) |
| RH ⇒ bounds for 1/ζ and 1/ξ near the line | `zeta_epsRH`, `xi_sharpUnifRH` | W741, W744 | conditional. Constants are computable from a proof of RH |
| RH at every height | `rh_iff_loc` | W751 | reformulation |
| Step form: RH ⇔ ∀ n, Loc n → Loc (n+1) | `rh_iff_step` | W753 | reformulation. The base case `loc7` is proved. The step is as hard as RH |
| Window form | `rh_iff_windows` | W753 | reformulation |
| Halting searches | `rh_iff_halts` | W749 | reformulation (Π⁰₂), section 6 |
| One Π⁰₁ sentence | `rh_iff_pi01X`, `rh_iff_pi01Y` | W754–W755 | reformulation, section 6 |
| Redheffer determinant | `rh_iff_redheffer` | W761 | reformulation |
| Polynomial-size certificates give RH | `CertSys.polyB_rh` | W756 | conditional (one direction). The hypothesis `PolyB` is at least as strong as RH. The converse is open |
| Sign changes account for all zeros at every height | `deficit_iff`, `deficit_zero_iff` | W764 | reformulation, conditional on `GoodHeights`. That hypothesis implies that every zero is simple (`gd_simple`, W752), which is itself open |
| RH ⇒ a lower bound for ξ right of the line at every height: 1 ≤ exp(7k + B)·(modulus of ξ)² for ¼ + 1/(2(d+1)) ≤ Re w ≤ X and abs(Im w) ≤ k, with w = s/2 | `xi_low_RHE` | W791 | conditional. B is computed from the rates in the hypothesis |
| No exact zero right of the line gives RH with its rates | `rh_of_nozero` | W792 | conditional (one direction; the other is immediate). The hypothesis is negative: (s−1)ζ(s) = 0 is impossible for Re s ≥ ½ + 1/(m+1). The rates are found by a finite walk from Re s = 5/2 to the left |
| The zeros of ξ (`XiOnLine`): every zero of ξ has Re s = ½ (in w = s/2: Re w = ¼); no region is assumed, since ξ has no zero outside the critical strip | `rh_iff_xi_online` | W808 | reformulation. The form a reader expects; it links the official statement `RiemannHypothesis`, about lower bounds of (s−1)ζ(s), to the zeros of ξ |
| Monotonicity (`XiMono`): for rational c > 0 and Re s ≥ (1+c)/2, the modulus of ξ(s − c) is at most the modulus of ξ(s) | `rh_iff_mono`, from `rh_mono` and `mono_rh` | W793, W796 | reformulation. Classical (Sondow and Dumitrescu 2010). The direction RH ⇒ monotonicity uses the Phragmén–Lindelöf principle on a strip, and no Hadamard product |
| Monotonicity with a rate (`XiMonoS`), in the coordinate w = s/2: for rational γ > 0, rational X ≥ 4 + γ and ¼ + γ/2 ≤ Re w ≤ X, exp(2κ·(Re w − ¼ − γ/2))·abs(ξ(w − γ))² ≤ abs(ξ(w))², for every κ with 2κ·(X − ¼ − γ/2) ≤ γ/5 | `rh_iff_monoS`, from `rh_monoS` and `monoS_mono` | W796, W797, W799 | reformulation. The rate comes from the far right (W795) through the three-lines theorem |
| Sign (`XiSign`), in w = s/2 with ξ′ the derivative in w: Re(ξ′(w)·conj ξ(w)) ≥ 0 for Re w ≥ ¼. Where ξ(w) ≠ 0 this says Re ξ′/ξ(w) ≥ 0 | `rh_iff_sign`, from `rh_sign` and `sign_mono` | W797, W799 | reformulation. A form without division of the classical criterion Re ξ′/ξ(s) > 0 for Re s > ½ (attributed to Hinkkanen; see Lagarias 1999) |
| RH ⇒ the sign with a rate: c·(Re w − ¼)·abs(ξ(w))² ≤ Re(ξ′(w)·conj ξ(w)) for Re w ≥ ¼, with c = 2/(20b + 95) and b a natural number that bounds Re w | `rh_sign_bd`, `rh_sign_gap` | W797, W799 | conditional |
| RH ⇒ every zero of ξ′ is on the critical line | `rh_xid_online`; off the line `rh_xid_nozero`, `rh_xid_nozero_left` | W797, W799 | conditional. Classical. Without a hypothesis this is proved only up to height 51.5 (W785) |
| RH ⇒ ζ′(s) ≠ 0 for 0 < Re s < ½ and height at least 12 | `rh_speiser12`, `rh_speiser12_apart` | W798, W799 | conditional. One direction of Speiser's theorem (1934), without the heights below 12. The converse is not proved |
| Monotonicity at rational points, and RH as a Π⁰₁ sentence over rational tuples (γ, a, b, n): for each tuple a Boolean test compares the n-th rational approximations of abs(ξ(a − γ + bi))² and abs(ξ(a + bi))² | `rh_iff_monoQ`, `rh_iff_monoTest` | W800 | reformulation. No level function is needed. No instance is evaluated |
| RH ⇒ the Laguerre inequality on the line: Ξ′(t)² − Ξ(t)·Ξ″(t) ≥ Ξ(t)²/192 for every real t | `rh_laguerre` (in w = s/2), `rh_laguerre_t` | W801, W802 | conditional. Without the constant this is classical (Laguerre–Pólya class) |
| RH ⇒ a zero of ξ′ on the line at which ξ ≠ 0 is simple, with an explicit bound | `rh_laguerre_crit`, `rh_xidd_apart` | W801 | conditional |
| RH ⇒ Ξ′ does not vanish at both ends of a fine grid on which Ξ stays apart from 0 | `rh_xid_not_two`, `rh_xid_not_two_neg` | W803 | conditional. With Rolle: one zero of Ξ′ between consecutive zeros of Ξ, in a grid form |
| Θ as a lower Dedekind cut: RH ⇔ no rational q > ¼ (in w = s/2) is in the cut `ZCut`; RH ⇔ no zero certificate right of the line passes (Π⁰₁) | `rh_iff_zcut`, `rh_iff_zcert` | W809, W814 | reformulation; also with no axioms in PureReal (H368) |
| The quasi-RH ladder at σ = ½ | `qladder_half_iff_rh` | W834 | reformulation (a map between approaches) |
| RH ⇒ Weil positivity at the hat test function (`0 ≤ Re WArith`) | `rh_weil_nonneg` | W879 | consequence of RH (one direction of Weil's criterion, one test function) |
| RH ⇒ Weil positivity for every admissible weight that is nonnegative on the real line | `grh_weil_nonneg` | W1099 | consequence of RH |
| Li's criterion: RH ⇔ λ_n ≥ 0 for every n ≥ 1 | `rh_iff_li`, from `li_rh` and `rh_li_nonneg` | W1049, W1068, W1069 | `rh_iff_li`: reformulation; `li_rh`: one direction (positivity ⇒ RH); `rh_li_nonneg`: consequence of RH. λ₁ … λ₁₀₀ > 0 is proved (`li_pos_100`) |
| Pólya: if every Jensen polynomial J^{d,0} of Ξ is hyperbolic, RH holds | `jensen_rh` | W1078 | one direction (the converse is not proved) |
| The one-parameter Weil function: RH ⇔ q(u) ≤ q(0) for all u ≥ 0 (q(u) = W((g(·−u) + g(·+u))/2), g the cubic B-spline; Lean units `qSh = π·q`) | `rh_iff_qshift`, from `rh_qshift_le` and `qshift_rh` | W1100, W1123 | `rh_iff_qshift`: reformulation; `rh_qshift_le`: consequence of RH; `qshift_rh` (q bounded above ⇒ RH): one direction |
| RH ⇒ every fixed-mesh Toeplitz section [q(\|i−j\|)] is positive semidefinite | `rh_mesh_psd` | W1124 | consequence of RH. The converse (H1′) is a conjecture |
| The Weil flow: RH ⇔ the arithmetic pairing on finite combinations of real shifts of the hat is positive | `rh_iff_wflow_pos` | W1158 | reformulation |

---

## 6. The target: RH as halting searches

This is the form chosen as the official target on 2026-11-09.

`rhTest n k : Bool` (`CxRHTarget.lean`) is a decidable test. On a finite mesh of rational points
of box n it checks that an approximation of |(s−1)ζ(s)| at level k stays above a threshold. Box n
is the region Re s ≥ ½ + 1/(n+1), ‖s‖ ≤ n, with ‖s‖ = |Re s| + |Im s|; a certificate for box n bounds
(s−1)ζ(s) on the larger region Re s ≥ ½ + 1/(2n+2), ‖s‖ ≤ n + 4. The boxes are nested and exhaust the part of the
half-plane to the right of the critical line.

| Statement | Theorem | Label |
|---|---|---|
| RH ⇔ ∀ n ∃ k, `rhTest n k = true`: every search halts | `rh_iff_halts` (W749) | reformulation |
| If some function K has `rhTest n (K n) = true` for all n, then RH | `rh_of_bound` (W749) | proved (implication) |
| RH ⇔ ∀ n, `rhTest n (3·modKbox (kbX n) + 2) = true`, with `kbX` a closed-form function | `rh_iff_pi01X` (W754) | reformulation |
| The same with `kbY n = kbX n + KB₃₀₈ n` in place of `kbX n` | `rh_iff_pi01Y` (W755) | reformulation |
| The instances n ≤ 302 of the `kbY` sentence hold. For the `kbX` sentence the same prefix holds only under the comparison KB₃₀₈ n ≤ kbX n, which is not proved | `pi01_prefix` (W755); `pi01X_prefix_of_le` | proved |
| Any verified rectangle proves the instances that fit inside it | `refl_test` (W756) | proved |

Three limits of the prefix, to keep it in proportion.

- The 303 instances are **proved, not evaluated**. They are derived from the height-308 theorem.
  The levels involved are far too large to run: the first version of the prefix (W750, n ≤ 46)
  already used a level near 10²⁴⁷. Evaluating `rhTest` in the kernel is out of reach even at small
  levels: one mesh point already exceeds the 8 GB memory limit.
- `rhTest` is not proved monotone in k. What is proved is that a box passes at every level above
  an explicit one.
- The Π⁰₁ sentence is exactly as hard as RH. Its value is that RH becomes a statement about one
  computable Boolean function, on definitions that are fixed in the code.

A second Π⁰₁ form came out of the monotonicity ladder (W800): RH ⇔ every `monoTest γ a b n` passes
(`rh_iff_monoTest`), for rational γ, a, b and natural n. It needs no level function. Its tests
compare rational approximations of abs(ξ)² at two rational points. No instance is evaluated, and
there is no reason to expect that evaluating one is feasible.

### 6.1 Tile certificates (Conjecture B)

A second way to prove instances `rhTest n k = true`, at small levels: cover the box by tiles, and
on each tile certify a lower bound for |(s−1)ζ(s)| from one Taylor expansion (`CertSys`,
W756–W763). These runs are **proved instances** with **measured** costs.

| Wave | Kernel-checked | Kernel calls | Time | Peak memory |
|---|---|---|---|---|
| W758 | boxes 0–14, one at a time | | 96 s (box 0) to 1,629 s (box 14) per box | 4.3 GB |
| W759 | boxes 15–22 | 60,061 for boxes 0–22 | about 10.4 h for boxes 0–22 | 4.63 GB |

The W758 and W759 modules were removed from the build on 2026-11-16 (about 8.4 GB of build output): W760 proves
the same band bounds, with the same constants, for boxes 0–31, and nothing else used them. Their rows above are
historical measurements; the modules remain in the git history.
| W760 | boxes 0–31 again, with shared expansions | 4,222 | about 70 min | 4.40 GB |
| W762 | one strip at distance 1/256 from the line, up to height 101: boxes 32–97 | 11,072 | 4.24 h | 4.90 GB |
| W763 | a second strip at distance 1/1024: boxes 98–101 | 14,672 | 6.07 h | 5.42 GB |

Fits: time ≈ 0.83·T^2.12 seconds at distance 1/256 (above height 20) and ≈ 0.67·T^2.22 at
distance 1/1024. At the same height the closer strip costs 34 % more time. Leaves per zero up to
height 100: 40.2 at distance 1/256, 46.7 at 1/1024 (both kernel-checked), 57.2 at 1/4096 (search
only).

Caveats. The exponents are at **fixed distance** from the line, while box n needs distance
1/(2n+2), which shrinks: the strip at 1/256 can serve boxes up to 127 only. Three distances are
too few to state a law. Beyond a height of about 130 the Euler–Maclaurin tail needs one more
correction term, which is not built. Peak memory is at 5.42 GB against a cap of 8 GB that is kept
on purpose.

### 6.2 Where the two conjectures of the thesis stand

The thesis document (kept outside the repository) frames two conjectures.

- **Conjecture A: the level function is tame.** Under RH the level exists as data (W740) and a
  closed-form level function gives the Π⁰₁ sentence (W754). Lower bounds for ξ at fixed distance
  from the line are proved under RH (W742–W744). As the distance tends to 0 there is only a
  finite-height result (W745–W746). **Open** beyond that.
- **Conjecture B: cheap certificates exist.** In target form this is `PolyB`: every box has a
  certificate of polynomial size. `PolyB ⇒ RH` is proved. Caution (audit, 2026-11-15): in Lean,
  `PolyB S size` is a schema over a certificate system and a size function. For a degenerate
  size (for example size 0) it is equivalent to RH, so "stronger than RH" only has a meaning for
  one fixed system and size, which are not yet named. The conjecture is meant for the tile
  system with size = number of tiles; it should be stated as one named proposition. The only
  evidence is the table above.
  **Open.**

---

## 7. The sign-change programme

Started on 2026-11-12, on the owner's view that understanding the sign changes of Ξ is the way
towards a general argument, where tile certificates remain computation box by box. It is a
programme of reformulations and structural theorems. It is not progress on RH itself. One caveat
was recorded at the start: the de Bruijn–Newman constant is ≥ 0 (Rodgers–Tao), so any argument of
this kind has no slack to spare.

| Step | Content | Status |
|---|---|---|
| L1–L3 (PureReal W290–W292) | the logarithm is forced by order | proved, no axioms |
| SV1–SV4 (PureReal W293–W296) | finite sign-variation calculus | proved, no axioms |
| W764 | the deficit: zeros counted minus sign changes located. RH ⇔ the deficit is 0 at every height | reformulation, conditional on `GoodHeights`. `GoodHeights` contains the simplicity of all zeros, which is open and not known to follow from RH; if some zero is multiple, the equivalence is vacuous |
| W765–W766 | bridge "sign changes ≤ zeros"; first sample: 20 sign changes = 20 zeros with abs(Im s) ≤ 51.5 (ten above the axis), deficit 0 | proved (one instance; it says nothing new about zeros) |
| R1 (W767) | Rolle link: a sample of Ξ with V sign changes gives a sample of Ξ′ with V − 1 | proved |
| R2, R3 (W768–W770) | counting for ξ′: 19 exact zeros of ξ′ on the line with abs(Im s) ≤ 51.5 (`xid_zeros51`); the identity D′ + N = D + 1 + N′ between the deficits and counts of ξ and ξ′ (`ddeficit_eq`) | proved |
| R4 (W771–W772) | on the line, 2·Re ζ′/ζ(½+it) = log π − Re ψ(¼ + it/2) (`speiser_line_id`); it is ≤ −1/3 for t ≥ 100 (`speiser_sign`); both where ζ(½ + it) ≠ 0 | proved. The true threshold, near 6.29, is not proved |
| R5 (W773–W774) | box theorems: under sign conditions on the boundary, N′ = N (`speiser_box`, Re F′/F < 0 on the boundary) and N′ = N + 1 (`rolle_box`, F′/F pointing outwards) | proved (tools) |
| W775–W780 | the conditions hold at height 51.5, from 37 certified expansions: N′ = 21 for ξ′ | proved. Deficit of ξ′ at that stage: 2 |
| W781–W782 | functional equation for ζ′/ζ and a sign in the strip | proved (tools) |
| W783–W785 (move 1) | a list of located zeros as long as the count is the complete list (`zero_listed`, `simple_all`); one more certified sign of Ξ′ just below 51.5 gives 21 sign changes (`xid_full_515`) | proved. Deficit of ξ′ at 51.5: 0. All 21 zeros of ξ′ in the rectangle are on the line and simple (`xid_online_515`, `xid_simple_515`) |
| W786–W799 (move 2) | monotonicity ladder. Tools: strip principle, far-right sign, growth bounds. Reformulations: RH ⇔ the modulus of ξ never decreases to the right of the line ⇔ the same with a rate ⇔ Re(ξ′·conj ξ) ≥ 0 right of the line (`rh_iff_mono`, `rh_iff_monoS`, `rh_iff_sign`). Under RH every zero of ξ′ is on the line (`rh_xid_online`) | proved tools, three reformulations, consequences of RH (sections 5 and 10) |
| W804–W805 (move 6b, criterion) | if Re(ξ′·conj ξ) ≥ 0 on ½ ≤ Re s ≤ 5/2 within a window of heights, every zero of ξ in the window is on the line (`sw_online`); the same from convexity of abs(ξ)² in Re s on the window (`conv_online`). No count is used | criteria with a hypothesis; no instance yet |
| W800–W803 (moves 6d, 6a) | RH as a Π⁰₁ sentence over rational tuples (`rh_iff_monoTest`). Under RH: the Laguerre inequality on the line (`rh_laguerre`, `rh_laguerre_t`), simple zeros of ξ′ where ξ ≠ 0 (`rh_xidd_apart`), and no two zeros of Ξ′ at the ends of a fine grid on which Ξ stays apart from 0 (`rh_xid_not_two`) | a reformulation and consequences of RH |
| R6 | Speiser's theorem: RH ⇔ ζ′ has no zero with 0 < Re s < ½ | **one direction, in part** (W798–W799): RH ⇒ ζ′(s) ≠ 0 for 0 < Re s < ½ and height ≥ 12 (`rh_speiser12`, conditional). Not done: the heights below 12, and the converse (deferred) |

What the rest of R6 still needs: ζ and ζ′/ζ for Re s ≤ 0 (the tower defines ζ only on Re s > 0,
and ξ everywhere); a left edge at Re s = −1; heights at which the horizontal edges behave ("good
heights", Levinson–Montgomery); indentation around zeros on the line; and for the converse an
input of Hadamard type. The tower has no Hadamard product and no partial-fraction formula for ξ′/ξ.
The direction proved in W798–W799 needs none of this. It works at one point at a time, from the
sign of Re ξ′/ξ to the left of the line and the formula that links ξ′/ξ with ζ′/ζ (`xi_logd`,
W776).

The deficit of ξ′ at height 51.5, before and after W785. W780 counted 21 zeros of ξ′ in the
rectangle, and the Rolle sample located 19 of them on the line, so the deficit was 2. Rolle's
theorem puts one zero of Ξ′ between the tenth zero of Ξ (49.77) and the eleventh (52.97). In
floating point it is at height 50.84, below the top edge 51.5. The Rolle sample could not see it,
because the eleventh zero is outside the rectangle. W785 certifies one more sign instead. At the
top edge, Ξ(51.5) ≥ 1/(10²¹ + 1) (from the certified boxes of W581) and Im ξ′/ξ ≥ 1/64 (a side
condition already proved in W780). On the line Ξ′ is −½·Im(ξ′/ξ)·Ξ, so Ξ′(51.5) < 0, and by
uniform continuity Ξ′ < 0 at a rational height t₁ just below 51.5. Adding t₁ and −t₁ to the sample
gives 22 points and 21 sign changes (`xid_full_515`). A list as long as the count is complete
(W783), so every zero of ξ′ in the rectangle is on the line (`xid_online_515`) and simple
(`xid_simple_515`). This is the first complete instance of the Rolle picture: 20 zeros of ξ and 21
zeros of ξ′, all on the line, interlaced. It is a statement about one rectangle. That all zeros of
ξ′ lie on the line is a consequence of RH (`rh_xid_online`, W799). Without RH it is not proved
beyond this rectangle.

How the two halves fit. Rolle's theorem works on the line: between two zeros of Ξ it puts a zero
of Ξ′. The monotonicity ladder works off the line: under RH the modulus of ξ grows to the right of
the line, with a rate, so ξ′ has no zero there. The count between two consecutive zeros of Ξ
comes from the Laguerre inequality Ξ′² − ΞΞ″ ≥ Ξ²/192, which under RH is proved for every real t
(W801–W802, move 6a). It says that Ξ′/Ξ decreases where Ξ ≠ 0. In Lean this is used on a grid and
without dividing by Ξ: Ξ′ cannot vanish at both ends of a fine grid on which Ξ stays apart from 0
(`rh_xid_not_two`, W803). With Rolle this gives one zero of Ξ′ between consecutive zeros of Ξ, in
a grid form. All of this is conditional on RH.

---

## 8. The axiom-free tower

Goal set on 2026-11-07: finish the axiom-free tower up to the verified height, then build the
thesis on those definitions.

**Height 15: done.** The port of the height-15 proof is complete (6,261 declarations in 230 modules,
plus 70 certificate modules).

**Height 308: done (2026-11-16).** `PureReal.C.rh_upto_308T` and `PureReal.C.count_exact_W308`
(module `CRH308308`, H298, guards `Audit/PureRealWave345`) are the axiom-free counterparts of
`Cx.rh_upto_308T` and `Cx.count_exact_W308`: every zero of ξ with −95 ≤ Re s ≤ 96 and height at most
308 has Re s = ½, and there are exactly 286 of them counting conjugates. Every declaration they use
is guarded "does not depend on any axioms".

How it was done (2026-11-16, rows H251–H346 of `PureReal/README.md`):

| Part | Rows | Content |
|---|---|---|
| Riemann–Siegel chain (stage 5) | H251–H269 | theta integrand, rotation, identity theorem, theta functional equation, Γ steps, series, terms, tail, disks, certificate checker |
| Turing chain (stage 6) | H300–H346 | derivative of log, sides, Γ factor, moments, sandwich, certificates, far term, theta integral, theta at 344 |
| Zero lists and located zeros | H270–H279 | zero lists to 50, 100, 200, 235 and 308, located zeros to 100, 235 and in the window 308–344 |
| Riemann–Siegel certificates | H297 | 132 modules `PRSH*` (heights in [235, 344]), about 70 kernel calls each, 165–281 s and 2.4 GB per module, 7 h serial |
| Assembly | H280–H296, H298 | tables, the 286 key rows in 13 blocks, Turing's method at 308/344, the exact count, RH to 308 |

The list of remaining work came from the proof database (`lean/scripts/proofdb`): the closure of
the two Constructive theorems, matched by name against the pure tower. Two agents ported the two
chains in parallel; every module was compiled under the shared lock and checked by `#print axioms`
before it was committed.

**The one exception to the 8 GB rule.** The final module must load about 5.8 GB of compiled
certificates (the Euler–Maclaurin pieces of the sides 2.8 GB, the ζ boxes, the Riemann–Siegel
certificates). Loading them needs more than 9 GB of address space, so `CRH308308` was compiled
under `ulimit -v 10500000` with the owner's approval of 2026-11-16. Its resident memory peaked at
3.6 GB. Every other module of the tower compiles under the 8 GB cap. A smaller footprint would need
more compact certificate families or Lean's module system.

Statement changes against the Constructive tower, all of form only: counts are integers of the pure
type `Z` instead of `Int`; certificate checks are propositions decided by the kernel instead of
Boolean equations; lists are read with `lGet`/`dkGet` (`List.getD` uses `propext`); one Stirling
certificate squares five times instead of four (the kernel stack overflows beyond about 400–600
Taylor steps).

## 9. Assessment

### 9.1 In proportion

Backlund verified RH by hand up to height 200 in 1914 (79 zeros), Hutchinson up to 300 in 1925
(138 zeros), Titchmarsh 1,041 zeros in 1936. Numerical verification today reaches height 3·10¹²
(Platt and Trudgian, 2021). The formal height 308 is small as a computation. Its value is the
level of certainty: no floating point, no trusted external program, no axiom of choice, every step
checked by the kernel.

On the theory side the tower contains the classical results up to Selberg (1942) and the
de la Vallée Poussin zero-free region. It does not contain the Vinogradov–Korobov region, zero
density estimates, or the proportions of Levinson and Conrey.

### 9.2 Strengths

- One formal statement of RH, with every equivalent form proved against that same definition.
- Every headline theorem has an axiom guard, and the build is clean.
- A per-height recipe exists (sign certificates, then Turing's method), with measured costs.
- Constants are explicit throughout: Turing's bound, the zero-free region, Selberg's theorem.
- The memory cap of 8 GB per process has been kept. It has repeatedly forced better proofs
  (shared expansions cut the tile runs from 10.4 hours to 70 minutes).

### 9.3 Gaps and risks

| # | Gap | Why it matters |
|---|---|---|
| 1 | No line of work is a route to RH. Finite heights never reach a universal statement. The Π⁰₁ form, the deficit form, the monotonicity and sign forms and Speiser are equivalent to RH. `PolyB` is at least as strong | this is the honest ceiling. Statements about progress must say so |
| 2 | The prefix n ≤ 302 holds by proof, at levels far too large to run. `rhTest` cannot be evaluated in the kernel, and its monotonicity in k is not proved | the "halting search" is a definition one reasons about. It is not a program one runs |
| 3 | Tile cost grows like T^2.1 to T^2.2 at fixed distance, and the target needs shrinking distance. Peak memory is 5.42 GB of 8 GB. The covers reach height 105, and beyond about 130 a new correction term is needed | Conjecture B has no supporting law, only three data points |
| 4 | The measured cost exponent of a Riemann–Siegel sign certificate is 0.74, above the expected 0.5, and unexplained | affects any plan for more height |
| 5 | `GoodHeights` assumes located simple zeros at every height, so it contains the simple-zero conjecture, which is open and not implied by RH | the deficit reformulation is conditional on something open, and vacuous if some zero is multiple |
| 6 | Closed on 2026-11-13: `simple_308` (W784) | no longer a gap |
| 7 | Speiser's theorem (R6) is half open. One direction is proved for height ≥ 12 (`rh_speiser12`, W799). The heights below 12 are not covered. The converse needs ζ on Re s ≤ 0 and an input of Hadamard type | the sign-change programme still has no closing theorem |
| 8 | Closed on 2026-11-16: the axiom-free port reaches height 308 (`C.rh_upto_308T`, `C.count_exact_W308`, H298). One exception to the 8 GB rule: the final module needs more than 9 GB of address space to load its imports and was compiled under a 10.5 GB cap (resident 3.6 GB) | no longer a gap; the exception stays recorded |
| 9 | Documentation drift: `rh_routes.md` describes the Rocq development; `lean/README.md` opens with the older framing (a mathlib-based second check of the Rocq results); three older `RiemannHypothesis` definitions exist in mathlib-based directories | a reader can pick up the wrong statement or the wrong status |
| 10 | Partly closed. The tower now has a maximum principle on rectangles, a Phragmén–Lindelöf principle and a three-lines theorem for vertical strips (W786–W788). It still has no Hadamard product, no partial-fraction formula for ξ′/ξ and no Harnack inequality | each is a tool a future argument is likely to need. In move 2 the three-lines theorem with a rate took the place of a Harnack inequality. The missing partial-fraction formula is the reason why RH up to height 308 gives no instance of the monotonicity or sign forms (section 10, move 6c) |
| 11 | Closed on 2026-11-15 (W808): `rh_iff_xi_online` states that `RiemannHypothesis` (lower bounds of (s−1)ζ(s) off the line) is equivalent to `XiOnLine`, "every zero of ξ has Re s = ½". The audit had found that this link existed only inside proofs | no longer a gap |

### 9.4 What would change the assessment

Only an unconditional proof of a universal statement: RH in any of its equivalent forms, or a new
partial result such as a wider zero-free region or a larger proportion of zeros on the line. No
such result is in sight in this repository. More height, more instances of the Π⁰₁ sentence, more
tile runs, deficit 0 at one more height, or one more equivalent form do not change it. They are worth doing for other
reasons, which section 10 states case by case.

---

## 10. Next moves

Working rules that shape the plan: one Lean build at a time on the machine; 8 GB of real memory
per process; a commit only after a full build with no errors; certificate files are generated,
then checked in the kernel.

Status on 2026-11-13: the owner chose moves 1 and 2. Both are done. Move 6 is new: four proposals
that build on move 2. Status on 2026-11-14: the owner chose move 0 and the follow-ups 6d and 6a;
all three are done. Moves 3, 4 and 5 and the follow-ups 6b and 6c are as they were.

### Move 0. Housekeeping (done, 2026-11-14)

The plan, as written on 2026-11-13:

- **`PZH*` family.** 200 generated files under `lean/TDLean/PureReal/` were untracked, yet every
  full build compiled them, because the lakefile builds by directory. Add the audit guards and a
  README row (H250), generate the missing member for height 51.5, and commit them with their
  generator `lean/scripts/genzh_pure.py`.
- Add `__pycache__/` to `.gitignore`.
- Bring the progress section of `PLAN308.md` up to H249.
- Commit this note, its pointers, and `lean/scripts/axiom_census.py`. Done with the update of
  2026-11-13.

Cost: hours. Done on 2026-11-14 as PureReal H250: the 201 `PZH*` modules (the member at 51.5
came from an older certificate format and needed a two-line change of the generator), the guard
file `PureRealWave297` (one guard per height, `zeta_half`, no axioms), a README row, the
generator, the `PLAN308.md` progress through H250, and `__pycache__/` in `.gitignore`.

### Move 1. Close the two open ends (done, W783–W785)

**Tool (W783, `CxCountFull`).** `wind_ge` (W580) says that a rectangle holds at most as many
located zeros as its winding count. W783 proves the case of equality. If n located zeros are
pairwise apart and the count is n, then every zero in the rectangle is equal to one of them
(`zero_listed`), and one positive lower bound for the derivative holds at every zero of the
rectangle (`simple_all`). No equality of real numbers is decided. The index of the listed zero is
found by a finite search at a fixed precision.

**1a. All zeros of ξ′ up to height 51.5 are on the line (W785).** W780 counted 21 zeros of ξ′ in
the rectangle and located 19. One more certified sign, Ξ′ < 0 at a rational height just below
51.5, gives the two missing sign changes (section 7). Results: `xid_full_515` (21 sign changes
for a count of 21, so the deficit is 0), `xid_online_515` (every zero of ξ′ with −1 ≤ Re s ≤ 2
and height at most 51.5 has Re s = ½), `xid_simple_515` (all 21 are simple). No new certificate
family was needed. Label: proved, finite height. It is the first complete instance of the Rolle
picture: 20 zeros of ξ and 21 zeros of ξ′, all on the line, interlaced.

**1b. `simple_308` (W784).** From the exact count 286 (W739) and the 286 located zeros:
`zeros_listed_308` (every zero of ξ up to height 308 is a listed zero), `zeros_window_308` (its
height lies in one of the 286 certified windows), `simple_308` (one positive rational q with
abs(ξ′) ≥ q at every zero). The module checks in about 20 seconds. Label: proved, finite height.

Not done: the optional Rolle box at height 100. The certificate at 51.5 took about 3,000 kernel
calls, 65 minutes and 4.88 GB, so expect a few hours.

### Move 2. The monotonicity ladder (done, W786–W799)

**Goal (reached).** Proved in the Constructive tower:

- `rh_mono`: RH ⇒ for every rational c > 0 and every s with Re s ≥ (1+c)/2, |ξ(s − c)| ≤ |ξ(s)|;
- the converse `mono_rh`, hence `rh_iff_mono`;
- three consequences of RH: Re ξ′/ξ ≥ 0 to the right of the line, with a rate (`rh_sign`,
  `rh_sign_bd`); every zero of ξ′ is on the line (`rh_xid_online`); ζ′(s) ≠ 0 for 0 < Re s < ½
  and height at least 12 (`rh_speiser12`), which is one direction of Speiser's theorem;
- beyond the plan: the sign statement gives monotonicity back (`sign_mono`), so RH has two more
  equivalent forms, `rh_iff_sign` and `rh_iff_monoS`.

None of the equivalent statements is proved. RH stays open.

In words: at a fixed height, moving a point horizontally towards the critical line never increases
|ξ|. The point s − c is closer to the line than s exactly when Re s ≥ (1+c)/2, and by the
functional equation |ξ| depends only on the height and on the distance from the line.

**Why this move.**

1. It is the structural statement the sign-change programme has been circling. On the line Ξ
   changes sign; off the line |ξ| never turns back. The statement mentions no zeros, no counting,
   no `GoodHeights` and no level function. It is one inequality between two values of ξ. If an
   instance fails, a finite computation shows it. So `rh_iff_mono` is a form of RH of Π⁰₁ type,
   and unlike the one in section 6 it needs no level function. One step is not written down in
   Lean: `XiMono` speaks about all complex points, and the restriction to rational points, which
   makes it a Π⁰₁ sentence in the strict sense, was added later (move 6d, W800).
2. It supplies the half of the ξ′ picture that Rolle cannot. Rolle puts zeros of ξ′ on the line,
   between zeros of ξ. Monotonicity excludes zeros of ξ′ off the line, under RH.
3. It reaches one direction of Speiser's theorem without ζ on Re s ≤ 0, which is what blocks the
   rest of R6.
4. Its first two steps are unconditional and reusable: a maximum principle for strips, and the
   sign of Re ξ′/ξ far to the right.
5. The textbook proof uses the Hadamard product, which the tower lacks. The route below avoids it.

**Label.** `rh_iff_mono`, `rh_iff_monoS` and `rh_iff_sign` are reformulations. The rest are
consequences of RH and unconditional tools. The equivalences are classical (Sondow and Dumitrescu
2010; for ζ, Matiyasevich, Saidak and Zvengrowski 2014; the sign criterion is attributed to
Hinkkanen, see Lagarias 1999). No novelty is claimed, and none of it is progress on RH itself. The
outlines below were written as a plan, before the work, and are kept as written. **The table
"Steps and status" names the Lean theorems for each step.** The paragraph after it says where the
formal route differs from the plan.

**Outline: RH gives monotonicity (step M3, formalised: `rh_mono`, W796).** Fix c > 0, put
a = (1+c)/2, take X ≥ c + 8, and let R(s) = ξ(s − c)/ξ(s) on the strip a ≤ Re s ≤ X.

1. *Left edge.* If Re s = a then s − c = 1 − s̄, so ξ(s − c) is the complex conjugate of ξ(s),
   and |R(s)| = 1.
2. *Right edge.* If Re s = X then |ξ(s − c)| ≤ |ξ(s)| with no hypothesis, because Re ξ′/ξ ≥ 0 on
   the segment from s − c to s (step M2, proved: `xi_far_mono`).
3. *Inside.* Under RH, ξ has no zero in the strip, so R is holomorphic there. `xi_sharpUnifRH`
   (W744) bounds 1/|ξ| by a constant times a power of the height times exp(π·height/4). With any
   upper bound for ξ of the same kind this gives |R(s)| ≤ exp(A·|Im s| + B). The constants A and B
   come out of the proof of RH, but the conclusion does not depend on them (step M3a, proved:
   `xi_strip_upE`, `xi_low_RHE`).
4. *Strip principle (step M1, proved: `strip_pl`).* A holomorphic function on a vertical strip
   that is at most 1 in modulus on both edges, and at most exp(A·|Im s| + B) inside, is at most 1
   inside. So |R| ≤ 1.

**Outline: step M1 (formalised, W786–W788).** The proof has two stages.

1. *Maximum modulus on a rectangle* (`max_mod_rect`). Let F be holomorphic on a closed rectangle
   with |F|² ≤ Y on the four sides. Cauchy's estimate (`cauchy_est_holo`, W421) for the powers
   F²ⁿ at an interior point p gives (|F(p)|²)ⁿ ≤ c·Yⁿ with c independent of n. A comparison of
   powers removes the constant: xⁿ ≤ c·Yⁿ for every n ≥ 1 gives x ≤ Y (`plRoot`). Interior points
   with rational coordinates approximate every point of the rectangle.
2. *Strip principle* (`strip_pl`). Apply the maximum principle to F(z)·exp(εz²) on the rectangle
   of half-height T + 1. Its modulus squared is |F|²·exp(2ε(x² − y²)). On the horizontal sides
   the Gaussian factor beats the growth exp(A·k + B) once T is large. On the vertical sides it is
   at most exp(2εM²), with M a bound for |Re z| on the strip. So |F(p)|² ≤ exp(2ε(M² + m²)) at a
   point p of height at most m, for every ε = 1/(N+1), and the comparison of powers gives
   |F(p)|² ≤ 1.

The three-lines theorem (`strip_three`) is the strip principle for F(z)·exp(κ(z − a)): bounds 1
on the left line and exp(−2κ(X − a)) on the right line give exp(−2κ(Re z − a)) inside, for |F|².
No logarithm and no case distinction is used anywhere. The plan had proposed Cauchy's formula for
F(z)ⁿ·exp((z − p)²/W²) on rectangles of growing height, the method of `lind_core` (W423). The
two-stage route is simpler and gives the maximum principle as a separate theorem.

**Outline: monotonicity gives RH (step M4, formalised: `mono_rh`, W792–W793).** Suppose
ξ(s₀) = 0 with Re s₀ > ½. The inequality at s = s₀, for every c between 0 and 2·Re s₀ − 1, makes
ξ vanish on a whole horizontal segment. By the identity theorem (`ident_disc`, W586) ξ vanishes
on a disc. Repeating the step along a chain of discs reaches a point with Re s = 2, where ξ is
not zero (`mono_xi_nozero`). So ξ has no exact zero to the right of the line. The formal
statement of RH asks for more, an explicit lower bound at each point. `rh_of_nozero` (W792)
supplies it: on a square with a known lower bound at its centre and no exact zero, the modulus
has a computed lower bound on the whole square (`holo_alt`, W443, which rests on the constructive
Hurwitz theorem). The squares are walked from Re s = 5/2 to the left, and the bound found on one
square is the centre bound of the next. The walk is finite. It uses no bar induction and no
choice.

**Steps and status (2026-11-13).**

| Step | Statement | Status | Lean |
|---|---|---|---|
| M1 | maximum modulus on a rectangle; strip principle; three-lines theorem | **proved**, unconditional tools | `max_mod_rect` (W786), `strip_pl` (W787), `strip_three` (W788) |
| M2 | Re ξ′/ξ ≥ 1/10 (derivative in w = s/2) for Re s ≥ 8, with no hypothesis; on that half-plane the modulus of ξ increases to the right, with an exponential rate | **proved**, unconditional | `xi_far_sign` (W794), `xi_far_mono`, `xi_far_mono_strict` (W795) |
| M3a | growth of ξ on strips at every height: an upper bound; a lower bound on Re s ≥ 2; under RH a lower bound right of the line | **proved**: two unconditional tools and one consequence of RH | `xi_strip_upE` (W789), `xi_strip_right_lowE` (W790), `xi_low_RHE` (W791) |
| M3 | `rh_mono`: RH ⇒ monotonicity, also in a strict form with a rate | **proved**, consequences of RH | `rh_mono`, `rh_monoS` (W796) |
| M4 | the converse: monotonicity ⇒ RH | **proved**, one direction of the reformulation | `rh_of_nozero` (W792), `mono_rh` (W793) |
| M3 + M4 | `rh_iff_mono` | **proved**, reformulation | `rh_iff_mono` (W796) |
| M5 | RH ⇒ Re ξ′/ξ ≥ 0 right of the line, strict with an explicit bound; hence every zero of ξ′ is on the line | **proved**, consequences of RH | `mono_sign`, `monoS_sign_bd`, `monoS_xid_online` (W797); `rh_sign`, `rh_sign_bd`, `rh_xid_online` (W799) |
| M6 | RH ⇒ ζ′(s) ≠ 0 for 0 < Re s < ½ and height ≥ 12 | **proved**, consequence of RH | `speiser12_of_sign` (W798), `rh_speiser12` (W799) |
| beyond the plan | the sign statement gives monotonicity back, so RH ⇔ `XiMono` ⇔ `XiMonoS` ⇔ `XiSign` | **proved**, reformulations | `sign_mono`, `rh_iff_sign`, `rh_iff_monoS` (W799) |

The formal statements, in the coordinate w = s/2, where the critical line is Re w = ¼:

- `XiMono` (`CxMonoDef.lean`): for every rational γ > 0 and every w with Re w ≥ ¼ + γ/2,
  |ξ(w − γ)|² ≤ |ξ(w)|².
- `XiMonoS` (`CxMonoSDef.lean`): the same on ¼ + γ/2 ≤ Re w ≤ X, with a factor. For rational
  γ > 0, X ≥ 4 + γ, and κ with 2κ·(X − ¼ − γ/2) ≤ γ/5:
  exp(2κ·(Re w − ¼ − γ/2))·|ξ(w − γ)|² ≤ |ξ(w)|².
- `XiSign` (`CxMonoSDef.lean`): Re(ξ′(w)·conj ξ(w)) ≥ 0 for every w with Re w ≥ ¼. Here ξ′ is
  the derivative in w.

The four statements RH, `XiMono`, `XiMonoS` and `XiSign` are proved equivalent. None of them is
proved.

**Where the formal route differs from the plan.**

- *M1.* See the outline above: a maximum principle first, then the strip principle from it.
- *M2.* The proved margin is 0.1024, from Re ψ(w) ≥ 1.254 for Re w ≥ 4, log π ≤ 1.145 and
  abs(Re ζ′/ζ(s)) ≤ 0.0033 for Re s ≥ 8. The theorem states 1/10.
- *M3a.* The upper bound comes from the integral that defines ξ, as planned: on a strip the
  modulus of ξ is at most a polynomial in the height. It is then weakened to exp(4k + B), because
  exponential type is all that the strip principle needs. The lower bound on Re s ≥ 2 uses
  Stirling's formula in absolute form and the Dirichlet series.
- *M3.* As planned, with three details. The strip principle is stated for functions on the whole
  plane, so the quotient ξ(z − γ)/ξ(z) is taken at the point with its real part clamped to the
  strip. Its growth is exp(11k + B) at height k, from `xi_strip_upE` and `xi_low_RHE`. On the
  left line its modulus is exactly 1, by the functional equation; on the right line the bound
  comes from `xi_far_mono_strict`, with the rate exp(γ/5).
- *M5.* The plan asked for a Harnack-type inequality. The three-lines theorem with a rate took
  its place: the strict gain on the far right (M2) gives a gain at every point of the strip,
  which is `XiMonoS`. Forward difference quotients of |ξ|² along a horizontal line then bound its
  derivative from below (`R.ms_deriv_ge`). This gives
  c·(Re w − ¼)·|ξ(w)|² ≤ Re(ξ′(w)·conj ξ(w)), with c = 2/(20b + 95) and b a natural number that
  bounds Re w. Nothing is divided by ξ. A zero of ξ′ to the right of the line would give
  |ξ(w)|² ≤ 0 by this bound, so ξ(w) = 0, which is excluded. To the left the functional equation
  gives ξ′(½ − w) = −ξ′(w). The equality Re w = ¼ follows from the two exclusions; no comparison
  of real numbers is decided.
- *M6.* As planned. By `xi_logd`, ξ′/ξ(w) = 1/w + 1/(w − ½) − log π + ψ(w) + 2·ζ′/ζ(2w). For
  0 < Re w ≤ ¼ and |Im w| ≥ 6: Re ξ′/ξ(w) ≤ 0 (the sign statement, reflected), Re 1/w ≥ 0,
  Re 1/(w − ½) ≥ −1/72, log π ≤ 1.145 and Re ψ(w) ≥ 1.64 − 1/3. So 2·Re ζ′/ζ(2w) ≤ −7/50, and
  ζ′(2w) = 0 is impossible. RH is used twice: for the sign, and for a lower bound of |ξ| to the
  left of the line, where the quotient ξ′/ξ is formed. The bound for ψ is the reason for the
  height 12. Nothing about ζ on Re s ≤ 0 is needed.
- *The cycle (not in the plan).* `sign_mono` proves monotonicity from the sign statement. Under
  `XiSign` the function t ↦ |ξ(t + iy)|² has a non-negative derivative for t ≥ ¼, so it never
  decreases there, and the functional equation mirrors a point on the left of the line to the
  right. Whether the point w − γ is left or right of the line is not decidable. The proof does
  not decide it: the goal is an inequality between real numbers, and such an inequality may be
  proved by contradiction (`R.le_of_not_lt`).

**Cost.** Fourteen waves (W786–W799): ten for M1, M2, M3a and M4, three for M3, M5 and M6, and
one for the statements under RH and the equivalences. The estimate was 10 to 15 waves. In all, 23
modules with 4,510 lines and 300 guarded names, written by hand. Move 2 has no generated
certificates.

**Checkpoints.** All reached: M1 and M2, `rh_mono`, `rh_iff_mono`, M5, M6.

**What move 2 does not give.**

- None of the four equivalent statements is proved. RH stays open.
- No instance next to the line. Without a hypothesis, the sign and the monotonicity are proved
  only for Re s ≥ 8.
- RH up to height 308 does not give the sign or the monotonicity up to any height. A strip is
  unbounded, so the strip argument needs the absence of zeros at every height. The classical way
  from finitely many verified zeros to the sign goes through the partial-fraction formula for
  ξ′/ξ, which the tower lacks (move 6c).
- Under RH the zeros of ξ′ are on the line. That they are simple where ξ ≠ 0, and the count
  between consecutive zeros of Ξ in a grid form, came later (move 6a, W801–W803).
- Speiser's theorem: the heights below 12 and the converse are missing.
- `XiMono` as a Π⁰₁ sentence over rational points came later (move 6d, W800).

### Move 3. Resume the axiom-free port to height 308 (done, 2026-11-16)

Done: `PureReal.C.rh_upto_308T` and `C.count_exact_W308` (H298), see section 8. The plan below is kept
as written.

- Why: it is the standing goal of 2026-11-07, it is half done, and it is the only move whose
  result is unconditional and at the strictest foundation level.
- Order: stage 5 (Riemann–Siegel chain) → stage 6 (theoretical Turing chain) → the rest of stage
  4 → zero lists → the Riemann–Siegel certificate family → assembly. Before generating the
  132-module certificate family, measure one certificate.
- Exit: `PureReal.C.count_exact_W308` and `PureReal.C.rh_upto_308T` with "does not depend on any
  axioms".
- Cost: about 2,730 declarations, a little under half the size of the whole height-15 port, plus
  tens of hours of kernel time for certificates. The earlier pace was rows H146 to H249 in three
  days.
- Constraint: it shares the single build slot with every other move. It ran before as a second
  agent with a shared compile lock.

### Move 4. One more measurement for Conjecture B (optional)

A kernel-checked strip at distance 1/4096 would turn the third data point (57.2 leaves per zero,
search only) into a checked one and give time and memory at a third distance. Expect more than the
6 hours of W763. Label: measurement. It cannot support the conjecture by itself. It can refute the
hope that cost is flat in the distance.

### Move 5. Deferred

- **Speiser's converse (the rest of R6).** Needs ζ on Re s ≤ 0, good heights, indentation and an
  input of Hadamard type. The cost is comparable to the Turing chain (about 100 waves). Step M6
  of move 2 proved the other direction, for height at least 12, at a fraction of that
  (W798–W799).
- **More height.** The recipe exists. The cost of the counting part grows like T²·log T, and a
  Riemann–Siegel certificate near height 1000 takes about 11 minutes of kernel time. Nothing
  structural is learned.
- **Deeper classical theory** (Vinogradov–Korobov, zero density, Levinson's one third). Real
  additions to the formal library, each a long project, none a route to RH.
- **Jensen polynomials and the Pólya criterion.** They would fit the sign-variation calculus
  (SV1–SV4). Not evaluated for this note.

### Move 6. Follow-ups to the ladder (6a, 6d, 6e done; 6b stopped; 6c proposed)

Four follow-ups that build on move 2. None is a route to RH. They were written as sketches on
paper on 2026-11-13. The owner chose 6d and 6a on 2026-11-14, and both are Lean theorems now; each
has a status paragraph below its sketch. 6b and 6c are still sketches and wait for the owner's
decision.

**6a. The Laguerre inequality on the line, under RH.** Label: consequence of RH. Cost: a few
waves.

- *Statement.* Under RH, Ξ′(t)² − Ξ(t)·Ξ″(t) ≥ c·Ξ(t)² for every real t, with an explicit
  constant c > 0. Without the constant this is classical: it is Laguerre's inequality for the
  Laguerre–Pólya class, to which Ξ belongs under RH.
- *Sketch.* The function Re(ξ′·conj ξ) is 0 on the critical line, by the functional equation. At
  distance x to the right of the line it is at least c·x·|ξ|² (`rh_sign_bd`). So its derivative
  across the line is at least c·|ξ|² on the line. This derivative is Re(ξ″·conj ξ) + |ξ′|². On
  the line ξ and ξ″ are real and ξ′ is purely imaginary, so it equals Ξ′² − Ξ·Ξ″.
- *What it gives.* Where Ξ(t) ≠ 0, the derivative of Ξ′/Ξ is at most −c. So Ξ′/Ξ decreases
  strictly between two consecutive zeros of Ξ, and Ξ′ has only one zero there (Rolle gives at
  least one), a simple one. With `rh_xid_online` this completes the Rolle picture under RH: all
  zeros of ξ′ are on the line, exactly one between two consecutive zeros of ξ, and no others
  except multiple zeros of ξ, if there are any.
- *Needs.* The second derivative of ξ near the line, and the tool `R.ms_deriv_ge` (W797) once
  more.
- *Status: done* (W801–W803). `rh_laguerre`: under RH, (1/48)·|ξ(w)|² ≤ Re(ξ″(w)·conj ξ(w)) +
  |ξ′(w)|² at every w = ¼ + iy. The formal route differs from the sketch in one point: the rate
  comes from `monoS_sign` with X = 5, which gives the constant 1/48 for ¼ ≤ Re w ≤ 4, and the
  modulus of ξ at the line is held fixed with `rh_mono`, so `R.ms_deriv_ge` applies with a
  constant. `rh_laguerre_t`: Ξ′(t)² − Ξ(t)·Ξ″(t) ≥ Ξ(t)²/192 for every real t, with
  Ξ″ = `RXdd` and its derivative relation `RXd_der` (W802). `rh_xidd_apart`: a zero of ξ′ on the
  line where |ξ|² ≥ 1/(k+1) has Re(ξ″·conj ξ) ≥ 1/(48(k+1)), so it is simple. `rh_xid_not_two`
  (W803): Ξ′ does not vanish at both ends of a fine grid on which Ξ ≥ 1/(m+1) (or ≤ −1/(m+1)).
  The proof walks along the grid with Ξ′ ≤ −jκh·Ξ and cancels the positive factor Ξ; it never
  divides by Ξ. The grid step is explicit. What is not formalised: the statement between grid
  points, and "consecutive zeros" as such.

**6b. The sign criterion on one window of heights, as a certificate.** Label: proved instance,
with a measured cost. Cost: a few waves for the theorem; the kernel time is not known.

- *Statement.* Take a window of heights T₁ ≤ Im s ≤ T₂. If Re(ξ′·conj ξ) ≥ 0 on the part of the
  window with ½ ≤ Re s ≤ 1, then every zero of ξ in the window is on the critical line.
- *Sketch.* The argument of `mono_rh` is local in the height. Let s₀ be a zero to the right of
  the line. The sign on the horizontal segment from the line to s₀ makes |ξ| non-decreasing
  along it, so ξ vanishes on the whole segment. The identity theorem excludes that. Zeros to the
  left are mirror images, and ξ has no zero with Re s ≥ 1.
- *The certificate.* Tiles, each with a certified expansion that gives the sign. Next to the line
  the sign cannot be read off directly, because Re(ξ′·conj ξ) is 0 on the line. There the
  certificate would show instead that its derivative across the line, Re(ξ″·conj ξ) + |ξ′|², is
  positive on a thin strip around the line. Near a simple zero on the line this is safe, because
  |ξ′|² is the main term there.
- *What would be different.* The tile certificates of section 6.1 stay at a positive distance
  from the line, and the method of section 4.1 counts all zeros from height 0 up to the top of
  the window. This certificate would cover the line itself and would need no count.
  *Correction (2026-11-14):* this comparison missed the theta-model route. RH up to heights 15,
  22 and 29 (W280–W286, W564–W566) already covers the line without a count: tiles bound ξ from
  below on a box, and each zero sits in a small hole centred on the line where ξ is shown
  injective (`HoleCert`, `inj_line`), so the hole holds one zero and it is on the line. So the
  kind of result 6b aimed at exists; a 6b certificate would be a second way to close a hole.
- *Expectation.* Turing's method should stay far cheaper: it works on the line, and this
  certificate covers an area. The result would be a second, independent proof of RH on one short
  window, and one measurement. It would say nothing above the window.
- *Status: in progress (stopped after W807; see the last item below).* The owner chose 6b on 2026-11-14.
  - Proved (W804–W805): `XiSignW y₁ y₂` (the sign on ¼ ≤ Re w ≤ 5/4, y₁ ≤ Im w ≤ y₂) gives
    `sw_online`: every zero of ξ in the window has Re w = ¼. `XiConvW y₁ y₂` (Re(ξ″·conj ξ) +
    |ξ′|² ≥ 0 there, that is, |ξ(x + iy)|² convex in x) gives `XiSignW` (`conv_sign`), because
    Re(ξ′·conj ξ) = 0 on the line. The argument of `mono_rh` localises: the sign is needed only on
    a short segment left of a zero, and the chain of discs to Re w ≥ 1 needs no hypothesis
    (`chain_of_seg`). No count of zeros is used.
  - Measured in floating point (not a proof), for the window 10 ≤ Im s ≤ 20, which contains the
    first zero: the convexity expression is positive on the whole region, with relative margin at
    least 0.17. The tower cannot yet enclose it, because ξ″ needs ψ′ (the second derivative of
    Γ), which the tower lacks.
  - The design for the certificate. Away from the zeros on the line, exclude zeros directly with
    tiles that give |G(2w)| ≥ 1/(K+1) for G(s) = (s − 1)ζ(s) (the tile machinery of W757–W780).
    Around each zero on the line (one, ρ₁, in this window) take a small box that starts on the
    line. Inside it, |ξ′|² − |ξ″|·|ξ| ≥ 0 suffices, with ξ″ bounded only by a Cauchy estimate from
    sup |ξ| on a circle. In floating point a box of half-width 0.02 to 0.04 (in w) and a circle
    of radius 0.2 to 0.3 leave 40 to 70 % of |ξ′|² as margin. A zero in a tile contradicts the
    tile. A zero in the box with Re w > ¼ contradicts convexity in the box (the criterion
    localises to boxes that start on the line).
  - Still to do, in about four to six waves plus kernel time: (1) the box form of the criterion,
    and the cover of the window by tiles and the box; (2) the bounds in the box: |ξ′| from below
    (W777 for G′, `psi_shift_far` for ψ, a bound for |Γ|), and |ξ| and the Cauchy bound for ξ″
    from above; (3) a generator for the tiles and the box; (4) the kernel run and its cost; (5)
    the instance: every zero of ξ with 10 ≤ Im s ≤ 20 is on the critical line, by a method that
    uses no count. The expectation is unchanged: Turing's method stays cheaper; the value is an
    independent proof on one window, and one measurement.
  - Revised on 2026-11-14, after the correction above. The cheapest instance reuses the
    theta-model cover of RH up to 15 (tiles and the hole at ρ₁) and replaces only the hole
    argument: convexity on the right half of the hole instead of injectivity. It needs bounds for
    ξ′ and ξ″ in the hole from the polynomial model, through the Taylor series of K(ξ − P) that
    `HoleCert` already uses for `FE_lip`, and a box form of the criterion. Estimate: two or three
    waves, little kernel time. The result would be a second proof of the part of RH up to height
    15 that concerns ρ₁, by a different hole argument. Paused: waits for the owner's decision.
  - Outcome on 2026-11-14 (the owner chose to finish 6b this way). Proved as tools: W806
    (`hole_conv_line`: convexity on the right half of a ball (in the norm |Re| + |Im|) centred on the line puts every zero
    of the disc on the line; `conv_of_bounds`), W807 (`cauchy_step`, the models of ξ′ and ξ″ from
    a hole certificate, the check `holeConvChk`, `HoleCert.conv_line`). **The instance at ρ₁ fails
    the check.** The polynomial bounds are good (on the hole, ‖P′‖ ≥ 2.68·10⁻³, ‖P‖ ≤ 3.6·10⁻⁵,
    ‖P″‖ ≤ 6.5·10⁻³), but the model error is about 10⁻⁵ (scale K = 48000; the theta run allows
    at most about 8·10⁴), and the tower's Cauchy estimate loses a factor of about 24 per
    derivative (`deriv_err_pt`; the Taylor coefficients use (m+1)ⁿ on a disc of radius
    3/(m+1)). The resulting error for ξ′, about 8·10⁻³, exceeds ‖ξ′‖. With optimal Cauchy
    constants the check would pass with a margin of about 8. Finishing would need sharper Cauchy
    or Taylor bounds (one or two waves) or a more precise theta run. 6b is stopped here; the owner
    chose the port next.

**6c. A partial-fraction formula for ξ′/ξ.** Label: unconditional tool. Cost: large.

- *Aim.* Re ξ′/ξ(s) as the sum of Re 1/(s − ρ) over the zeros ρ of ξ, in a form that the tower
  can state and prove.
- *What it would give.* RH up to height T ⇒ the sign statement, and with it the monotonicity,
  for heights up to T − ½, with no hypothesis. The reason: a zero on the line contributes a
  positive term at every point to the right of the line. A pair of zeros ρ and 1 − ρ̄ off the
  line contributes a non-negative amount at every point whose height differs from the height of
  ρ by at least ½. With T = 308 this would give the first instances of the new forms next to the
  line.
- *Obstacle.* The classical formula is a sum over all zeros. Above the verified height the zeros
  are not located, and the tower has no enumeration of them. A formula with a contour integral in
  place of the sum (of Poisson–Jensen type; the tools of W718–W735 work on discs) may avoid this.
  It is not worked out.

**6d. The monotonicity form as a Π⁰₁ sentence.** Label: reformulation. Cost: one or two waves.

- *Aim.* RH ⇔ a statement of the form "for all rational γ > 0, all rational points w with
  Re w ≥ ¼ + γ/2 and all n, a decidable inequality between two rational numbers holds".
- *Sketch.* A real number of the tower is a sequence of rational approximations, and x ≤ y means
  xₙ ≤ yₙ + 2/(n+1) for every n. So at a rational point the inequality of `XiMono` already has
  this form. Rational points are dense and ξ is uniformly continuous on bounded sets, so the
  rational points suffice.
- *What it gives.* A second Π⁰₁ form of RH in the strict sense, with no level function (the form
  of section 6 needs the function `kbX`). Like the first one it is exactly as hard as RH, and
  there is no reason to expect that its instances can be evaluated in the kernel.
- *Status: done* (W800). `XiMonoQ` is `XiMono` at rational points; `mono_of_monoQ` shows that
  they suffice. A point w is approximated by the rational points (x_K + 1/(K+1)) +
  (y_K + 1/(K+1))i, where x_K and y_K are approximants of Re w and Im w. Their real part stays
  above ¼ + γ/2, so no comparison of reals is decided. The uniform continuity of |ξ|² on balls
  comes from `Xi_ucs` and `normSq_lip`. `monoTest γ a b n` is the Boolean test, and
  `rh_iff_monoTest`: RH ⇔ every test passes.

**6e. Θ, the supremum of the real parts of the zeros, as a lower Dedekind cut.** Label:
reformulation (RH ⇔ Θ ≤ ½), plus proved instances (Θ₃₀₈ = ½ with no axioms; a two-sided bracket
for every Θ_T). Cost: three or four waves for parts (a)–(c); part (d) is optional and larger.
Sketched on 2026-11-16 at the owner's request.
*Status (2026-11-16):* (a) done (W809, `CxThetaCut`: `ZCut`, `zcut_down`, `zcut_open`, `zcut_quarter`,
`rh_iff_zcut`, all with `[propext, Quot.sound]`); (b) done (`C.theta308_cut` in `CRH308308`, no axioms);
(c) done (W810, `CxThetaBracket`: `theta_bracket`, ½ ≤ Θ_{2T} ≤ 1 − δ(2T) for T ≥ 8, both sides unconditional,
`[propext, Quot.sound]`; δ(20) ≈ 2^−1311). (d) done (W811–W814): `zcut_sigma01`, the cut is Σ⁰₁ — q is in it
exactly when some finite certificate passes a computable Bool check (Hurwitz dichotomy on a window, reached by a
chain of rational centres from ξ(½) = ½) — and `rh_iff_zcert`: RH ⇔ no certificate to the right of the line passes,
a Π⁰₁ form. The certificates exist but cannot be run in practice (their rates grow like an iterated tower).
Also done (W815, `CxThetaLog`): the upper side with the width W(T) of `zero_free_unc`, `theta_bracket_log`:
½ ≤ Θ_{2T} ≤ 1 − max(W(2T), δ(2T)). W(T) has the c/log T shape, but its constant (den of nδ(2^482 + 2)) is so
large that it beats δ(2T) only far above height 2^482; at every computable height δ(2T) is the better bound.
*Axiom-free port (2026-11-17, PureReal H347–H368 and H380–H388):* the counterparts with no axioms at all of
`rh_iff_zcut`, `theta_bracket`, `zcut_sigma01` and `rh_iff_zcert`, plus `C.rh_iff_xi_online` (RH ⇔ every zero
of ξ is on the line) for a literal transcription of the RH definition (`C.RiemannHypothesis`, H348). Two
differences from the Constructive tower: the direction "every zero on the line ⇒ RH" is re-proved through the
Hurwitz dichotomy rather than ported (`C.xi_low_at`, H368); and the checker `zcertChk` with its budget
functions is declared `noncomputable` in the pure tower, because Lean's code generator would otherwise evaluate
e^{N+1} — the kernel terms and statements are the same explicit Bool functions. The log-width bracket (W815)
is not ported; it would need the W297 zero-free region in the pure tower (about 1,100 declarations). Two corrections to the sketch: the cut is defined with an explicit rational margin
(q + 1/(k+1) ≤ Re w), since the tower's strict order is data, not a proposition; and the upper side of (c)
comes out with the fixed width δ(T) of the zero-free rectangle (`nδ`, `wden_apart`), not with c/log T, which
would need the zeros of ξ converted to zeros of ζ first.

- *Why cuts.* Neither tower uses Dedekind cuts: a real is a sequence of rationals with an explicit
  rate. Θ = sup{Re ρ : ζ(ρ) = 0, 0 < Re ρ < 1} is the natural quantity behind RH, but it is not such
  a sequence: nobody can compute its rational approximations, because that would decide RH. What
  can be stated honestly is one side of it, the rationals below it. That is a lower Dedekind cut (a
  "lower real"): it needs no choice, no excluded middle and no knowledge of where the zeros are.
- *Definitions.* In the coordinate s (Re s = 2 Re w), for a rational q:
  - L(q) :⇔ there is a w with ξ(w) = 0 and q < Re s;
  - L_T(q) :⇔ the same with |Im s| ≤ T (for the box of the height theorems: w in `rW308` when
    T = 308).
  These are the lower cuts of Θ and of the truncated Θ_T. RH is about the upper side: "Θ ≤ ½"
  means ¬L(q) for every rational q > ½.
- *(a) Θ is a lower real, and RH ⇔ Θ ≤ ½* (Constructive tower). The cut is
  - downward closed: L(q) and q′ < q give L(q′);
  - open: L(q) gives L(q′) for a rational q′ > q, by a rational between q and Re s;
  - inhabited: L(q) for every q < ½, by ρ₁ (`rho15`, a zero with Re s = ½);
  - bounded: ¬L(1) (sketch only: not stated as a theorem for the untruncated `ZCut`; it follows from
    `theta_bracket` at the height of the zero), since ξ has no zero with Re s ≥ 1: `zero_free_unc` (W297) gives Re s < 1 for
    every zero of ζ with Re s ≤ 2, the Dirichlet series excludes Re s > 2, and the link between
    zeros of ξ and of ζ (`xi_zero_of_zeta1` and its converse) carries this over.
  The equivalence goes through `rh_iff_xi_online` (W808). If every zero has Re s = ½, a zero with
  Re s > q > ½ is impossible. Conversely, if ¬L(q) for all q > ½, a zero w with Re s > ½ gives a
  rational q in between, so L(q), a contradiction; a zero with Re s < ½ is excluded by its mirror
  image 1 − s̄ (`sw_refl`). So Re s = ½ follows from two negative statements, as in W808.
  Nothing is decided about reals, so no choice and no excluded middle are used.
- *(b) Θ₃₀₈ = ½ with no axioms* (PureReal). L₃₀₈(q) ⇔ q < ½ for every rational q. "⇐" holds by
  ρ₁ (`C.rho15_zero`, height 14.13). "⇒" holds by `C.rh_upto_308T`: every zero in the box has
  Re s = ½. So the lower cut of Θ₃₀₈ is the decidable cut of the rational ½. In words: up to height
  308, the supremum of the real parts of the zeros exists as an exact real, and it is ½. This
  restates the result of 2026-11-16 as a value; it adds no new zero information.
- *(c) A two-sided bracket for every T* (Constructive). Sketch (superseded; the proved form is `theta_bracket`,
  ½ ≤ Θ_{2T} ≤ 1 − δ(2T) for T ≥ 8, see the status above). For T ≥ 15: ½ ≤ Θ_T ≤ 1 − c/log T. The
  lower side holds by ρ₁; with Hardy's theorem (`hardy_inf`) it also holds above any height. The
  upper side is the unconditional zero-free region (`zero_free_unc`, W297; its explicit width is
  1/(K·bitlength(2T + 10)) with fixed constants, i.e. c/log T), read as a
  bound on the cut: ¬L_T(q) for every q > 1 − c/log T. Both sides are proved theorems; the gap
  between them is exactly RH below height T.
- *(d) Optional: L(q) is semi-decidable (Σ⁰₁).* Sketch (superseded; the proved route is the Hurwitz-certificate
  one of W811–W814, see the status above). L(q) ⇔ some rational rectangle with Re s > q has
  a non-zero winding number of ξ around its boundary. "⇐" exists in the towers: a winding
  certificate gives a located zero (`ZPt`, `CZPtGen308`). "⇒" needs a rectangle around a given
  zero whose boundary keeps ξ apart from 0. Constructively that means choosing one of several
  radii, which works because the zeros in a disc are finitely many (Jensen) and the comparisons are
  only approximate. This part explains why every form of RH found so far is Π⁰₁: "Θ ≤ ½" is the
  negation of a Σ⁰₁ statement. It costs several waves.
- *What it does not give.* Cuts add no computational content: membership of a rational in the cut
  of a value of ζ can be confirmed but not refuted in general, so the kernel cannot evaluate it the
  way it evaluates the certificates. Equality of cuts must be pointwise (↔), as for the existing
  reals; set equality would bring in `propext` and function extensionality.
- *Related, not proposed.* The de Bruijn–Newman constant Λ is also one-sided (RH ⇔ Λ ≤ 0, and
  Λ ≥ 0 by Rodgers–Tao). It needs the heat flow of Ξ, which the towers do not have. The open item
  of `TDLean/Dual` (the Dedekind completion of `G∞`) is a separate use of cuts, with no bearing on
  RH.

### Move 7. Weil's positivity criterion (the precise form of the Hilbert–Pólya route; started 2026-11-17)

- *Why.* The naive Hilbert–Pólya statement ("a self-adjoint operator has the γ as spectrum") is a tautology:
  under RH the diagonal operator with entries γₙ does it. Its real content, in the form Connes works with, is
  Weil's criterion: **RH ⇔ W(f ∗ f̃) ≥ 0 for every test function f**, where W is the arithmetic side of the
  explicit formula and f̃(x) = conj f(−x). The `Spectral` area holds only vocabulary for this route (section on
  the audit); the analytic tower has most of the ingredients.
- *Stages.*
  1. **Weighted argument principle** (2–4 waves): on a rectangle with |ξ| ≥ c on the boundary,
     (1/2πi)∮ h·ξ′/ξ = Σ h(ρ) over the zeros inside, for h holomorphic near the rectangle. Generalises
     `wind1_exact` (h(z) = z, W605) through the factorisation of `CxDivZero`.
  2. **Test functions** (2–3 waves): f a fixed-degree spline supported in [−a, a], g = f ∗ f̃, and
     h = ĝ = |f̂|² on ℝ, entire, with explicit bounds |h(x+iy)| ≤ C·e^{a|y|}/(1+x²)².
  3. **The explicit formula over all zeros** (8–15 waves, the bulk): Σ_{|γ| ≤ T_k} h(γ) = W(g) + error → 0
     along good heights T_k. Needs horizontal bounds for ξ′/ξ (the Turing chain's sides), the functional
     equation (`logd_fe`), −ζ′/ζ = Σ Λ(n) n^{−s} right of the line, the Γ term (digamma), and N(T) to control the
     zeros. No Hadamard product is needed.
  4. **RH ⇒ positivity** (1 wave): under RH every γ is real, so h(γ) = |f̂(γ)|² ≥ 0 and W(f ∗ f̃) ≥ 0.
  5. **Positivity ⇒ RH** (2–5 waves, harder): for a zero off the line, construct f with W(f ∗ f̃) < 0.
- *Labels.* Stage 3 is an unconditional theorem (the Weil explicit formula). Stages 4–5 together are a
  reformulation of RH; RH stays open. A by-product: a measured truncated Weil form from the 286 certified
  zeros below 308 (evidence only).
- *Status (2026-11-17):* stage 1 done (W816, `windh_exact`); stage 2 mostly done (W817–W821: the test weight
  h = |f̂|² for the hat function, its decay, the residue of e^{cz}/z⁴, the rectangle FTC); still open in stage 2: the
  line integral and contour shift giving ∫ h(x+i)e^{ixu} dx = 2π g(u)e^u (about 2–3 waves; done: W822–W825); stage 3
  planned (9–13 waves, all ingredients named; done: W860–W873).
- *Status update (2026-11-17):* stage 2 done (W822–W825: contour shift, the two sign cases, `spline_ft`). **Stage 3
  done (W860–W873): Weil's explicit formula for the test weight, unconditional** — `weil_explicit`: along good
  heights the weighted contour integral of ξ′/ξ converges to 2i·WArith, WArith = wPole + wLogPi + wPsi − 2·(prime
  sum), with wPole = π(h(i/2) + h(−i/2)) by residues, the prime side a finite sum over n ≤ 7, and the zero side
  Σ h(γ) for any certified zero list (`zerosW_pi`). Stage 4 (RH ⇒ Re W ≥ 0) and stage 5 open; the certified value of
  wPsi is in progress (move 10). (Done since: stage 4 at W879, wPsi at W906; stage 5 is still open.)
  *Stage 4 plan (2026-11-17, route M):* the zeros of ξ are not data and not known to be simple, so instead use
  the roots of a polynomial model P of ξ on each rectangle — data by the constructive FTA, counted by Rouché
  (#inside = winding number of ξ), and under RH all within δ of the line (RH ⇒ |ξ| ≥ c_δ off the line). Then
  ∮ tfW·P′/P = 2πi·Σ tfW(roots) with Re tfW ≥ −Bδ near the line, the model error is controlled by |ξ| ≥ c on the
  boundary, and δ → 0 gives Re W(g) ≥ 0. About 9–11 waves; the global polynomial model of ξ is the main cost.
  *Stage 4 done (W874–W879, 2026-11-17):* `rh_weil_nonneg : RiemannHypothesis → 0 ≤ Re WArith` for the test weight
  h = |f̂|² of the hat function. Route: under RH |ξ| is bounded below off the line (`rh_xi_off`); a polynomial model
  of ξ (`xi_modelW`) gives one list of root readings that represents ∮ F·ξ′/ξ for every weight (`box_xi`); under RH
  every reading is near the line where Re tfW ≥ −1/(k+1) (`rh_read_pos`); the number of readings is bounded
  independently of the model accuracy (`count_le`), so Im ∮ ≥ 0 (`rh_windW_pos`) and the limit of `weil_explicit`
  gives the result. A consequence of RH, one direction of Weil's criterion for one test function. Open: stage 5 (the
  converse). **The digamma term is certified** (W890–W906): ψ(1) = −γ, the Weierstrass series, contour residues for
  each term, the closed form wPsi = (2π/3)(S − γ) − (3π/8)ζ(4,¼) + (π/2)ζ(3,¼) + (π/8)G, and `wPsi_in'`: wPsi ∈
  [−2.449750581138950, −2.449750581138549]. With the prime terms (W881), log π and the pole term, every term of
  W(g) for the test weight now has a certified value.
  *Units.* In Lean the arithmetic sides `WArith`, `gWArith A`, `qG2`, `qG3` (and `qSh` of move 16) are π times the
  classical Weil functional W(g) (resp. q) defined by Σ h(γ) = W(g): `WArith = π·W(g)` (by `zerosW_pi`). Signs and
  positivity are unaffected.
  **First move-10 rung (W907):** `WArith_in`: Re WArith (= π·W(g)) ∈ [0.001061508662758, 0.001061508668759],
  Im WArith = 0, and `weil_pos_hat`: Weil's functional is positive at g = f ∗ f̃ (f the hat function),
  unconditionally. By `weil_explicit` and `zerosW_pi`, at every good height where the zeros in the rectangle are given
  as a certified list (separated, count = winding number), π·Σ h(γ) over that list is within C/(n′+1) of WArith;
  such lists exist where the zeros are simple (proved to height 308, open in general). The margin (about 10⁻³) is
  dominated by the first zero pair.
  A proved instance of the positivity RH predicts — one test function, not a family; RH stays open.
  **Second rung, a family (W908–W921, 2026-11-18):** spectral test weights (z⁴H = c₀ + Σ c_j(e^{iλ_j z} + e^{−iλ_j z}),
  covering translates, dilates and combinations of the hat) with the whole arithmetic side redone for any admissible
  weight; the cross entry W₁ (weight cos z·h) certified, and **`weil_gram2`**: Weil's form is positive definite on
  span{hat, hat(x−1)} (both eigenvalues W₀ ± W₁ ≥ 8.1·10⁻⁴), by a kernel-checked interval certificate. Arithmetic
  side. **Meaning and third rung (W922–W930):** the explicit formula for every admissible weight (`gweil_explicit`)
  and linearity in the weight, so for F = c₀·hat + c₁·hat(·−1) the weight of F∗F̃ has arithmetic side
  qG2 ≥ 8.1·10⁻⁴(c₀²+c₁²), and at good heights π·Σ H_F(γ) over a certified zero list (separated, count = winding
  number; available where the zeros in the rectangle are simple) is within C/(n′+1) of it (`weil_gram2_meaning`,
  `weil_gram2_zeros`); the
  same for span{hat, hat(x−½), hat(x−1)} with bound 5·10⁻⁴(c₀²+c₁²+c₂²) (`weil_gram3_meaning`). Unconditional proved
  instances of Weil positivity on finite-dimensional test spaces; RH needs it on all test functions, so RH stays open.
  W931–W933 close the identification: the spectral weights equal the hat weight, cos z and cos(z/2) times it at every
  point (no apartness from 0 needed), and the zero side of both certificates is stated with the weight written out.

### Move 8. The quasi-RH ladder Q(σ) (started 2026-11-17)

- *Aim.* One family of statements Q(σ), σ rational in [½, 1), with every quasi-RH language as a rung and the
  rungs proved equivalent at each σ (classically all are "Θ ≤ σ"; at σ = ½ each is RH):
  - zeros: no rational above σ in the cut `ZCut` (W809; Σ⁰₁ by W814 for any q);
  - zero-free half-plane: `ZeroFreeHalfPlaneU σ` (already general);
  - primes: `PNTPowerSaving θ` for every θ > σ (already general; `ps_zfhp` is the bridge to zero-free);
  - Möbius: `MertensBound θ C` for every θ > σ (`zfh_mertens` general; only `mertensHalf_zfhp` is fixed at ½);
  - size of 1/ζ: 1/ζ ≪ t^ε on Re s ≥ σ + ε (`zeta_epsX`, general);
  - monotonicity: |ξ| non-decreasing under rational shifts to the right on Re s ≥ σ (`XiMono` is fixed at ½);
  - certificates: no zero certificate to the right of σ passes (`zcertChk`).
- *What the foundations add.* Each rung is a one-sided real (an exponent as a Dedekind cut); the bridges are
  constructive maps between witnesses, so constants pass between languages; the rungs differ in logical form
  (Π⁰₁ for the zero rung, Π⁰₂ for the growth rungs) and the bridges show they coincide anyway.
- *Stages.* (1) definitions at general σ for the monotonicity and certificate rungs (1 wave); (2) generalise
  `mertensHalf_zfhp` and close the loop Mertens ⇔ zero-free ⇔ ψ ⇔ 1/ζ-size ⇔ Θ ≤ σ for every σ (2–4 waves);
  (3) monotone on Re ≥ σ ⇒ Θ ≤ σ (1 wave; the converse needs the partial-fraction formula, 6c); (4) the
  quantitative transfer maps as functions between witness data (1–2 waves); (5) the unconditional anchors (Θ ≤ 1,
  Θ_T ≤ 1 − δ(T), the √log error terms) recorded on the ladder; (6) optionally the axiom-free port.
- *Label.* A map between approaches: it does not move σ; Θ < 1 stays open.
- *Status (2026-11-17): done* (W830–W835, 63 declarations, `[propext, Quot.sound]`). `QLadder σ`: at every rational
  σ ∈ [½, 1) the rungs are equivalent — uniform and pointwise zero-free half-plane, no exact zeros, Θ ≤ σ, no passing
  certificate, M(x) = O(x^θ) and ψ(x) = x + O(x^θ) for every θ > σ, 1/ζ ≪ T^ε on θ ≤ Re s ≤ 2 for every θ > σ; `MonoFrom σ` implies
  them (the converse needs the partial-fraction formula, 6c); `qladder_half_iff_rh`. Not done: data-valued transfer
  maps (the bridges are Prop-level ∃-witnesses), and stage (5): the unconditional anchors are not recorded on the
  ladder in Lean (`ThetaLe` is only proved from hypotheses).

### Move 9. The spectral-gap bridge to group theory (started 2026-11-17)

- *Idea.* For groups and graphs, "RH" is a spectral-gap statement, and the quasi-RH ladder has exact analogues
  whose rungs are partly proved: a (q+1)-regular graph satisfies RH for its Ihara zeta (poles on |u| = q^{−½})
  exactly when it is Ramanujan (every nontrivial adjacency eigenvalue has |λ| ≤ 2√q); a pole at |u| = q^{−σ}
  corresponds to an eigenvalue of size q^σ + q^{1−σ}, so "Θ ≤ σ" is a gap bound. Selberg's λ₁ ≥ 3/16 and
  Kim–Sarnak are proved rungs for hyperbolic surfaces; Lubotzky–Phillips–Sarnak Cayley graphs are proved
  Ramanujan. Finite groups and graphs are fully decidable, so here an RH-type statement can be proved outright,
  with no axioms, by kernel computation.
- *Ramanujan as a quadratic form.* To avoid eigenvalue existence, "Ramanujan" is stated as: for every rational
  vector v with Σv = 0, ‖Av‖² ≤ 4q‖v‖² (`Ram.Ramanujan`; classically equivalent to the real form by density). For a
  non-bipartite graph this is checked as positive semidefiniteness of M = c·J + 4qI − AᵀA for an integer c (the J
  term vanishes on Σv = 0), which has an exact rational certificate (fraction-free elimination with nonnegative
  pivots) that the kernel can check.
- *Stages.* (1, PureReal) finite graphs, regularity, the quadratic-form Ramanujan predicate, the LDLᵀ certificate
  checker and its soundness; (2, PureReal) certified instances: Paley graphs, Cayley graphs of small groups (A₅,
  PSL(2,7)) built from permutation generators; (3, Constructive) the Ihara zeta of a regular graph, the Ihara–Bass
  determinant formula, and RH for the Ihara zeta ⇔ Ramanujan, through the real roots of the characteristic
  polynomial of a symmetric matrix; (4) the σ-ladder for graphs (|λ| ≤ q^σ + q^{1−σ}); (5, optional) the ladder for
  Dirichlet characters, and the Hasse bound for elliptic curves.
- *Label.* Proved instances of RH-type statements for groups and graphs, and a common formal frame with the ζ
  ladder. Nothing new about ζ itself.
- *Status (2026-11-17):* stage 3 done in spectral form (W840–W844, 108 declarations, `[propext, Quot.sound]`): RH for
  the Ihara zeta ⇔ Ramanujan, factorwise and in product form, and the σ-ladder |λ| ≤ q^σ + q^{1−σ}; eigenvalues of
  symmetric matrices are real given an eigenvector. The Ihara zeta is *defined* by its spectral product; the
  non-backtracking-walk definition, the general Ihara–Bass identity and det = Π over eigenvalues are open (per-instance
  Ihara–Bass checks: W847) (no determinant
  theory in the Constructive tower). Stages 1–2 done in PureReal with no axioms (H400–H404, 128 declarations):
  `Ramanujan N q` as a quadratic form over rational vectors, an exact Bareiss checker `ramChk` with soundness, and
  certified instances — Paley graphs p = 13, 17, 29, 37 and a cubic Cayley graph of A₅ (60 vertices: every
  nontrivial eigenvalue |λ| ≤ 2√2). One kernel call costs about n³; n = 60 takes 30 s and 3.95 GB. PSL(2,7)
  (168 vertices) would need about 16 chunked calls and 6–7 MB of generated data (not built at that point; done:
  H405–H432, below).
  End to end (W845–W848): with the Ihara zeta defined by Hashimoto's Z⁻¹ = det(I − uB), the per-instance
  Ihara–Bass identity and the factorisation of χ_A are checked by the kernel, giving RH for the Ihara zeta of K₄
  (`k4_rh`) and of the 5-cycle (`c5_rh`, irrational eigenvalues; q = 1, a degenerate case). In Lean these
  instances say: every zero of the nontrivial factor of 1/Z (`k4NT`, …) has |u|² = 1/q; constructively a zero of
  the product need not be a zero of a factor. Laplace determinants limit this to small graphs;
  a Sturm checker and a general "χ_A = Π(x−λ) ⇒ Ihara factorisation" theorem are open. PSL(2,7) done (H405–H432,
  no axioms): a cubic Cayley graph on 168 vertices is Ramanujan, by 26 chained kernel checks (2,850 s, at most
  5.25 GB, about 9 MB of checkpoint data). W849–W852: with the Ihara zeta in its walk-count form (equivalent to the
  Euler product), 1/Z is certified by Newton identities from a trace recursion, with no determinant theory; RH for
  the Ihara zeta of K₃,₃, the Petersen graph and Paley 13 (`k33_rh`, `pet_rh`, `pal_rh`; each about the zeros of
  the named nontrivial factor, `k33NT`, `petNT`, `palNT`). Open: Hashimoto's
  determinant formula, and a formal link between the trace-certified spectrum and the quadratic-form predicate
  (the spectral theorem for symmetric matrices).
- *Next (started 2026-11-17): the moment link and the growth rung for graphs.* Iterating the quadratic-form bound
  gives |tr(A^k) − (q+1)^k| ≤ (n−1)(4q)^{k/2} with no eigenvectors; with a trace-certified spectrum this forces
  λ² ≤ 4q for every nontrivial λ (an explicit power where a violation would overtake the bound), joining the two
  tracks without the spectral theorem. The same bounds, through the non-backtracking recursion A₁ = A,
  A₂ = A² − (q+1)I, A_{m+1} = A·A_m − q·A_{m−1} and the tail correction for N_m, give the graph prime number theorem
  with RH-quality error, N_m = main term + O(n·q^{m/2}) — the growth rung of the graph ladder, for every certified
  Ramanujan graph (PSL(2,7) included) without computing a spectrum.
- *Status (2026-11-17):* proved with no axioms (PureReal H440–H446, H460–H469). Moments: for a certified Ramanujan
  graph, (q+1)^{2m} ≤ tr(A^{2m}) ≤ (q+1)^{2m} + (n−1)(4q)^m (`moment_even`); spectral link: a trace-certified spectrum
  then has λ² ≤ 4q for every nontrivial λ (`spectrum_ram`), with no spectral theorem. Walk matrices: (A_m)_{xy} counts
  non-backtracking walks (`nbA_walk`), A_m is a Chebyshev polynomial in A. **Growth rung for closed non-backtracking
  walks**: |tr A_k − (q+1)q^{k−1}| ≤ 2(n−1)(k+1)q^{⌈k/2⌉} for every k, by an energy identity for the Chebyshev
  recursion — instances for Paley 13/17/29/37, A₅ and PSL(2,7). Tail correction N_m = tr A_m − (q−1)Σ tr A_{m−2k}
  proved for every simple regular graph without loops (`tail_thm`; the earlier statement without the no-loop
  hypothesis is false, `tailConj_false`). **Prime-cycle form** (H447–H448): for the six certified graphs,
  |N_m − (q^m + q)| ≤ err(m) for even m and |N_m − (q^m + q²)| ≤ err(m) for odd m, with err(m) = O(n·m²·q^{m/2+1})
  explicit (recursive form) — the graph prime number theorem with square-root error, the counterpart of the open
  ζ rung ψ(x) = x + O(√x). (The classical main term is q^m plus a bounded correction; the stated main terms differ
  from it by a constant inside the error.)

### Move 10. A Weil-positivity ladder by finite certificates (planned 2026-11-17)

- *Idea.* Move 9 showed the template: one positive quadratic form, certified by an exact decidable check, drives the
  whole chain from spectral gap to prime counts with square-root error. For ζ the corresponding form is Weil's,
  W(f ∗ f̃) ≥ 0, and RH ⇔ positivity for all test functions. Take finitely many test functions f₁, …, f_k supported
  in [−a, a], form the Gram matrix W_ij = W(f_i ∗ f̃_j) with certified interval entries (Λ(n), digamma integrals,
  log π), and certify it positive semidefinite as `ramChk` certifies a graph.
- *What it gives.* Each passing certificate is a theorem: Weil's form is positive on that test space. As a grows,
  these rungs approach RH; small a is known unconditionally (Yoshida) and serves as a check. A new measure of
  progress in the currency a Hilbert–Pólya proof would need. RH stays open.
- *Needs.* Move 7 stages 2–3 (the explicit formula); an interval version of the PSD checker (move 9).
- *Order (owner's decision, 2026-11-17).* (1) finish move 7 stage 2; (2) move 7 stage 3; (3) move 10 certificates,
  starting in the small-support range; (4) in parallel: certified non-Ramanujan graphs as negative instances for
  testing any proposed RH mechanism on the graph side.
- *Status (2026-11-17):* item (4) done and the PSD side of (3) prepared, in PureReal with no axioms (H470–H474):
  certified non-Ramanujan graphs by decidable violating vectors (Q₃, two copies of K₄, a circulant C₂₀, a quartic
  Cayley graph of A₅), with a matched Ramanujan partner (same group and degree, other generators, `a5b_ram`); an
  interval PSD checker (`box_psd`, `box_psd_real`: every real matrix in a certified rational box is positive
  semidefinite on rational vectors); the closed-form error 2(n−1)(k+1)(1+(q−1)k)q^{⌈k/2⌉} for the graph prime-cycle
  theorem. Interval checker completed (H475–H477): per-entry radii in Gershgorin form and positivity on real
  vectors (`boxG_psd_realv`), worked on the 4×4 Hilbert matrix given only by 9-digit intervals. Item (1) done:
  move 7 stage 2 (W822–W825, `spline_ft`: ∫ h(x+i)e^{iu(x+i)} dx = 2π·g(u) for the cubic B-spline). Item (2), the
  explicit formula, in progress (done: W860–W873).
  Numeric plan for (3) done (H478–H479 and /home/dev/pureport/port308/weil/): `gram_psd_of_cert` packages the interval
  certificate for Gram matrices; a high-precision generator for Weil Gram matrices of hat translates (validated
  against the first 300–400 zeros to 10⁻⁸) finds every family tested positive definite (support A = ½ to 6, up to
  16 functions), with the smallest eigenvalue falling from about 10⁻⁴ to 6·10⁻⁸ as A grows; certificates pass when
  the entries are enclosed to about λmin/(2k), i.e. 7–10 correct decimals. A data-only demo certificate (A = 2,
  k = 8) passes in one kernel call; the enclosure of the true Weil entries stays a hypothesis until move 7 stage 3 (done since: W873; the
  entries are certified in W907–W933).


### Move 11. Weil positivity for all test functions of small support (planned 2026-11-18)

- *Idea.* Move 10 proves positivity on finite spans. Move 11 proves it on a whole space: P(a) := Re W(f ∗ f̃) ≥ 0
  for every f in a fixed class supported in [−a, a]. RH ⇔ P(a) for all a; small a is known (Yoshida; Connes–Consani
  for the archimedean range, where 2a < log 2 and no prime terms enter).
- *What it gives.* A frontier number a* (the cut of the a with P(a) proved, cf. the Θ cut of 6e) with a proved lower
  bound a* ≥ a₀, so progress becomes "push a* up"; RH ⇔ a* = ∞. The move-10 certificates (support reaching primes
  up to 19) act as probes ahead of the uniform result. RH stays open.
- *Plan (2026-11-18).* Class PLC(a): continuous piecewise-linear f with rational knots in [−a, a] (contains every
  move-10 family). Route: a dual certificate. Q(f) = (1/2π)∫|f̂|²Φ with Φ = Ω + (pole part) − 2Σ_{log n<2a} Λ(n)n^{−½}
  cos(t log n) + μ̂, μ any measure supported in |u| ≥ 2a (it pairs to zero with every admissible g); one interval check
  Φ ≥ ε on ℝ gives Q(f) ≥ ε‖f‖² for all f in the class. First rung P(1/5) with ε ≈ 0.04 (5 parameters), about 13–15
  waves; then the Σ⁰₁ cut a*_cert (certified lower bound for the frontier) and further rungs by generator.
  Numerics: λmin(a) = 0.46, 0.097, 0.0076, 1.3·10⁻³, 1.9·10⁻⁴, ≈10⁻⁶ at a = 0.1, 0.2, 0.3, log2/2, 0.4, 0.5 — positive
  where resolved, collapsing once primes enter; without the pole term the even sector is negative from a ≈ 0.1.
  Literature: Yoshida (1992) proves the archimedean range (a = log2/2) with f̂(±i/2) = 0; Connes–Consani (2021)
  semi-local trace formula, partly numerical; nothing in this range is formalised. RH stays open.
- *Status (2026-11-18): phase A DONE (W934–W950).* **`weil_pos_P15`**: for every continuous piecewise-linear f with
  rational knots in [−1/5, 1/5], (1/100)·∫|f̂|² ≤ 2·Re W(f∗f̃) (knots listed in increasing order, a
  normalisation); so Re W(f∗f̃) ≥ 0 on this whole infinite-dimensional class, unconditionally
  (`weil_nonneg_hat15` checks a concrete member). Route: |f̂|² ≥ 0 on ℝ (W934), the Paley–Wiener residue lemma (W935), the digamma terms on the line (W936), the dual-certificate form
  (W938), a reflective interval checker (W940–W941) and 3552 kernel-checked intervals (W943–W948, about 1¾ h).
  This range is classical (Yoshida); the proof here is the first formal one we know of. Next: phase B (the cut
  a*_cert ≥ 1/5) and higher rungs (1/4, 3/10, …, approaching log 2/2 where the primes enter) (done: W951–W994). RH stays open.
- *Status (2026-11-18): phase B DONE, rung 1/4 DONE (W951–W961).* The frontier cut `WCut` (Σ⁰₁, downward closed,
  sound with a uniform margin; completeness a conjecture) contains 1/5 and 1/4 (`weil_pos_P14`, margin 1/250,
  6560 kernel intervals, about 81 min). A faster checker (blocks, angle addition, grouping; 5.6–7.2×) is proved sound.
  Exponential atoms stall near a ≈ 0.27–0.28; oscillatory atoms reach 3/10 numerically (ε ≈ 0.0036 with 92 atoms);
  checker generation 3 (oscillatory atoms, period reduction) in progress (done: W962–W978). Proved frontier: a*_cert ≥ 1/4.
- *Status (2026-11-18): rung 3/10 DONE (W962–W978).* Oscillatory extension pairs, period-reduced block starts and a
  second-order slope checker (all proved sound); the cut `WCutX` over all certificate generations. `weil_pos_P310`:
  positivity on PWL(3/10) with margin 1/1000 (1694 kernel intervals, about 63 min). **Proved frontier: a*_cert ≥ 3/10.**
  Numerically a certificate exists at 693/2000, just below log 2/2 ≈ 0.3466 where the first prime enters (margin
  6·10⁻⁴, 127 atoms), at an estimated 20–25 h of kernel time — not run. RH stays open.
- *Scope decision (2026-11-18).* Under RH the margin is ≥ 0 at every a but tends to 0 faster than exponentially
  (functions of wider support can concentrate f̂ below the first zero γ₁ ≈ 14.13 and vanish at the first few zeros —
  the uncertainty principle), so certificate cost grows steeply and no finite rung approaches RH; a failure of RH would
  show as a negative margin at a support large enough to isolate an off-line zero (beyond any height checked so far).
  Plan: a cheaper checker, one rung past log 2/2 to handle the prime terms, then stop climbing; further effort toward
  RH belongs to the structural question of why the zero sum stays nonnegative for every a.
- *Status (2026-11-18): DONE as scoped (W979–W994).* Checker generation 4 on integer fixed-point arithmetic (6.4×
  faster per interval, proved sound), the prime term of n = 2 in the certificate (2a ≤ log 3), the cut `WCutY` over
  generations 1–4, and **`weil_pos_P720`: positivity on PWL(7/20), margin 10⁻⁴, past log 2/2 with the prime term**
  (8779 kernel intervals, about 2 h 38 min). **Proved frontier: a*_cert ≥ 7/20.** Numeric margins: 4.3·10⁻⁴ at 0.35,
  4.6·10⁻⁴ at 0.36, 1.6·10⁻⁴ at 0.38. The climb stops here, as decided. RH stays open.

### Move 12. RH where it is a theorem: curves over finite fields (started 2026-11-19)

- *Idea.* The zeta function of a curve over 𝔽_q is an Euler product over its closed points, and its RH is proved
  (Hasse for elliptic curves, Weil in general; elementary proofs by Manin and by Stepanov–Bombieri). Formalise the
  most elementary route in the tower as a worked example where the Euler product forces positivity, to compare with
  the Weil route for ζ (moves 7, 10, 11) and the graph side (move 9, where Ramanujan ⇔ RH for the Ihara zeta).
- *Status (2026-11-19): DONE (PureReal H480–H498, no axioms).* **`Hasse.hasse`**: for every odd prime p and all a, b
  with p ∤ 4a³ + 27b², (#E(𝔽_p) − p − 1)² ≤ 4p, with #E the literal point count; **`Hasse.hasse_rh`**: every zero of
  the zeta numerator 1 − a_pT + pT² has |T| = p^{−1/2} (stated for 1 − |a_p|T + pT²; the sign of a_p does not change
  the moduli of the roots). Manin's elementary proof on x-coordinates only (no group law,
  no gcd algorithm): the heights of the multiples satisfy the parallelogram law d₊ + d₋ = 2d + 2 (`Manin.step`), so
  they form a quadratic form n² + a_p n + p whose discriminant a_p² − 4p must be ≤ 0; the point count enters as one
  height, N + 1. *The comparison:* here positivity is free (a degree is ≥ 0) and the content is that the degree is a
  quadratic form; for ζ, Weil's form is a quadratic form fed by the primes, but no "degree" is known that makes it
  nonnegative for free — moves 10–11 certify it piece by piece. Rationality of Z(E,T) is not formalised. This is RH for
  curves, not for ζ; RH for ζ stays open.

### Move 13. A prime-by-prime ladder: the semi-local Weil form (started 2026-11-19)

- *Idea.* Weil's form splits by places, W = W_∞ + Σ_p W_p; a support-a rung of move 11 uses exactly the primes
  p ≤ e^{2a}. Measure positivity of the semi-local forms W_∞ + Σ_{p∈S} W_p as S grows: from which support the
  primes are needed (numerically W_∞ alone fails near a ≈ 0.37), and how much margin each prime contributes. First
  Lean target: a certified test function on which W_∞ alone is negative (the primes are necessary).
- *Status (2026-11-19):* numerics done (plan /home/dev/pureport/port308/move13_plan.md). On PWL(a), the archimedean
  part W_∞ alone fails from a ≈ 0.372 (odd sector); each prime power is needed soon after it enters the window
  (2: enters 0.347, needed ≈ 0.373; 3: 0.549 / ≈ 0.560; 4: 0.693 / ≈ 0.70; 5: 0.805 / ≈ 0.814); one prime alone
  (W_∞ + W₃) does not rescue; W_p is indefinite (it lowers the even ground state and lifts the odd one). A numerical
  shadow of the Euler product, not a mechanism. W1010 `primes_needed3`: a certified test function (support 3/2) where
  W_∞ ≤ −5 while W ≥ 10⁻³, so the primes are necessary there. W1011–W1015: the digamma term in closed form for every
  nonnegative-frequency spectral weight, and certified test functions showing W_∞ alone is not positive on PWL(2/5)
  (`arch_not_pos_25`), the prime 3 is needed on PWL(3/5) (`semi2_not_pos_35`) and the prime 5 on PWL(9/10)
  (`semi23_not_pos_910`). Negative statements about partial forms; positivity of the full form at those supports is
  numerical only. W1016–W1030 (owner's go-ahead): **`prime2_nec_suff_1950`** — on PWL(19/50), where only the prime 2
  is in the window, W = W_∞ + W₂ ≥ (1/20000)·π‖f‖² for every f, while W_∞ alone is ≤ −(1/100)·π‖f‖² for an explicit f:
  the prime 2 is necessary and sufficient on this class. The frontier cut now contains 19/50 (8717 kernel intervals,
  about 3 h; a regularised LP keeps certificates small). Move 13 done as planned. RH stays open.

### Move 14. Li's criterion: an indexing of RH with growing margins (started 2026-11-19)

- *Idea.* The infinite dimension splits into two infinities: at a fixed support the Weil form is finite-dimensional
  plus a controllable tail (move 11 handles it); the real obstruction is uniformity as the support grows, where margins
  vanish faster than exponentially. Li's coefficients λ_n (Keiper–Li: RH ⇔ λ_n ≥ 0 for all n) index RH differently:
  each instance is one number, and under RH λ_n grows like (n/2)·log n, so certificates get relatively easier. A
  second track, Jensen polynomials of Ξ (Pólya; Griffin–Ono–Rolen–Zagier for fixed degree), is kept for later.
- *Plan (2026-11-19, /home/dev/pureport/port308/move14_plan.md).* λ_n defined from the Taylor coefficients of ξ at
  s = 1 (coefficient of z^{n−1} in φ′/φ, φ(z) = ξ(1/(1−z)); no zeros, no log). Numerics (two independent routes agree
  to 10⁻⁴⁷): λ₁…λ₁₀₀₀ > 0, λ_n − ((n/2) log n + C₁n) stays in [−6.2, 9.2] — margins grow. The archimedean part of the
  Bombieri–Lagarias split is negative exactly for n = 1…7 (the counterpart of move 13). Li's test functions are not
  in the admissible class (poles at z = ±i/2, slow decay), so moves 10–13 say nothing about λ_n. Plan: L0–L2
  `li_pos_100` (λ₁…λ₁₀₀ > 0 by theta-moment certificates, ~6–8 waves, < 1 h kernel); L3 (∀n λ_n ≥ 0) ⇒ RH by a
  quantitative Pringsheim argument, no zeros needed (5–8 waves); L4 RH ⇒ λ_n ≥ 0 via a Li explicit formula and route M
  (8–12 waves, riskiest). Not new mathematics (Johansson certified n ≤ 100,000); no zero-free region beyond height 308.
- *Status (2026-11-19):* W1031–W1042 `li_pos_100`: the coefficients liL n defined from theta moments by the exact
  recursion are ≥ explicit positive rationals for 1 ≤ n ≤ 100 (moment certificates, an a-posteriori certificate for the
  recursion). W1043–W1050: the link is proved (`li_xi_ser`: ξ(1+u) = Σ xiA_j uʲ; `li_unique`: liL n is the coefficient of
  z^{n−1} in φ′/φ), so `li_pos_100` is about Li's λ_n; and **`li_rh`: (∀n ≥ 1, λ_n ≥ 0) → RH**, with no zeros and no
  Hadamard product (a reciprocal-series argument). **DONE (W1051–W1069): `rh_li_nonneg` (RH ⇒ λ_n ≥ 0) and
  `rh_iff_li : RiemannHypothesis ↔ ∀ n ≥ 1, 0 ≤ λ_n`** — Li's criterion in the tower. Route: order-k residues uniform in
  k (`ro_resid`), the Taylor series of ξ′/ξ at s = 1 (`lxd_li`, `li_match`), the pole term −2πi·λ_n (`lb_res`), and a
  Gaussian-damped symmetric contour (no zero counts) with route M under RH (`li_contour`, `li_small`). Together with
  `li_pos_100`, RH is now indexed by n with growing margins. A reformulation; RH stays open.

### Move 15. Jensen polynomials of Ξ (scoped 2026-11-19)

- *Setup (GORZ normalisation):* 8ξ(½ + z) = Σ γ(n) z^{2n}/n!, J^{d,n}(X) = Σ C(d,j) γ(n+j) X^j. Pólya: RH ⇔ every
  J^{d,n} is real-rooted ⇔ every J^{d,0} is real-rooted. Plan: /home/dev/pureport/port308/move15_plan.md.
- *Honest map:* Griffin–Ono–Rolen–Zagier (fixed d, all large n) covers the corner far from RH and contributes nothing
  toward it; RH needs all d at n = 0. Every J^{d,n} anyone could compute is already covered by "RH to height T ⇒
  d ≤ T²" (Chasse; Griffin–Ono–Rolen–Thorner–Tripp–Wagner). Unlike Li's coefficients, the margins shrink as d grows
  (≈ 0.63d digits of precision at n = 0). Known all-n families: d = 2 (Csordas–Norfolk–Varga 1986), d = 3
  (Dimitrov–Lucas 2011).
- *Numerics:* γ(0..130) two ways (agree to 10⁻⁶⁹); every J^{d,n} with d ≤ 20, n ≤ 50 and J^{d,0} with d ≤ 60 has d
  simple real roots.
- *Cheapest first theorem:* `jensen_rh : (∀ d ≥ 1, J^{d,0} real-rooted) → RH` (5–8 waves) — via positive coefficients,
  factorisation, monotonicity of |Q_d| in (Re z)², the Pólya limit and the existing `rh_iff_mono` (W799); then
  certificates for small d, and the Turán family d = 2 for all n (needs log-concavity of Φ(√s)). The converse (RH ⇒
  real-rooted) is 15–25 risky waves. All reformulations or instances; RH stays open.
- *Status (2026-11-19):* W1070–W1078: γ(n) in the tower, γ(n) > 0 for every n with an explicit lower bound (a moment
  recursion with a visibly nonnegative integrand), the Pólya limit with rate C/d, and **`jensen_rh : (∀ d ≥ 1, J^{d,0}
  hyperbolic) → RH`** through `mono_rh` (no zeros, no Hurwitz). W1079–W1081: `turan_ge2` — the Turán inequalities for
  n ≥ 2, **conditional** on a log-concavity hypothesis `JgLC`. Stall: near u = 0, log-concavity needs the exact
  identities Φ̃′(0) = Φ̃‴(0) = 0 from the theta functional equation (a single theta term is not log-concave there; the
  next term cancels it exactly), so no numeric certificate suffices; n = 1 needs the identity 4ψ′(1) + ψ(1) = −½.
  Owner chose to finish: W1082–W1097 — the exact theta identities (Σ(λ−¼)e^{−λ} = 1/8, Φ̃′(0) = Φ̃‴(0) = 0), the case
  n = 1, exact positivity of E_M and log-concavity (93 kernel cells), and **`turan_all : ∀ n ≥ 1, γ(n−1)γ(n+1) ≤ γ(n)²`**,
  unconditional — the tower's first proved infinite family on this track (Csordas–Norfolk–Varga 1986, formalised). Move
  15 done as planned (P0–P2, P4). It does not bear on RH, which stays open.

### Move 16. The structural question, scoped (memo 2026-11-20)

- *Question.* What object would make Weil's form a norm ‖Tf‖² with T built from arithmetic, not from the zeros?
  Memo: /home/dev/pureport/port308/move16_memo.md (literature, numerics E1–E8, labelled).
- *Answer from the literature:* none is known. Published work is small-window positivity (Yoshida; Connes–Consani),
  restatements (Krein extension, de Branges, Sonin, Toeplitz positivity) or conjectures without a finite prediction
  (Deninger, F₁). Each place acts as a Toeplitz operator; the places interact only through the shared Krein extension μ
  supported in |u| ≥ 2a — exactly move 11's dual certificate. De Branges' specific positivity conditions are false
  (Conrey–Li 2000; first violation at the zero γ ≈ 111.03, inside our certified range).
- *Ranked testable hypotheses (numeric only, all to be checked):* H1 a fixed-mesh Toeplitz ladder (conjecturally
  equivalent to RH, margins fall only polynomially ≈ a⁻⁴; an indexing like Li's; every certifiable rung is expected — heuristically, not proved — to follow from RH
  to height 308); H2 an odd-sector ladder (Yoshida: odd positivity ⇒ RH; odd margins 29–360× even — corrected in H2 phase A); H3
  Pisarenko/Carathéodory–Fejér approximants of the zeros from primes 2, 3 (γ₁ to 6·10⁻⁵ at a = 0.6); H4 negative-
  eigenvalue counts of W_∞ (≈ 4a) and "every prime power is needed" at a = 2; H5 an edge-parity lemma explaining move
  13's even/odd pattern; H6 archimedean positivity under extra vanishing constraints. Control to run first: the same
  ladder for a curve over 𝔽_p, where RH holds. Note: move-13 readings above a ≈ 0.55 sit at the fixed-mesh floor.
  None of these is a route to a proof; RH stays open.
- *H1 phase A (paper, 2026-11-20, /home/dev/pureport/port308/move16_h1.md):* the fixed-mesh equivalence is NOT proved.
  Proved on paper: RH ⇒ PSD at every mesh d (trivial); no exact cancellation between aliased zeros (the residue of an
  aliasing class has positive real part, using that off-line zeros lie above height 308); PSD at one d ⇒ any zero of
  maximal real part is on the line, so PSD_d + "Θ attained" ⇒ RH. Obstruction: infinitely many off-line zeros with Θ not
  attained and aliased poles accumulating on an uncountable set — nothing known excludes it. Kept as conjecture H1′.
  Numerics match (arithmetic vs zero side to 10⁻¹⁰ at d = 1); a fake off-line zero at height 200 makes sections fail at
  N ≈ 200. Lean: only RH ⇒ PSD and finite rungs are cheap (8–16 waves); not an RH-equivalent index unless H1′ is settled.
- *H2 phase A (paper + numerics, 2026-11-20, /home/dev/pureport/port308/move16_h2.md):* Yoshida's Prop. 1 (quoted via
  Suzuki; original not read) — positivity on all odd test functions (in log-variable) implies RH; reconstructed on paper
  via the explicit formula and Landau's theorem. Corrections to the memo: all supports are needed (a single support is
  only a rung RH implies); for ζ the even sector is RH-equivalent too, so the odd ladder is not stronger, just larger
  margins (29–360×); the prime-3 odd rung is NOT within reach (margin ≈ 8·10⁻⁶ at a ≈ 0.56, no LP found, > 100 h).
  New: a one-parameter form — RH ⇔ q(u) ≤ q(0) for all real u ⇔ q bounded above, q(u) = W(g(· − u)) for a fixed
  B-spline g — which is H1 in the continuum, where H1's aliasing gap disappears. Proposed: (B) `rh_iff_qshift`, both
  directions (17–27 waves, high risk: Laplace transform of the archimedean term, a constructive Landau step); (A) an
  odd/mean-zero rung at 11/25 as a demonstration (9–12 waves). Reformulations; RH stays open.
- *Option (B) DONE (W1099–W1123, 2026-11-21):* **`rh_iff_qshift : RiemannHypothesis ↔ ∀ u ≥ 0, q(u) ≤ q(0)`**, with
  q(u) = W((g(·−u) + g(·+u))/2) for the cubic B-spline g — Weil positivity reduced to one real function of one
  variable, both directions proved. Direct direction: route M for every admissible weight (`grh_weil_nonneg`).
  Converse (`qshift_rh`, even "q bounded above ⇒ RH"): Laplace moments and Fubini, a box certificate giving moments
  ≤ M·k!/3^{k+1}, a constructive Landau sum, holomorphy and a Taylor expansion of the Laplace transform, a local
  identity at rational points extended by density and chains, Grönwall, `rh_of_nozero`. A reformulation (Yoshida's
  odd-positivity criterion in smoothed Landau form); RH stays open.
- *H1 in Lean (W1124–W1129, 2026-11-21):* `rh_mesh_psd` (RH ⇒ every fixed-mesh section PSD, d = 1), the entries
  q(0)…q(3) certified, the explicit-formula meaning of each section, and certified rungs `mesh_psd3` (≥ 10⁻⁴|c|²) and
  `mesh_psd4` (≥ 3·10⁻⁵|c|²). H1′ (the converse) stays a conjecture.
- *H2 option (A) in Lean (W1140–W1157, 2026-11-21):* the mean-zero dual certificate (weight = z·entire, a sinc atom),
  a checker with a sinc channel, the cut `WCutZ`, and **`weil_pos_z1125`**: Weil positivity (margin 10⁻⁴) for every
  mean-zero piecewise-linear f supported in [−11/25, 11/25] — including every odd f; 0.06 past the full-class frontier.
  Move 16 built as planned. RH stays open.
- *The structural question, sharpest form (memo /home/dev/pureport/port308/move16_struct.md, 2026-11-21):* what forces
  q(u) ≤ q(0)? Answer: up to equivalence only a unitary flow whose generator has the zeros as spectrum (GNS is unique) —
  i.e. a Hilbert–Pólya operator; a weaker sufficient target is any flow of subexponential growth with q as a matrix
  coefficient (Landau). The hierarchy collapses: q positive-definite ⇔ |q| ≤ q(0) ⇔ q(u) ≤ q(0) ⇔ sup q < ∞ ⇔ inf q > −∞
  ⇔ q(u) ≤ C_ε e^{εu} ⇔ RH (paper; several pieces in the tower). Known constructions sit on either side of the gap:
  Meyer (2005) unconditional but only e^{|u|/2}; Connes (1999) unitary but identifying its coefficients with q is
  RH-equivalent. No finite set of places gives PD (q_S grows like cosh(u/2)); limsup q/q(0) ≥ 1 unconditionally, so no
  uniform margin exists; the curve control behaves as expected (rank 2g). RH stays open.

### The statement checked against Mathlib (2026-11-21)

- `Cx.RiemannHypothesis` (CxRH.lean:39), the statement every headline equivalence uses, is proved equivalent to
  Mathlib's `RiemannHypothesis` (`∀ s, riemannZeta s = 0 → s not a trivial zero → s ≠ 1 → s.re = ½`):
  `TDLean.Audit.BridgeCx.cx_rh_iff_mathlib`, the composition of `cx_rh_iff_zeta_rh` (the constructive statement ↔ the
  classical one on Mathlib's ℂ, via a map from the constructive reals to ℝ; the tower's η matches the classical
  continuation term by term) and `BridgeMathlibRH.zeta_rh_iff_mathlib` (the from-scratch ζ equals Mathlib's
  `riemannZeta` on Re s > 0 by the identity theorem; zeros with Re s ≤ 0 are trivial by Mathlib's functional
  equation). Files under `lean/TDLean/Audit/` (the only place Mathlib's ζ is allowed); classical axioms there. So
  every result labelled as an equivalence with RH in this document is an equivalence with Mathlib's RH. RH stays open.

### Move 17. The Weil flow: the missing object made concrete (started 2026-11-21)

- *Idea.* Define, from the arithmetic side only, the space of finite combinations of real shifts of the hat f (so
  that f ∗ f̃ = g, the cubic B-spline), the pairing ⟨F, F′⟩ = W(F ∗ F̃′) (primes, π, Γ, pole — no zeros), and the
  translation flow T(u). Translation is an isometry of the pairing and ⟨T(u)f, f⟩ = q(u). RH ⇔ the pairing is
  positive ⇔ the flow is unitary (after GNS). Heuristic, on paper and not formalised: if RH fails, the off-line zeros
  are exactly the negative directions (a Krein space). Also: visibility — the hat weight
  vanishes on the real line only at nonzero multiples of 2π, and off-line zeros always carry nonzero weight.
- *Status (2026-11-21): DONE (W1158–W1159).* `CxWFlow`: vectors are finite combinations of real shifts of the hat f, the
  pairing `wflowP` is Weil's arithmetic side at the combined weight (no zeros), translation `wflowT`; unconditionally a
  symmetric bilinear form, translation invariant, with ⟨T(u)f, f⟩ = q(u) (Lean units `qSh = π·q`); **`rh_iff_wflow_pos : RH ↔ ∀ F, 0 ≤ ⟨F, F⟩`**.
  `CxWFlowVis`: z⁴ĝ = (2 − e^{iz} − e^{−iz})², the hat weight vanishes on the line exactly at 2πℤ∖{0}, and is bounded
  below at every off-line zero position — off-line zeros are always visible. Not built: the GNS completion / Krein
  space. A reformulation; RH stays open.

### Decisions for the owner

1. The main line. Decided on 2026-11-13: moves 1 and 2 (the monotonicity ladder). Decided on
   2026-11-14: move 0, then 6d and 6a, all done; then 6b, stopped after W807 (tools proved, the
   instance fails with the current Cauchy constants). Next, chosen on 2026-11-14: the port (move 3).
2. Done on 2026-11-14: the 201 `PZH*` files are committed with guards and their generator
   (move 0).
3. Done on 2026-11-16: the port (move 3), with two agents in parallel; the final module compiled
   under a 10.5 GB address cap by the owner's decision.
4. The thesis document and the progress map were brought up to date with move 2 on 2026-11-13.
   The progress map also shows move 0 and the follow-ups 6a and 6d (2026-11-14); the thesis
   document does not yet.

---

## 11. How this was checked

For this note (2026-11-13 and 2026-11-14, first version and three updates):

- The headline statements were read in the source files named above.
- Axiom footprints were read from the audit files. `lean/scripts/axiom_census.py` gives the
  census: 1,161 audit files, 23,213 `#print axioms` commands, 22,669 distinct names. Of the 9,446
  distinct names guarded for the Constructive tower, 8,883 have `[propext, Quot.sound]`, 305 have
  `[propext]`, 253 have no axioms, and none has `Classical.choice`. Of the 10,727 for the PureReal
  tower, 10,683 have no axioms; the other 44 are in `PureRealWave8.lean`, the bridge to the
  Constructive tower, by design. The 1,732 names that do use `Classical.choice` belong to the
  mathlib-based areas and to bridges into mathlib (Spectral 1,693, Core 18, NumberTheory 13,
  Symbols 8).
- The last full build log ends with "Build completed successfully (9473 jobs)" and exit code 0.
  It was run on 2026-11-16 after wave 808 and the removal of the W758/W759 modules. After it, `scripts/check_sorry.sh`
  reported 5,738 files clean.
- Costs, timings and memory figures are quoted from the wave notes and README rows. They were not
  measured again.
- The plan in move 2 was a paper sketch in the first version of this note. All its steps are Lean
  theorems now (section 10). Two numbers had been checked in floating point for the first
  version: the margin 0.1056 in step M2 (the proved margin is 0.1024), and the zero of Ξ′ at
  height 50.84 (W785 proves the sign change).
- The proposals 6b and 6c of move 6 are paper sketches. They are not checked in Lean or
  numerically. 6a and 6d are Lean theorems (W800–W803).
- References for moves 12–17 (Li, Bombieri–Lagarias, Pólya, Griffin–Ono–Rolen–Zagier, Csordas–Norfolk–Varga,
  Yoshida, Manin, Hasse, Connes, Meyer) were added on 2026-11-21 from memory, not checked against the journals;
  entries marked "(details to check)" are the least certain.
- References for move 2: the entry for Lagarias (1999) was checked against the journal's page.
  The attribution of the sign criterion to Hinkkanen comes from secondary sources; the original
  paper was not read for this note.

To check again, from `lean/`:

```sh
python3 scripts/axiom_census.py
cat TDLean/Audit/*.lean | grep -c '^#print axioms'                        # 23213
cat TDLean/Audit/ConstructiveWave*.lean | grep -c 'Classical.choice'      # 0
grep -l 'depends on axioms' TDLean/Audit/PureRealWave*.lean               # only PureRealWave8.lean
grep -rnw sorry TDLean/Constructive TDLean/PureReal TDLean/Factor --include='*.lean' | wc -l   # 0
grep -rn native_decide TDLean/Constructive TDLean/PureReal TDLean/Factor --include='*.lean' | wc -l   # 0
grep -rn -B2 '#print axioms TDLean.Constructive.Cx.rh_upto_308T$' TDLean/Audit/
grep -rn -B2 '#print axioms TDLean.PureReal.C.rh_upto_15$' TDLean/Audit/
```

A full build remains the real check. Run one at a time, under the memory watchdog.

Local tooling, outside the repository, on the build machine: the tooling of moves 1 and 2 in
`/home/dev/pureport/wipM` (`install.sh` and `full.sh` run one build at a time under a lock,
`wave.py` writes the guard file of a wave, `commit_waves.py` makes one commit per wave), older
wave tooling in `/home/dev/pureport/wipE` (`cc.sh`), the certificate generator for ξ′/ξ in
`/home/dev/pureport/wipC/logd`, port tools `/home/dev/pureport/pwave.py`, `mkrow.py`, `check.sh`,
the full-build wrapper `/home/dev/pureport/work/full4.sh`, and the memory watchdog
`/home/dev/pureport/work/rsswatch.sh`. Tile generators are in the repository:
`lean/scripts/genband4.py`, `genband5.py`.

---

## 12. References

- R. Backlund, *Sur les zéros de la fonction ζ(s) de Riemann*, C. R. Acad. Sci. Paris 158 (1914).
- G. H. Hardy, *Sur les zéros de la fonction ζ(s) de Riemann*, C. R. Acad. Sci. Paris 158 (1914).
- J. I. Hutchinson, *On the roots of the Riemann zeta function*, Trans. Amer. Math. Soc. 27 (1925).
- A. Speiser, *Geometrisches zur Riemannschen Zetafunktion*, Math. Ann. 110 (1934).
- E. C. Titchmarsh, *The zeros of the Riemann zeta-function*, Proc. Roy. Soc. London A 151 (1935)
  and 157 (1936).
- A. Selberg, *On the zeros of Riemann's zeta-function*, Skr. Norske Vid. Akad. Oslo (1942).
- A. M. Turing, *Some calculations of the Riemann zeta-function*, Proc. London Math. Soc. 3 (1953).
- N. Levinson, H. L. Montgomery, *Zeros of the derivatives of the Riemann zeta-function*, Acta
  Math. 133 (1974).
- J. C. Lagarias, *On a positivity property of the Riemann ξ-function*, Acta Arith. 89 (1999)
  217–234.
- J. Sondow, C. Dumitrescu, *A monotonicity property of Riemann's xi function and a reformulation
  of the Riemann hypothesis*, Period. Math. Hungar. 60 (2010) 37–40. arXiv:1005.1104.
- Yu. Matiyasevich, F. Saidak, P. Zvengrowski, *Horizontal monotonicity of the modulus of the zeta
  function, L-functions, and related functions*, Acta Arith. 166 (2014) 189–200. arXiv:1205.2773.
- B. Rodgers, T. Tao, *The de Bruijn–Newman constant is non-negative*, Forum Math. Pi 8 (2020).
- D. Platt, T. Trudgian, *The Riemann hypothesis is true up to 3·10¹²*, Bull. London Math. Soc. 53
  (2021).
- H. Hasse, *Zur Theorie der abstrakten elliptischen Funktionenkörper I–III*, J. Reine Angew. Math. 175 (1936)
  (details to check).
- Yu. I. Manin, *On cubic congruences to a prime modulus*, Izv. Akad. Nauk SSSR Ser. Mat. 20 (1956), in Russian;
  English translation in Amer. Math. Soc. Transl. (details to check).
- G. Pólya, *Über die algebraisch-funktionentheoretischen Untersuchungen von J. L. W. V. Jensen*, Kgl. Danske
  Vidensk. Selsk. Math.-Fys. Medd. 7 (1927) (details to check).
- G. Csordas, T. S. Norfolk, R. S. Varga, *The Riemann hypothesis and the Turán inequalities*, Trans. Amer. Math.
  Soc. 296 (1986).
- H. Yoshida, *On Hermitian forms attached to zeta functions*, in: Zeta Functions in Geometry, Adv. Stud. Pure
  Math. 21 (1992) (details to check).
- X.-J. Li, *The positivity of a sequence of numbers and the Riemann hypothesis*, J. Number Theory 65 (1997).
- E. Bombieri, J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*, J. Number Theory 77
  (1999).
- A. Connes, *Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*, Selecta Math.
  (N.S.) 5 (1999).
- R. Meyer, *On a representation of the idele class group related to primes and zeros of L-functions*, Duke Math.
  J. 127 (2005) (details to check).
- M. Griffin, K. Ono, L. Rolen, D. Zagier, *Jensen polynomials for the Riemann zeta function and other sequences*,
  Proc. Natl. Acad. Sci. USA 116 (2019).

### Move 18. The sliding-window (semi-local) form (started 2026-11-21)

- *Idea.* In q(u) the prime power n enters only through g(log n ∓ u), and g = hat ∗ hat is supported in [−2, 2], so
  only n in the multiplicative window e^{u−2} < n < e^{u+2} contribute: q(u) = pole(u) + arch(u) − 2·(window sum),
  with pole(u) ∝ cosh(u/2). Each value is a semi-local quantity over the places {∞} ∪ {primes in the window}; RH ⇔ the
  window sums cancel the pole up to a bounded error, one-sidedly and uniformly as the window slides (from
  `rh_iff_qshift`). Isolates the global cancellation (hurdle 2) as a statement about primes in fixed-ratio windows.
- *Status (2026-11-21): DONE (W1160–W1162).* `qSh_window` (q(u) = pole + arch − 2·window sum, only e^{u−2} < n < e^{u+2})
  and `rh_iff_window` (RH ⇔ window sums ≥ ½(pole + arch) − C for all u). Numerics (primes to e^18; /home/dev/pureport/port308/m18):
  the windows cancel the pole to |1 − S/pole| ≈ 1.8·10⁻², 3.4·10⁻⁴, 6.8·10⁻⁶, 1.5·10⁻⁷ at u = 4, 8, 12, 16 — about e^{−u/2},
  the RH rate (this range is already implied by RH to height 308). Reading: the windows are long (ratio e⁴), so
  short-interval results are not the bottleneck; the best unconditional input (Vinogradov–Korobov) gives
  exp(−c u^{3/5}(log u)^{−1/5}), an exponential gap to the e^{−u/2} RH needs. A reformulation; RH stays open.
- *Θ link and length form (W1163–W1181, 2026-11-21):* `qgrowth_zerofree` — for rational θ ∈ [½, ¾), if q(u) ≤ C·e^{(θ−½)u}
  (window error relatively ≪ x^{θ−1}) then ζ has no zero with Re s > θ, i.e. Θ ≤ θ; at θ = ½ this is RH. One direction
  only (converse and θ ≥ ¾ not done). `rh_iff_length` — RH ⇔ the window bound at centres u = L + j/(lenΩ(L)+1), a mesh
  refining with the length L; `rh_length_nat` (RH ⇒ the bound at every integer length) and instances L ≤ 3 certified;
  the converse over integer lengths alone is open (no uniform modulus; aliasing). In length terms: at length L the
  primes must cancel about L/2 nats, and a growth exponent θ − ½ bounds the zeros by Θ ≤ θ. RH stays open.
- *Θ converse (W1182–W1187):* `nozero_qgrowth` — no zero with Re s > θ ⇒ q(u) ≪ e^{(θ+ε−½)u} (θ ∈ [½, 1)), by shifting the
  Weil contour into the zero-free region; hence **`qgrowth_iff_nozero`**: on θ ∈ [½, ¾) the growth exponent of the
  uncancelled part is exactly Θ − ½ (in length terms: the primes of length L cancel all but about (Θ − ½)·L nats).
  Extending the forward direction to [¾, 1) would give the equivalence on all of [½, 1) (3–5 waves).

### Move 19. The Davenport–Heilbronn control (started 2026-11-21)

- *Idea.* The Davenport–Heilbronn function (coefficients (1, κ, −κ, −1, 0) mod 5) has a functional equation of the
  same kind as ζ's but no Euler product, and zeros off the line (first at 0.808517 + 85.699348i). Its analogue of the
  Weil pairing must therefore go negative somewhere. Numerics (memo /home/dev/pureport/port308/dh_control.md): a vector
  of 109 shifts (step 1/36) has ⟨F, F⟩_DH ≈ −4.32·10⁻⁵ from the arithmetic side alone (only n ≤ 148 enter), while the
  same vector is positive for ζ; the zero-side breakdown attributes the negative part to the off-line quartet at 85.70.
- *Plan:* certify `dh_wflow_neg` (an explicit negative upper bound) in the Constructive tower, and in Audit the DH
  functional equation via Mathlib's `ZMod.LFunction`. A control on a function known to violate its own RH: it shows the
  positivity criterion is a real constraint not implied by the functional equation; it says nothing about ζ. RH stays
  open.
- *Status (2026-11-22): DONE (W1188–W1199, Audit/BridgeDH).* **`dh_wflow_neg`**: ⟨F, F⟩_DH ≤ −1.3·10⁸ (Lean units) for an
  explicit 109-shift vector, certified from the coefficients of −f′/f for n ≤ 148; `dh_not_pos`. In Audit (Mathlib's
  `ZMod.LFunction`): the coefficient vector is a DFT eigenvector and the DH functional equation holds (`dh_fe`,
  `dhLam_fe`), with the same coefficients. Caveats: the archimedean closed form is used as a definition; the explicit
  formula for DH and the bridge between the two κ's are not formalised; shifts are rational. Says nothing about ζ.

### Move 20. Narrowing the structure (started 2026-11-22)

- *Goal (owner):* narrow what forces Weil positivity, along three axes. (A) Axioms, by controls: the negative control
  (DH, move 19) is done; the positive control is the lattice Weil flow of an elliptic curve over 𝔽_p — positive iff
  a² ≤ 4p, hence always positive by Hasse (move 12), of rank 2 — bracketing ζ between a provably positive and a provably
  negative example. (B) Local data: a "negative budget" ledger — how many negative directions the archimedean form has
  at support a, and how many each prime power removes (numerics, then certifiable rungs). (C) Pseudorandomness: which
  property of the primes the window form needs, compared with random multiplicative models and the parity barrier
  (memo with numerics). None of this proves RH; each narrows what a proof must explain.
- *Axis A done (PureReal H499–H500):* the curve Weil flow is the binary form 2(U² + aUV + pV²) (rank 2), positive ⇔ a² ≤ 4p,
  hence always positive by Hasse (`curve_flow_pos`) — the positive bracket to the DH control.
- *Axis C done (memo /home/dev/pureport/port308/random_memo.md):* the minimal pseudorandomness property is P_½ — the primes
  cancel in every window at least as well as an independent random model, up to x^ε (one-sided, or in mean square);
  RH ⇔ P_½ ⇔ bounded window error (P₀). Random models (Cramér, random Euler products) satisfy P_½ almost surely but not
  P₀; for ζ the stronger rigidity P₀ follows from the discrete spectrum (explicit formula + Landau), not from randomness.
  Numerics (u ≤ 16): ζ's window error is far below random and matches the zero-sum prediction to 0.1–1%; the Möbius
  windows match the random-multiplicative variance (the Gonek–Hejhal constant). Not a correlation property in any
  known sense (Hardy–Littlewood errors would also have to cancel across shifts). In reach: random models, averages over
  characters, exp(−c u^{3/5}) relative precision; blocked by parity: sieve-only routes; the gap stays exponential.
- *Axis B done (memo /home/dev/pureport/port308/budget_memo.md, numerics):* the archimedean form alone has
  ν_∅(a) = ⌊4a − 0.44⌋ negative directions on PWL(a) (≈ 2 log X, X = e^{2a}: one per sector per factor e — the
  smoothed zero density log(t/2π) is negative below 2π). The full form has none, but there is **no per-prime ledger**:
  partial prime sets increase the count (to ≈ 0.7X), dropping any single prime power leaves ≈ 0.7X negative
  directions, and a 0.1% change of one weight already breaks positivity. The meaningful finite objects are global: the
  archimedean negative space (≈ 2 log X) and the near-null space of the full form (≈ 2X, the zero-count excess). The
  curve control shows the same drop-one fragility for any degenerate positive form, so that part is not ζ-specific;
  what is ζ-specific is a growing archimedean deficit and a near-null space growing like 2X with no finite cohomology.
  *Certified (W1240–W1249):* for a = 1/2, 3/4, …, 4 the archimedean form is negative definite on an explicit
  (4a − 1)-dimensional subspace of PWL(a) (`arch_negdim_a*`), so fewer than 4a − 1 rational linear constraints never
  force W_∞ ≥ 0 (`arch_cons_a*`), and three moment conditions do not suffice at a = 1 (`arch_mom_neg`).
- *Axis C formalised (W1270–W1275, reformulations):* RH ⇔ q grows subexponentially (`rh_iff_window_subexp`, P_½ one-sided)
  ⇔ its mean square grows subexponentially (`rh_iff_window_L2`, also the weighted form `rh_iff_window_L2w`); under RH
  |q(u)| ≤ q(0) (`rh_qshift_ge`).
- *Heat flow (de Bruijn, Λ ≤ ½; unconditional, about the deformed H_t, not ζ):* part A, the polynomial strip lemma, done
  (W1210–W1212: `dbn_step`, `dbn_iter`, `dbn_iter_mono`); parts B–E (H_t in moment form, Rademacher form of e^{−tD²},
  polynomial models of Ξ with roots in a strip without the Hadamard product, assembly) DONE W1213–W1227:
  **`dbn_mono : ½ ≤ t → HMono t`** (de Bruijn 1950, Λ ≤ ½, monotonicity form; |H_t|² nondecreasing in (Im z)²), with
  `dbn_H0` (H_0 = Ξ(z/2)/8). The first infinite positive flow attached to ζ's kernel proved unconditionally; ζ itself
  is t = 0, and Λ ≤ 0 is RH (open; Rodgers–Tao: Λ ≥ 0). Zero form `dbn_real` (identity-theorem step) not done.
  Numerics (heatflow_memo.md): smoothing to t = ½ buys only a factor 1.4–3 in section margins; for t < 0 sections
  fail abruptly at span ≈ 4.2|t|^{−0.62}.
- *Commutant search (memo /home/dev/pureport/port308/commute_memo.md, numerics + an elementary lemma):* does the
  Weil form on PWL(a) commute with a second-order differential operator, as Slepian–Pollak's kernel commutes with the
  prolate operator? **No.** Once 2a > log 2 a prime-power shift forces p(y + log n) = p(y), so no polynomial
  −∂(p∂) + q commutes with any form containing a prime (ζ, W_S, DH) except scalars (paper lemma, not refereed). The
  apparently tiny banded commutators for full ζ come from its ≈ 2X near-null degeneracy (rank-spectrum test), not
  from structure; ζ is no better than DH or fake-prime controls. What survives is generic: the archimedean negative
  space is ≈ the first ν prolate functions at c = t₀ ≈ 2π (overlap ≈ 0.98–0.99), moving with the conductor, with no
  Euler-product content; primes destroy the alignment. Verdict: this class of strategies is ruled out in log variables
  (Connes–Moscovici's prolate operator lives in the additive variable and is not contradicted).
- *Near-null space described (memo /home/dev/pureport/port308/nearnull_memo.md, numerics; not new in substance):* the
  ≈ 2X near-flat directions are exactly (cos² ≈ 0.999–1.000) the restrictions to [−a, a] of Eφ(x) = Σ n^{−½}φ(x + log n)
  with small tail — the log-variable form of Connes–Consani's map ℰ (arXiv 2106.01715). Since (Eφ)^ = φ̂·ζ(½ − it), the
  form vanishes on Eφ exactly; the small eigenvalues are aliasing errors of the tail. Count 2(X − 1) (DH: 2(X − 1)/5,
  predicted and observed); zero side: f̂ ≈ 0 at the zeros up to 2πX (Gram points fail, so positions matter);
  ζ-specific in depth (weight noise ε raises it like ε²). It explains why the eigenvalues are small, not their sign:
  RH on PWL(a) becomes a Schur complement involving the infinite-dimensional complement, with no per-prime structure.
- *Family averages (memo /home/dev/pureport/port308/family_memo.md, numerics + an elementary theorem on paper):* the
  Weil functional averaged over the nontrivial characters mod a prime q is ≥ (log(q/8πe^γ) − O(a e^a/q))‖f‖² for
  support up to σ = 2a/log q → 2 (the positivity reading of Hughes–Rudnick; numerically ≈ 0.5–0.78·log q, past σ = 2).
  The slack is the conductor term log q, merely shielded from the prime terms by orthogonality: fake families
  (additive characters, random phases, random multiplicative functions) have the same average, though their members
  go negative individually; true characters never did (0 of ≈ 4000, consistent with GRH). Single L-functions are
  tight from σ ≈ 1, like ζ. Averaging discards each function's prime terms rather than repairing them, so it says
  nothing about any single L-function or ζ. Proposed certifiable statement S1 (7–11 waves), not started.

### Move 21. Families of L-functions (started 2026-11-22)

- *Goal (owner):* use families to shrink the problem space. *Family track (W1290–W1295, unconditional, arithmetic side):*
  the explicit-formula functional averaged over the nontrivial characters mod q is ≥ [log(q/π) + αψ(¼) + βψ(¾) − 2E]‖f‖²
  (`fam_F1`, every q and f ∈ PWL(a)), with 2E ≤ 8√N log N/(q−2); instances: q ≥ 10007 gives ≥ 1.5‖f‖² on PWL(6)
  (`fam_inst6`). Next: characters as data, per-member functionals, and a count of members below δ‖f‖² (F2).
  *L-function layer (`CxLch*`, W1330+):* periodic L-functions continued into the strip DONE W1330–W1332
  (`lchL0`/`lchP`: L(s, a) on Re s > 0 for periodic data, `lch_approx`, `lch_grow`: ‖L‖ ≪ q|s|/σ); Euler product
  with a rate for completely multiplicative data DONE W1333 (`lch_euler`; `lch_lower`: L(s, a) apart from 0 on
  Re s > 1); characters mod q as data DONE W1334 (`LchChar`; `lchChar_euler`/`lchChar_lower` for L(s, χ)
  defined on Re s > 0; real characters mod 3, 4, 5, 7, 8 by `decide`); functional equation started: twisted Poisson summation
  DONE W1335–W1337 (`poissonT`, rational x and shift); Gauss sums of character tables W1338; theta transformation for even
  characters at rational x DONE W1339–W1341 (`theta_char`: θ_v(x) = τ A(x) θ*_v(x); instances mod 5, 8); at real
  points DONE W1342–W1343 (`theta_chi_real`: y Ψ_w(y²/N²) = τ Ψ_w(1/y²), A(r²) = 1/r); functional equation for even real
  characters DONE W1344–W1348 (`mellin_psiw_N`: ∫_ℝ e^{wu}Ψ(e^u/N) du = N^w π^{−w}Γ(w)L(2w, χ); `fe_mellin_chi`: = I(w) + ε I(1/2 − w)
  with I(v) = ∫_0^∞ e^{vu}Ψ(e^u/N) du defined for every v, ε = τ/√N; `eps_one`: ε² = 1, i.e. τ² = N, by the theta
  transformation applied twice and Ψ(1) apart from 0; **`LamChi_fe`: Λ(s, χ) = ε Λ(1 − s, χ)** for the continuation
  Λ(w) = I(w) + ε I(1/2 − w), s = 2w; instances mod 5 and 8); Λ(s, χ) entire DONE W1349 (`LamChi_holo`: I(v) holomorphic on every disk);
  root number ε = 1 whenever Ψ(1/N) is apart from 0 DONE W1350 (`eps_eq_one`, from the theta transformation at its
  fixed point u = 0), so τ = +√N and Λ(1 − s, χ) = Λ(s, χ) for χ mod 5 and 8 (`LamChi_fe_one_chi5`/`_chi8a`;
  Ψ(1/N) apart from 0 by exact Taylor certificates); the general sign theorem not proved; odd characters started: twisted Poisson summation for u e^{−πxu²} DONE W1351–W1354
  (`poissonOdd`: Σ_n (n+a) e^{−πx(n+a)²} = −(iA/x) Σ_m m e(ma) e^{−πm²/x}, by differentiating `poissonT` in the shift
  along rational steps with explicit second-order remainders); odd theta transformation at rational x DONE W1355–W1356
  (`theta_oddC`: −2πx Σ v(n) n e^{−πxn²/N²} = N τ 2πi A(x) Σ v(m) m e^{−πm²/x}; instances mod 3, 4); at real points
  DONE W1357–W1358 (`theta_odd_real`: y³ Ψ₁(y²/N²) = N(−iτ) Ψ₁(1/y²)); functional equation for odd real characters DONE
  W1359–W1362 (`mellin_psio_N`: ∫_ℝ e^{wu}Ψ₁(e^u/N) du = N^w π^{−w}Γ(w)L(2w − 1, χ), the weight m absorbed by a
  log 2 shift; `fe_mellin_odd`: = I₁(w) + ε I₁(3/2 − w), I₁ defined for every w, ε = −iτ/√N; `epsO_eq_one`: ε = 1 once
  Ψ₁(1/N) is apart from 0; **`LamO_fe_chi3`/`_chi4`: Λ(1 − s, χ) = Λ(s, χ)** for χ mod 3 and 4, s = 2w − 1, with
  τ(χ₃) = i√3, τ(χ₄) = 2i); odd Λ(s, χ) entire DONE W1363 (`LamO_holo`; instances mod 3, 4); explicit formula for L(s, χ) started (2026-11-25): E1 DONE W1364 (`lamEnt`/`lamOEnt`: Λ(s, χ) as entire data with
  its derivative; `windh_exact_lam`/`_lamO`: ∮ h Λ′/Λ = 2πi Σ h(ρ) on any rectangle with |Λ| bounded below on the
  boundary and a certified zero list); E2 DONE W1365 (`lamE_logd_fe`/`lamOE_logd_fe`: Λ′/Λ(w) = −Λ′/Λ(a − w) when
  ε² = 1, instances mod 3, 4, 5, 8); E3a DONE W1366 (`lamChi_series`: (Σ χ(n)Λ(n)n^{−s})(Σ χ(n)n^{−s}) = Σ χ(n) log n·n^{−s}
  on Re s > 1, twisted Λ ∗ 1 = log by `dmul_lim`); E3b DONE W1367 (`lch_hasDeriv`, `lamChi_logd_div`: −L′/L(s, χ) = Σ χ(n)Λ(n)n^{−s}
  on Re s > 1); E4 DONE W1368 (`lam_logd_arith`: Λ′/Λ(w) = log(N/π) + ψ(w) − 2Σ χ(n)Λ(n)n^{−2w} on Re w > ½ for even
  real χ, by the product rule and uniqueness of derivatives; instance mod 5; the apartness of e^{−wc}, Γ(w), L(2w, χ)
  discharged in E4b DONE W1369, `lamE_apart`, `lam_logd_unc`: Λ(w) apart from 0 and the formula unconditional on
  Re w > ½); E4c DONE W1370 (`lamO_logd_unc`: the same for odd real χ with
  L(2w − 1, χ), instance mod 3); E5a DONE W1371 (`windh_sym_lam`: ∮ h Λ′/Λ = 2·(bottom + right) on rectangles symmetric
  about w = ¼, for even χ with ε = 1 and symmetric weights; instances mod 5, 8; odd case W1373, `windh_sym_lamO`, centre ¾,
  instances mod 3, 4); E5b (pointwise) DONE W1372 (`wFh_arith`,
  `wFh_arithO`: the kernel integrand of ∮ h Λ′/Λ on the right half-plane in arithmetic form); planned: E5c the right edge as
  an integral of the arithmetic integrand (continuity and decay along the edge); E5 the explicit formula on one rectangle
  (zero side = right edge + reflected left edge + horizontal edges); E6 good heights for L(s, χ) (|L| bounded below
  and L′/L bounded on horizontal lines, by the generic monic-model route of `holo_pt`/`far_logd`; the largest step:
  E6a DONE W1374, `holo_line_low`: for any holomorphic F with |F(z₀)| ≥ 1/(z+1), one of B + 1 heights carries
  |F| ≥ 1/A along the whole line in the rescaled window; E6b DONE W1375, `holo_line2`: on that line the monic model's
  root sum obeys Landau's bound and every root is separated from the line; E6c DONE W1376, `holo_logd_line`: on that line
  |G| ≥ 1/A and ‖G′/G‖ ≤ 2(32 + q) + q with q the Landau bound, via the model's derivative error (`deriv_err_pt`,
  chain rule `affDc`) and `logd_line_bd`, the factor 1/A cancelling; E6d-i DONE W1377, `Ent.aff`, `ent_logd_line`:
  the same for any entire data at any scale, by stretching u ↦ F(z₀ + Lu) first (the bare window has radius ≈ 1/70,
  a contour edge crosses the strip); E6d-ii DONE W1378, `lam_good_line`/`lamO_good_line`: for Λ(s, χ),
  even or odd real χ, centred at w₀ in the half-plane of absolute convergence (rate from `lamE_apart`) and
  stretched by L, one of B + 1 heights carries |Λ(s)| ≥ 1/A and (L/64)‖Λ′/Λ(s)‖ ≤ 2(32 + q) + q along the whole
  window |s − w₀| ≤ 9L/640; note |Λ| ≈ e^{−πT/4} at the centre, so the zero budget B is
  O(T) rather than the classical O(log T), which needs L(s, χ) itself);
  E5 DONE W1379 (`expl_rect_lam`/`expl_rect_lamO`: 2πi Σ h(ρ) = 2·(∫_{bottom} + ∫_{right}) h Λ′/Λ on one rectangle symmetric about the centre of the functional equation, with |Λ| bounded below on the boundary; instances mod 5, 8, 3, 4); E5c-i DONE W1380 (`lamE_low`/`lamOE_low`: |Λ(w)| ≥ 1/(K+1) uniformly on Re w ≥ σ_j, ‖w‖ ≤ S + 1, after making the Γ witness uniform, `gaJLu`; `bdlow_lam`/`bdlow_lamO`: the boundary hypothesis of E5 from the two horizontal edges alone, the right edge and the reflected left edge being free); E5c-ii DONE W1381 (`top_of_bot`, `bdlow_lam_bot`/`bdlow_lamO_bot`: the top edge from the bottom edge by w ↦ a − w, so the whole boundary hypothesis reduces to the bottom edge); E5c-iii DONE W1382 (`lam_good_bot`/`lamO_good_bot`: the stretched good-line window placed on the bottom edge [x₁, x₂] + i y₁ of the rectangle, ∃ i ≤ B with |Λ| ≥ 1/A and (L/64)‖Λ′/Λ‖ ≤ M along the whole edge); E5d DONE W1383 (`expl_good_lam`/`expl_good_lamO`: ∃ i ≤ B such that on every symmetric rectangle with bottom edge at the good height y₁(i), 2πi Σ h(ρ) = 2·(∫_{bottom} + ∫_{right}) h Λ′/Λ with no boundary hypothesis left; the zero list and winding number still data); E5e DONE W1384 (`edgeBot_bd`, `expl_of_good`/`expl_of_goodO`: for a good height, the explicit formula and ‖∫_{bottom} h Λ′/Λ‖ ≤ 2·H·(64/L)·M·|x₂ − x₁| together); E5f DONE W1385 (`uci_dEdge`/`uci_dEdgeO`: the twisted von Mangoldt series is uniformly continuous along the right edge, via entire partial sums and the uniform tail; `rt_split`/`rt_splitO`: ∫_{right} h Λ′/Λ = ∫ h(log(N/π) + ψ) i dt − ∫ h·2Σ χ(n)Λ(n)n^{−s} i dt, s = 2w or 2w − 1); E5g DONE W1386 (`rt_interG`: the series and the integral interchanged with tail 2·C_k·|y₂ − y₁| past dμ(k); `rt_arith`/`rt_arithO`: ∫_{right} h Λ′/Λ = ∫ h(log(N/π) + ψ) i dt − Σ_{d ≤ N} ∫ h·2χ(d+1)Λ(d+1)(d+1)^{−s} i dt up to that tail); E7a DONE W1387 (`expl_arith`/`expl_arithO`: one uniformly continuous Γ integrand such that for every k and N ≥ dμ(k), ‖2πi Σ h(ρ) − 2(∫ h(log(N/π) + ψ) i dt − Σ_{d ≤ N} ∫ h·2χ(d+1)Λ(d+1)(d+1)^{−s} i dt)‖ ≤ 2(2·H_b·(64/L)·M·|x₂ − x₁| + 2·C_k·|y₂ − y₁|), H_b any bound of |h| on the bottom edge (`edgeBot_bdH`); the tail tends to 0 in k); E7b-i DONE W1388 (`Ent.comp`; `gauEnt`: h(w) = exp(δ(w − c)²) entire, `gau_symE`/`gau_symO`: symmetric about the centre 1/4 or 3/4 as the explicit formula needs; `gau_bot`: |h| ≤ 2/(M+1) along a bottom edge with δ(X² − y₁²) ≤ −t, M + 1 ≤ 2ᵗ); E7b-ii DONE W1389 (`expl_gau`/`expl_gauO`: the explicit formula with h = exp(δ(w − c)²), the symmetry hypothesis discharged, bottom-edge error 2·(2/(M_h+1))·(64/L)·M·|x₂ − x₁| once δ(X² − y₁²) ≤ −t, M_h + 1 ≤ 2ᵗ, plus the tail 2·C_k·|y₂ − y₁|); E7c-i DONE W1390 (`expl_cont`/`expl_contO`, Gaussian `expl_contG`/`expl_contGO`: the zero side as the contour integral Z_h = ∮ h Λ′/Λ, with no zero list or winding number, |Λ| ≥ 1/(c+1) on the whole boundary as part of the conclusion; Z_h = 2πi Σ h(ρ) whenever a complete list exists, `windh_exact_lam`; a general list of all zeros would need multiplicities decided, which is not available constructively); E7d DONE W1391 (`ExplSys`, `expl_contA`: the contour form for an abstract system whose fields are sorted into continuation/functional equation, which need the additive structure of ℤ, and Euler product, which hold for Beurling generalized primes; `lamSys`/`lamSysO`: Λ(s, χ) is an instance); E7e DONE W1392 (`BSys`, `BSys.Z_low`, `BSys.logd`, `ofGrowth`: for a Beurling system given by its prime measure, ζ_P = exp(Σ a(d)N(d)^{−w}) is differentiable on Re w ≥ σ, bounded below by 1/(2e^B + 1) there, and ζ_P′/ζ_P = −Σ a(d)ℓ(d)N(d)^{−w}: the Euler-product fields `low`/`arith` of `ExplSys` with no integer structure; every system with N(d) ≥ d + 1, |a| ≤ 1 qualifies on Re w ≥ 1 + 4/(j+1); the continuation/functional-equation fields remain the ones needing ℤ); E7f DONE W1393 (`ESys`, `ESys.D_hasDeriv`, `ESys.G_hasDeriv`, `ESys.zetaP_tends`: generalized integers with N_k = (k+1)(1 + O((k+1)^{−τ})) give ζ_P = 1/(w − 1) + η + D with D = Σ(N_k^{−w} − (k+1)^{−w}) differentiable on Re w ≥ σ whenever σ + τ ≥ 1 + 4/(j+1), so ζ_P continues to Re w > 1 − τ with only the pole at 1; even spacing of the integers gives continuation past the line but no functional equation and nothing about zeros in 1 − τ < Re w < 1; the integers are not yet linked to the prime measure of W1392); E7g DONE W1394 (`beur_euler_factor`: exp(Σ_{k≥1} xᵏ/k)(1 − x) = 1 on ‖x‖ ≤ m/(m+1), by a zero derivative telescoped along [0, x] (`seg_const`); `finite_euler`: Π_{i<r}(1 − N_i^{−w})·exp(prime series of the first r primes) = 1, so the W1392 zeta of finitely many generalized primes is their Euler product; `halfSys`: N_k = (k+1)e^{(k+1)^{−1/2}} is an evenly spaced system with θ = 1/2; not done: infinitely many primes and the rearrangement into a sum over generated integers); E7h DONE W1395 (`euler_inf`: the Euler product of infinitely many generalized primes with Σ‖N_i^{−w}‖ < ∞ converges to exp(prime series)^{−1}, explicit rate; `box_euler`/`box_close`: the sum of N(v)^{−w} over generated integers with exponents ≤ N equals exp(L_r)·Π(1 − N_i^{−(N+1)w}) and tends to exp(L_r); `monoV_exp`: monomials are N(v)^{−w}); E7i DONE W1396 (`zNice_low`, `bsys_nice`: if the prime series is log(1/(w−1)) plus a bounded G on a region D, ζ_P continues to D as e^G/(w−1) with |ζ_P| ≥ 1/(2e^B(S+1)+1), zero-free; for ℤ the matching prime condition at β = 1/2 + ε is RH-equivalent, so this relocates the question to the primes without answering it); E7c-ii DONE W1397–W1403 one certified instance (switched to the even character mod 5, whose line Re w = ¼ matches the certificate machinery; E7c-ii-1 DONE W1397: `cj_LamE`, `LamE_line_im`: Λ(¼ + it/2, χ) is real, `LineFn.ofReal`, `lamLine`, `lam_sgn_zero`: sign changes are exact zeros on the line; E7c-ii-2 DONE W1398: `IvL_trunc`: ‖I(v) − ∫₀⁵ Σ_{m≤5} χ(m+1)e^{vu − π(m+1)²eᵘ/5} du‖ ≤ 6·10⁻¹¹ for Re v ≤ 1/2; E7c-ii-3 DONE W1399: `rlam_val`: |Λ(¼ + ib, χ₅) − 2S| ≤ 2(E_trunc + Σ e_j + 500·10⁻¹⁶) from a kernel-checked third-order midpoint rule on 500 pieces of [0, 5] (Σ e_j ≈ 1.85·10⁻⁷, every Re w ≤ 1/2, ‖w‖ ≤ 9); `lam5_zeros`: certified signs +, −, +, −, + at t = 0, 8, 21/2, 13, 33/2 give four exact zeros of L(s, χ₅) on the critical line, near heights 6.65, 9.83, 11.96, 16.06; E7c-ii-4 DONE W1400: `IvL_trunc1`, `lamI_certK`: ‖I(w) − Σ_{j<1000} T_j(w)‖ ≤ 56·U28 + Σ e_j ≈ 1.3·10⁻⁸ for every Re w ≤ 1, ‖w‖ ≤ 10 (1000 kernel-checked pieces), the evaluator for the right edge Re s = 2 of the counting rectangle; plan: rectangle [−½, 1] × [−33/4, 33/4] in w (top at t = 16.5, where Λ is certified positive), winding number 8 = four zeros and their conjugates (floating point: the argument turns by 4π along the quarter path s = 2 → 2 + 16.5i → ½ + 16.5i); E7c-ii-5 DONE W1401 (generic in the runs): `I_modelK`, `lam_model`: ‖Λ(w₀ + u) − Q̂(u)‖ ≤ 2(E₁ + tol) on discs ‖u‖ ≤ 5/2 around w₀ = ¼ + ib from a moment table; `lam_half`: half-plane tiles Re((p + iq)Λ) ≥ m > 0 on ‖u − u₀‖ ≤ r, rational checks; E7c-ii-6 DONE W1402 (generic): `junction`: log(i^{q'}z) − log(i^q z) = i(π/2)d exactly; `side_half`, `wind_half`, `wind_count`: a rectangle boundary split into half-plane pieces with quarter-turn directions has ∮F'/F = −i(π/2)·D, an integer read off the certificate, so windI = 2πiN when D = −4N; E7c-ii-7 DONE W1403: `cdLam`: the count data of Λ(s, χ₅) on [−½, 1] × [−67/8, 67/8] in w (−1 ≤ Re s ≤ 2, |Im s| ≤ 16.75; the top at 67/8 instead of the planned 33/4), from 37 kernel-checked half-plane tiles of the degree-60 models at b = 3/2, 9/2, 15/2 on the right and top edges and the two symmetries for the rest, |Λ| ≥ 1/(4·10⁶ + 1) on the boundary and quarter-turn total −32, so N = 8; a line sample with eight sign changes; `lam5_all_listed`, `lam5_all_online`, `lam5_all_simple`: every zero of L(s, χ₅) with −1 ≤ Re s ≤ 2, |Im s| ≤ 16.75 is one of the eight simple zeros on the critical line near ±6.65, ±9.83, ±11.96, ±16.06 — a finite verification of GRH for one character, not progress on GRH; the moment sums are checked block by block (`CxLamMom`, `tabOK_of_rows`) to keep each module under the 8 GB cap; E7c-ii-8 DONE W1404: `chi5_cm`: χ₅ completely multiplicative (the first discharged instance of the `LchCM` hypothesis); `zsL5`, `zsL5_all`: the eight zeros as located points, and every zero of the rectangle is one of them; `lam5_zero_side`: 2πi Σ_{i<8} h(ρᵢ) = 2·(∫_{bottom} + ∫_{right}) h Λ′/Λ for every entire symmetric weight h; `lam5_explicit`: ‖2πi Σ_{i<8} h(ρᵢ) − 2·(∫_{bottom} h Λ′/Λ + ∫ gRt − Σ_{d ≤ N} ∫ h·2χ₅(d+1)Λ(d+1)(d+1)^{−2w} i dt)‖ ≤ 4·C_k·(67/4) for N ≥ dμ(k), the tail C_k → 0: the explicit formula for L(s, χ₅) as a sum over all its zeros with |Im s| ≤ 16.75, no hypothesis left, the bottom edge kept as an explicit integral; E7c-ii-9 DONE W1405: `edgeBot_ld` (generic): the bottom edge from |h| ≤ H_b, |F′| ≤ D, |F| ≥ 1/(c₀+1) along it, c₀ separate from the kernel index; `lam5_dbd`: |Λ′(w)| ≤ 6·10⁶⁰ on ‖w‖ ≤ 18 from the I′ ball bounds of W1349 (crude: the polynomial models hold only on −½ ≤ Re w ≤ 1, so they give no Cauchy disc at the corners of the bottom edge); `lam5_bot`, `botQ_le`: for h(w) = exp(8(w − ¼)²) the bottom edge is at most 10⁻⁸⁰; `lam5_gauss`: ‖2πi Σ_{i<8} h(ρᵢ) − 2·(∫ gRt − Σ_{d ≤ N} ∫ h·2χ₅(d+1)Λ(d+1)(d+1)^{−2w} i dt)‖ ≤ 2·(botQ + 2·C_k·(67/4)), no edge integral left; the weight is narrow (h(ρ₀) ≈ e^{−88}) because the Λ′ bound is crude; next: a sharp Λ′ bound near the corners (the I-model extended to Re w ≤ 1 + ε, or the arithmetic form of Λ′/Λ on Re w ≥ 3/4) to allow a wide weight, and numerical bounds for the Γ integral and the prime terms) (originally planned: a real character mod 4 at a small height) where the list is produced from a line sign sample (`CxCountFull`) so the formula holds as Σ over all zeros with no hypotheses, toward a first zero-density statement for the family mod q. None of this is
  about ζ alone (a family of size 1, conductor 1, with no slack); RH and GRH stay open.

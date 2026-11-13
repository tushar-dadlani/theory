# The Riemann hypothesis in this repository: status and next moves

Status date: 2026-11-13. Repository state: commit `bfca970` (Constructive wave 795, PureReal
wave 296). This note covers the Lean towers under `lean/TDLean/`. The older note `rh_routes.md`
describes the Rocq development.

History of this note. It was written as a review at commit `b2fc008` (wave 782), with the plan of
section 10. The owner then chose moves 1 and 2 of that plan. Move 1 is done (waves 783–785). Move 2
is in progress (waves 786–795 are done). Sections 1, 4, 5, 7, 9, 10 and 11 were updated to match.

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
| And with no axioms at all? | 15. The first zero ρ₁ is on the line, is simple, and is the only zero up to height 15. | `PureReal.C.rh_upto_15`, `C.rho15_simple` |
| Are the zeros simple? | Proved up to height 308. Every zero of ξ in that range is one of the 286 located zeros, and all are simple, with one positive lower bound for the modulus of ξ′ at all of them. | `Cx.zeros_listed_308`, `Cx.simple_308` (W784) |
| Where are the zeros of ξ′? | Up to height 51.5 there are exactly 21 with −1 ≤ Re s ≤ 2. All are on the critical line and simple. Nothing is proved above that height. | `Cx.xid_online_515`, `Cx.xid_simple_515` (W785) |
| Which theorems hold at all heights? | Hardy (infinitely many zeros on the line), Selberg (a positive proportion of zeros on the line), the zero-free region of width c/log t, the prime number theorem with error exp(−c√log X), Turing's criterion with explicit constants. | section 4.2 |
| Which equivalent forms are proved? | Mertens with exponent ½ + ε, power saving in the prime number theorem, uniform and local forms, a determinant form, halting searches, and one explicit Π⁰₁ sentence. For the monotonicity form one direction is proved so far: monotonicity ⇒ RH (`mono_rh`, W793). | sections 5, 6 and 10 |
| How far is the Π⁰₁ sentence verified? | Its instances n ≤ 302 are proved. They follow from the height-308 theorem. They are not evaluated. | `Cx.pi01_prefix` (W755) |
| Is the code healthy? | The last full build finished without errors (9,621 jobs). There are 22,896 axiom guards in 1,147 audit files. The three towers contain no `sorry`, no `native_decide` and no `axiom` declaration. No guard of the Constructive tower mentions `Classical.choice`. | section 11 |

### 1.2 Assessment in five points

1. The mathematical state of RH is unchanged by this work, and the repository does not claim any
   result that is new as mathematics.
2. What it adds is certainty and explicitness. RH up to height 308, Hardy's theorem, Selberg's
   theorem, the classical zero-free region and the prime number theorem with error term are
   checked by the Lean kernel, starting from a construction of the real numbers that never uses
   the axiom of choice. Up to height 15 no axiom is used at all.
3. RH has been restated in several machine-checkable forms. The sharpest is one explicit Π⁰₁
   sentence whose first 303 instances are proved.
4. The three lines of work that go beyond classical material (cheap certificates, the modulus,
   sign changes) are explorations. Each one currently ends at a statement that is equivalent to
   RH or stronger than RH. The monotonicity ladder (move 2) is of the same kind: it restates RH
   and derives consequences of RH.
5. The weak points today are mostly organisational. The axiom-free port to height 308 is paused
   at about half. 200 generated files are compiled but not committed. Speiser's theorem is still
   not proved: its forward half is step M6 of move 2, and its converse is deferred.

### 1.3 Moves and their status

Details, costs and exit criteria are in section 10.

| # | Move | Kind of result | Rough cost | Status on 2026-11-13 |
|---|---|---|---|---|
| 0 | Housekeeping: integrate and commit the `PZH*` family, refresh `PLAN308.md`, ignore `__pycache__` | none (hygiene) | hours | open; waits for the owner's decision. This note and the census script are committed |
| 1 | Close the two open ends of the latest waves: all zeros of ξ′ on the line up to height 51.5 (deficit 2 → 0), and `simple_308` | proved, finite height | 3 waves | **done** (W783–W785) |
| 2 | **Monotonicity ladder.** RH ⇔ "the modulus of ξ never decreases as you move away from the critical line". Then: RH ⇒ all zeros of ξ′ are on the line, and the forward half of Speiser's theorem | reformulation, consequences of RH, unconditional tools | 10–15 waves | **in progress.** Done (W786–W795): the strip principle, the far-right sign, the growth bounds, and monotonicity ⇒ RH. Pending: RH ⇒ monotonicity, and the consequences for ξ′ and ζ′ |
| 3 | Resume the axiom-free port to height 308 | proved, no axioms | large: about 2,700 declarations plus certificates | not started; recommended as a parallel track |
| 4 | One more measurement for Conjecture B (a strip at distance 1/4096 from the line) | measurement | about a day of kernel time | not started; optional |
| 5 | Speiser's converse, more height, deeper classical theory | varies | large | deferred |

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
  | Constructive | `lean/TDLean/Constructive` | `propext`, `Quot.sound`. Never `Classical.choice` | 2,605 files, 1.64 million lines, waves W1–W795 | main line. All headline theorems live here, in namespace `TDLean.Constructive.Cx` |
  | PureReal | `lean/TDLean/PureReal` | none | 989 files (789 committed), 0.77 million lines, waves 1–296 | axiom-free rebuild, namespace `TDLean.PureReal.C` |
  | Factor | `lean/TDLean/Factor` | none in its `Pure*` part | 21 files | factor graphs. Holds the axiom-free Redheffer determinant |
  | Audit | `lean/TDLean/Audit` | not applicable | 1,147 files | the axiom guards, compiled in every full build |

- **Wave.** One numbered unit of work: a few modules, one audit file, one row in the tower's
  `README.md`. "W739" is Constructive wave 739. PureReal rows are also numbered H1–H249 (the RH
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
| Selberg: a positive proportion of the zeros is on the line, N₀(T) ≥ c·T·log T | `selberg_positive` | W479–W717 | the constants are explicit and very weak: c is about 10⁻²⁷³, and the bound starts at T ≥ 2^k₀ with k₀ about 2³⁹⁵ |
| Zero-free region of width c/log t, at every height | `zero_free_unc` | W287–W297 | explicit constants |
| ψ(X) = X + O(X·exp(−c√log X)) | `psi_sqrt` | W365–W375 | also `mertens_sqrt` (W376) and `pi_li_sqrt` for π(X) − Li(X) (W379) |
| Explicit formula for ψ₁ over a Landau contour | `psi1_explicit_L` | W359 | pointwise pieces. Not in closed asymptotic form |
| No zero-free half-plane and no Mertens bound below exponent ½ | `no_zfhp_below_half`, `no_mertens_below_half` | W380, W360 | both follow from the first zero. This is the sense in which ½ is the best possible exponent |
| Turing's criterion: a completeness test for a zero list from values on the line | `turing_certify_wideF` and its chain | W598–W738 | the error term is 3·lg(T+8) + 24 (after the sharpening of W715–W738). Instances at 100, 200, 308 give the exact counts above |
| Lower bound for ξ near the line at small height: below height 50, the modulus of ξ is at least δ/10⁸⁹ at distance δ | `xi_A2print` | W746 | far from sharp |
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
| RH up to height 15; the zero is ρ₁ or its conjugate | `C.rh_upto_15` | `PureReal/CRH15.lean:140` |
| ρ₁ is a simple zero | `C.rho15_simple` | PureReal wave 182 |
| Re ζ(x + 308i) ≥ ½ for x in [½, 33/16], through an axiom-free Euler–Maclaurin continuation | `PZLine308.re_zeta_ge` | PureReal wave 38 and the F1–F11 rows |
| The numeric side terms of Turing's bound at 308 and 344 | `C.side308`, `C.far308` | rows H235–H248 |
| The logarithm is forced by order | `LogLike.eq_scale_mul` | rows L1–L3 |
| A finite sign-variation calculus (variation, closure, Descartes) | `SignVar`, `SignVarQ`, `SignClosed`, `Descartes` | rows SV1–SV4 |
| The determinant of the Redheffer matrix equals the Mertens function M(N) | `Factor.Pure.redheffer_det` | Factor wave 20 |

### 4.4 What "proved" rests on

- The declaration is in a module compiled by the last full build (9,621 jobs, exit code 0, on
  2026-11-13, covering W795).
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
| Monotonicity (`XiMono`): for c > 0 and Re s ≥ (1+c)/2, the modulus of ξ(s − c) is at most the modulus of ξ(s) | `mono_rh` | W793 | conditional (one direction): monotonicity ⇒ RH. The other direction is step M3 of move 2 and is not proved yet. The equivalence is classical (Sondow and Dumitrescu 2010) |

---

## 6. The target: RH as halting searches

This is the form chosen as the official target on 2026-11-09.

`rhTest n k : Bool` (`CxRHTarget.lean`) is a decidable test. On a finite mesh of rational points
of box n it checks that an approximation of |(s−1)ζ(s)| at level k stays above a threshold. Box n
is the region Re s ≥ ½ + 1/(2n+2), |s| ≤ n. The boxes are nested and exhaust the part of the
half-plane to the right of the critical line.

| Statement | Theorem | Label |
|---|---|---|
| RH ⇔ ∀ n ∃ k, `rhTest n k = true`: every search halts | `rh_iff_halts` (W749) | reformulation |
| If some function K has `rhTest n (K n) = true` for all n, then RH | `rh_of_bound` (W749) | proved (implication) |
| RH ⇔ ∀ n, `rhTest n (3·modKbox (kbX n) + 2) = true`, with `kbX` a closed-form function | `rh_iff_pi01X` (W754), `rh_iff_pi01Y` (W755) | reformulation |
| The instances n ≤ 302 of that sentence hold | `pi01_prefix` (W755) | proved |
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

### 6.1 Tile certificates (Conjecture B)

A second way to prove instances `rhTest n k = true`, at small levels: cover the box by tiles, and
on each tile certify a lower bound for |(s−1)ζ(s)| from one Taylor expansion (`CertSys`,
W756–W763). These runs are **proved instances** with **measured** costs.

| Wave | Kernel-checked | Kernel calls | Time | Peak memory |
|---|---|---|---|---|
| W758 | boxes 0–14, one at a time | | 96 s (box 0) to 1,629 s (box 14) per box | 4.3 GB |
| W759 | boxes 15–22 | 60,061 for boxes 0–22 | about 10.4 h for boxes 0–22 | 4.63 GB |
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
  certificate of polynomial size. `PolyB ⇒ RH` is proved. Nothing is known in the other
  direction, so `PolyB` may be strictly stronger than RH. The only evidence is the table above.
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
| W764 | the deficit: zeros counted minus sign changes located. RH ⇔ the deficit is 0 at every height | reformulation, conditional on `GoodHeights` |
| W765–W766 | bridge "sign changes ≤ zeros"; first sample: 20 sign changes = 20 zeros below 51.5, deficit 0 | proved (one instance; it says nothing new about zeros) |
| R1 (W767) | Rolle link: a sample of Ξ with V sign changes gives a sample of Ξ′ with V − 1 | proved |
| R2, R3 (W768–W770) | counting for ξ′: 19 exact zeros of ξ′ on the line below 51.5 (`xid_zeros51`); the identity D′ + N = D + 1 + N′ between the deficits and counts of ξ and ξ′ (`ddeficit_eq`) | proved |
| R4 (W771–W772) | on the line, 2·Re ζ′/ζ(½+it) = log π − Re ψ(¼ + it/2) (`speiser_line_id`); it is ≤ −1/3 for t ≥ 100 (`speiser_sign`) | proved. The true threshold, near 6.29, is not proved |
| R5 (W773–W774) | box theorems: under sign conditions on the boundary, N′ = N + 1 (`speiser_box`, `rolle_box`) | proved (tools) |
| W775–W780 | the conditions hold at height 51.5, from 37 certified expansions: N′ = 21 for ξ′ | proved. Deficit of ξ′ at that stage: 2 |
| W781–W782 | functional equation for ζ′/ζ and a sign in the strip | proved (tools) |
| W783–W785 (move 1) | a list of located zeros as long as the count is the complete list (`zero_listed`, `simple_all`); one more certified sign of Ξ′ just below 51.5 gives 21 sign changes (`xid_full_515`) | proved. Deficit of ξ′ at 51.5: 0. All 21 zeros of ξ′ in the rectangle are on the line and simple (`xid_online_515`, `xid_simple_515`) |
| W786–W795 (move 2, in progress) | monotonicity ladder: strip principle, far-right sign, growth bounds, monotonicity ⇒ RH (`mono_rh`) | proved tools and one direction of a reformulation (section 10) |
| R6 | Speiser's theorem: RH ⇔ ζ′ has no zero with 0 < Re s < ½ | **not done.** The forward half for height ≥ 12 is step M6 of move 2 (pending). The converse is deferred |

What R6 still needs: ζ and ζ′/ζ for Re s ≤ 0 (the tower defines ζ only on Re s > 0, and ξ
everywhere); a left edge at Re s = −1; heights at which the horizontal edges behave ("good
heights", Levinson–Montgomery); indentation around zeros on the line; and for the converse an
input of Hadamard type. The tower has no Hadamard product and no partial-fraction formula for ξ′/ξ.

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
ξ′ lie on the line is a consequence of RH, and it is not proved.

---

## 8. The axiom-free tower

Goal set on 2026-11-07: finish the axiom-free tower up to the verified height, then build the
thesis on those definitions.

**Height 15: done.** The port of the height-15 proof is complete (6,261 declarations in 230 modules,
plus 70 certificate modules).

**Height 308: about half done, paused since 2026-11-09** (last commit `b9b8a77`, row H249). The
plan is `lean/TDLean/PureReal/PLAN308.md`. The targets are axiom-free counterparts of
`Cx.rh_upto_308T` and `Cx.count_exact_W308`. Of the 258 analytic modules (6,152 declarations),
about 121 modules (3,420 declarations, 56 %) are ported. The counts below are rough: they compare
the plan's module list with the README rows.

| Stage | Content | Status | Left (declarations) |
|---|---|---|---|
| 1 | winding-number core | ported (H146–H179) | 0 |
| 2 | ζ to the right of the line, sharp Euler–Maclaurin | ported (H206–H230) | 0 |
| 3 | Stirling, phase, sign of Z | ported except two constant modules | about 57 |
| 4 | counting zeros | partly (H180–H205) | about 97 |
| 5 | Riemann–Siegel | started (H231–H233, H249) | about 590 |
| 6 | Turing's bound | numeric sides ported (H235–H248); the theoretical chain is not | about 285 or more |
| 7 | assembly: zero lists and the final theorems | not started | about 1,200 semi-generated, plus about 170 |
| certificates | ζ lines at 308 and 344, far parts, the phase family `PPH*` | done | |
| certificates | `PZH*`: ζ(½+it) boxes, 200 of 201 heights | generated and compiled, **not committed, no guards, no README row** | the member for height 51.5 |
| certificates | Riemann–Siegel heights (132 modules in the Constructive tower) | not started | needs stage 5 first |

Total left on the analytic side: about 137 modules and 2,730 declarations. `PLAN308.md` estimated
25 to 150 hours of serial kernel time for the two big certificate families together; the first of
them (`PZH*`) is now built.

---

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
| 1 | No line of work is a route to RH. Finite heights never reach a universal statement. The Π⁰₁ form, the deficit form, the monotonicity form and Speiser are equivalent to RH. `PolyB` is at least as strong | this is the honest ceiling. Statements about progress must say so |
| 2 | The prefix n ≤ 302 holds by proof, at levels far too large to run. `rhTest` cannot be evaluated in the kernel, and its monotonicity in k is not proved | the "halting search" is a definition one reasons about. It is not a program one runs |
| 3 | Tile cost grows like T^2.1 to T^2.2 at fixed distance, and the target needs shrinking distance. Peak memory is 5.42 GB of 8 GB. The covers reach height 105, and beyond about 130 a new correction term is needed | Conjecture B has no supporting law, only three data points |
| 4 | The measured cost exponent of a Riemann–Siegel sign certificate is 0.74, above the expected 0.5, and unexplained | affects any plan for more height |
| 5 | `GoodHeights` assumes located simple zeros at every height | the deficit reformulation is conditional on something open |
| 6 | Closed on 2026-11-13: `simple_308` (W784) | no longer a gap |
| 7 | Speiser's theorem (R6) is missing its foundations. Its forward half for height ≥ 12 is step M6 of move 2 (pending). The converse needs ζ on Re s ≤ 0 and an input of Hadamard type | the sign-change programme has no closing theorem yet |
| 8 | The axiom-free port is paused at about 56 %. 200 `PZH*` files (39 MB) are compiled by every build but are untracked. The progress section of `PLAN308.md` stopped at H148 | risk of losing generated work, and the plan no longer matched the code. A pointer was added today |
| 9 | Documentation drift: `rh_routes.md` describes the Rocq development; `lean/README.md` opens with the older framing (a mathlib-based second check of the Rocq results); three older `RiemannHypothesis` definitions exist in mathlib-based directories | a reader can pick up the wrong statement or the wrong status |
| 10 | Partly closed. The tower now has a maximum principle on rectangles, a Phragmén–Lindelöf principle and a three-lines theorem for vertical strips (W786–W788). It still has no Hadamard product, no partial-fraction formula for ξ′/ξ and no Harnack inequality | each is a tool a future argument is likely to need. In move 2 the three-lines theorem with a rate takes the place of a Harnack inequality |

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

Status on 2026-11-13: the owner chose moves 1 and 2. Move 1 is done. Move 2 is in progress. Moves
0, 3, 4 and 5 are as they were, except that this note is now committed.

### Move 0. Housekeeping

- **`PZH*` family.** 200 generated files under `lean/TDLean/PureReal/` are untracked, yet every
  full build compiles them, because the lakefile builds by directory. Add the audit guards and a
  README row (H250), generate the missing member for height 51.5, and commit them with their
  generator `lean/scripts/genzh_pure.py`.
- Add `__pycache__/` to `.gitignore`.
- Bring the progress section of `PLAN308.md` up to H249.
- Commit this note, its pointers, and `lean/scripts/axiom_census.py`. Done with the update of
  2026-11-13.

Cost: hours. The other items still need the owner's go-ahead.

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

### Move 2. The monotonicity ladder (main line, in progress)

**Goal.** Prove in the Constructive tower:

- `rh_mono`: RH ⇒ for every c > 0 and every s with Re s ≥ (1+c)/2, |ξ(s − c)| ≤ |ξ(s)|;
- the converse, hence `rh_iff_mono`;
- three consequences of RH: Re ξ′/ξ ≥ 0 to the right of the line; every zero of ξ′ is on the
  line; ζ′(s) ≠ 0 for 0 < Re s < ½ and height at least 12, which is the forward half of Speiser's
  theorem.

In words: at a fixed height, moving a point horizontally towards the critical line never increases
|ξ|. The point s − c is closer to the line than s exactly when Re s ≥ (1+c)/2, and by the
functional equation |ξ| depends only on the height and on the distance from the line.

**Why this move.**

1. It is the structural statement the sign-change programme has been circling. On the line Ξ
   changes sign; off the line |ξ| never turns back. The statement mentions no zeros, no counting,
   no `GoodHeights` and no level function. It is one inequality between two values of ξ. If an
   instance fails, a finite computation shows it. So `rh_iff_mono` would be a second Π⁰₁ form of
   RH, and unlike the one in section 6 it needs no level function.
2. It supplies the half of the ξ′ picture that Rolle cannot. Rolle puts zeros of ξ′ on the line,
   between zeros of ξ. Monotonicity excludes zeros of ξ′ off the line, under RH.
3. It reaches the forward half of Speiser without ζ on Re s ≤ 0, which is what blocks R6 today.
4. Its first two steps are unconditional and reusable: a maximum principle for strips, and the
   sign of Re ξ′/ξ far to the right.
5. The textbook proof uses the Hadamard product, which the tower lacks. The route below avoids it.

**Label.** `rh_iff_mono` is a reformulation. The rest are consequences of RH. The equivalence is
classical (Sondow and Dumitrescu 2010; for ζ, Matiyasevich, Saidak and Zvengrowski 2014). No
novelty is claimed, and none of it is progress on RH itself. The outlines below were written as a
plan, before the work. **The table "Steps and status" says which parts are Lean theorems today.**
The paragraph after it says where the formal route differs from the plan.

**Outline: RH gives monotonicity (step M3, not yet formalised).** Fix c > 0, put a = (1+c)/2,
take X ≥ c + 8, and let R(s) = ξ(s − c)/ξ(s) on the strip a ≤ Re s ≤ X.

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
| M3 | `rh_mono`: RH ⇒ monotonicity, also in a strict form with a rate | pending | |
| M4 | the converse: monotonicity ⇒ RH | **proved**, one direction of the reformulation | `rh_of_nozero` (W792), `mono_rh` (W793) |
| M3 + M4 | `rh_iff_mono` | pending (needs M3) | |
| M5 | RH ⇒ Re ξ′/ξ ≥ 0 right of the line, strict with an explicit bound; hence every zero of ξ′ is on the line | pending | |
| M6 | RH ⇒ ζ′(s) ≠ 0 for 0 < Re s < ½ and height ≥ 12 | pending | |

The formal statement of monotonicity is `XiMono` (`CxMonoDef.lean`), in the coordinate w = s/2:
for every rational γ > 0 and every w with Re w ≥ ¼ + γ/2, |ξ(w − γ)|² ≤ |ξ(w)|².

**Where the formal route differs from the plan.**

- *M1.* See the outline above: a maximum principle first, then the strip principle from it.
- *M2.* The proved margin is 0.1024, from Re ψ(w) ≥ 1.254 for Re w ≥ 4, log π ≤ 1.145 and
  abs(Re ζ′/ζ(s)) ≤ 0.0033 for Re s ≥ 8. The theorem states 1/10.
- *M3a.* The upper bound comes from the integral that defines ξ, as planned: on a strip the
  modulus of ξ is at most a polynomial in the height. It is then weakened to exp(4k + B), because
  exponential type is all that the strip principle needs. The lower bound on Re s ≥ 2 uses
  Stirling's formula in absolute form and the Dirichlet series.
- *M5.* The plan asked for a Harnack-type inequality. The three-lines theorem with a rate is to
  take its place: the strict gain on the far right (M2) gives a gain at every point of the strip,
  which is a strict form of monotonicity, and its derivative gives the sign of Re ξ′/ξ.

**Cost so far.** Ten waves (W786–W795) for M1, M2, M3a and M4. The estimate for the whole ladder
was 10 to 15 waves.

**Checkpoints.** After M1 and M2: reached. After `rh_mono`: pending. After `rh_iff_mono`:
pending. Then M5 and M6.

### Move 3. Resume the axiom-free port to height 308 (parallel track)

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
  of move 2 aims at the forward half at a fraction of that.
- **More height.** The recipe exists. The cost of the counting part grows like T²·log T, and a
  Riemann–Siegel certificate near height 1000 takes about 11 minutes of kernel time. Nothing
  structural is learned.
- **Deeper classical theory** (Vinogradov–Korobov, zero density, Levinson's one third). Real
  additions to the formal library, each a long project, none a route to RH.
- **Jensen polynomials and the Pólya criterion.** They would fit the sign-variation calculus
  (SV1–SV4). Not evaluated for this note.

### Decisions for the owner

1. The main line. Decided on 2026-11-13: moves 1 and 2 (the monotonicity ladder).
2. This note and its pointers are committed. Open: whether to integrate and commit the 200
   `PZH*` files with their generator (move 0).
3. Open: whether to run the port (move 3) as a second agent alongside the main line.
4. The thesis document and the progress map are brought up to date when move 2 is complete.

---

## 11. How this was checked

For this note (2026-11-13, first version and update):

- The headline statements were read in the source files named above.
- Axiom footprints were read from the audit files. `lean/scripts/axiom_census.py` gives the
  census: 1,147 audit files, 22,896 `#print axioms` commands, 22,352 distinct names. Of the 9,330
  distinct names guarded for the Constructive tower, 8,780 have `[propext, Quot.sound]`, 302 have
  `[propext]`, 248 have no axioms, and none has `Classical.choice`. Of the 10,526 for the PureReal
  tower, 10,482 have no axioms; the other 44 are in `PureRealWave8.lean`, the bridge to the
  Constructive tower, by design. The 1,732 names that do use `Classical.choice` belong to the
  mathlib-based areas and to bridges into mathlib (Spectral 1,693, Core 18, NumberTheory 13,
  Symbols 8).
- The last full build log ends with "Build completed successfully (9621 jobs)" and exit code 0.
  It was run on 2026-11-13 for the update of this note and includes the W795 modules. On the same
  day `scripts/check_sorry.sh` reported 5,886 files clean.
- Costs, timings and memory figures are quoted from the wave notes and README rows. They were not
  measured again.
- The plan in move 2 was a paper sketch in the first version of this note. Its steps M1, M2, M3a
  and M4 are Lean theorems now (section 10). Two numbers had been checked in floating point for
  the first version: the margin 0.1056 in step M2 (the proved margin is 0.1024), and the zero of
  Ξ′ at height 50.84 (W785 proves the sign change).

To check again, from `lean/`:

```sh
python3 scripts/axiom_census.py
cat TDLean/Audit/*.lean | grep -c '^#print axioms'                        # 22896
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
- J. Sondow, C. Dumitrescu, *A monotonicity property of Riemann's xi function and a reformulation
  of the Riemann hypothesis*, Period. Math. Hungar. 60 (2010) 37–40. arXiv:1005.1104.
- Yu. Matiyasevich, F. Saidak, P. Zvengrowski, *Horizontal monotonicity of the modulus of the zeta
  function, L-functions, and related functions*, Acta Arith. 166 (2014) 189–200. arXiv:1205.2773.
- B. Rodgers, T. Tao, *The de Bruijn–Newman constant is non-negative*, Forum Math. Pi 8 (2020).
- D. Platt, T. Trudgian, *The Riemann hypothesis is true up to 3·10¹²*, Bull. London Math. Soc. 53
  (2021).

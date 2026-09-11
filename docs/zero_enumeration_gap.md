# The zero-enumeration gap (Gap A) — **CLOSED**

> `XiGreedyEnum.xi_zero_enumG_exists : exists rho Gseq, ZeroEnumG rho Gseq`, unconditional
> and axiom-clean. The obstruction was description, not choice, and the construction is a
> greedy sweep in the order (|z|, Im z): at each step take the lex-least zero not yet used
> to its full multiplicity. What follows is the audit that led there, kept for the record.

What it would take to *construct* an enumeration of `XiC`'s zeros, rather than assume one.
Written after a direct audit of the axiom budget, the counting machinery, and the
`ZeroEnum`/`ZeroEnumG` call sites. Every claim below was checked against source, not recalled.

## 1. The problem

`ZeroEnumG rho Gseq` (`spectral-theory/XiHcof.v:53-59`) is **assumed in 13 files and proved
in none**. It gates the whole Hadamard chain — `XiHadamardOrderOne.xi_hadamard_factor`,
`XiSubQuadLog.xi_subquadlog`, `XiLogDerivZeros.xi_logderiv_zeros` — and hence any de la
Vallée Poussin zero-free region built on the partial-fraction expansion of `ζ'/ζ`.

The companion hypothesis `Hlow : forall n, 1 <= Cmod (rho n)` was reduced to a
normalisation question by `XiZeroModulus.xi_zero_modulus_lower`; see that file's footer.

## 2. The obstruction is not choice

`spectral-theory/XiZeroEnum.v:9-16` says turning the per-radius zero lists into a function
"is exactly `choice`", and `spectral-theory/CZeroFactorDisk.v:34-40` says extracting a
derivative function from pointwise holomorphy "would need a choice axiom this development
does not use". **Both overstate the obstruction.** `XiTMSelect.v:13-20` draws the line
correctly and is the accurate statement in the repo.

The four-axiom budget already contains three `Prop`→data eliminators:

| mechanism | gives | already used at |
|---|---|---|
| `Raxioms.completeness : forall E : R -> Prop, bound E -> (exists x, E x) -> {m \| is_lub E m}` | an **arbitrary Prop predicate** → a real, as data | `LimSup.v:94-105` builds a whole `nat -> R`; `Ell2.v:592` builds an ℓ² limit vector |
| `sig_forall_dec`; `ConstructiveEpsilon.epsilon_smallest` (axiom-free) | `(exists n : nat, P n) -> {n \| P n}`, with minimality | `XiTMSelect.natsel:40` |
| `sig_not_dec` + `classic` | `{P} + {~P}` for **any** Prop | `CDescription.prop_dec` |

`completeness` is a **Lemma**, not an Axiom — `Raxioms.v:453`, proved from
`sig_forall_dec`/`sig_not_dec`. `R` itself is sealed by opaque ascription
(`RbaseSymbolsImpl : RbaseSymbolsSig`, `Rdefinitions.v:65`), so its Dedekind-cut
representation is inaccessible and `completeness` is the only way in.

The operative distinction is therefore

> **choice** (pick one of many) — out of budget, versus
> **description** (name the unique one) — in budget.

`CDescription.v` makes this concrete: `R_definite_description`, `C_definite_description`,
and `Cderiv_fun`, which manufactures a derivative *function* from pointwise existence
using only `is_Cderiv_unique` and `completeness`. `prop_dec`'s `Print Assumptions` is
exactly `sig_not_dec` + `classic`.

An enumeration ordered by (modulus, then argument) is uniquely determined, hence
*describable*. Note that `XiZeroEnum.v:21-26` discards sortedness "for no gain" — but for
construction sortedness is precisely the gain, since it is what makes the enumeration
canonical.

## 3. The geometry: three instruments that never meet

**Jensen is an exposure meter.** `∫log|ξ|` around a circle, minus `log|ξ(0)|`, bounds how
many zeros fit inside. It measures total darkness, never what cast it. *Every* count in the
repo has the shape `INR (length L) <= bound` with `L` an **input** —
`ZetaWindowCount.zeta_window_count:514`, `ZetaNTBound.zeta_N_bound:182`,
`XiZeroDensity.xi_count_peel:150`, `CPeelBound.peel_count_explicit:173`. Every one would be
true of a function with no zeros at all. Upper bound, and blind.

**IVT on the critical line is a tripwire.** `xir t = Re XiC(1/2+it)`
(`CoherenceSingularity.v:94`) is real-valued; a certified sign change forces a zero between,
and `IVT_interv` returns its location as **data** (`ZeroCounting.sign_change_zero_up:78`).
This is the only place in the repo where a zero becomes an object rather than a bound. It
has fired nine times — `NineZeros.nine_zeros:63`, heights ≤ 49, each zero pinned to an
interval of width 3–6, sign facts by `vm_compute` quadrature. `ZeroCountSandwich:54` brackets
the count in `|z| < 50` between 9 and `Bxi 50 ≈ 731`. But the tripwire sees only zeros *on
the line*, and only where a wire was laid by hand.

**The argument principle is the reconciliation** — `CArgPrincipleRect.arg_principle_rect:244`,
axiom-clean — but it has **never been pointed at `XiC` or `zetaC`**; its only consumer is a
toy example on `f(z) = z`. And even it takes the count as `length l` of a *hypothesised*
list, so it does not manufacture a number either.

The enumeration lives exactly where the meter and the tripwire meet. They do not meet.

**What a construction would look like.** You never pick a zero. You sweep a circle outward
from the origin and record the radii at which the zero count jumps; each such radius is the
supremum of a definable set, and `completeness` turns a supremum into data. Then you sweep a
ray around each critical circle for the angles. A radar scan, not a selection — which is why
no choice is needed.

**Status of the scan.** The count is `XiCountData.Ncount` (blocker 2). The radii are
`XiJumpRadius.rjump n := sup { r >= 0 | Ncount r <= n }`, data via `completeness`, and
`XiJumpRadius.rjump_attained` proves a zero sits at modulus *exactly* `rjump n` — not
merely arbitrarily close. That is where a limit would have forced a convergent-subsequence
extraction, i.e. choice; finiteness is used instead, via `Ncount_left` (the staircase is
left-continuous, because a peel list at radius `t` has finitely many elements all of modulus
strictly below `t`, so it is already a peel at a smaller radius) and `mingap` (only finitely
many moduli occur near `rjump n`, so there is a genuine gap unless a zero sits on it).
Multiplicity as data is `XiMultiplicity.Mult` (same technique). And the `Gseq` half of the
assembly is **gone**: `XiGseqSkolem.ZeroEnum_to_ZeroEnumG` proves
`forall rho, ZeroEnum rho -> exists Gseq, ZeroEnumG rho Gseq`, because the cofactor of a
given list is *unique* (`CFiniteCancel.prodfac_cancel`) and a unique object can be named by
`C_definite_description` without being chosen. `XiHcof.v:15-22` called that step "exactly the
`choice` we deferred"; it is description. So the whole Hadamard chain now rests on
`ZeroEnum rho` alone.

The angular tie-break is `XiLexCount`: `Nlex r t` counts lexicographically below `(r, t)`,
`Nlex_jump` puts a zero at every jump, and `lex_jump_attained` pins the second coordinate
exactly, by the same finiteness argument (`gapf`, the coordinate-generic form of `mingap`).
`zero_determined` closes the design question: since `ZetaOpenStrip` gives `0 < Re z`, the
pair `(|z|, Im z)` determines a zero, so the lexicographic order on those two coordinates is
a total order **on the zeros** — no third tie-break, and no invented order on `C`.

**The analysis is now finished.** `XiPeelExtend.peel_iff_sub_mult` characterises peel lists
combinatorially — given that its members are zeros, `XiPeel s` holds **iff**
`count_occ s w <= Mult w` for every `w` (upper half `Mult_count`, lower half
`sub_mult_peel`, built on `peel_add_one`, which extends a peel list by any not-yet-saturated
zero). Consequently `XiPeelExtend.ZeroEnum_of_spec` reduces `ZeroEnum rho` to four purely
combinatorial conditions on `rho`: every term is a zero; no zero is over-counted; the moduli
escape; each disk is eventually exhausted to full multiplicity. Nothing in that reduction
differentiates, integrates or estimates anything.

`XiGreedyEnum` exhibits such a sequence. Greedy — take the lex-least unsaturated zero — and
the whole thing turns on `grho_mono`: a zero unsaturated now was unsaturated earlier too, so
if it were lex-smaller it would already have been taken. Hence the sequence is
lex-nondecreasing, and both remaining conditions are pigeonhole on that, against
`Ncount B` as the number of slots in a disk.

Note that `rjump`/`rjump_attained` and `lex_jump_attained` are **not used**: greedy takes a
minimum over a *finite* candidate set rather than a supremum, so no attainment step is
needed. They remain the sharper statements about where the count jumps.

## 4. What actually blocks it — mathematics, in order

1. ~~**Infinitude of the zeros.**~~ — **CLOSED.** `XiInfinitelyManyZeros.xi_zero_outside`:
   ξ has a zero outside every finite list, unconditionally. The route described here was
   the one taken: assume every zero lies in `|z| < R0`, peel, show the cofactor entire and
   zero-free (`XiFiniteFactor`) with sub-quadratic log (`XiFiniteSubQuad`), apply
   `CBorelBound.order_one_step_uncond` to get `ξ = prodfac l · A · e^{bz}` — exponential on
   the real axis — and contradict `XiRealGrowth.xi_real_growth`, which is factorial because
   `Γ(2N/2) = (N−1)!` and `StirlingSharp.Tlog_sharp` gives `ln(N!) ≥ N ln N − N + 1`.
   No Jensen anywhere; the Hadamard factorisation does the same bookkeeping. ~230 lines.
2. ~~**No count is ever data.**~~ — **CLOSED.** `XiCountData.Ncount : R -> nat`, with
   `Ncount_spec`/`Ncount_max` (it *is* the maximal peel length), `Ncount_mono`, and the
   payoff `Ncount_jump`: where the count jumps there is a zero. Two things made it
   reachable — `XiPeelEntire.xi_XiPeel`, which inhabits the predicate
   `PeelLenR R n := exists l, XiPeel l /\ moduli < R /\ length l = n` (bounded above by
   `xi_count_peel`), and `CDescription.prop_dec`, which decides any Prop into `Type` from
   `sig_not_dec` + `classic`, so the axiom-free `ConstructiveEpsilon.epsilon_smallest` can
   search `nat` for the least `n` with no peel of length `n+1`. The search is over `nat`,
   exactly the case the budget affords. Checked against the nine certified zeros:
   `Ncount_50_ge_9`.
3. **Directedness** — *mostly dissolved; a precise residue remains.* This was twice
   mis-stated. It does **not** block making the cofactor entire: `cofactor_zero_free`'s
   factorisation identity is already `forall z`, and off the disk `prodfac l` never
   vanishes, so G is the quotient there and entire by overlap
   (`XiPeelEntire.peel_cofactor_entire`, no hypotheses). Nor is it what `XiPeel` asks —
   `XiPeel s` mentions no radius, and `XiPeelEntire.xi_XiPeel` now proves it outright for
   the complete list at each radius, the first concrete `XiPeel` in the repo. Set-level
   containment across radii is `XiPeelEntire.peel_incl` (five lines, from completeness).
   **Multiset containment is now available.** `XiMultiplicity.Mult : C -> nat` is the order
   of vanishing as **data** (same `prop_dec` + `epsilon_smallest` route as `Ncount`, with
   `MultLen w k := XiPeel (repeat w k)`); `Mult_count` bounds any peel list's count of `w`
   above by `Mult w`; and `XiMultTransfer.MultTransfers_holds` supplies the matching lower
   half — after peeling any list not containing `w`, the full multiplicity of `w` survives
   in the cofactor. The obstruction `CZeroListFactor.v:30` names ("`F = (z−w)·H` says
   nothing about `H w`") is sidestepped rather than solved: because `Mult` knows the answer
   as a number, the two factorisations can be *compared*, the common `(z−w)^k` cancels off
   `w`, and `CFiniteCancel.ptcont_eq_off_finite` closes the single puncture by continuity.
4. **`Gseq` needs the derivative at each peeled zero.** In budget, by §2 — this one is
   solved by `CDescription.Cderiv_fun`.

## 5. Clause audit: most of `ZeroEnum` is dead

Measured by grepping every destructuring of `ZeroEnum`/`ZeroEnumG`:

| clause | status |
|---|---|
| 1 — `rho n <> C0` | used (`XiHcof.v:86,125`, `XiHcofCoh.v:68`), but **re-derived from `Hlow`** at `XiLogDerivZeros.v:284-287`, so redundant |
| 2 — moduli escape | **never used anywhere.** Destructured and rebuilt at `XiHcof.v:63` and nowhere applied |
| 3 — every prefix is an `XiPeel` | **the workhorse.** Sole route to `enum_sum_bound` → `hadamard_prod_cv` → `TM`/`Msel`/`Pinf` |
| 4 — per-radius zero-free cofactor | `ZeroEnum`'s form **never used**; `ZeroEnumG`'s eventually-form used in exactly one place, `XiHcof.Hcof_ne0:120` |

So the live content is clause 3 plus `ZeroEnumG`'s clause 4.

## 6. What is now proved unconditionally

`XiPeelComplete.v` applies `CZeroFree.cofactor_zero_free` to `XiC` — all four of its
hypotheses were already discharged in `XiZeroCount.v`, and no file had ever applied it:

```coq
xi_peel_complete : forall R, 0 < R -> exists l G,
  (forall z, XiC z = Cmul (prodfac l z) (G z))
  /\ disk_holo G (4*R+2) /\ ptcont G
  /\ (forall w, In w l -> Cmod w < R) /\ (forall z, Cmod z < R -> G z <> C0)

xi_zeros_caught : ... /\ (forall z, Cmod z < R -> XiC z = C0 -> In z l)
```

`XiPeelEntire.v` then upgrades this to `XiPeel` proper, unconditionally:

```coq
xi_XiPeel : forall R, 0 < R -> exists l,
  XiPeel l /\ (forall w, In w l -> Cmod w < R)
           /\ (forall w, In w l -> XiC w = C0)
           /\ (forall z, Cmod z < R -> XiC z = C0 -> In z l)
```

with two corollaries that were previously unreachable: `xi_disk_count`
(`INR (length l) <= Bxi R`, **with multiplicity**, for the actual zeros of a disk) and
`xi_disk_invsq` (`sumlist invsq l <= 4·agrow`, likewise).

## 7. Cost

| option | cost |
|---|---|
| what is done here | ~230 lines, landed, axiom-clean |
| infinitude of zeros (blocker 1) | **done**, ~230 lines (`XiRealGrowth`, `XiFiniteFactor`, `XiFiniteSubQuad`, `XiInfinitelyManyZeros`) |
| full polar-scan construction | est. 1500–2000+ lines, gated on blocker 1 |
| `Hlow` constant 1 → r0 | 18 files, 188 occurrences, load-bearing in exactly one (`XiHadamardUnif.dev_unif:113-121`) |
| add a fifth axiom (functional choice) | a few lines — but every downstream theorem then carries it |

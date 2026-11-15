# Stage B, part 2: definition fidelity of ζ, ξ, the RH statement and the zero counts

Date: 2026-11-15. Repository state: commit `3bd5cca` (Constructive W807, PureReal H250). Plan:
`docs/audit_plan.md`, stage B. Part 1 (number systems, exp, log, π, Γ in general) is a separate note; this
part relies on it for the meaning of `R.Le`, `R.Eqv` and the arithmetic of `Cx`.

**The Riemann hypothesis is open. Nothing in this repository proves it, and this audit does not change that.**
The question here is narrower: do the Lean definitions mean the classical objects, so that the statements built
on them say what the documents say?

Method. Source read-through of the definitions and the identities that pin them down; axiom footprints from the
proof database (`python3 scripts/proofdb/proofdb.py .lake/proofdb/proofdb.sqlite axioms NAME`, run from `lean/`);
numerical cross-checks of every certified value of four families against mpmath 1.3.0 at 40–50 digits. No build,
no Lean process, no git operation. Unless stated otherwise every name below is in `TDLean.Constructive.Cx`, and
every footprint quoted as "PQ" is `[propext, Quot.sound]` (none uses `Classical.choice`); "none" means no axioms.

**Result in one line.** No disagreement found. The definitions of ζ, ξ, Ξ, the RH statement, the zero count and
"simple zero" agree with the classical objects. `RiemannHypothesis` is classically equivalent to the usual RH and is
not vacuous. All 936 certified numerical values checked (201 + 201 ζ boxes, 333 signs of Ξ, 201 phase boxes) and the
143 zero windows agree with mpmath. The risks found are about presentation and missing bridge theorems, not about
correctness (section 8).

---

## 1. Conventions that the reading depends on

| Item | Lean | Reading | Checked |
|---|---|---|---|
| Constructive rationals | `structure Q where num : Int; den : Nat; den_pos` (`Constructive/Rat.lean`) | `⟨a, b, _⟩` is a/b | `invSucc n = ⟨1, n+1, _⟩` = 1/(n+1) |
| PureReal rationals | `def frac (k : Z) (j : Nat) : Q := ⟨k, Z.ofNat (j + 1), _⟩` (`PureReal/Rat.lean:48`); `Z.ofNat k = ⟨k, 0⟩` (`PureReal/Int.lean:43`) | `Q.frac (Z.ofNat a) b` is **a/(b+1)** | yes, from the definitions; confirmed by the 201 PZH boxes (section 7.2), whose numbers only fit with this reading |
| Norm on `Cx` | `norm z = |Re z| + |Im z|` (`CxDeriv.lean:25`) | the ℓ¹ norm; between |z| and √2·|z| | positivity of `norm` ⇔ z ≠ 0, so every "apart from 0" statement means the usual thing |
| `ZStrip j s` | `R.Le (R.ofQ (invSucc j)) s.re` (`CxZetaCont.lean:352`) | Re s ≥ 1/(j+1) | union over j is Re s > 0 |
| Coordinate of ξ | `Xi w`, `w = s/2` | critical line Re w = 1/4 | `wLine t = ⟨1/4, t/2⟩` (`CxXiConj.lean:81`), i.e. s = ½ + it |
| `hf` | ½ | | |

---

## 2. ζ

### 2.1 Dirichlet series, `zeta`

- **Classical:** ζ(s) = Σ_{n≥1} n^{−s} for Re s > 1.
- **Lean** (`CxZeta.lean:155`):
  ```lean
  def zeta (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx := (zetaSeq j s hs).lim
  ```
  `zetaSeq` has partial sums `zsum s` of `npow s n = exp (−s · log(n+1))` (`DirichletTerm.lean:299`) and an
  explicit Cauchy modulus `zμ j`, on Re s ≥ 1 + 1/(j+1).
- **Agreement:** yes. `npow s n = (n+1)^{−s}` with the principal real logarithm `R.lnat n = log(n+1)`.
- **Risks:** none found. The limit is that of a Cauchy sequence with a rate (part 1).

### 2.2 The continuation to Re s > 0: `eta`, `zetaC`, `zeta1`

- **Classical:** ζ(s) − 1/(s−1) extends to an entire function; (s−1)ζ(s) is holomorphic on Re s > 0 with value 1
  at s = 1; η(1) = γ (Euler's constant).
- **Lean** (`CxZetaCont.lean:822, 838`; `CxRH.lean:24`):
  ```lean
  def eta (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
    (dSeq (cterm s) (2 * Kb S) j (cterm_le hs hS)).lim
  def zetaC (j S : Nat) (s : Cx) hs hS (a : Apart s (ofR (R.ofQ 1))) : Cx :=
    inv (s + -ofR (R.ofQ 1)) a + eta j S s hs hS
  def zeta1 (j S : Nat) (s : Cx) hs hS : Cx :=
    ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS
  ```
  with `cterm s n = (n+1)^{−s}(1 − (n+1)·L·φ((s−1)L))`, `L = log(n+2) − log(n+1)`, `φ(w) = (1 − e^{−w})/w` as a
  power series (no division by s − 1). Here "eta" is the regular part ζ(s) − 1/(s−1), **not** the Dirichlet eta
  function; the docstring says so.
- **Identities proved (all PQ):**

  | Identity | Name |
  |---|---|
  | cₙ(s) = (n+1)^{−s} − ((n+1)^{1−s} − (n+2)^{1−s})/(s−1) (telescoping) | `cterm_identity` |
  | `zetaC = Σ n^{−s}` on Re s > 1 (agreement with the Dirichlet series) | `zeta_eqv_zetaC` |
  | η does not depend on the witnesses j, S, hs, hS | `eta_eqv` |
  | η is differentiable on Re s > 0 (hence `zetaC` away from 1, `zeta1` everywhere on Re s > 0) | `eta_hasDeriv`, `zetaC_hasDeriv`, `eta_holoE`, `zeta1_holoD` |
  | simple pole of residue 1: ‖(s−1)ζ(s) − 1‖ ≤ B‖s − 1‖ | `zetaC_residue` |
  | `zeta1 = (s−1)·zetaC` away from 1 | `zeta1_eq` |
  | Euler–Maclaurin form ζ_E on Re s > −3 agrees with `zetaC` | `zetaE_eqv_zetaC` (CxEMAgree) |
  | ζ_E(s̄) = conj ζ_E(s) | `zetaE_conj` |
  | `eulerGamma := eta 0 1 1 …` = Σ (1/(n+1) − log((n+2)/(n+1))) = γ | definition (`CxZetaCont.lean:847`) |

- **Agreement:** yes. Agreement with Σ n^{−s} on Re s > 1 plus holomorphy on Re s > 0 determine the function
  uniquely (identity theorem), so `zetaC` is the classical ζ on Re s > 0, s ≠ 1, and `zeta1` is (s−1)ζ(s). The ζ
  boxes of section 7 confirm this numerically on the critical line.
- **Functional equation:** proved for the completed function Λ (section 3.2), for ξ (`Xi_symm`), and for ζ′/ζ in
  the strip (`logd_fe`, PQ). There is no separate statement ζ(1−s) = χ(s)ζ(s), and ζ is not defined at all for
  Re s ≤ −3 (the Euler–Maclaurin form `zetaE` stops at Re s > −3). Neither is needed for RH as stated.
- **Risks:** none for correctness. Naming: `eta` could be mistaken for the Dirichlet eta function by a reader of
  the code (low; the docstring is clear).

### 2.3 Γ (only as far as ξ needs it)

- **Lean** (`CxGamma.lean:499`): `Gam j S s hs hS = ∫_ℝ e^{su − e^u} du` as two series of unit integrals, on
  Re s ≥ 1/(j+1). This is ∫₀^∞ t^{s−1}e^{−t} dt after t = e^u.
- **Proved (PQ):** Γ(1) = 1 (`Gam_one`), Γ(s+1) = sΓ(s) (`CxGammaRec`), a positive lower bound for |Γ| on
  Re s > 0 (`gam_low`), Stirling with explicit remainder (`stirling_all`), π^{−w}Γ(w) = C·e^{E(t)} on the line
  (`zGam_phase`). Γ(1) = 1 and the recurrence, with log-convexity implicit in the integral, pin Γ down
  (Bohr–Mollerup); the phase check of section 7.4 also confirms arg Γ(¼ + it/2) numerically.
- **Risks:** none found here (the general audit of Γ is part 1).

---

## 3. ξ and Ξ

### 3.1 `Xi`

- **Classical:** ξ(s) = ½ s(s−1) π^{−s/2} Γ(s/2) ζ(s), entire, ξ(1−s) = ξ(s), ξ(s̄) = conj ξ(s), ξ(0) = ξ(1) = ½,
  and Riemann's integral form ξ(s) = ½ + ½ s(s−1) ∫₁^∞ ψ(x)(x^{s/2} + x^{(1−s)/2}) dx/x, ψ(x) = Σ_{n≥1} e^{−πn²x}.
- **Lean** (`CxXi.lean:55, 62`; `CxFE4.lean:252`; `CxFE1.lean:131, 173`):
  ```lean
  def Lz (w : Cx) : Cx := Iw w + Iw (hf + -w)
  def Xi (w : Cx) : Cx := (ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w + hf
  ```
  with `Iw v = ∫₀^∞ e^{v u⁺} ψ(e^{u⁺}) du` (`HInt` of the θ-series `thTc v m u = thT v m (u⁺)`, terms
  e^{vu − π(m+1)²e^u}). With x = e^u and s = 2w: x^{s/2} = e^{wu}, dx/x = du, and ½ s(s−1) = w(2w−1) = 2w(w − ½).
  So `Xi` is exactly Riemann's integral form, total in w (no side conditions).
- **Identities proved:**

  | Identity | Name | Footprint |
  |---|---|---|
  | ξ entire (holomorphic on every disk) | `Xi_holo` | PQ |
  | ξ(½ − w) = ξ(w), i.e. ξ(1 − s) = ξ(s) | `Xi_symm` | PQ; PureReal `C.Xi_symm`: none |
  | ξ(0) = ½ | `Xi_zero` | PQ |
  | ξ = 2w(w − ½)·Λ(w) where Λ is defined (w ≠ 0, ½) | `Xi_eq` | PQ |
  | **ξ(w) = 2w(w − ½)·π^{−w}Γ(w)·ζ(2w)** on Re w ≥ 1/(j+1), ‖w‖ ≤ S, ‖w − ½‖ ≥ 1/(k+1) | **`Xi_strip`** (`CxXi.lean:127`) | PQ; PureReal `C.Xi_strip`: none |
  | the same with ζ written as `zetaC` of 2w: π^{−w}Γ(w)ζ_C(2w) = Λ(w) | `zeta_strip` (`CxStripId.lean:558`) | PQ; PureReal: none |
  | Mellin form for Re w > ½: π^{−w}Γ(w)ζ(2w) = Λ₀(w) + ½(1/(w−½) − 1/w) | `fe_mellin` | PQ |
  | Λ(½ − w) = Λ(w) | `LamC_symm` | PQ |
  | ξ(s̄) = conj ξ(s) | `cj_Xi` | PQ |
  | a zero of (s−1)ζ(s) with Re s ≥ ½ is a zero of ξ at s/2 | `xi_zero_of_zeta1` | PQ |

  The polar part checks out by hand: −1/s − 1/(1−s) at s = 2w is −1/(2w) + 1/(2(w−½)) = ½(1/(w−½) − 1/w) = `Pol`.
  The identity asked for in the brief, ξ(w) = w π^{−w} Γ(w) (2w−1) ζ(2w), is `Xi_strip` (2w(w−½) = w(2w−1)).
- **Domain of `Xi_strip`:** Re s > 0 and s ≠ 1. It covers the whole critical strip. On Re s ≤ 0, ξ is pinned
  down by `Xi_symm` and analytic continuation.
- **Agreement:** yes. Also numerically: ξ(½) = 0.4971207781883141 (mpmath), consistent with the certified Ξ signs
  (section 7.3).
- **Risks:** none for correctness.

### 3.2 `Xid`, `Xidd` (CxEntire.lean)

- **Lean:** `xiEnt : Ent Xi Xid` records that `Xid` is the derivative of `Xi` on every disk, with moduli
  (`CxEntire.lean:165`); `Xidd w := xiEnt.dd w` is read off the Taylor series, and `xidEnt : Ent Xid Xidd`.
  Derivatives are unique (`deriv_unique2`), so both are pinned down.
- **Meaning:** `Xid = dξ/dw = 2·ξ′(s)`, `Xidd = 4·ξ″(s)`. Statements of the form "‖Xid w‖ ≥ q" are therefore
  equivalent to ξ′(s) ≠ 0 with a rate.
- **Footprints:** `xiEnt`, `Xidd`: PQ.
- **Risks:** none. The docs should keep saying "derivative in w" where a constant matters (e.g. `rho15_simple`'s
  bound 1/96000 is in w, i.e. |ξ′(ρ₁)| ≥ 1/192000 in s; the docstring says this).

### 3.3 The line function `RXi`, and `RXd`, `RXdd`

- **Classical:** Ξ(t) = ξ(½ + it), real and even for real t; its real zeros are the zeros of ζ on the critical
  line.
- **Lean:**
  ```lean
  def RXi (t : R) : R := (Xi (wLine t)).re                          -- CxXiConj.lean:90
  def RXd (t : R) : R := -(R.ofQ (invSucc 1) * (Xid (wLine t)).im)  -- CxXiRolle.lean:54
  def RXdd (t : R) : R := -(R.ofQ (invSucc 3) * (Xidd (wLine t)).re) -- CxLaguerreT.lean:31
  ```
- **Check of the chain rule:** w(t) = ¼ + it/2, so dw/dt = i/2. d/dt Ξ = (i/2)·Xid, whose real part is
  −½ Im Xid = `RXd`; d²/dt² Ξ = (i/2)²·Xidd = −¼ Xidd, real part −¼ Re Xidd = `RXdd`. Correct. Taking `.re` loses
  nothing: Im ξ(½ + it) = 0 is proved (`Xi_line`, `Xi_im_zero`, PQ; PureReal `C.Xi_line`: none), and evenness is
  `RXi_even` (PQ).
- **Agreement:** yes. Sign convention: Ξ(0) = ξ(½) > 0, the classical one. All 333 certified signs agree with
  mpmath (section 7.3).
- **Risks:** none.

---

## 4. Is `RiemannHypothesis` the Riemann hypothesis?

### 4.1 The statement

`lean/TDLean/Constructive/CxRH.lean:39` (footprint of the definition: PQ):

```lean
def RiemannHypothesis : Prop :=
  ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
      ∃ k, R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S s hs hS))
```

In words: for every s with Re s ≥ 1/(j+1) and ‖s‖ ≤ S, if |Re s − ½| ≥ 1/(m+1), then ‖(s−1)ζ(s)‖ ≥ 1/(k+1)
for some k.

**Classical RH:** every zero of ζ with 0 < Re s < 1 has Re s = ½.

### 4.2 Verdict

**Yes. Classically, `RiemannHypothesis` is equivalent to the Riemann hypothesis.** It is neither weaker nor
stronger, and it is not vacuous. Constructively it is the apartness form. The repository proves it equivalent to
the negative form "no exact zero right of the line", so the choice of the ∃k form loses nothing.

### 4.3 Reasoning, side condition by side condition

1. **`ZStrip j s` (Re s ≥ 1/(j+1)).** Every s with Re s > 0 satisfies it for some j, and j is universally
   quantified, so the region is the open half-plane Re s > 0. It contains the whole critical strip
   0 < Re s < 1. It also contains Re s ≥ 1, where ζ has no zero classically (Euler product for Re s > 1,
   de la Vallée Poussin/Hadamard on Re s = 1) and where `zeta1(1) = 1`. Including Re s ≥ 1 therefore adds only
   true facts. Excluding Re s ≤ 0 loses nothing: zeros there are the trivial zeros −2, −4, …, plus none on Re s = 0
   (by the functional equation from Re s = 1). The repository even proves the left half from the right half
   (`zfhp_rhU`, with `left_G_low` via the functional equation, PQ).
2. **`hS` (‖s‖ ≤ S).** Every s has such an S, and S is universally quantified. This is a bookkeeping witness, not
   a restriction. `eta_eqv` shows that the value does not depend on j, S or the proofs.
3. **The gap from the line, 1/(m+1) ≤ |Re s − ½|.** Classically the union over m is Re s ≠ ½. Since m is
   universally quantified, every point off the line is covered. Nothing is excluded except the line itself.
4. **The conclusion ∃k, 1/(k+1) ≤ ‖zeta1‖.** Classically this says zeta1(s) ≠ 0 (the ℓ¹ norm is positive exactly
   when z ≠ 0). For s ≠ 1, zeta1(s) = (s−1)ζ(s) ≠ 0 ⇔ ζ(s) ≠ 0 (`zeta1_eq`). At s = 1, zeta1 = 1. So the statement
   says "ζ has no zero with Re s > 0, Re s ≠ ½", which is classical RH.
5. **Is the ∃k form the right constructive reading of "no zero"?** It is the apartness form, constructively
   stronger than ¬(ζ(s) = 0) at a single point. But the repository proves the converse globally:
   `rh_of_nozero` (CxMonoConvDich, PQ) derives `RiemannHypothesis` from the purely negative hypothesis "for every
   m, (s−1)ζ(s) = 0 is impossible for Re s ≥ ½ + 1/(m+1)". It carries rates in from Re s = 5/2 square by square,
   then uses the functional equation for the left half. So "apart" and "not zero" give equivalent global
   statements here. Uniformity is also free: `rh_iff_rhU` and `rh_iff_rhUD` (rates as data) are proved without
   the fan theorem.
6. **Is `zeta1` really (s−1)ζ(s)?** Yes (section 2.2): agreement with Σ n^{−s} on Re s > 1 (`zeta_eqv_zetaC`) and
   holomorphy on Re s > 0 (`eta_hasDeriv`) fix it. Also `Xi_strip` ties it to `Xi`, whose integral definition is
   independent of the series.
7. **Non-vacuity: would a zero off the line falsify it?** Yes. Suppose ζ(ρ) = 0 with 0 < Re ρ < 1 and Re ρ ≠ ½.
   Choose j with 1/(j+1) ≤ Re ρ, S ≥ ‖ρ‖, and m with 1/(m+1) ≤ |Re ρ − ½|. Then ‖zeta1(ρ)‖ = 0, and 1/(k+1) ≤ 0 is
   false for every k. The repository runs this exact argument for a related statement:
   `no_zfhp_below_half` (CxOpen, PQ) instantiates the same template (`ZeroFreeHalfPlane σ₀`, identical except for
   the hypothesis on Re s) at the certified zero ½ + i·t₁ and derives `False`. This shows three things: the
   template can be refuted; `zeta1` does vanish at a real zero (via `zeta_zero_15`, `zeta1_eq`); and `R.Le` is not
   trivially true. The hypotheses are satisfiable: any s off the line in the strip satisfies them, for example
   s = 3/4.
8. **Independent anchors.** `RiemannHypothesis` is proved equivalent (all PQ) to:
   - `MertensHalf` (`rh_iff_mertensHalf`): ∀m ∃C ∀n, |M(n+1)| ≤ C(n+1)^{½+1/(m+1)}. This is an arithmetic
     statement about the Möbius function, which is pinned down by `Factor.mertens_identity`
     (Σ_{d≤x} μ(d)⌊x/d⌋ = 1). This is Littlewood's classical equivalence;
   - a power saving in the prime number theorem (`rh_iff_psaving`); `RedhefferHalf`; `∀n, Loc n`; the
     monotonicity forms; the halting form `rh_iff_halts`.

   The equivalence with `MertensHalf` matters most for fidelity. Even if the analytic definitions had a subtle
   defect, the statement would still have to be equivalent to an elementary statement about μ that classically is
   RH. A defect would have to be compensated exactly in a long chain of proved theorems to go unnoticed.

### 4.4 The variants

| Name | Lean form (abridged) | Relation | Footprint |
|---|---|---|---|
| `RiemannHypothesisU` (CxOpen.lean:61) | ∀ m S j₀, ∃ k, ∀ s with ‖s‖ ≤ S, Re s ≥ 1/(j₀+1), |Re s − ½| ≥ 1/(m+1): ‖zeta1 s‖ ≥ 1/(k+1) | `rh_iff_rhU` (no fan theorem) | PQ |
| `RiemannHypothesisUD` (CxRHUData3.lean:29) | the same with k given as a function (a `Type`) | `rh_iff_rhUD : RiemannHypothesis ↔ Nonempty RiemannHypothesisUD` | PQ |
| `Loc n` (CxRHModulus.lean:38) | RH restricted to |Im s| ≤ n | `rh_iff_loc : RH ↔ ∀ n, Loc n` | PQ |
| `Robin` (CxRH.lean:63) | ∀ n ≥ 5041, ∃ m, σ(n) + 1/(m+1) ≤ e^γ · n · logC 0 (log n) | classically Robin's criterion; **no equivalence with RH is proved** | definition PQ |

Remarks on `Robin`. `σ` is computed by `sigmaUpTo` (checked by `decide` on 6 and 12). `eulerGamma.re = η(1) = γ`.
`R.logC 0 y = log(max(1, y))` (`LogDeriv.lean:68`); since log n ≥ log 5041 ≈ 8.5 > 1 the clamp is inactive, so
the right side is e^γ n log log n. The strict inequality with a rational margin is the classical strict
inequality. The form agrees with Robin (1984). It is only a statement; nothing depends on it.

### 4.5 What is not there

There is no single named theorem "RiemannHypothesis ↔ every zero of `Xi` with 0 < Re w < ½ has Re w = ¼". The
finite-height results (`rh_upto_15`, `rh_upto_308T`) are stated for zeros of `Xi`; `RiemannHypothesis` is stated
for `zeta1`. The bridge exists only as internal lemmas: `xi_zero_of_zeta1` (ζ-zero ⇒ ξ-zero), `Xi_strip`,
`gam_low`, `rh_of_nozero`. There is also no theorem `Loc 308` connecting the height-308 result to the `Loc` form
of RH. This is a presentation gap, not an error (risk R2).

---

## 5. Zero counting

### 5.1 `windI`, `xiCount`

- **Classical:** for f holomorphic on a rectangle r with no zero on ∂r, (1/2πi)∮_{∂r} f′/f is the number of
  zeros inside, counted with multiplicity (argument principle).
- **Lean** (`CxWindF.lean:59`, `CxXiData.lean:182`):
  ```lean
  abbrev windI (h : HoloR r F F') (m : Nat) (hM : r.Bd M) : Cx := rint (wF F F' m) r (h.ucs m).2 hM
  abbrev xiCount (hM : r.Bd M) (c : Nat) : Cx := windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM
  ```
  The integrand is `F′ · kern₀(F)`, a total, uniformly continuous regularisation of F′/F. It equals F′/F where
  |F| ≥ 1/(c+1) (`kern0_inv`, for parameter ≥ 4c + 4). With `BdLowF r F c` (|F| ≥ 1/(c+1) on the four sides),
  `windI_int` gives 2πi·n with n ∈ ℤ.
- **What the count theorems say:**
  - `count_exact_W308` (CxRH308.lean:257, PQ): `xiCount rW308_bd cT3 = 2πi · 286`, where
    `rW308 = [−95/2, 48] × [−154, 154]` in w, i.e. −95 ≤ Re s ≤ 96 and |Im s| ≤ 308.
  - `lowW308 : BdLowF rW308 Xi cT3` (CxRH308A.lean:72) uses **the same** `cT3`, so the regularised integral is
    the true ∮ ξ′/ξ.
  - The argument principle in the direction that matters is proved in general: `wind_ge` (n distinct zeros ⇒
    winding ≥ n) and `zero_listed` (n distinct listed zeros with winding exactly n ⇒ every zero in r is one of
    them), both PQ. Applied at 308: `zeros_listed_308` and `zeros_window_308` (PQ). Every zero of ξ in `rW308` is
    one of the 286 listed zeros, all with Re w = ¼ and heights in certified windows. `rh_upto_308T` (PQ) is the
    "Re = ½" part.
- **Agreement:** yes, and the count is of ξ, not ζ. The rectangle reaches Re s = −95, where ζ has its trivial
  zeros −2, …, −94. ξ does not vanish there (the poles of Γ cancel them), so the count 286 = 2·143 counts exactly the
  nontrivial zeros with |Im s| ≤ 308. This matches N(308) = 143 above the axis (mpmath: the 143rd zero is
  307.2195, the 144th 310.1095).
- **Risks:** `count_exact_W308` alone is an equation about a regularised integral; it means "286 zeros" only
  together with `lowW308` (same c) and `zero_listed`/`wind_ge`. The semantic content is in `zeros_listed_308`.
  The docs already cite both; keep it that way (risk R4).

### 5.2 Simple zeros

- **Classical:** a zero ρ of ξ is simple iff ξ′(ρ) ≠ 0.
- **Lean** (CxSimple308.lean:61, PQ):
  ```lean
  theorem simple_308 : ∃ q : Q, Q.Lt 0 q ∧
      ∀ w, rW308.In w → Eqv (Xi w) (ofR (R.ofQ 0)) → R.Le (R.ofQ q) (norm (Xid w))
  ```
  This gives one positive rational lower bound for |dξ/dw| at every zero in the rectangle. That is the
  constructive (rate-carrying) form of "all zeros are simple"; it implies ξ′(ρ) ≠ 0 at each zero, hence
  multiplicity 1. `rho15_simple` (PQ; PureReal `C.rho15_simple`: none): ‖Xid(ρ₁/2)‖ ≥ 1/96000. Numerically
  ‖Xid(ρ₁/2)‖₁ = 2|ξ′(ρ₁)| = 0.0027654 (mpmath), so the bound holds with room.
- **Agreement:** yes.
- **Risks:** none.

### 5.3 Zeros of ξ′ below 51.5

`xid_online_515` and the count 21 (`xid_count515U`, PQ). mpmath: Ξ′ changes sign at 10 points in (0, 51.5]
(near 15.55, 22.05, 26.25, 31.2, 34.15, 38.45, 41.7, 44.5, 48.6, 50.8). With t = 0 and the mirror images that makes
21. Agrees.

---

## 6. Footprints of the names used above

From the proof database (`lean/.lake/proofdb/proofdb.sqlite`).

| Footprint | Names |
|---|---|
| `[propext, Quot.sound]` | `zeta`, `zetaC`, `eta`, `zeta1`, `zeta_eqv_zetaC`, `zeta1_eq`, `eta_hasDeriv`, `zetaC_hasDeriv`, `zetaC_residue`, `zetaE_eqv_zetaC`, `zetaE_conj`, `Gam`, `Gam_one`, `gam_low`, `stirling_all`, `zGam_phase`, `fe_mellin`, `LamC_symm`, `zeta_strip`, `Xi`, `Xi_symm`, `Xi_holo`, `Xi_eq`, `Xi_strip`, `cj_Xi`, `Xi_line`, `RXi_even`, `xiEnt`, `Xidd`, `RXd`, `RXdd`, `RiemannHypothesis`, `Robin`, `eulerGamma`, `zeta_zero_15`, `rho15_loc`, `rho15_simple`, `rh_upto_15`, `rh_upto_51`, `rh_upto_200`, `rh_upto_308T`, `count_exact_W100`, `count_exact_W200`, `count_exact_W308`, `zeros_listed_308`, `zeros_window_308`, `simple_308`, `wind_ge`, `zero_listed`, `simple_all`, `windI_int`, `xid_online_515`, `xid_count515U`, `rh_iff_rhU`, `rh_iff_rhUD`, `rh_iff_loc`, `rh_iff_mertensHalf`, `mertensHalf_iff`, `rh_iff_psaving`, `rh_iff_redheffer`, `rh_iff_mono`, `rh_iff_halts`, `rh_of_nozero`, `xi_zero_of_zeta1`, `zfhp_rhU`, `rh_zfhpU`, `no_zfhp_below_half`, `logd_fe`, `rsSignCxRS10000`, `zeta_zero_9995_10005`; `TDLean.Factor.mertens_identity` |
| none (PureReal) | `C.Xi_strip`, `C.zeta_strip`, `C.Xi_symm`, `C.Xi_line`, `C.zeta_eqv_zetaC`, `C.rh_upto_15`, `C.rho15_loc`, `C.rho15_simple`, `PPZH14.zeta_half` (and the other `PZH*` boxes) |

PureReal has no `RiemannHypothesis` definition. Its RH-to-15 is stated for `C.Xi`. `C.Xi_strip` (none) ties `C.Xi`
to the axiom-free `C.zetaC`, so the axiom-free result is about the right function.

---

## 7. Numerical cross-checks against mpmath

mpmath 1.3.0, 40–50 digits, Python with `-I`. ξ(s) = ½ s(s−1) π^{−s/2} Γ(s/2) ζ(s); Ξ(t) = Re ξ(½ + it);
θ = `mpmath.siegeltheta`; zeros from `mpmath.zetazero`. Comparisons of rationals are exact: the mpmath value is
converted to a 35–40-digit `Fraction`. Scripts (not committed; scratch only): `pzh.py`, `cx.py`, `phase.py`,
`counts.py` in `/home/dev/.claude/jobs/f1f97fc1/tmp/agents/b2/`. They parse the certified literals straight from
the `.lean` sources (`abbrev NAME : Q := ⟨a, b, by decide⟩` in Constructive; `Q.frac (Z.ofNat a) b` = a/(b+1) in
PureReal).

### 7.1 Summary

| Family | Source | Count | Disagreements |
|---|---|---|---|
| ζ(½ + iτ) boxes, axiom-free | `PureReal/PZH*.lean`, `theorem zeta_half`, height `abbrev tau` | 201 (τ = 14 … 233.75) | **0** |
| ζ(½ + it) boxes, constructive | `Constructive/CxZetaHalf*.lean`, `theorem zeta_half*` | 201 | **0** |
| signs of Ξ(t) (`R.Le (RXi (R.ofQ t)) 0` or `0 ≤ RXi …`) | every such theorem in Constructive (zero lists 50/100/200/235, ZSign, RS certificates incl. `rsSignCxRS9995`, `rsSignCxRS1000`, `rsSignCxRS10000`) | 333 (t = 14 … 10000.5) | **0** |
| phase boxes Im E(t) = θ(t) | `Constructive/CxPhaseHalf*.lean`, `theorem phase_half*` | 201 | **0** (every box contains θ(t) itself, no 2π offset) |
| zero windows at 308 | `azW i ≤ γ ≤ bzW i` (CxRH308A.lean:84, 231), i < 143 | 143 | **0**; windows disjoint and ordered; the k-th window contains the k-th zero; max width 1.5 |
| exact counts | `rh_upto_15/22/29`, `count_exact_W100/W200/W308`, `rh_upto_51` | 7 heights | **0** |
| first zero | `rho15_loc` | 1 | **0** |
| ξ′ at ρ₁ | `rho15_simple` | 1 | **0** |

### 7.2 ζ boxes (sample; all 201 PZH boxes contain the mpmath value)

| τ | Re ζ box | mpmath Re ζ | Im ζ box | mpmath Im ζ |
|---|---|---|---|---|
| 14 | [0.021005, 0.023519] | 0.022241143 | [−0.104518, −0.102005] | −0.10325812 |
| 47 | [0.326932, 0.331580] | 0.32927022 | [−1.969514, −1.964866] | −1.9671959 |
| 88 | [0.611637, 0.617883] | 0.61474766 | [0.343058, 0.349304] | 0.34618006 |
| 139.5 | [−0.008819, −0.001144] | −0.0049774276 | [−0.437670, −0.429995] | −0.43384105 |
| 156 | [−0.302692, −0.294489] | −0.29859555 | [−0.229132, −0.220930] | −0.225023 |
| 200 | [4.585953, 4.595198] | 4.5905774 | [−3.194032, −3.184787] | −3.1894012 |
| 233.75 | [−0.203675, −0.193744] | −0.1987064 | [0.149800, 0.159731] | 0.15477262 |

Box widths grow from 0.0025 (τ = 14) to 0.0099 (τ = 233.75). The mpmath value always sits near the centre (the
smallest margin is 0.00124, at τ = 14), so the boxes are not merely valid but tight around the true value. The 201
constructive boxes (`CxZetaHalf*`) were checked the same way, with the same result.

### 7.3 Signs and phases (sample)

| t | certified | mpmath |
|---|---|---|
| 150.75 | Ξ ≤ 0 (`xi15075_nonpos`); ζ box Re [0.2083, 0.2163], Im [−0.0918, −0.0838] | Ξ < 0; ζ inside |
| 151.25 | Ξ ≥ 0 (`xi15125_nonneg`) | Ξ > 0 |
| 999.5 / 1000.5 | Ξ ≥ 0 / Ξ ≤ 0 (`rsSignCxRS9995`, `rsSignCxRS1000`) | agree; the zero in between is at 999.79157 |
| 10000.5 | Ξ ≤ 0 (`rsSignCxRS10000`) | Ξ < 0 |
| 150.75 | Im E ∈ [163.7537, 163.7585] | θ = 163.75503 (inside) |
| 100 | Im E ∈ [87.9703, 87.9773] | θ = 87.97217 |

### 7.4 First zero and counts

| Quantity | Certified | mpmath |
|---|---|---|
| t₁ (`rho15_loc`) | centre 2·(45/8 + 721181/500000) = 14.134724, radius 2·(101729/8000000 + 2(1/(2³²+1) + 2⁻³⁴)) = 0.0254323 | 14.1347251417; distance from the centre 1.14·10⁻⁶ |
| zeros with 0 < γ ≤ 15, 22.5, 29.25, 51.5, 100, 200, 308 | 1, 2, 3, 10, 29, 79, 143 (counts 58, 158, 286 include conjugates) | 1, 2, 3, 10, 29, 79, 143 |
| ‖Xid(ρ₁/2)‖₁ (`rho15_simple`) | ≥ 1/96000 ≈ 1.04·10⁻⁵ | 0.0027654 |

---

## 8. Risks, ranked, with proposed actions

None of these is a defect in a proof or a definition. Ranked by risk to the headline claims.

| # | Risk | Severity | Proposed action |
|---|---|---|---|
| R1 | **Dependence on part 1.** Everything here assumes that `R.Le`, `R.Eqv`, `R.exp`, `R.log`, the integral `HInt` and limits mean what they say. Stage B part 1 audits this. Independent evidence that they do: 936 certified values agree with mpmath and sit centrally in their boxes; `no_zfhp_below_half` shows that `R.Le (1/(k+1)) 0` is refutable; `rh_iff_mertensHalf` ties RH to an arithmetic statement | low (mitigated) | none beyond part 1; cite this cross-check in the findings |
| R2 | **No named bridge between the ξ-form and the ζ-form.** The finite-height theorems are about zeros of `Xi`; `RiemannHypothesis` is about `zeta1`. The link exists only inside proofs (`xi_zero_of_zeta1`, `Xi_strip`, `gam_low`, `rh_of_nozero`). A reader cannot see from one statement that `rh_upto_308T` is "RH up to 308" in the sense of `RiemannHypothesis`/`Loc` | low–medium (presentation) | add `rh_iff_xi : RiemannHypothesis ↔ (∀ w, 0 < Re w < ½, Xi w = 0 → Re w = ¼)` (or its apartness form), and a corollary `Loc`-style statement at height 308 (in s, `Loc 308` restricted to the strip), so that the headline in `rh_status.md` §1.1 has a single theorem in the vocabulary of `RiemannHypothesis` |
| R3 | **No ζ functional equation in ζ form, and ζ undefined for Re s ≤ −3.** The FE is proved for Λ, ξ and ζ′/ζ, not as ζ(1−s) = χ(s)ζ(s); trivial zeros are not stated | low | optional: state ζ_E(1−s) = χ(s)ζ(s) on −3 < Re s, and note in `rh_status.md` §3 that ζ is defined on Re s > −3 only |
| R4 | **`count_exact_W308` read alone.** It is an equation about a regularised contour integral with parameter `cT3`; it means "286 zeros, with multiplicity" only together with `lowW308` (same `cT3`) and the argument-principle lemmas | low | in docs, always pair the count with `zeros_listed_308`; optionally add a corollary that packages `BdLowF` and the count into one statement |
| R5 | **`Robin` is stated but not connected.** No theorem relates it to RH; a reader might assume `rh_iff_robin` exists | low | the note already says "nothing is proved about it"; keep it |
| R6 | **Name `eta`.** It is ζ(s) − 1/(s−1), not the Dirichlet eta function | very low | a docstring already says this; optionally rename in a hygiene pass (stage E) |
| R7 | **Cross-check scripts not in the repository.** The numerical checks of this note cannot be rerun from a clean clone | low (reproducibility) | commit a cleaned version as `lean/scripts/audit_numeric.py` (stage D), with mpmath as its only dependency |

---

## 9. Summary

- **ζ:** the Dirichlet series (`zeta`), its continuation to Re s > 0 (`eta`, `zetaC`, `zeta1 = (s−1)ζ(s)`), and the
  Euler–Maclaurin form on Re s > −3 (`zetaE`) are the classical ζ. They are pinned down by agreement with
  Σ n^{−s} (`zeta_eqv_zetaC`) and holomorphy (`eta_hasDeriv`). The pole at 1 has residue 1 (`zetaC_residue`),
  ζ(s̄) = conj ζ(s) holds (`zetaE_conj`), and the functional equation is proved for Λ and ξ.
- **ξ:** `Xi` is Riemann's θ-integral form, total and entire. ξ(w) = 2w(w−½) π^{−w}Γ(w) ζ(2w) is proved on
  Re s > 0, s ≠ 1 (`Xi_strip`, also axiom-free as `C.Xi_strip`), together with ξ(1−s) = ξ(s), ξ(s̄) = conj ξ(s),
  ξ(0) = ½, and reality and evenness on the line. `Xid`, `Xidd` are the derivatives in w. `RXi`, `RXd`, `RXdd` are
  Ξ, Ξ′, Ξ″ with the correct chain-rule factors.
- **RH:** `RiemannHypothesis` is classically equivalent to the Riemann hypothesis. The side conditions exclude no
  part of the critical strip. Including Re s ≥ 1 adds only known facts. A zero off the line would falsify it, and the
  same template is refuted at ρ₁ in `no_zfhp_below_half`. The ∃k apartness form is equivalent to the negative
  "no exact zero" form (`rh_of_nozero`). It is equivalent to its uniform forms and to Littlewood's Mertens form,
  which is arithmetic. RH remains open; nothing here proves it.
- **Counts and simplicity:** the winding count is the true ∮ ξ′/ξ under the proved boundary bound. Its meaning,
  "every zero in the rectangle is listed", is proved (`zeros_listed_308`). `simple_308` is a uniform lower bound
  for |ξ′| at all zeros, a faithful form of "all simple".
- **Numerics:** 936 certified values (ζ boxes, signs of Ξ, phases) and 143 zero windows checked against mpmath:
  **no disagreement**.
- **Actions:** R2 (a named ξ ↔ RH bridge and a `Loc`-form corollary at 308) is the most useful follow-up; R7
  (commit the numeric script) helps stage D. Nothing found requires a fix to a definition or a proof.

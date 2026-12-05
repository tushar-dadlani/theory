# Poincaré scoping: where a choice-free formalisation of Perelman's proof would break

**Status (2026-12-05):** scoping note only. No Lean was written or built. **Nothing here formalises the
Poincaré conjecture or any part of it.** The conjecture is a theorem (Perelman 2002–03; expositions:
Morgan–Tian 2007, Kleiner–Lott 2008, Cao–Zhu 2006). It has not been formalised in any proof assistant, as far
as I know (*uncertain*: I know of no such project, classical or constructive).

**Tags.** Every claim carries one tag:
- **[std: ref]**: standard, with a reference in §8;
- **[mine]**: my assessment (reasoned, not checked in the literature or in Lean);
- **[unc]**: uncertain. Treat it as a pointer to check, not as a fact.

**The setting measured against.** The repo's choice-free tier is Lean 4 with axioms `[propext, Quot.sound]`
only. There is no `Classical.choice`, so no excluded middle in general, and no countable or dependent choice
either. That is stricter than Bishop-style constructive analysis, which assumes countable or dependent choice
[std: Bishop–Bridges 1985, Ch. 1]. Every real is a regular Cauchy sequence of rationals. Every limit carries a
modulus (`Constructive/Complete.lean`). A function is a function on rationals with a modulus of uniform
continuity (`Constructive/Continuous.lean`). Below it sits the axiom-free `PureReal` tower (`docs/rh_status.md`
§8). Known tactic leaks of choice are listed in the toolchain memory note: `linarith`, `nlinarith`,
`positivity`, `exact_mod_cast`, `omega` on `↔`/`¬(A∧B)`/conjunction goals, `by_cases` without a `Decidable`
instance, `decide` on `Fintype`/`ZMod`, and others. These matter for the combinatorial milestones in §6.

**The statement.** `TDLean.Millennium.Poincare3` (`lean/TDLean/Millennium/Poincare.lean`) is mathlib's
`proof_wanted` turned into a `Prop`: a compact, Hausdorff, simply connected space charted on `ℝ³` is
homeomorphic to `S³ ⊂ ℝ⁴`. It is classical: mathlib's `ℝ`, `TopologicalSpace`, `SimplyConnectedSpace`.

---

## 0. Summary

1. **Logical status.** The combinatorial form ("every finite closed combinatorial 3-manifold with trivial
   edge-path group is PL-homeomorphic to `∂Δ⁴`") is a **Π⁰₂ arithmetical sentence**, with "simply connected"
   read as a Σ⁰₁ witness (van Kampen diagrams) and "PL ≅ S³" as a Σ⁰₁ witness (a Pachner-move sequence)
   [mine, from std facts §1].
   - With Mijatović's explicit bound on Pachner moves, the conclusion becomes decidable with an elementary
     bound. The sentence is then **equivalent to a Π⁰₁ sentence** [mine, using std: Mijatović 2003].
   - A finite counterexample would refute it.
2. **In principle, a constructive proof exists.**
   - Shoenfield absoluteness removes AC for arithmetical sentences (ZFC ⊢ φ ⇒ ZF ⊢ φ) [std].
   - Friedman's A-translation, or for the Π⁰₁ form just the Gödel–Gentzen negative translation, removes
     excluded middle for Π⁰₂ sentences: PA → HA [std], Z₂ → HAS [std, Friedman 1978, *unc* on exact system list].
   - If Perelman's proof formalises in second-order arithmetic (plausible, since every object is separable;
     [mine/unc]), there is a proof in HAS. HAS embeds in choice-free Lean [mine].
   - This settles possibility only, not cost. The translated proof is the classical proof with
     double negations threaded through. It gives no practical formalisation route.
3. **Main breaking points, ranked by repair cost** (§2):
   1. compactness-and-contradiction arguments (Hamilton–Cheeger–Gromov compactness, compactness of κ-solutions,
      the canonical neighbourhood theorem, asymptotic solitons, the "there exists δ" surgery parameters);
   2. parabolic PDE existence and regularity (DeTurck, Shi, standard solution);
   3. variational existence (ℒ-minimisers, minimal disks or spheres in finite extinction, W-entropy
      minimisers);
   4. measure-theoretic and almost-everywhere arguments (reduced volume, cut locus, barrier-sense
      inequalities);
   5. pervasive excluded-middle case splits on real inequalities (cheap individually);
   6. the missing Riemannian-geometry infrastructure;
   7. PL ↔ smooth bookkeeping;
   8. the topological endgame (cheap).

   Full choice (d) is essentially never needed mathematically [mine]. The hard part is (b) together with (c),
   inside nested compactness arguments.
4. **The tower has** constructive reals and complex analysis, 1-D integrals and derivatives, Fourier and
   Fejér, symmetric real matrices. **It lacks** everything else that is needed: multivariable analysis, ODE
   and PDE existence, function spaces, manifolds, Riemannian geometry, simplicial complexes, homology,
   fundamental groups (§3).
   - mathlib (classical) has manifolds, tangent bundles, a Riemannian metric with path length, the
     fundamental groupoid, `SimplyConnectedSpace`, Arzelà–Ascoli and Picard–Lindelöf.
   - mathlib has no connection or curvature, geodesics, PDE theory, Jordan curve theorem, invariance of
     domain, simplicial approximation, Hurewicz or Poincaré duality (grep, §3).
5. **Bridge (combinatorial ⇒ `Poincare3`).** The bridge needs **Moise's triangulation theorem** (existence
   only; the Hauptvermutung is needed only for the converse direction). It also needs edge-path group ≅ π₁,
   PL-homeomorphism ⇒ homeomorphism, and `|∂Δ⁴| ≅ S³`.
   - Rough size: **60–170 kloc**, dominated by Moise and its 2-D prerequisites [mine, unc].
   - The bridge to mathlib's *smooth* `proof_wanted` is cheaper: Whitehead triangulation instead of Moise,
     roughly 30–60 kloc [mine, unc].
6. **Recommended milestones** (§6):
   - M1: the 2-D pilot (another agent).
   - M2: choice-free combinatorial 3-manifold kernel.
   - M3: **"Poincaré up to n tetrahedra" by certificate**, the analogue of RH-to-height-308.
   - M4: normal surface theory.
   - M5: a verified 3-sphere recognition algorithm with combinatorial Alexander theorem.
   - M6: analytic pilots in the tower (ODE, linear heat equation on `T³`, ε-maximum principle, Hamilton–Ivey
     pinching as an ODE statement).
   - M7: a proof-mining pilot on one compactness argument.
   - M8: Ricci flow on surfaces.
   - Full Perelman is beyond any milestone listed. It is a research programme, not a project:
     10⁵–10⁶ lines and open effectivity questions [mine].

---

## 1. Logical status of the statement

### 1.1 The combinatorial form

**Data.** A finite abstract simplicial complex `T`, given as a list of 4-element subsets of `{0, …, n−1}`
(tetrahedra), closed under faces implicitly.

**Predicates, and their complexity:**

| predicate | definition | complexity |
|---|---|---|
| `Closed3(T)` | every triangle lies in exactly two tetrahedra; every vertex link `Lk(v)` is a triangulated 2-sphere (each link edge in two link triangles, the link of each link vertex is one cycle, `Lk(v)` connected, `χ(Lk(v)) = 2`); `T` connected | Δ⁰₀ (bounded, primitive recursive) [mine; the 2-sphere test is the classification of surfaces, std: e.g. Moise 1977 Ch. 8] |
| `SC(T)` | edge-path group `π(T, v₀)` trivial | Σ⁰₁ (below) |
| `S3(T)` | `T` PL-homeomorphic to `∂Δ⁴` | Σ⁰₁: there is a finite sequence of bistellar (Pachner) moves from `T` to `∂Δ⁴` [std: Pachner 1991] |

- **Requiring vertex links to be spheres loses nothing in dimension 3.** Every triangulation of a
  topological 3-manifold has 2-sphere vertex links: a link is a simply connected closed surface, hence `S²`
  [std: Moise 1977; folklore].
- The 2-D pilot (M1) is exactly the decision procedure for the link test.

**Poincaré, combinatorial form (CP):**

    ∀T.  Closed3(T) ∧ SC(T) → S3(T).

### 1.2 What "simply connected" means constructively for a finite triangulation

The edge-path group has an explicit finite presentation [std: Spanier 1966 §3.6; Seifert–Threlfall]:
- generators: the edges not in a spanning tree, which is computable;
- relators: one per triangle.

**The constructive definition I recommend:** `SC(T)` is the *data* of, for each generator `g`, a word
`Π wᵢ rᵢ^{±1} wᵢ⁻¹` in the free group that freely reduces to `g`. Equivalently, a van Kampen diagram for each
generator. This is a Σ⁰₁ witness, checkable by free reduction (decidable) [mine].

Remarks:
- **Triviality is undecidable for general finite presentations** [std: Adian 1955, Rabin 1958]. So no
  Δ⁰₁ definition of `SC` is available a priori. The Σ⁰₁ form is the natural one.
- **For 3-manifold groups, triviality is decidable, but the known proofs go through Perelman.** Use the
  3-sphere recognition algorithm (Rubinstein 1995, Thompson 1994) together with Poincaré itself, or
  geometrisation's solution of the word problem [std: Aschenbrenner–Friedl–Wilton 2015, §4].
  - Before Perelman this was open, as far as I know [unc].
  - A choice-free development must therefore *not* assume decidability of `SC`.
- **The alternatives are weaker as hypotheses**, hence give stronger theorems, and are harder:
  - `¬¬SC`;
  - "every edge loop is null-homotopic" as a Π-statement about continuous loops in `|T|`.

  With the Σ form, CP has the shape `∀T ∀w (w witnesses SC(T) → S3(T))` [mine].
- **The Σ form is classically equivalent to `SimplyConnectedSpace |T|`.** The edge-path group is isomorphic
  to `π₁(|T|)` by simplicial approximation [std: Spanier 1966 Thm 3.6.17]. This is part of the bridge (§4).

### 1.3 Arithmetical complexity

- **CP is Π⁰₂.** In `∀T ∀w (Δ⁰₀(T, w) → ∃s Δ⁰₀(T, s))`, the matrix is a decidable check of the witness `w`
  and the Pachner sequence `s` [mine].
- **CP is equivalent to a Π⁰₁ sentence.** Mijatović proved that a triangulation of `S³` with `t` tetrahedra
  is connected to the standard one by at most `a·2^{b t²}` Pachner moves, with explicit constants
  (`a ≤ 6·10⁶`, `b < 5·10⁴` as read from the arXiv abstract) [std: Mijatović 2003; exact constants *unc*, check the paper].
  - So `S3(T)` ⇔ `∃s ≤ B(|T|) …`, a bounded and hence decidable predicate.
  - CP becomes `∀T ∀w (Δ⁰₀ → bounded search succeeds)`, which is Π⁰₁ [mine].
  - The equivalence needs Mijatović's theorem itself. Its proof is normal surface theory (Rubinstein–Thompson
    plus explicit bookkeeping). It should be formalisable in a weak arithmetic such as `IΣ₁` [mine, unc].
  - Practical point: a Π⁰₁ form makes CP **falsifiable by a finite counterexample**. It also makes finite
    verification ("CP for all `T` with `≤ n` tetrahedra") a decidable, certificate-checkable statement. This
    is the basis of milestone M3.
- **Other recognition routes give the same decidability:**
  - Rubinstein–Thompson, Jaco–Rubinstein 0-efficiency;
  - S³ recognition is in NP [std: Schleimer 2011; Ivanov 2008];
  - S³ recognition is in coNP assuming GRH [std: Zentner 2018 with Hass–Kuperberg; *unc* on exact attribution].

### 1.4 Conservativity facts and what they buy

1. **Shoenfield absoluteness.** Σ¹₂ sentences, in particular arithmetical ones, are absolute between `V`
   and `L`. Hence ZF + DC (in fact ZF) proves every arithmetical sentence that ZFC proves
   [std: Shoenfield 1961; Jech 2003 Thm 25.20]. **Consequence:** the choice in Perelman's proof, as written,
   is logically irrelevant for CP [std].
2. **Excluded middle, Π⁰₂.**
   - PA is Π⁰₂-conservative over HA [std: Friedman 1978; Dragalin 1980; Kreisel for the Π⁰₂ case via the
     no-counterexample interpretation].
   - Friedman's paper also treats finite types (PAω/HAω), second-order arithmetic (Z₂ over HAS) and ZF over
     IZF [std per Selinger's notes on Friedman 1978; *unc* on the precise form of the IZF variant: replacement
     vs collection].
   - For a Π⁰₁ sentence with decidable matrix, the Gödel–Gentzen negative translation alone suffices
     (`⊢ ∀x ¬¬φ(x)`, then decidability of `φ`) [std: Troelstra–van Dalen 1988, Ch. 3].
3. **Countable and dependent choice.**
   - HA and HAS contain no choice principles, so the conservativity results land in choice-free systems
     [std].
   - Our setting is not weaker than HAS [mine]: `Nat`, primitive recursion and induction give HA, and
     `Nat → Prop` with impredicative `Prop` gives full comprehension. Everything is choice-free.
   - Whether *IZF* interprets in choice-free Lean is *unc*. Werner 1997 relates ZFC + inaccessibles and CIC
     *with* choice principles. Aczel's sets-as-trees gives CZF in Martin-Löf type theory; impredicative
     `Prop` plausibly upgrades separation [unc].
4. **Does Perelman's proof formalise in Z₂?** [mine, unc]
   - Every object is separable: smooth metrics on a compact 3-manifold, Ricci flows on compact time
     intervals, pointed limits coded by countable dense data.
   - Reverse mathematics places most separable analysis in subsystems of Z₂: Arzelà–Ascoli and
     Bolzano–Weierstrass sit at ACA₀ [std: Simpson 2009, III.2]; Peano existence for ODEs at WKL₀
     [std: Simpson 2009, IV.8].
   - Iterated compactness arguments (nested limits of limits) may need ACA₀⁺ or beyond [mine, unc].
   - No one has calibrated Perelman's proof in reverse mathematics, as far as I know [unc].
   - ACA₀ is conservative over PA for arithmetical sentences [std: Simpson 2009, IX.1], so the
     **ACA₀ case reduces CP to PA ⇒ HA**.
   - Even if the proof needed Π¹₁-CA₀ or full Z₂, the Z₂/HAS Π⁰₂-conservativity covers it (via Friedman) [unc].

**In-principle conclusion** [mine, conditional on the formalisability of the classical proof in Z₂ or ZF,
which nobody doubts but nobody has checked]:
- **a choice-free, LEM-free proof of CP exists**, and it can in principle be extracted mechanically from a
  classical one;
- by Kreisel/Friedman/Kohlenbach, the Π⁰₂ form has a proof whose extracted bound is a provably recursive
  function of the system;
- for the Π⁰₁ form, the A-translation is not even needed.

**What this does *not* give:**
- (i) A *readable* or *practical* proof. The translated proof contains the whole classical proof.
- (ii) Anything for `Poincare3` itself. `Poincare3` quantifies over arbitrary topological spaces and is not
  arithmetical. A constructive topological statement would need a constructive notion of 3-manifold
  (located compact metric spaces with charts given as data) and a constructive meaning of "simply connected".
  That is a design problem of its own; I recommend not attempting it [mine].
- (iii) Any cost estimate. A choice-free formalisation needs either the classical proof formalised in a
  system we can then translate (i.e., all of it), or a direct effective rewrite.

---

## 2. Dependency map of Perelman's proof

**Sources.** Morgan–Tian (MT) 2007 for the surgery proof; Kleiner–Lott (KL) 2008; Perelman 2002, 2003a,b;
Colding–Minicozzi (CM) 2005, 2008 for finite extinction.

**Strength tags** describe the proof *as typically written*:
- **(a)** choice-free with explicit rates, or straightforwardly so;
- **(b)** needs countable or dependent choice: subsequence extraction, Arzelà–Ascoli, diagonal arguments.
  Note that Bolzano–Weierstrass is equivalent to LPO over Bishop's base (countable choice), and is the jump
  of WKL computably [std: Mandelkern 1988; Brattka–Gherardi–Marcone 2012]. In our base, without countable
  choice, it is at least as bad [mine];
- **(c)** needs excluded middle: case splits on real inequalities, existence by contradiction, "first time
  where …", attained extrema;
- **(d)** needs full choice.

**Cost** is a rough size of a choice-free Lean formalisation on top of the infrastructure it needs, *not*
counting that infrastructure. S < 5 kloc, M 5–20, L 20–80, XL 80–250, XXL > 250 or research-level [mine].

| # | ingredient | where | tag as written | repair strategy in our setting | cost |
|---|---|---|---|---|---|
| 1 | Short-time existence and uniqueness, compact `M` (DeTurck trick → strictly parabolic quasilinear system; harmonic-map heat flow for the gauge) | MT Ch. 3–4; KL §§4–5 | (a)/(b)/(c) mixed: contraction in Hölder spaces is (a), but Schauder estimates are often proved by blow-up and contradiction (b, c), and smooth-existence proofs use compactness or Galerkin limits (b) | parametrix / heat-kernel construction with explicit constants (Friedman 1964 style); Picard iteration in weighted Hölder norms with explicit moduli; bootstrap with explicit constants; uniqueness via energy estimates | XL |
| 2 | Shi's local derivative estimates; existence for complete bounded-curvature noncompact flows (needed for the standard solution and for limits) | MT Ch. 3, 12; KL App. | (a) for the estimates (Bernstein / maximum principle with explicit constants), but existence on noncompact `M` is by exhaustion and limit (b) | the estimates as-is with ε-maximum principle (#3); noncompact existence only for the explicit rotationally symmetric standard solution (#12) | L |
| 3 | Maximum principles (scalar, weak/strong; Hamilton's tensor / vector-bundle version with convex fibrewise sets preserved by the ODE) | MT Ch. 2, 4; Hamilton 1986 | (c): "first time the inequality fails", attained minimum on a compact `M`, strong principle by contradiction | ε-perturbation proof (`u − εt` or `u + εe^{t}`) at *approximate* minimisers: constructively the infimum is a computable real, with ε-minimisers, but no exact minimiser; convex sets as located sets with support functions; strong principle via quantitative Harnack-type lower bounds | M |
| 4 | Hamilton–Ivey pinching (dim 3) | MT Ch. 4; Hamilton 1995 | (c): eigenvalue case splits (`ν < 0` or not), ODE comparison | ordered eigenvalues of a symmetric 3×3 matrix are continuous (min/max formulas, `CxSymReal`); replace case splits by `max`/`min` expressions and approximate splitting (`x < 0 ∨ x > −ε` is decidable); then apply #3 | S–M |
| 5 | Hamilton's Harnack inequality (bounded nonnegative curvature operator) | MT Ch. 4; Hamilton 1993 | (c) via tensor maximum principle; on noncompact solutions also (b) | via #3; restrict to the cases used (κ-solutions) | M |
| 6 | Hamilton's compactness theorem (pointed Cheeger–Gromov–Hamilton convergence of flows given curvature bounds and a base-point injectivity bound) | MT Ch. 5; Hamilton 1995b | **(b) + (c) at its core**: Arzelà–Ascoli, diagonal subsequences, centre-of-mass gluing of approximate isometries | **main breaking point.** Do not take limits. Replace each use (below) by a quantitative statement ("ε-close on `B(x, 1/ε)` in `C^{1/ε}` for all data with …"), proved via metastable or finite approximation versions (Kohlenbach; Tao). Proof mining guarantees *computable* moduli exist for the Π⁰₂ conclusions, but no one has extracted them | XXL |
| 7 | Cheeger's injectivity-radius lemma, Bishop–Gromov, Toponogov / comparison, Cheeger–Gromoll soul theorem, splitting theorem | MT Ch. 1–2, 9; KL | (c) (rigidity cases, contradiction), some (b) (limits of geodesics, minimising geodesics by Arzelà–Ascoli/Hopf–Rinow) | geodesics by ODE shooting with explicit Lipschitz bounds; ε-minimising curves; rigidity statements in quantitative "almost" form (almost-splitting) | XL |
| 8 | Perelman's reduced length ℒ, ℒ-geodesics, ℒ-exponential map, ℒ-cut locus | MT Ch. 6–7; KL §§14–23 | (b) (minimising ℒ-geodesics by the direct method), (c) (cut locus, a.e. differentiability of Lipschitz `L`, barrier-sense inequalities) | ℒ-geodesics via the ℒ-exponential map as an ODE (explicit); ε-minimisers instead of minimisers; integrate over the ℒ-injectivity *domain* in tangent coordinates; replace "a.e." by explicit negligible-set estimates | XL |
| 9 | Reduced volume monotonicity and κ-noncollapsing (with surgery: via reduced volume; without surgery: alternatively Perelman's W-entropy, whose minimiser needs elliptic direct method, (b)) | MT Ch. 8, 16; KL §§24–28 | (c) + (b) | quantitative statement with constants; constructive Jacobian computation along ℒ-geodesics; avoid W-minimisers (use reduced volume throughout); the constants κ are explicit in principle | XL |
| 10 | Classification of κ-solutions (asymptotic soliton, compactness of the space of κ-solutions, necks/caps/compact cases; Hamilton's strong maximum principle and splitting) | MT Ch. 9; KL §§38–51 | **(b) + (c) heavily**: the asymptotic soliton is a subsequential limit; compactness is (b); the whole structure is by contradiction | proof mining or metastability of each limit argument; the target statements ("every κ-solution is, at every point, ε-close to …") are Π-type with computable moduli in principle | XXL |
| 11 | Canonical neighbourhood theorem (for Ricci flow with surgery, with parameters `r(t)`, `δ(t)`) | MT Ch. 10–11, 15–17; KL §§52–80 | **(b) + (c)**: argue by contradiction, take a sequence of counterexamples, rescale, extract a limit via #6, contradict #10 | the hardest step. Needs an effective version of #6 and #10 together with explicit control of surgery effects. No effective version is in the literature, to my knowledge [unc] | XXL |
| 12 | Standard solution (existence, uniqueness, curvature bounds) | MT Ch. 12; KL §§59–61; Chen–Zhu 2006 for uniqueness | (b) (noncompact existence by limit), (c) | rotationally symmetric reduction to a 1+1 parabolic PDE (warped product), explicit existence; uniqueness by energy argument with explicit constants | L |
| 13 | Surgery: δ-necks, the surgery process, choice of parameters, finitely many surgeries on finite intervals (volume drops by a fixed amount) | MT Ch. 13–17; KL §§68–80 | (c): parameters are "there exists δ …" from #11's contradiction arguments; discarding components needs deciding geometric properties; the finiteness count is (a) | if #11 is effective, parameters are computable functions; replace exact geometric decisions by thresholds with a margin (decide "> 2ε or < ε"); the volume count is arithmetic | L (given #11) |
| 14 | Topology of thick and thin parts: ε-necks, caps, ε-round components; components covered by necks and caps are `S³`, `S²×S¹`, `RP³#RP³`, `RP³`; ε-round components are `S³/Γ` | MT Ch. 18–19; KL §§67, 81 | (a)/(c): gluing necks needs `π₀ Diff(S²) = ℤ/2` (Smale 1959) [std: as used in MT, *unc* on exact place]; round implies space form via closeness to constant curvature, a quantitative developing-map argument | Smale's theorem combinatorially (PL `S²` automorphisms ≃ `O(3)` on `π₀`; the PL version is classical and constructive in flavour, e.g. Alexander trick + PL Schoenflies); space-form recognition with explicit `C²`-closeness | L |
| 15 | Finite extinction time for simply connected (more generally, no aspherical summand) `M` | Perelman 2003b; CM 2005, 2008; MT Ch. 18 | (b) + (c): existence of minimal disks (Plateau / Morrey) or min-max 2-spheres (harmonic replacement, Sacks–Uhlenbeck bubbles); width as an infimum; π₃(`M`) ≠ 0 via Hurewicz | only *upper bounds* on the evolution of width are needed: use ε-almost-minimising sweepouts and a curve-shortening / harmonic-replacement step with explicit rates (the infimum need not be located, only approximated from above); π₃ ≠ 0 from the degree-one collapse map `M → S³` with simplicial-homology degree (computable) | XL |
| 16 | Topological endgame: inverse of surgery = connected sum; van Kampen for connected sums; nontriviality of free products with a nontrivial finite or ℤ factor; `π₁(S³/Γ) = Γ` | MT Ch. 18–19 | (a) in combinatorial form (normal forms in free products are decidable when factors have decidable word problem) | combinatorial group theory with normal forms; van Kampen in edge-path form | M |
| 17 | Prime decomposition (Kneser existence, Milnor uniqueness) | Kneser 1929, Milnor 1962; Hempel 1976 | (a) combinatorially: Kneser's finiteness via normal surfaces is algorithmic [std: Jaco–Tollefson 1995] | **not needed** for the simply connected case. The endgame (#16) suffices [mine; MT state Poincaré before geometrisation]. Useful for confidence (M4–M5) only | L (optional) |
| 18 | PL → smooth (smoothing the input triangulation) | Whitehead 1961; Munkres 1960; obstruction groups `Γ_k = 0`, `k ≤ 6` (`Γ₃`: Smale; `Γ₄`: Cerf) | (a)/(c) explicit constructions, but proofs via obstruction theory and general position | explicit smoothing of a combinatorial 3-manifold: smooth along open stars, using that links are PL 2-spheres, hence standard (from M1), and the Alexander trick at vertices; produce an explicit initial metric with explicit curvature and injectivity bounds | L |
| 19 | Smooth → PL (pulling back "diffeomorphic to `S³`" to `S3(T)`) | Whitehead 1940; Cairns | (a)/(c): C¹ triangulation with explicit mesh, but compatibility/uniqueness arguments | effective Whitehead triangulation with explicit mesh from explicit `C¹` bounds; alternatively avoid it: certify `S3(T)` combinatorially from the surgery decomposition (necks/caps → explicit PL pieces) | L–XL |
| 20 | Moise (triangulating topological 3-manifolds), Hauptvermutung | Moise 1952, 1977; Bing 1959 | (c) (point-set topology), some (b) | **not on the choice-free path.** CP takes triangulations as input. Needed only for the classical bridge (§4) | — (bridge) |
| 21 | Alexander's theorem (PL 2-sphere in `S³` bounds balls on both sides) | Alexander 1924; Moise 1977 Ch. 17; Hatcher 3-manifold notes | (a) combinatorially (innermost-disk / induction on complexity) | combinatorial proof, choice-free; prerequisite for 3-sphere recognition and for #14 | M–L |

### Notes on the table

- **Where choice really is** [mine]. Mathematically, Perelman's proof uses at most dependent choice: diagonal
  subsequences and recursive choice of surgery times. It uses no Zorn's lemma or well-ordering. Full choice
  (d) appears only through mathlib-style libraries, and Shoenfield makes it irrelevant for CP anyway.
- **The real obstruction is (b) and (c) interleaved in nested contradiction arguments.** #6 → #10 → #11 →
  #13 form a chain. Each step says "if no ε-good constant existed, a sequence of counterexamples would have a
  limit contradicting the previous step."
  - Constructively this is exactly where one needs **proof mining** [std: Kohlenbach 2008]. The monotone
    functional interpretation of such an argument yields a bound, typically of very high complexity when
    limits are nested.
  - **Metastability** (Tao 2008; Kohlenbach–Avigad–Gerhardy) is the right replacement for "a subsequence
    converges": for every `F`, there is `N` such that the sequence is ε-stable on `[N, F(N)]`, with `N` bounded
    in terms of `F`.
  - Metastable Arzelà–Ascoli is plausible [mine]. A metastable Cheeger–Gromov–Hamilton compactness has, to my
    knowledge, not been written [unc].
- **Singular Ricci flow** (Kleiner–Lott 2017; Bamler–Kleiner 2022, uniqueness through singularities) removes
  the surgery parameters and gives a canonical flow. This could simplify #13 in an effective rewrite, at the
  cost of more noncompact analysis [mine, unc].
- **Excluded-middle case splits (c) are individually cheap.** The repo's pattern already handles them:
  locally non-vanishing data plus approximate sign decision, as in `PureReal/CExactIVT.lean`. The cost is
  that they are *everywhere*. Every "if the curvature at `x` is ≥ r⁻² then …" becomes a three-way split with
  margins [mine].

---

## 3. What the tower has vs lacks

Measured by grep on this worktree (`lean/TDLean/**`) and on the pinned mathlib (`v4.29.0-rc6`, under
`/shared/repos/theory/lean/.lake/packages/mathlib/Mathlib`), 2026-12-05.

### Choice-free tower (`Constructive/`, about 3 100 modules; `PureReal/`)

| needed | status | evidence |
|---|---|---|
| constructive reals with moduli, completeness | **yes** | `Constructive/Real`, `Complete.lean` (limit of a Cauchy sequence with modulus, diagonal) |
| uniformly continuous functions (with modulus) | **yes**, 1-D | `Constructive/Continuous.lean` (`UCFun`: function on `Q` and modulus `ω`) |
| integrals, FTC, derivatives | **yes**, 1-D and complex line integrals | `CxIntegral.lean` (`∫₀¹`, FTC), `CxDeriv*`, `CxIntDeriv`, `CFTCReal` |
| complex analysis (holomorphy, Cauchy, identity theorem, Rouché) | **yes** | `CHolo*`, `CCauchy*`, `CIdentity*`, `CxRouche`, `PureReal/CRouche308` |
| exact IVT under a locally non-vanishing hypothesis (LEM-avoidance pattern) | **yes** | `PureReal/CExactIVT.lean` |
| Fourier series, Fejér kernels | **yes**, 1-D | `CFourier`, `CFejer`, `CGaussFT` |
| symmetric real matrices, real eigenvalues | **partial** | `CxSymReal.lean`, `CxZDet.lean` |
| finite graph spectral objects | **partial** | `CxIharaZeta.lean` (defined by product form), `Spectral/HeatFlow.lean` (heat walk on `𝔽₂³`, classical tier) |
| multivariable calculus (`ℝⁿ`, partial derivatives, Taylor in several variables) | **no** | no hits |
| ODE existence (Picard with explicit rates) | **no** | no `Picard`/`Gronwall` in the tower |
| metric spaces, total boundedness, located sets, compactness | **no** (only intervals implicitly) | no hits |
| measure theory / Lebesgue integral | **no** (Riemann sums with modulus only) | — |
| function spaces (Hölder, Sobolev), PDE (elliptic, parabolic) | **no** | — |
| manifolds, tangent bundles, Riemannian metrics, curvature, geodesics | **no** | — |
| simplicial complexes, homology, edge-path groups, free groups, presentations | **no** | — |

### mathlib (classical, so usable for the bridge but not for the choice-free tier)

| area | present | absent |
|---|---|---|
| manifolds | `ChartedSpace`, `IsManifold`, `MFDeriv`, tangent and vector bundles, `Diffeomorph`, partition of unity, `SmoothApprox`, Whitney embedding, integral curves, `Bordism`, sphere instances | — |
| Riemannian | `Geometry/Manifold/Riemannian/{Basic, PathELength}` (Riemannian bundle metric, path length, induced distance) | Levi-Civita connection, curvature tensors, geodesics / exponential map, comparison geometry (0 hits for `LeviCivita`, `covariantDerivative`, curvature) |
| analysis | Picard–Lindelöf, Gronwall, Arzelà–Ascoli (`Topology/ContinuousMap/Bounded/ArzelaAscoli`), Hölder functions, a Sobolev inequality (`SobolevInequality`), Laplacian on inner-product spaces, harmonic functions | parabolic or elliptic PDE existence theory, heat equation (0 hits), Schauder theory |
| algebraic topology | fundamental groupoid, `FundamentalGroup`, `SimplyConnectedSpace`, homotopy groups, covering-space lifting, singular homology (basic definition), simplicial sets, geometric simplicial complexes (`Analysis/Convex/SimplicialComplex`), `PresentedGroup`, free groups | Seifert–van Kampen for spaces (hits are only categorical "van Kampen colimits"), Hurewicz theorem (one docstring hit, in covering lifting), Poincaré duality, simplicial approximation, edge-path groups, Jordan curve theorem, invariance of domain, Brouwer fixed point (all 0 relevant hits) |
| PL / 3-manifolds | — | triangulations of manifolds, PL maps, normal surfaces, Moise, Hauptvermutung, classification of surfaces |

**Verdict** [mine]. For the analytic route, the tower supplies only the scalar 1-D layer. Every geometric
and PDE layer would be new. It would also have to be built choice-free, which mathlib's existing manifold
library cannot supply even classically for most of it. For the combinatorial route, nothing exists yet, but
the infrastructure is finite, decidable and small (M2).

---

## 4. The bridge cost: CP ⇒ `Poincare3` (classical)

Direction needed: given `M` as in `Poincare3`, produce `M ≃ₜ S³` from CP.

| step | content | mathlib | size [mine, unc] |
|---|---|---|---|
| B1 | **Moise:** a compact topological 3-manifold has a (combinatorial) triangulation `K` with `|K| ≃ₜ M` | absent; needs 2-D Schoenflies (needs Jordan curve), PL approximation of homeomorphisms, Bing's side approximation (or Moise 1977's route) | **50–150 kloc** (Moise 1977 is about 250 pages including the 2-D theory) |
| B2 | vertex links of `K` are 2-spheres (if B1 is not already combinatorial): link is a simply connected closed surface | needs local homology / invariance of domain, classification of surfaces; or obtain it directly from Moise's construction | 0–15 kloc |
| B3 | edge-path group of `K` ≅ `π₁(|K|)` (simplicial approximation, Lebesgue number) | Lebesgue number lemma yes; simplicial approximation and edge-path groups absent | 5–10 kloc |
| B4 | geometric realisation as a mathlib space: compact, T2, charted on `ℝ³` (from B1) | geometric simplicial complexes exist in `Analysis/Convex/SimplicialComplex` | 2–5 kloc |
| B5 | PL-homeomorphism (Pachner sequence) ⇒ homeomorphism of realisations; `|∂Δ⁴| ≃ₜ S³` by radial projection | absent but routine | 3–8 kloc |
| B6 | the choice-free CP (with `Nat`-coded `T`) equals the classical CP on mathlib-side data: an `Audit/` bridge in the usual style | — | 1–3 kloc |

- **The Hauptvermutung is not needed** for this direction, only for the converse `Poincare3 ⇒ CP`
  [mine; Moise 1952 proves both].
- **Smoothing is not needed in the bridge** [mine]. It sits *inside* the choice-free proof (#18, #19 in §2),
  because Ricci flow runs on a smooth manifold.
- **Total: about 60–170 kloc, dominated by B1** [mine, unc].
- **Cheaper alternative.** Bridge to mathlib's *smooth* `proof_wanted`
  (`SimplyConnectedSpace.nonempty_diffeomorph_sphere_three`). Replace B1 by Whitehead/Cairns triangulation
  of smooth manifolds (about 20–40 kloc), and the conclusion needs a smoothing of the PL homeomorphism (#18
  again). Total about 30–60 kloc [mine, unc].
- **Comparison.** The bridge is large but entirely classical and conventional: mathlib-style geometric
  topology with no research content. It is roughly the scale of other big Lean libraries [mine].

---

## 5. Where it breaks, ranked (summary of §2)

1. **Compactness by contradiction** (§2 #6, #10, #11; also inside #1, #7, #9, #15). Tags (b) + (c),
   nested. Repair: proof mining or metastable rewrites, with no existing effective version. Research-level,
   XXL.
2. **Parabolic and elliptic PDE theory on manifolds** (#1, #2, #12). Repair: explicit parametrix and Picard
   with moduli. Large but understood. XL plus infrastructure.
3. **Variational existence** (#8, #9, #15). Repair: ε-minimisers and flows with rates. XL.
4. **Measure theory and a.e. arguments** (#8, #9). Repair: integrate over explicit domains, use quantitative
   negligibility. L–XL.
5. **LEM case splits** (#3, #4, #13 and everywhere). Repair: the repo's margin pattern. Cheap per instance,
   pervasive.
6. **Riemannian geometry infrastructure** (#7): none in the tower, little in mathlib. XL.
7. **PL ↔ smooth** (#18, #19). L–XL.
8. **Topological endgame** (#14, #16, #21). M–L, constructive in combinatorial form.

**Overall** [mine]. A choice-free formalisation of Perelman's proof is in principle possible (§1.4), but
practically it is far beyond the RH tower:
- probably 10⁵–10⁶ lines of Lean;
- it depends on effective versions of Perelman's compactness arguments that do not exist in the literature.

The combinatorial and topological parts (items 7–8 and the logical framing) are where the repo can make real,
checkable progress.

---

## 6. Recommendation: milestones, in order

Ordered by confidence gained per kloc. Sizes are [mine], with uncertainty factors of about 2.

| M | milestone | content | size |
|---|---|---|---|
| **M1** | **2-D pilot** (another agent, concurrent) | combinatorial closed surfaces, `χ = 2` and connected ⇒ PL sphere, choice-free. Gives the vertex-link test of `Closed3` | (in progress) |
| **M2** | combinatorial 3-manifold kernel, choice-free | list-coded complexes (avoid `Finset`/`Fintype` `decide` leaks; use the repo's kernel-decided propositions as in `PureReal`); `Closed3` decision procedure using M1; edge-path group presentation; `SC` as Σ-witness (van Kampen words, free reduction); simplicial ℤ-homology via Smith normal form; Pachner moves; `∂Δ⁴`; **CP stated choice-free** with both Π⁰₂ and (later) Π⁰₁ forms | 4–8 kloc |
| **M3** | **"Poincaré up to n tetrahedra" by certificate** (the analogue of RH-to-height-308) | for every closed triangulation with `≤ n` tetrahedra, a kernel-checked certificate of either `S3(T)` (an explicit Pachner sequence) or `¬SC(T)` (nonzero `H₁`, or a surjection to a finite group, e.g. `A₅` for the Poincaré homology sphere). This gives `∀T, |T| ≤ n → S3(T) ∨ ¬SC(T)`, which constructively implies CP up to `n`. Certificates generated offline (e.g. with Regina; Burton's census work suggests this succeeds for small `n` [unc]) and checked in the kernel. Watch the census size: all triangulations, not only minimal ones, grow quickly [unc] | 3–6 kloc + certificates; `n` ≈ 5–8 feasible [unc] |
| **M4** | normal surface theory | normal coordinates, matching equations, Haken's finiteness, fundamental and vertex solutions (rational linear algebra and Hilbert bases: constructive), Kneser's finiteness | 15–30 kloc |
| **M5** | **3-sphere recognition, verified** | combinatorial Alexander theorem (§2 #21); Rubinstein–Thompson (almost normal spheres) or Jaco–Rubinstein (0-efficiency, crushing); correctness proved choice-free. Then `S3` is decidable *with proof*, CP becomes `∀T ∀w. Rec(T) = true`, and M3 needs only `¬SC` certificates or a run of `Rec`. Optional next: Mijatović's bound (Π⁰₁ form, M5′, +10–20 kloc) | 30–60 kloc |
| **M6** | analytic pilots in the tower | multivariable reals; Picard–Lindelöf with explicit rates in `ℝⁿ`; linear heat equation on flat `T³` via Fourier with explicit rates (reuses `CFourier`/Fejér); scalar weak maximum principle via ε-minimisers; Hamilton–Ivey pinching as an ODE / convex-set statement on symmetric 3×3 matrices (reuses `CxSymReal`) | 20–40 kloc |
| **M7** | proof-mining pilot | a metastable Arzelà–Ascoli in the tower, then one compactness-by-contradiction lemma from Ricci flow (e.g. a simplified Hamilton compactness for flows on a fixed torus) with extracted moduli. This tests breaking point 1 directly | research; 10–30 kloc |
| **M8** | Ricci flow on surfaces | Hamilton / Chow: normalised Ricci flow on `S²` converges to constant curvature, choice-free with rates. The 2-D analytic analogue of Perelman. It connects to M1 by giving an analytic proof of the 2-D statement | research; 50–150 kloc |
| (M9) | Dehn's lemma, loop theorem, sphere theorem combinatorially; prime decomposition (Jaco–Tollefson) | not on the Perelman path for the simply connected case (§2 #17). Pursue only for broader 3-manifold coverage | 40–100 kloc |
| (—) | full Perelman, choice-free | §2 #1–#19 | research programme; 10⁵–10⁶ lines [mine] |

**What to do first after M1:** M2 then M3. They are small, entirely choice-free in nature, and produce a
checkable finite-verification theorem in the repo's established style. They also force the statement design
(how `SC` and `S3` are coded) on which everything later depends.

M5 is the most valuable large milestone. It makes the conclusion side of CP decidable with proof, so the
entire remaining content of Poincaré is isolated in one implication: `SC(T) → Rec(T) = true`.

---

## 7. Open questions this note does not settle

- **Exact Friedman systems** [unc]: whether the ZF/IZF Π⁰₂-conservativity is stated for IZF with
  replacement or with collection, and whether IZF (or HAS plus dependent choice, or neither) is the right
  target for interpreting into choice-free Lean.
- **Reverse-mathematics strength of Perelman's proof** [unc]: ACA₀ vs ACA₀⁺ vs Π¹₁-CA₀. Uncalibrated, as far
  as I know.
- **Effective Perelman** [unc]: whether any explicit constants for the canonical neighbourhood theorem
  exist in the literature.
- **Mijatović's exact constants** [unc]: and whether the bound's proof formalises in a weak arithmetic.
- **M3 feasibility** [unc]: whether every census triangulation with trivial-looking homology but nontrivial
  π₁ has a small finite quotient.

---

## 8. References

- Adian, S. I. (1955). Algorithmic unsolvability of problems of recognition of certain properties of groups.
  *Dokl. Akad. Nauk SSSR* 103.
- Alexander, J. W. (1924). On the subdivision of 3-space by a polyhedron. *PNAS* 10.
- Aschenbrenner, M., Friedl, S., Wilton, H. (2015). *3-Manifold Groups*. EMS.
- Bamler, R., Kleiner, B. (2022). Uniqueness and stability of Ricci flow through singularities. *Acta Math.* 228.
- Bing, R. H. (1959). An alternative proof that 3-manifolds can be triangulated. *Ann. Math.* 69.
- Bishop, E., Bridges, D. (1985). *Constructive Analysis*. Springer.
- Brattka, V., Gherardi, G., Marcone, A. (2012). The Bolzano–Weierstrass theorem is the jump of weak Kőnig's
  lemma. *APAL* 163.
- Burton, B. A. (2011). The Pachner graph and the simplification of 3-sphere triangulations. *SoCG*;
  arXiv:1011.4169. Also: Regina software.
- Cao, H.-D., Zhu, X.-P. (2006). A complete proof of the Poincaré and geometrization conjectures. *Asian J.
  Math.* 10.
- Chen, B.-L., Zhu, X.-P. (2006). Uniqueness of the Ricci flow on complete noncompact manifolds. *J. Diff.
  Geom.* 74.
- Colding, T., Minicozzi, W. (2005). Estimates for the extinction time for the Ricci flow on certain
  3-manifolds and a question of Perelman. *J. AMS* 18.
- Colding, T., Minicozzi, W. (2008). Width and finite extinction time of Ricci flow. *Geom. Topol.* 12.
- DeTurck, D. (1983). Deforming metrics in the direction of their Ricci tensors. *J. Diff. Geom.* 18.
- Dragalin, A. G. (1980). New kinds of realizability and the Markov rule. *Soviet Math. Dokl.* 21.
- Friedman, A. (1964). *Partial Differential Equations of Parabolic Type*. Prentice-Hall.
- Friedman, H. (1978). Classically and intuitionistically provably recursive functions. In *Higher Set
  Theory*, LNM 669, Springer, 21–27. doi:10.1007/BFb0103100.
- Haken, W. (1961). Theorie der Normalflächen. *Acta Math.* 105.
- Hamilton, R. (1982). Three-manifolds with positive Ricci curvature. *J. Diff. Geom.* 17.
- Hamilton, R. (1986). Four-manifolds with positive curvature operator. *J. Diff. Geom.* 24.
- Hamilton, R. (1993). The Harnack estimate for the Ricci flow. *J. Diff. Geom.* 37.
- Hamilton, R. (1995a). The formation of singularities in the Ricci flow. *Surveys in Diff. Geom.* II.
- Hamilton, R. (1995b). A compactness property for solutions of the Ricci flow. *Amer. J. Math.* 117.
- Hatcher, A. *Notes on Basic 3-Manifold Topology* (online).
- Hempel, J. (1976). *3-Manifolds*. Princeton.
- Ivanov, S. (2008). Computational complexity of the 3-sphere recognition problem (NP). *Trans. AMS* 360.
- Jaco, W., Rubinstein, J. H. (2003). 0-efficient triangulations of 3-manifolds. *J. Diff. Geom.* 65.
- Jaco, W., Tollefson, J. (1995). Algorithms for the complete decomposition of a closed 3-manifold. *Ill. J.
  Math.* 39.
- Jech, T. (2003). *Set Theory*, 3rd ed. Springer. (Shoenfield absoluteness, Thm 25.20.)
- Kleiner, B., Lott, J. (2008). Notes on Perelman's papers. *Geom. Topol.* 12.
- Kleiner, B., Lott, J. (2017). Singular Ricci flows I. *Acta Math.* 219.
- Kohlenbach, U. (2008). *Applied Proof Theory: Proof Interpretations and their Use in Mathematics*. Springer.
- Mandelkern, M. (1988). Limited omniscience and the Bolzano–Weierstrass principle. *Bull. LMS* 20.
- Mijatović, A. (2003). Simplifying triangulations of S³. *Pacific J. Math.* 208(2); arXiv:math/0008107.
- Milnor, J. (1962). A unique decomposition theorem for 3-manifolds. *Amer. J. Math.* 84.
- Moise, E. (1952). Affine structures in 3-manifolds V. *Ann. Math.* 56.
- Moise, E. (1977). *Geometric Topology in Dimensions 2 and 3*. Springer GTM 47.
- Morgan, J., Tian, G. (2007). *Ricci Flow and the Poincaré Conjecture*. Clay Math. Monographs 3, AMS.
- Munkres, J. (1960). Obstructions to the smoothing of piecewise-differentiable homeomorphisms. *Ann. Math.* 72.
- Pachner, U. (1991). PL homeomorphic manifolds are equivalent by elementary shellings. *Europ. J. Comb.* 12.
- Perelman, G. (2002). The entropy formula for the Ricci flow and its geometric applications.
  arXiv:math/0211159.
- Perelman, G. (2003a). Ricci flow with surgery on three-manifolds. arXiv:math/0303109.
- Perelman, G. (2003b). Finite extinction time for the solutions to the Ricci flow on certain
  three-manifolds. arXiv:math/0307245.
- Rabin, M. (1958). Recursive unsolvability of group theoretic problems. *Ann. Math.* 67.
- Rubinstein, J. H. (1995). An algorithm to recognize the 3-sphere. *Proc. ICM 1994*, Birkhäuser.
- Schleimer, S. (2011). Sphere recognition lies in NP. In *Low-dimensional and Symplectic Topology*, Proc.
  Symp. Pure Math. 82.
- Seifert, H., Threlfall, W. (1934). *Lehrbuch der Topologie*.
- Selinger, P. Notes on the Friedman translation (online, mscs.dal.ca/~selinger/papers/friedman.pdf).
- Shoenfield, J. (1961). The problem of predicativity. In *Essays on the Foundations of Mathematics*.
- Simpson, S. (2009). *Subsystems of Second Order Arithmetic*, 2nd ed. CUP.
- Smale, S. (1959). Diffeomorphisms of the 2-sphere. *Proc. AMS* 10.
- Spanier, E. (1966). *Algebraic Topology*. McGraw-Hill.
- Tao, T. (2008). Norm convergence of multiple ergodic averages for commuting transformations (metastability).
  *Ergodic Theory Dynam. Systems* 28.
- Thompson, A. (1994). Thin position and the recognition problem for S³. *Math. Res. Lett.* 1.
- Troelstra, A., van Dalen, D. (1988). *Constructivism in Mathematics*, Vol. I. North-Holland.
- Werner, B. (1997). Sets in types, types in sets. *TACS '97*, LNCS 1281.
- Whitehead, J. H. C. (1940). On C¹-complexes. *Ann. Math.* 41.
- Whitehead, J. H. C. (1961). Manifolds with transverse fields in Euclidean space. *Ann. Math.* 73.
- Zentner, R. (2018). Integer homology 3-spheres admit irreducible representations in SL(2, ℂ). *Duke Math.
  J.* 167.

Bibliographic details above are from memory except Mijatović and Friedman (checked by web search,
2026-12-05). Treat volume and page details as [unc] until checked.

# Scoping: can `PlaceAt2` (the place at 2 for route C+) be obtained elementarily?

**Status (2026-12-06):** scoping note, mathematics + exact computation + Lean plan. No Lean was written.
It answers option (c) of the route-C+ plan: can the local datum consumed by the digit argument of
`docs/sp_nonzero_probe_p1.md` §6 (reviewed in `docs/sp_nonzero_probe_p1_review.md`) be produced without
class field theory and without Serre–Tate?

Tags used below:
- *proved (paper)*: argued here or in the cited notes.
- *exact*: checked by exact computation, with the range stated.
- *literature*: a published result, cited but not re-derived here.
- *conjectural*.

Scripts are `scripts/explore/sp_nonzero/pa2_*.py` (§9).

## 0. Verdict

1. **Yes. An elementary route exists, and it avoids both class field theory and Serre–Tate.** It has three
   parts.
   - **(S1, unramified at 2)** comes from an explicit change of variable. The orbit coordinate is
     `y_O = (w_O − 1)/(1+i) = (1+i)/2 − 2/(x_O² + 1)`. With it, the polynomial `F_y = ∏_O (T − y_O)` has
     2-integral coefficients **and is separable mod (1+i)**. So `ℤ₂[i][T]/F_y` is étale over `ℤ₂[i]`.
     - *exact*, for `p = 17, 41, 73`, with the factor degrees matching the predicted residue degrees;
       `p = 89` is in §3.1.
     - The uniform reason is a **good model of the quartic twist `y² = x³ − (1+2i)x` over `ℤ₂[i]`**, which
       reduces to `Ȳ: Y² + Y = X³ + X²` over `F₂`. In that model, `F_y mod (1+i)` is exactly the
       `p`-division polynomial of `Ȳ` rewritten in `X² + X`. Both facts are *exact* for `p = 17, 41`. The
       division polynomial of `Ȳ` is separable for every odd `n ≤ 151` (*exact*).
     - A uniform proof follows from the discriminant formula for division polynomials (*literature*,
       §3.3), or from "reduction is injective on odd torsion" for `Ȳ`.
   - **(S2, moving the place, and `σ_e` as a ring map)** is replaced by a **torsor algebra**
     `A = K[T]/(F_off)` on which the full group `(O/p)^×/μ₄ ⋊ ⟨c⟩` acts *by construction*. An elementary
     counting argument (§5.3) then gives an inertia involution at a factor of `A ⊗ ℤ₂`. No surjectivity
     (CM main theorem) is needed: the place is moved inside `A`, not inside `L`.
   - **(P0, the place map itself)** is the problem nobody had flagged. `Place2.φ : PlaceHom Lp B` must be
     a function `CxQ → B` that is a ring map on the analytic subring `Lp ⊂ CxQ`. That cannot be built
     without knowing every relation among route C's values. In practice this means `[L:K] = |G|` plus
     `Classical.choice`.
     - The torsor algebra avoids it. Route C's identity is moved into `A` by evaluating at **all**
       `|G|` roots: Vandermonde, with `disc F_off ≠ 0`. It holds at every root by a **relabelling
       corollary of `c5_out`** (pure reindexing: `p·χ(g)·S = (1+i)⁷τ_p·W^{(g)}`), squared to remove
       `χ(g)`.
     - The place is then a plain ring map out of an explicitly presented ring. It is choice-free.
2. **The datum the digit argument actually uses is smaller than `Place2`** (§1.2). Steps 3–5 use `τ` only
   through the **pairing congruence**
   `(PC)  φ(w_h) + φ(w_{ι h}) ≡ 1+i  (mod 2(1+i)B)`, with `ι(x, y) = (y, −x)`,
   together with `φ(w_h) ≡ 1 (mod (1+i)B)`.
   - `τ`, `U`, `ψ`, `S2` and `inert` are what you need to *prove* PC. They are not needed to *use* it.
   - The PC interface needs just one ring map and no automorphism.
3. **Option 2 (subring reduction) fails** (§4). On generators, the condition `τ(z) − z ∈ 2B` is equivalent
   to PC itself: `τ(y_h) = y_{ιh} − i`, so `τ(y_h) ≡ y_h ⟺ y_h + y_{ιh} ≡ i (mod 2)`. The
   `(1+i)`-saturation that N2 uses is not automatic. PC holds only at one place up to the `G`-action. So
   it cannot be a formal consequence of route C's global identities (compare the fake solutions of probe
   §4).
4. **Option 3 (a finite certificate per `p`)** is possible but low value (§6). `p < 20000` is already
   unconditional, and a per-`p` certificate still needs the P0/torsor machinery.
5. **Option 4 (Lemma A residue form and G1)** is solved by the good model (§7). All `x(P)` with
   `P ∈ E[p]` are `≡ δ^{−2} (mod 2)`, so `y_O` is integral. "`(1+i)` radical" holds in every factor of the
   étale algebra, because the factors are unramified.
6. **Cost** (§8):
   - elementary torsor route: about **9–16 kloc**, plus the uniform S1 at 3–8 kloc;
   - CFT-lite: 30+ kloc, and P0/S2 are still open;
   - Serre–Tate: 12–25 kloc, and P0/S2 are still open.

   The elementary route is the only one that also removes P0. Its main cost and risk is the CM
   multiplication maps `R_β` (`x([β]Q)²` as a `K`-rational function of `x(Q)²`), together with their
   `CxQ` compatibility. Route C's theta addition law `T1` (`Constructive/CxEllWr`) is the starting point.
7. **First Lean step** (§9): **`c5_out_relabel`**, the relabelling corollary of `HeckeC5Assembly.c5_out`.
   - It is generic over the ring, a finite reindexing, choice-free, and about 0.5–1 kloc at low risk.
   - It removes the "move to a good place" use of S2 at the level of route C.
   - Next is the consumer interface `PairCong` plus `mod32_of_pairCong` (squared form), reusing N2.

## 1. The datum, exactly as N1/N2/N3 consume it

### 1.1 The current interface (`HeckeC3Place`, branch of the concurrent N1/N2 agent, not yet on main)

`HeckeC3Place.Place2 p Ob` has these fields:
- a ring `B` with `LocConj B`:
  - `i² = −1`;
  - a ring endomorphism `τ` with `τ i = −i`;
  - a subset `U` closed under `+`, `·`, containing `ℤ` and `i`, and `(1+i)`-saturated;
  - **`unram : ∀ z ∈ U, τ z − z ∈ 2B`** (review G4);
- `can2` (2 is cancellable) and `nondeg` (`1 ∉ (1+i)B`);
- `Lp ⊆ CxQ` with `SubR`, containing `ζ = zeta(p−1)` and every `w_v`;
- **two** `PlaceHom`s, `φ` (`= v₀`) and `ψ` (`= v₀∘σ_e`), and `φ(w_v) ∈ U`;
- `S2 : ψ(w(x, y)) = φ(w(x, −y))`;
- `inert : τ(φ w_v) = ψ(cjQ w_v)`.

On top of that, `Place2.ResA` requires `φ(w_v) ≡ 1 (mod 1+i)`. `resA_of_lemmaA` gives it from `rad` plus
Lemma A. `PlaceAt2 p` asks, for every normalisation, for some `D : Place2` with `D.ResA`. The other named
inputs are `GaussSq`, `RouteCComb` and `Delta1`.

### 1.2 What Steps 3–5 really use: the pairing congruence (*proved (paper)*)

Write `a_h = φ(w_h)`, and let `ι(x, y) = (y, −x) = e·h̄`.
- **Step 3.** `W_H = Σ_{pairs} (a_h + a_{ιh})`. If `a_h + a_{ιh} ≡ (1+i) (mod 2(1+i))` for every pair,
  then `W_H ≡ (|H̄|/2)(1+i) ≡ 0`, because `|H̄|/2` is even. **No residue condition is needed here.**
- **Step 4.** Pair `(x, 0) ↔ ι(x, 0) = (0, −x)` and use `(−x/p) = (x/p)`. Then PC on the axis gives
  `V ≡ ((π̄ − π)/4)·Σ_x (x/p)·a_{(x,0)} (mod 2(1+i))`.
  - `(π̄ − π)/4 = −ib₀/2 ∈ 2ℤ[i]`, since `4 | b₀` for `p ≡ 1 (8)`.
  - `Σ_x (x/p)a_{(x,0)} ≡ Σ (x/p) = 0 (mod 1+i)` **uses `ResA`**.
  - So `V ≡ 0`.
- **Step 5** is unchanged.
- **Where PC comes from.** In `O_U[i]` with `τ` = conjugation, `a_{ιh} = iτ(a_h)`, and so
  `a + iτ(a) = (1+i)(A + B)` with `A + B` odd. That gives PC. In `y`-coordinates, `w = 1 + (1+i)y` and
  `PC ⟺ y_h + y_{ιh} ≡ i (mod 2)`.

**Proposed consumer interface** (a suggestion to the N1/N2 agent; names follow `HeckeC3Place`):

    structure PairCong (p) (Ob) where
      B : Type, [CommRing B], iB, hi : iB*iB = −1, can2, nondeg
      A : Type, [CommRing A], ev data …          -- an explicitly presented algebra (see §5), or Lp
      φ : A →+* B                                  -- ONE ring map
      pc  : ∀ h, φ(w h) + φ(w (ι h)) = (1+iB) + 2(1+iB)·t_h
      res : ∀ h, φ(w h) = 1 + (1+iB)·s_h
      ident : (p·S)² = (1+i)¹⁴·p·(W)²  in A       -- route C's identity, squared (see §5.2)

- `mod32_of_pairCong` is the squared form of `mod32_of_locDigit`.
  - From `φ(W) = (1+i)·odd + 2(1+i)·t` we get `φ(W)² = 2i·(odd² + 2(…))`.
  - Then `16 | S` and `32 | S` give `2^{10}·N²·m² = (1+i)^{14}·p·2i·(unit + …)`, which forces
    `1 ∈ (1+i)B`.
- `Place2 ⟹ PairCong` is N1 + N2, which already exist.

## 2. The three inputs hidden inside `PlaceAt2`

| input | content | where it is used |
|---|---|---|
| **P0** | a ring map from the ring generated by route C's values to a 2-adic `B` | everything; it carries `p·S = (1+i)⁷z` into `B` |
| **S1** | `L/K` unramified at 2 (`τ ≡ id mod 2B`, `(1+i)` radical) | PC, and G1 |
| **S2** | `σ_e` exists, and a place with inertia `σ_e c` exists (review G2) | `ψ`, `inert`, place choice |

**Why P0 is a real obstruction for `CxQ`** (*proved (paper)*, a Lean-design fact):
- `PlaceHom.f : CxQ → B` must be a total function on `CxQ`. On `Lp`, it can only be
  `f(P(gens)) := P(φ(gens))`.
- For that to be well defined, every polynomial relation among the generators that holds in `CxQ` must
  also hold in `B`. That is, one needs the kernel of `ℤ[i][X] → CxQ`, which is `(g)` with `g` the minimal
  polynomial.
- Exhibiting the kernel needs irreducibility of an explicit polynomial over `K`, i.e. `[L:K] = |G|`, which
  is S2-strength.
- Defining `f` off `Lp` and choosing preimages needs `Classical.choice`. Membership in `Lp` is not
  decidable.
- So under the present interface, every discharge (CFT, Serre–Tate or elementary) first has to pay for P0.
  §5 removes P0 by transporting the identity instead of the elements.

## 3. Option 1: the explicit algebraic model at 2

### 3.1 The naive generator is far from étale; the orbit coordinate is étale (*exact*)

`pa2_etale.py` works directly from the classical division polynomial `ψ_p` of `y² = x³ − x`, computed
exactly mod `2^K`. It is even in `x`, so `ψ_p = p·F_t(x²)` with `F_t = ∏_O (T − x_O²)` over all
`n = (p²−1)/4` μ₄-orbits.

| p | n | `v_{1+i}F_t(1)` (= 2n) | `v_{1+i}F_t(−1)` (= 3n) | `F_y` integral | `F_y mod (1+i)` separable | factor degrees mod `(1+i)` | predicted |
|---|---|---|---|---|---|---|---|
| 17 | 72 | 144 | 216 | yes | **yes** | 4², 8⁸ | 4², 8⁸ |
| 41 | 420 | 840 | 1260 | yes | **yes** | 5⁴, 20²⁰ | 5⁴, 20²⁰ |
| 73 | 1332 | 2664 | 3996 | yes | **yes** | 18⁷⁴ | 18⁷⁴ |
| 89 | 1980 | *(see the log line in §9; run in progress at the time of writing)* | | | | | |

How to read the table:
- **Naive generator.** `F_t ≡ (T−1)^n (mod 1+i)`, and `v(F_t(1)) = 2n ≫ 1`. So the Kummer–Dedekind
  criterion at `(1+i)` fails badly for `t = x²`, and `ℤ[i][x²]` has huge index at 2. The two
  `F_t(±1)` columns are Lemma A in integer form: `v(x²−1) = 1` and `v(x²+1) = 3/2` at every place.
- **Orbit coordinate.** `y = (w−1)/(1+i) = (1+i)/2 − 2/(t+1)`, a Möbius map of `t` with determinant `4i`.
  `F_y = ∏(T − y_O)` is monic with `(1+i)`-integral coefficients. Its reduction is **separable**, so
  `ℤ₂[i][T]/F_y` is étale. Two consequences:
  - `K(x²(E[p]))/K` is unramified at 2, which is S1;
  - `ℤ_(2)[i][y_O : all O]` is 2-maximal. The local rings are explicit: the factors of `F_y` over
    `ℤ₂[i]` given by Hensel.
- **Factor degrees.** They match the order of `[1+i]` in `(O/p)^×/μ₄` (off-axis) and in `(O/π)^×/μ₄`
  (axis). This is an independent consistency check of the CM-Frobenius picture, using no class field
  theory.

**Lemma B** (equivalent to the separability): `v(x_O² − x_{O'}²) = v(4)` at every place above 2, for
`O ≠ O'`. The reason is that `y_O − y_{O'} = 4i(t_O − t_{O'})/((1+i)²(t_O+1)(t_{O'}+1))`, and
`v(t+1) = 3/2`.

### 3.2 Why it is étale: a good model of a quartic twist (*exact*, *proved (paper)*)

`pa2_goodmodel.py` does the following.
- **G1.** `E_D : y² = x³ − Dx`, with `D = 1+2i`, has good reduction **over `ℤ₂[i]`**. Take
  `x = 2iX + 1` and `y = (1+i)³Y + 2iX + (1+3i)`, i.e. `(u, r, s, t) = (1+i, 1, 1, 1+3i)`. This gives:
  - `(a₁, a₂, a₃, a₄, a₆) = (1−i, −i, 1−2i, 2i, 1+i)`;
  - `Δ = −D³`, a unit;
  - reduction `Ȳ : Y² + Y = X³ + X²` over `F₂`, supersingular, with `#Ȳ(F₂) = 5` and Frobenius
    `−1 ± i`.
- **Twist.** `E ≅ E_D` over `K(δ)` with `δ⁴ = D`, via `(x, y) ↦ (δ²x, δ³y)`. On `x²` this is `t ↦ Dt`,
  and `D ∈ K`. So `K₂(x²(E[p])) = K₂(x_D²(E_D[p]))`, and **no ramified extension is needed.**
- **G2.** In good-model terms the orbit coordinate is
  `y = −(X² − iX + 1)/(1 + (1+i)X − (1−i)X²)`. Hence `y ≡ X² + X + 1 (mod 1+i)`, which is invariant under
  `X ↦ X+1` (the reduction of `[i]`).
- **G3.** For every odd `n ≤ 151`, the division polynomial `ψ̄_n` of `Ȳ` over `F₂` has degree
  `(n²−1)/2` and is **separable**. Note that `ψ̄₂ = 1`, so every `ψ̄_n` lies in `F₂[X]`.
- **G4.** At `p = 17, 41`: `ψ̄_p = Q(X² + X)`, and `Q(T+1)` **equals** `F_y mod (1+i)` computed from `E`'s
  own division polynomial. So K3 ⟺ `ψ̄_p` separable.

**Uniform statement** (*proved (paper)*, given one input). Suppose `ψ̄_p(Ȳ)` is separable, i.e. reduction
is injective on `E_D[p]`. Then:
- `X_P` is integral for `P ∈ E_D[p]`;
- `X_P ≢ X_Q` unless `Q = ±P`;
- so `v(x_P − x_Q) = v(2)` for `Q ≠ ±P`, and Lemma B follows. With Lemma A's `v(t+1) = 3/2`, `F_y` is
  étale.

Two ways to supply the input:
- **(a) Discriminant formula** (§3.3).
- **(b) Elementary dynamics, in the style of Lemma A.**
  - Odd-order points have integral `X`: in the good model, `[2]` strictly increases `v` on the formal
    group (height 2: `[2]z ≡ unit·z⁴`), which contradicts periodicity exactly as in
    `LemniscateOddTorsion`.
  - If `X_P ≡ X_Q`, the x-only addition law `X(P+Q)X(P−Q) = N(X_P, X_Q)/(X_P − X_Q)²` makes `X(P±Q)`
    non-integral. That is a contradiction, unless `N ≡ 0`. `N(X₀, X₀)` is the doubling numerator, and
    `ψ̄₂ = 1`, so the bad case is `X̄(2P̄) = 0`. Iterating doubling escapes it, because `P̄` has order
    `p ≥ 17`, not 3.
  - (b) needs a valued field containing the points, i.e. the hand-rolled `LemnVal` style. It is *proved
    (paper)* in outline only.

### 3.3 The discriminant formula (*literature*; consistency checked here)

For odd `n` and `y² = x³ + ax + b`, the squarefree division polynomial has discriminant
`± n^{(n²−3)/2}·(16Δ)^{(n²−1)(n²−3)/24}` with `Δ = −(4a³ + 27b²)` (Unibas preprint,
[edoc.unibas.ch/id/document/21913](https://edoc.unibas.ch/id/document/21913); I saw the statement only in a
search snippet, so treat it as *literature, unverified here*).

Consistency check for `y² = x³ − x`, `p = 17`:
- `16Δ = 2⁶`, so the formula gives `v₂ = 6·288·286/24 = 20592`.
- From étaleness one gets `v₂ disc_x(ψ_p/p) = 2n + 2·v₂ disc(F_t)`, with `v₂ disc(F_t) = 2n(n−1)`, using
  `disc f(x²) = (−4)^n f(0) disc(f)²` and `v(f(0)) = 0`.
- With `n = 72` that is `144 + 20448 = 20592`. **They agree.**
- So the formula (any `n`) plus Lemma A gives `v₂ disc F_y = 0` uniformly. That is S1 by a single
  identity of integers, but the formula is hard to formalise (§8).

## 4. Option 2: subring reduction (negative; *proved (paper)*)

- **Generators.** With `τ(w_h) = −i·w_{ιh}` one gets `τ(y_h) = y_{ιh} − i`. So `τ(y_h) − y_h ∈ 2B` is
  **exactly PC** for the pair `(h, ιh)`. On the ring generated by the `y_h` the datum then propagates for
  free, because `τ(z₁z₂) − z₁z₂ ∈ 2B` and sums are fine.
- **Saturation is not free.** If `(1+i)t = z` and `τ z ≡ z (mod 2)`, one only gets
  `τ t ≡ t (mod 1+i)`. The ramification information sits exactly there.
- **PC is not a global identity.** At the other places it fails: in review §4.2, only `p−1` of
  `(p−1)²/4` conjugates of `w_1 + i w_f` gain a digit. And route C's linear relations admit digit-flipping
  fake solutions (probe §4). So no identity already proved in route C implies PC. Its content is local and
  arithmetic.
- **Minimal subring.** The span of `{w_h}` over `ℤ[i]` (H-labels and axis) is enough for the
  *conclusion*. For the *proof* you need the full étale order `ℤ_(2)[i][y_O]`, i.e. the factor where
  `τ` is inertia.

## 5. Removing P0 and S2: the torsor algebra (*proved (paper)*)

### 5.1 Construction

- `F_off(T) = ∏_{O off-axis}(T − y_O)`, of degree `|G| = (p−1)²/4`, with coefficients in
  `ℤ_(2)[i][1/p]`. Set `A = K[T]/F_off`, with `T ↦ y_{O₀}`, where `O₀` is the orbit of the real point
  `1/p`.
- **`G` acts on `A`** by `T ↦ R_β(T)`, where `R_β` is the **CM multiplication map** in the `y`-coordinate.
  It is a `K`-rational function: `x([β]Q)²` as a function of `x(Q)²` is a Lattès map on `E/μ₄ ≅ ℙ¹`.
- **`c` acts** by conjugating coefficients together with `T ↦ T − i` (this is `c(y_O) = y_Ō − i`, i.e.
  N1).
- **Well defined.** `F_off(R_β(T)) ≡ 0 mod F_off`, because it vanishes at all `|G|` roots `y_O` (`CxQ`
  values) and the roots are distinct. The Vandermonde determinant `V` satisfies `V² = disc F_off`, a
  nonzero rational (a 2-adic unit by §3), so `V` is **invertible in `CxQ` constructively**.
- **Torsor.** `Γ' = G ⋊ ⟨c⟩` acts simply transitively on the `2|G|` `ℚ`-embeddings `A → ℂ`, which are
  the roots times `{id, conj}`. **Surjectivity of `Gal(L/K) → G` is never used.** `A ≅ L^{[G:Gal]}`
  whatever the degree of `L` is.

### 5.2 Moving route C's identity into `A`

- **Relabelling** (`c5_out_relabel`, *proved (paper)*, pure reindexing). For `g ∈ (O/p)^×`, instantiate
  `c5_out` with `e∘g`:
  - `hDp`, `hDpb`, `hO` and `h2e` are invariant;
  - `hK` holds with `κ'(a) = κ(a·N(g)^{−1})`;
  - so `S' = χ(N g)·S`.

  Hence `p·χ(g)·S = (1+i)⁷·τ_p·W^{(g)}` for every `g`, with `W^{(g)}` the relabelled `W`.
- **Squaring.** `(pS)² = (1+i)^{14}·p·(W^{(g)})²`, using `GaussSq` (`τ_p² = p`). This holds at every root
  `y_{gO₀}`.
- **Polynomial expression.** `W` is a polynomial in the `w_h = 1 + (1+i)y_h`, and
  `y_{βO₀} = R_β(y_{O₀})`. So `W^{(g)} = 𝒲(y_{gO₀})` for **one** fixed `𝒲 ∈ K[T]`.
- **Transport.** By Vandermonde, `(pS)² = (1+i)^{14}p·𝒲(T)²` **in `A`**.
- **No kernel needed.** Any ring map out of `A` now carries the identity, so no knowledge of the kernel is
  required.

### 5.3 The place and the inertia involution, by counting

- `A_ℤ ⊗ ℤ₂ = ∏_j B_j`, each `B_j = O_{U_j}[i]` unramified of degree `f_j`. This uses §3 (étale).
- `Stab_j ⊂ Γ'` maps to `Aut(B_j/ℤ₂)`, which has order `2f_j`.
  - **Injective**: an element acting trivially fixes a geometric point, and the torsor action is free.
  - **Orbit bound**: `|orbit(j)|·f_j ≤ Σ f = |G|`, so `|Stab_j| = 2|G|/|orbit| ≥ 2f_j`.
  - **So bijective.**
- Hence some `τ_j ∈ Stab_j` acts on `B_j` as `id ⊗ conj`. Then:
  - `τ_j(z) − z ∈ 2B_j`, which is S1 in the G4 form;
  - `τ_j² = 1`;
  - `τ_j = σ_α c` with `αᾱ ∈ μ₄`.
- **Moving the place.** `σ_g` sends factor `j` to factor `σ_g(j)`, with inertia `σ_{αg/ḡ}c`. Since `G` is
  the whole group, pick `g` with `x/y = s^{−1}`, which reaches `α = e`. The sign is forced by residues
  (probe Step 2).
- **No CM surjectivity** is needed, and Step 3's need for a place in the `H̄` class (G2) is met
  automatically.
- PC then holds at `φ : A → B := A_{𝔪_j}` (localisation, no completion needed) by N2's algebra.
  `B = A_{𝔪}` is 2-torsion-free, and `1 ∉ (1+i)B`.

### 5.4 What remains non-trivial

**(R)** The maps `R_β` with `K`-coefficients, and `R_β(y_O) = y_{βO}` in `CxQ`. This needs the analytic
addition theorem for route C's `x(u)`.
- `θ₁(a+b)θ₁(a−b)` is the identity `T1`/`A4` of `Constructive/CxEllWr`.
- `[i]` and `[1+i]` are already there (`CxEllCM`, `x((1+i)u) = (x²−1)/(2ix)`).
- The counting argument needs the action of the **whole** group `G`, so `R_β` is needed for every `β`,
  not just for a few generators. Each `R_β` can be defined by recursion along an addition chain (a
  ladder), using the x-only differential addition law. It never has to be written out explicitly.

## 6. Option 3: a finite certificate per `p` (fallback; low value)

- `v₂ disc F_y = 0` (`DiscOdd p`) is a decidable statement about one rational number.
  `pa2_etale.py` checks it in seconds to minutes for `p ≤ 89`.
- But a per-`p` certificate gives nothing beyond `p < 20000`, which is already unconditional.
- It still needs §5 (R) to define the place.
- Its only use: `DiscOdd p` is a much more concrete named hypothesis than `PlaceAt2 p`. It is a good
  intermediate target for the conditional theorem.

## 7. Option 4: Lemma A residue form and G1

- In the good model (§3.2), every `x(P)` with `P ∈ E[p]` is `≡ δ^{−2} (mod 2O)`. Therefore:
  - `x_P x_{(1+i)P} + 1 ≡ 0 (mod 2)`;
  - `y_O` is integral at every place. This is K2, and it is *exact* for `p ≤ 73`.
- In the torsor approach, `ResA` is just "`F_y` has integral coefficients". The `rad` hypothesis of
  `resA_of_lemmaA` holds in every `B_j = O_U[i]`, because the residue field is perfect of characteristic 2.
- With the explicit étale algebra, `ResA` and `rad` together cost about 0.3 kloc of glue.

## 8. Costs and risks

| route | S1 | S2 / place choice | P0 | estimate | risk |
|---|---|---|---|---|---|
| **elementary (this note)** | good model + `ψ̄_p(Ȳ)` separable (3–8 kloc), or keep `DiscOdd p` as a named hypothesis (0) | counting in the torsor `A` (1–2) | Vandermonde transport + `c5_out_relabel` (1.5–3) | (R) `R_β` + `CxQ` compatibility 3–6; `A`, `B_j` local ring, Hensel-free localisation 2–3; glue to `HeckeC3Place` 0.5–1. **Total 9–16 kloc** (+3–8 for uniform S1) | medium: (R) is the main risk, and also the separability of `ψ̄_n` over `F₂` (isogeny degree, or formula (a)) |
| CFT-lite (ray class field mod `p` of `ℚ(i)`) | yes | yes | **not solved** (still needs `[L:K]` and choice) | 30+ kloc (mathlib has no CFT) | high |
| Serre–Tate / Néron–Ogg–Shafarevich | yes | no (still needs S2 or §5) | not solved | 12–25 kloc | high |

The discriminant formula (§3.3) would give uniform S1 as an integer identity. A Lean proof needs the
general theory of division-polynomial resultants (5–10 kloc). Mathlib's `WeierstrassCurve.ψ` has degrees
and leading coefficients but no discriminant. I do not recommend it ahead of (b).

## 9. Recommendation and first Lean step

1. **`c5_out_relabel`** (new file, e.g. `Millennium/HeckeC5Relabel.lean`): for `g` a unit mod `p`, with
   `e' = e∘g` and `κ' = κ∘(·N(g)^{−1})`, show `c5_out`'s hypotheses for `(e', κ')`. Conclude
   `p·χ(Ng)·S = (1+i)⁷·τ_p·W(wlab ∘ g)`.
   - Generic ring, finite reindexing, choice-free; 0.5–1 kloc, low risk.
   - It is useful whatever the eventual discharge: it replaces the S2 place move by a relabelling.
2. **`PairCong` and `mod32_of_pairCong`** (squared identity, one ring map). Prove `Place2 → PairCong`
   from N1/N2 (about 0.5 kloc). Coordinate with the `HeckeC3Place` agent.
3. **`DiscOdd p` as the named S1 hypothesis.** Build the torsor algebra `A`, the Vandermonde transport and
   the counting lemma, so the conditional theorem rests on (R) and `DiscOdd`.
4. **Discharge (R)** from the theta addition law. Then discharge `DiscOdd` uniformly via the good model
   (`E_D`, `D = 1+2i`) and the separability of `ψ̄_n` over `F₂`.

### Scripts (`scripts/explore/sp_nonzero/`)

| script | what it does | run |
|---|---|---|
| `pa2_etale.py` | exact `ψ_p` mod `2^K`; K1 (Lemma A valuations, Kummer–Dedekind failure for `x²`), K2 (`F_y` integral), K3 (`F_y mod (1+i)` separable, i.e. étale), K4 (factor degrees vs CM-Frobenius prediction) | `python3 -I pa2_etale.py 17 41` (seconds); 73: about 8 min; 89: about 25 min |
| `pa2_goodmodel.py` | G1 good model of `y² = x³ − (1+2i)x` over `ℤ₂[i]`, `Ȳ: Y²+Y = X³+X²`; G2 `y ≡ X²+X+1`; G3 `ψ̄_n` separable for odd `n ≤ N`; G4 `F_y mod (1+i) = Q(T+1)` with `ψ̄_p = Q(X²+X)` | `python3 -I pa2_goodmodel.py 151 17 41` (about 15 s) |

Log of the long run: `p=73 … K3 separable: True | K4 factor degrees {18: 74}, predicted {18: 74} [490.6s]`.

# L2.2 feasibility probe: the EDS root `ψ_p(x₀) = 0` at route C's p-torsion values

Scope: item L2.2 of `docs/paircong_consolidation.md` §8 (the "analytic EDS root", item (Z) of
`docs/paircong_classical_scoping.md`), rated **high** risk at 1.5–2.5 kloc.

Lean: `lean/TDLean/Millennium/HeckeC3EdsRoot.lean`. It has 522 lines and 14 `#print axioms` guards, all
`[propext, Quot.sound]`. It contains no `sorry`, `axiom` or `native_decide`, and none of the banned
tactics. It is checked with `lake env lean` under the memory cap. It is **not** registered in
`lean/TDLean.lean` (the probe was not allowed to edit that file).

Python: `scripts/explore/sp_nonzero/eds_check.py` (plain Python, under 1 s).

## 0. Verdict

**Feasible, and already done.** `EdsRoot P` is a **theorem**, `HeckeC3EdsRoot.edsRoot`. It needs
only `IsPrime (2P+1)` and is choice-free.
- It took about 0.5 kloc, against the planned 1.5–2.5 kloc.
- It needed **no new analytic input.** Everything comes from identities already in main: T1
  (`Cx.ell_T1`), DUP (`Cx.ellX_dupN/D`), the addition law `xadd_N`, the torsion invertibilities
  (`uu_apz`, `int_ndvd`) and the periodicity used by `xroot_tors` (`bz_half`, `ellXEq_lat`, `ellXEq_neg`).
- L2.2 drops from **high** to **done**. The remaining risk moves to the interface with L2.1 (§5).

## 1. What route C's `x₀` are in Lean

- **Type.** `x₀ ∈ CxQ`, the quotient of the constructive complexes `Cx` by `Cx.Eqv`.
- **Definition.** `xv P r hP hm hr' h2k (g₁, g₂) := (obB P r … g₁ g₂).xs 0`, in
  `HeckeC3TorsorRoots`.
  - `torDataB` gives `XN(wB) ≡ xv·XD(wB)`, with `wB = wB(2P+1, r, g₁, g₂)`.
  - `wB_apz` gives `wB ≡ apz(wbA, wbB) = (A + Bi)/p`.
  - So `x₀ = X(z)`, where `X = XN/XD = (θ₃/θ₁)²(πz)` is the x-coordinate of `E : y² = x³ − x`.
- **Already proved about `x₀`:**
  - **Torsion.** `uu_apz` and `int_ndvd`: `XN` and `XD` are invertible at `mz` for `1 ≤ m < p`.
  - **Addition law.** `xadd_N` and `xadd_D` (from T1 and T3); `gth_sig` here is the unsquared T1.
  - **Duplication.** `ellX_dupN/D`, with absolute constants `θ₃(0)⁶`.
  - **Multiplication maps.** `xmul_tors` (`X(βz)·Ψ_β = Φ_β`, ladder polynomials) and `xroot_tors`
    (`X(Pz) = X((P+1)z)`).

## 2. Routes compared

| route | rests on | missing before this probe | cost |
|---|---|---|---|
| **(a) analytic, via `θ₁(nα)`** (**chosen, done**) | `ell_T1`, `ellX_dupN/D`, `xadd_N`, `uu_apz`, `int_ndvd`, `bz_half`, `ellXEq_*`, `torDataB`, `wB_apz`, `lab_lin`, `rootPoly_of_vanish` | the EDS relation of `g_n = θ₁(nπz)` (3× T1, ring algebra); the scaling to `H_n`; the initial values `H₂, H₃, H₄`; strong induction against the doubling recursion | **0.52 kloc, done** |
| (b) algebraic: `ψ_n(x₀)²(x([n]P) − x₀) = −ψ_{n+1}ψ_{n−1}` by induction on the x-only addition law | `xadd_N/D`, `xmul_tors` | `x([n]P) = φ_n/ψ_n²` for the recursively defined `ψ_n`, which is the classical "division polynomials give `[n]`" theorem. It needs EDS identities for **all** index pairs, not just the doubling ones (the Ward/Shipsey-type `ψ_{m+n}ψ_{m−n}` identity), plus care at 2-torsion and at `O` | 2–4 kloc (Mathlib has no choice-free version; its `normEDS` theory is `Polynomial`-based) |
| (c) `emN = (s_nφ_n, s_nψ_n²)` with `xroot_tors` | `xroot_tors`, `xmul_tors` (gives `Ψ_n(x₀) = s_nψ_n²` invertible, so `s_P, s_{P+1}` are units) | two all-`n` polynomial identities: `φ_{n+1}φ_{n+3} = (xφ_{n+2} + ψ_{n+2}²)²` and `φ_{P+1}ψ_P² − φ_Pψ_{P+1}² = −ψ_{2P+1}`. Both are general EDS identities, the same hard core as (b) | 1.5–3 kloc |

**Why (a) is so cheap.**
- The analytic sequence satisfies the **general** EDS relation directly. It is three instances of T1,
  with no induction.
- The algebraic `ψ_n` is only ever used through its **definition** (the doubling recursion).
- So the only induction is "same recursion, same initial values ⇒ same sequence". It is generic
  (`eq_edsS`) and needs only the two doubling instances of the relation.
- (b) and (c) instead have to prove EDS identities *about* the recursively defined polynomials. That
  is the notoriously hard part of EDS theory.

**Avoided pitfalls.**
- We never need `θ₁` at a lattice point, nor `θ₁(0) = 0`.
  - `g_p = 0` comes from T1 at `((P+1)α, Pα)`: the right side is
    `XD((P+1)z)XN(Pz) − XN((P+1)z)XD(Pz)`, which is `0` by the projective equality
    `X(Pz) = X((P+1)z)`.
  - Index 0 never occurs, because the recurrences start at `n = 5, 6`.
- No intermediate multiple hits `O` or 2-torsion. The only invertibilities used are
  `XN(z), XD(z), XD(2z)` (and `θ₃(0)`).
- The relation `H_n = ψ_n(x₀)` holds for **all** `n`, not just `n ≤ p`.

## 3. The Lean development (lemma by lemma)

`HeckeC3EdsRoot.lean`. Sizes are lines of code.

| § | lemma | statement | lines |
|---|---|---|---|
| 1 | `edsW B f₃ f₄ : ℕ → S` | x-only EDS over any `CommRing`, by well-founded recursion with no division: `f_{2m+1} = B^{2[m even]}f_{m+2}f_m³ − B^{2[m odd]}f_{m−1}f_{m+1}³`, `f_{2m} = f_m(f_{m+2}f_{m−1}² − f_{m−2}f_{m+1}²)`; `edsW_odd`, `edsW_even` | 50 |
| 1 | `eq_edsS` | `H₁ = 1`, `H₂² = B`, `H₂` cancellable, `H₃ = f₃`, `H₄ = H₂f₄`, plus the doubling recurrences ⇒ `H_n = edsW n` (odd `n`), `H₂·edsW n` (even `n`) | 50 |
| 1 | `h3term`, `h3term_H` | `g₁²g_{M+N}g_{M−N} = g_{M+1}g_{M−1}g_N² − g_{N+1}g_{N−1}g_M²` and `c·w·g₁ = 1` ⇒ `H_n = c·w^{n²}g_n` satisfies the normalised relation (`ring` with symbolic exponents) | 25 |
| 2 | `psiE x n` | `edsW (4x³−4x) (3x⁴−6x²−1) (2(x⁶−5x⁴−5x²+1)) n`, i.e. `ψ_n` of `y² = x³ − x` (`ψ_n = f_n` for odd `n`) | 5 |
| 3 | `gth_sig` | `θ₃(0)²θ₁(π(z+w))θ₁(π(z−w)) = XD(z)XN(w) − XN(z)XD(w)` (unsquared T1) | 12 |
| 3 | `sigN`, `g3term` | T1 at `(Mα, Nα)`; three instances give the EDS relation of `g_n = θ₁(nπz)` | 30 |
| 4 | `dupD2`, `dupN2`, `xadd3` | DUP at `z`, addition law at `(2z, z)` | 35 |
| 4 | `init_vals` | `H₂² = B(x)`, `H₃ = f₃(x)`, `H₄H₂ = B(x)f₄(x)`, with `H_n = θ₃(0)⁻¹(θ₃(0)/g₁)^{n²}g_n` | 50 |
| 4 | `h2_can` | `H₂` is cancellable when `XD(2z)` is invertible | 15 |
| 5 | `edsW_root_of` | `XN(z), XD(z), XD(2z)` invertible and `X(Pz) = X((P+1)z)` ⇒ `psiE (X z) (2P+1) = 0` | 55 |
| 6 | `edsW_root_apz` | every nonzero p-torsion `z = (A+Bi)/p` | 20 |
| 6 | `EdsRoot`, **`edsRoot`** | the statement below, and its proof from `torDataB`, `wB_apz` and `lab_lin` (with `s = 0`) | 40 |
| 6 | `rootPoly_of_edsRoot` | glue to `RootPoly` via `rootPoly_of_vanish` | 15 |

The initial value `H₄` cannot come from the doubling recursion, since that recursion is trivial at
`n = 4`. It comes from:
- T1 at `(3α, α)`: `θ₃(0)²g₄g₂ = g₃²XN(z) − XN(3z)g₁²`;
- the absolute `XN(3z)` from `xadd_N` at `(2z, z)` (this cancels `XN(z)`, which is invertible at
  torsion);
- the polynomial identity `x(f₃² − (x⁴+6x²−3)²) = B·f₄`, i.e.
  `(x⁴−6x²+1)(x²+1) = x⁶−5x⁴−5x²+1`.

## 4. The exact `EdsRoot` statement

It uses the same binders as the hypothesis `hV` of `HeckeC3TorsorApart.rootPoly_of_vanish`, with
`psiE … (2P+1) = 0` in place of `Fev … = 0`:

```lean
def psiE {S : Type*} [CommRing S] (x : S) (n : ℕ) : S :=
  edsW (4 * x ^ 3 - 4 * x) (3 * x ^ 4 - 6 * x ^ 2 - 1) (2 * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) n

def EdsRoot (P : ℕ) : Prop :=
  ∀ (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)), r < 2 * P + 1 →
    ∀ g1 g2 : ℕ, 1 ≤ g1 → g1 ≤ P → 1 ≤ g2 → g2 ≤ 2 * P →
      psiE (xv P r hP hm hr' h2k (g1, g2)) (2 * P + 1) = 0

theorem edsRoot {P : ℕ} (hp : IsPrime (2 * P + 1)) : EdsRoot P
```

The glue, for L2.3:

```lean
theorem rootPoly_of_edsRoot (hp : IsPrime (2 * P + 1)) (hmP : m + 1 = 2 * P * P)
    (hF : ∀ r hP hm hr' h2k, r < 2 * P + 1 → ∀ g1 g2, 1 ≤ g1 → g1 ≤ P → 1 ≤ g2 → g2 ≤ 2 * P →
      psiE (xv …) (2 * P + 1) = 0 → Fev (gi CxQ.i CxQ.i_sq) f lc (m + 1) (xv …) = 0) :
    RootPoly P f lc m
```

L2.3 therefore only has to show that `F` vanishes wherever `ψ_p` does, at the transversal values.
This is the factorisation `c·ψ_p(x₀) = F_ax'(x₀)·F(x₀)`, with `F_ax'(x₀)` invertible at off-axis
labels.

## 5. Plan for the neighbours, and the remaining risks

1. **L2.1 must use `edsW`.** Instantiate `edsW` with the b-invariant formulas of a general
   Weierstrass model:
   - `B = 4x³ + b₂x² + 2b₄x + b₆`;
   - `f₃ = 3x⁴ + b₂x³ + 3b₄x² + 3b₆x + b₈`;
   - `f₄ = 2x⁶ + b₂x⁵ + 5b₄x⁴ + 10b₆x³ + 10b₈x² + (b₂b₈ − b₄b₆)x + (b₄b₈ − b₆²)`.

   Do not write a second EDS. Then `psiE x = edsW` at `(a₁..a₆) = (0,0,0,−1,0)` holds by `ring` on
   the three parameters. The coefficient-list form (degree, leading coefficient `n`, `ℤ[i]`
   coefficients) is a separate evaluation lemma: `edsW` commutes with ring homomorphisms. That is the
   same strong induction, about 40 lines.
2. **Twist and change of variables.** These are again `eq_edsS`, applied to the sequence
   `H_n := λ^{n²−1}·edsW^E (n)`. For the twist, the scaling `ψ_n^{E_D}(λx) = λ^{(n²−1)/2}ψ_n^E(x)` with
   `λ² = D` is a statement about the parameters `(B, f₃, f₄)`. Allow about 60–100 lines.
   - **Risk: low.** The exponent bookkeeping (`ring` with symbolic exponents) worked in `h3term`.
3. **Registration and README** (not done here): add the module to `lean/TDLean.lean` and add a README
   row. Lake will need to build the `.olean`; this probe checked the file with `lake env lean` only.
4. **Large-`p` numerics are not a proof obligation.** The Lean proof is uniform in `p`. The double
   precision check in `eds_check.py` is only meaningful for `p ≤ 7`:
   - at `p = 5, 7` (generic `z`), `H_n` matches `ψ_n` to `1e-13`, and `|ψ_p(x₀)|` is about `1e-15`;
   - at `p ≥ 11`, cancellation in `θ₁(nα)^{n²}` swamps double precision.

   The exact checks hold: degree `(n²−1)/2` and leading coefficient `n` for odd `n ≤ 13`.
5. **No remaining analytic risk in L2.2.** The estimate for the whole consolidation drops by about
   1–2 kloc. The largest open item is now L2.1 or L2.3 (medium).

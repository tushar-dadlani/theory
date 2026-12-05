# heH scoping: identifying C2's table `e(v)` with `H(z₂ + w)/ϖ`

**Status (2026-12-05):** scoping note: math, numerics and a Lean plan. No Lean was written or built.
Every claim is tagged *proved (paper)*, *numerical (N digits)*, *Lean* (already a theorem in the repo) or
*conjectural*. The scripts are in `scripts/explore/heH/` (§7); they use mpmath 1.3.0.

Context: route C proves `16 ∣ S_p` (Birch's sum, `p ≡ 1 mod 8`) from (K′), (Dist), `2e(0,0) = 1+i` (all
discharged for the concrete table `eT`, `HeckeC3Norm`) and (ORB). (ORB) enters through
`HeckeC3CxOrb.orbHyp_of_cx`. That needs two things: `OrbShape` (C3-6's `ell_ORB` at the torsion labels,
`HeckeC3CxW.orbShape_W`), and the identification

    heH:   eTc p r x y ≈ Hv x y · vi    at every nonzero label,

where `orbShape_W` uses `Hv v = Hs(z₂ + wpt v)`, `wpt v = (dlU + i·dlV)/p`, `z₂ = (1−i)/4`,
`vi = (1+i)h⁻¹/2 = ϖ⁻¹`, `h = Hs(z₂)`.

## 0. Summary

1. **heH as stated is false.** With `Hv v = Hs(z₂ + wpt v)`, the error is of order `p`: the maximum of
   `|eT(v) − Hs(z₂ + wpt v)·vi|` is 17.8, 43.6, 78.1, 95.3, 104.0 for `p = 17, 41, 73, 89, 97`. It also fails
   in the weaker orbit-summed form that `orbHyp_of_cx` actually consumes: (ORB) with `X(wpt v)` misses by
   15.7 … 102. *numerical (60 digits)*. There are two independent reasons:
   - (i) C2's class sums are `Σ e^{−π|α|²y}/ᾱ`, so they give **`conj(H)`**, not `H`;
   - (ii) the class `β mod g` sits at `β/g`, with `g = (2+2i)p`, not at `β/p`. The factor
     `t = (2+2i)⁻¹ mod p` is missing.
2. **The correct identity.** For every label `v` (`v = 0` included), with `β_v = dlB1 + i·dlB2` the
   `eLab` label (`β ≡ dlU + i·dlV mod p`, `dlB1 ≡ 1`, `dlB2 ≡ 0 mod 4`):

        eT p r x y  =  Hs( conj(β_v) / g ) · vi  =  Hs(z₂ + w′_v) / ϖ,
        w′_v := ( (b₁ − b₂ − p)/4 − i·(b₁ + b₂ − p)/4 ) / p,        z₂ + w′_v = conj(β_v)/g  exactly.     (heH′)

   - Mod `ℤ[i]`, `w′_v = t·conj(β_v)/p ≡ wpt(τv)`, where `τ(x, y) = ((2+2r)⁻¹y, (2−2r)⁻¹x) mod p` is a
     label bijection (`β ↦ t·β̄`).
   - Equivalently, `eT(v) = i·conj(Hs(z₂ + t·β_v/p))/ϖ`.
   - Holds at **all** nonzero labels for `p = 17, 41, 73, 89, 97`, both roots `r`, to ≥ 56 digits (49 248
     (label, r) pairs). (ORB) holds with `X(w′_v)`. *numerical (60 digits)*; *proved (paper)*, §2.
   - Constants: `Φ̂ = ϖ/4 = 0.65551438857302995…`, `h = (1+i)ϖ/2`, `ϖ = 2.62205755429211981…` (the
     lemniscate constant). *numerical (60 digits)*.
3. **What `e(v)` is.** `L_g(β) = LgG(β) = conj(E₁*(β/g))/ḡ`, with `E₁*(z) = Hs(z)` the non-holomorphic
   weight-1 Eisenstein series (`ζ_W(z) − πz̄` for `ℤ[i]`) at the shifted torsion point `β/g ≡ z₂ + tβ/p`. So
   it is E(u₂ + w)-type, as expected, but at `w = tβ/p` and conjugated.
4. **Route (b) does not bypass heH.** The table `e` reaches `S_p` only through (K′) (`hK`). (K′) for an
   `H`-table either needs the identification `H`-table = `eT` (that is heH′) or a second C1 (multi-kloc).
   (K′), (Dist) and `2e(0,0)` do not determine `e`. §4.
5. **heH′ is cheap.** It is a pure lattice-sum identity between two objects that are already in Lean
   (C2's `LgC` closed form and C3's `Hs`). It needs no new analysis, only reindexings with existing
   templates. **Recommended route: (a)**, about 2.0–3.0 kloc in total. §5.
   - **First Lean step:** `Cx.LgC_Hs`, `LgC P r s ≈ (1/M)·conj(Hs((r+si)/M))`, from the existing
     `Cx.LgC_sym` by two `bzs` reindexings.
   - **The torsion-side interface must move** from `wpt` to `w′`. `HvW`, `TorData`/`torData` and
     `orbShape_W` are tied to `wpt`. `OrbShape`, `orbHyp_of_cx` and `sixteen_dvd_birch_orb_cx` are generic
     and stay as they are.

## 1. The objects, exactly as in Lean

`p` prime, `p ≡ 1 (8)`, `p ∣ r² + 1`, `r < p`, `M = 4p`, `P = M − 1`, `d = 2p`, `g = (2+2i)p`.

| object | Lean | value |
|---|---|---|
| CRT label | `Cx.dlU`, `Cx.dlV` (`CxDistLabel`) | `u ≡ (x+y)/2`, `v ≡ r(y−x)/2 (mod p)`; `β ≡ u + vi (mod p)`; σ(x,y) = (rx, (p−r)y) is `β ↦ iβ` |
| lift | `Cx.dlB1`, `Cx.dlB2` | `b₁ ≡ u (p)`, `b₁ ≡ 1 (4)`; `b₂ ≡ v (p)`, `b₂ ≡ 0 (4)`; so `β = b₁ + b₂i ≡ 1 mod (2+2i)` |
| class sum | `Cx.Cls1 P r s (y)` (`CxClassLimit2`) | `Σ_{α ≡ r+si (M), α≠0} e^{−π|α|²y}/ᾱ` |
| class limit | `Cx.LgC P r s` (`CxClassLimit7`, def) | `Cls1(r,s;1) + (−i/M)Σ_{k,l<M} e((kr+ls)/M)·Cls1(k,l;1/M²)` |
| | `Cx.LgC_sym` (`CxClassLimit8`, *Lean*) | `= Cls1(r,s;1/M²) + (−i/M)Σ_{k,l} e((kr+ls)/M)·Cls1(k,l;1)` |
| class mod `g` | `Cx.LgG`, `Cx.eLab` | `eLab v = LgC(b₁,b₂) + LgC(b₁+d, b₂+d)` (the two `M`-classes of `β + gℤ[i]`) |
| normalisation | `HeckeC3Norm.cN`, `eT`, `eTc` | `cN = p(1+i)/(2Φ̂)`, `eT = cN·eLab` |
| | `p_mul_L00` (*Lean*) | `p·eLab(0,0) = Φ̂` |
| | `h2e_eT` (*Lean*) | `2eT(0,0) = 1+i` |
| split series | `Cx.Hs` (`CxSplitH`) | `Σ_γ e^{−π|z+γ|²}/(z+γ) − i Σ_{λ≠0} e^{−π|λ|²}e(Re(λ̄z))/λ` |
| | `Cx.ell_link` (*Lean*) | `θ₁(πz)(Hs − 2πi Im z) = πθ₁′(πz)` |
| symmetries | `Hs_add1`, `Hs_addI`, `Hs_neg`, `Hs_mulI` (*Lean*) | periodic, odd, `Hs(iz) = −i·Hs(z)`; **`Hs(z̄) = conj Hs(z)` is not in Lean** |
| torsion point | `HeckeC3Cx.wpt` | `(dlU + i·dlV)/p = β/p mod ℤ[i]` |

## 2. What `e(v)` is (question 1)

Steps L1–L4 below are *proved (paper)*; each one is also checked numerically against the Lean definitions
(§3).

**L1 (the C2 closed form is `conj(Hs)`).** For `(r, s) ≢ (0, 0) mod M` and `z = (r+si)/M`:

    LgC P r s = (1/M) · conj(Hs(z)).

*Proof.* Start from `LgC_sym`.
- First term: write `α = M(z + γ)`. Then `e^{−π|α|²/M²} = e^{−π|z+γ|²}` and `1/ᾱ = (1/M)·conj(1/(z+γ))`,
  so `Cls1(r,s;1/M²) = (1/M)·conj(Hs1(z))`. This is the sparse reindexing `a = r + Ma′`, `b = s + Mb′`.
- Dual term: the classes `(k, l) mod M` partition `ℤ²∖0`, and the phase depends only on the class. So
  `Σ_{k,l} e((kr+ls)/M)·Cls1(k,l;1) = Σ_{λ≠0} e(Re(λ̄z))·e^{−π|λ|²}/λ̄ = −conj(Hs2(z))` (`λ ↦ −λ`).
- Together: `LgC = (1/M)(conj Hs1 + i·conj Hs2) = (1/M)·conj(Hs1 − i·Hs2)`. ∎
- (The docstrings of `CxClassLimit8` and `CxSplitH` already state this as "paper; not formalised".)

**L2 (the `(1−i)`-isogeny: the class mod `g` is one class mod `M`).** With `r′ = (b₁+b₂) mod M` and
`s′ = (b₂−b₁) mod M`, i.e. `(1−i)β mod M`:

    LgG(P, d, b₁, b₂) = (1+i) · LgC(P, r′, s′).

*Proof.* `α ↦ (1−i)α` is a bijection from `β + gℤ[i]` onto `(1−i)β + Mℤ[i]`, because `(1−i)g = M`. Since
`|(1−i)α|² = 2|α|²` and `conj((1−i)α) = (1+i)ᾱ`, we get `ClsG(β; y) = (1+i)·Cls1(r′, s′; y/2)` at every
`y > 0`. Let `y → 0` (`clsG_lim`, `cls_lim`). ∎
- Equivalently, at the `Hs` level, `Hs(z) + Hs(z + (1+i)/2) = (1−i)·Hs((1−i)z)`. This is the distribution
  relation of `E₁*` over `ker(1−i) = {0, v₀}`.

**L3 (`Hs(z̄) = conj Hs(z)`).** In the first series, reindex `γ ↦ γ̄`, i.e. `(a, b) ↦ (a, −b)`; this gives
`Hs1(z̄) = conj Hs1(z)`. In the dual series, reindex `λ ↦ −λ̄`, i.e. `(a, b) ↦ (−a, b)`; this gives
`Hs2(z̄) = −conj Hs2(z)`. Hence `Hs(z̄) = conj Hs1 + i·conj Hs2 = conj(Hs(z))`. No swap of the order of
summation is needed (contrast `Hs_mulI`). ∎

**L4 (assembly).** With L1 and L2 at `ζ′ = (r′ + s′i)/M ≡ β/g (mod ℤ[i])`:

    eLab(v) = (1+i)/(4p) · conj Hs(β/g),        eT(v) = i·conj(Hs(β/g)) / (4Φ̂).

Then `conj Hs(β/g) = Hs(β̄/ḡ)` (L3). Since `ḡ = −i·g`, `Hs(β̄/ḡ) = Hs(i·β̄/g) = −i·Hs(β̄/g)` (`Hs_mulI`).
Hence

    eT(v) = K · Hs(conj(β_v)/g),    K = 1/(4Φ̂)  (a constant).

- At `v = 0` we have `β₀ = p`, so `conj(β₀)/g = 1/(2+2i) = z₂` and `eT(0,0) = K·h`. Then `h2e_eT` (*Lean*)
  gives `K = (1+i)/(2h) = vi`, provided `h` has an inverse (`eh`, already a hypothesis of `orbShape_W`).
  **So the normalisation `Φ̂ ↔ h` needs no separate analysis.**
- (As a by-product, `4Φ̂ = ϖ`, and `ϖ = 2h/(1+i)` is real.)

**L5 (the torsion point).** `β ≡ 1 mod (2+2i)` and `p ≡ 1 mod (2+2i)`, so
`conj(β)/g − z₂ = (conj(β) − p)/g = w′_v`, with the explicit integer numerator of (heH′); the
divisibility by 4 comes from `b₁ ≡ 1`, `b₂ ≡ 0`, `p ≡ 1 (mod 4)`.
- Mod `p`, `p·w′ ≡ t·conj(β)` with `t = (2+2i)⁻¹`. In CRT coordinates, conjugation swaps `x ↔ y`, and `t`
  acts as `((2+2r)⁻¹, (2−2r)⁻¹)`. Hence `w′_v ≡ wpt(τv)`.
- Rotation laws: `w′(σv) ≡ −i·w′(v)`, `w′(σ²v) ≡ −w′(v)`, `w′(σ³v) ≡ i·w′(v) (mod ℤ[i])`. **`σ` acts by
  `−i` on `w′`, versus `+i` on `wpt`.**
- `p·w′_v ≢ 0 mod p` for `v ≠ 0`, so C3-7's `apOrbit` applies. ∎

**Answer to Q1.** `e(v) = cN·L_g(β_v)`, with `L_g(β) = conj(E₁*(β/g))/ḡ`, `E₁* = Hs`, and `β/g ≡ z₂ + t·β/p`.
So `e(v)` is `E₁` at the shifted torsion point `u₂ + tβ/p`, conjugated. In un-conjugated form it is `H` at
`z₂ + t·β̄/p`:
- `u₂ ↔ z₂ = (1−i)/4 = 1/(2+2i)`; no sign flip (`−z₂` fails: D5 below);
- the torsion point is `w′ = t·β̄/p`, not `β/p`;
- the constants are `cN·(1+i)/(4p) = i/(4Φ̂)` and `4Φ̂ = ϖ`.

## 3. Numerical evidence (question 2)

Run: `HEH_MPMATH=<dir> python3 -I scripts/explore/heH/heh_check.py 60`. That covers all nonzero labels for
`p = 17, 41, 73, 89, 97` and both `r`, about 6 minutes. Then `… heh_lgc_def.py`, about 20 s.

`eT` is computed through L1 (closed form) with `Hs` in theta form. L1 itself, the `Hs` theta form and L2 are
checked separately against the Lean definitions (`heh_lgc_def.py`).

| check | result |
|---|---|
| `Hs` theta form vs split series (`ell_link`), 3 random points | 7.5e-60 *numerical (60)* |
| L1 vs the Lean **definition** of `LgC` (brute-force lattice sums), p = 17, all 578 classes | 1.4e-15 (float) |
| same, p = 41, the classes of 40 random labels | 5.3e-16 (float) |
| same at 45 digits, p = 17, 6 classes (lattice radius 379) | 1.1e-45 *numerical (45)* |
| L2 at the Lean definition level, p = 17, all labels | 2.9e-15 (float) |
| L2 via `Hs`: `Hs(z)+Hs(z+v₀) = (1−i)Hs((1−i)z)`, 5 random z; all labels p = 17, 41 | ≤ 1.2e-60 *numerical (60)* |
| exact label identities (L5: `z₂+w′ = β̄/g`, `w′ ≡ wpt(τv)`, rotation laws, `p ∤ pw′`), all labels, 5 primes, both r | 0 failures (exact rationals) |
| `Φ̂ = p·eLab(0,0)`; `4Φ̂ − ϖ`; `X(z₂)` | `0.6555143885730299526…`; 1.6e-61; `i` |

The heH candidates (max over all nonzero labels; both `r` give identical numbers):

| form | p = 17 | 41 | 73 | 89 | 97 |
|---|---|---|---|---|---|
| **A** `Hs(z₂ + wpt v)·vi` (literal heH) | 17.8 | 43.6 | 78.1 | 95.3 | 104.0 |
| **B** `Hs(z₂ + wpt(τv))·vi` | 1.6e-59 | 2.3e-59 | 2.1e-58 | 2.5e-58 | 2.9e-57 |
| **B′** `Hs(conj(β_v)/g)·vi` (= `Hs(z₂ + w′_v)·vi`) | 4.5e-60 | 9.7e-60 | 6.7e-59 | 7.4e-59 | 3.2e-58 |
| **C** `i·conj Hs(z₂ + tβ/p)·vi` | 1.6e-59 | 2.3e-59 | 2.0e-58 | 2.5e-58 | 2.8e-57 |
| D1 `Hs(z₂ + β̄/p)` (no `t`) | 17.8 | 7.2 | — | — | — |
| D2 `Hs(z₂ + tβ/p)` (no conj) | 8.4 | 8.6 | — | — | — |
| D3 `Hs(z₂ − β/p)`, D4 `i·conj Hs(z₂+β/p)`, D5 `Hs(−z₂ + β/p)` | ≥ 17.5 | ≥ 7.2 | — | — | — |
| (ORB) `Σ_j eT(σʲv) = 2(1+i)(X²−1)/(X²+1)`, `X = X(w′_v)` | 1.2e-59 | 2.9e-59 | 1.1e-58 | 2.1e-58 | 1.2e-57 |
| (ORB) with `X = X(wpt v)` | 15.7 | 41.5 | 76.0 | 93.3 | 102.0 |

("—": the D-variants are abandoned after 40 labels once they fail; they fail for every `p` tried.) The
loss of 2–3 digits at `p = 97` is the conditioning of `Hs` near its poles (`|Hs| ~ p` at the labels
closest to the lattice). It is not a drift.

## 4. Can heH be bypassed? (question 3b)

`sixteen_dvd_Sp_of_orb` takes `e : ℕ → ℕ → CxQ` and the hypotheses `hS`, `hK`, `hDpb`, `hDp`, `h2e`, `hO`.
`e` occurs in `hK`, `hDpb`, `hDp`, `h2e`, `hO`. The conclusion is about `S`, which is tied to `κ` by `hS`, and
`κ` is tied to `e` **only** by `hK`. *Lean (read off the statement)*. So any table works, provided it
satisfies all five. For the replacement `e_H(v) := H(z₂ + w_v)/ϖ`:

- `hO`: `ell_ORB` + `OrbShape` gives it directly. This is the gain.
- `hDp`, `hDpb`, `h2e`: for `e_H` these are the `ℤ[i]`-distribution relations of `E₁*` under `π`, `π̄` and
  the value at `u₂`. They are provable from `Hs` lattice symmetries plus a `Hs`-level (Dist), about
  1–2 kloc, comparable to C2's (Dist).
- **`hK`: `p·κ(4a/p) = (1−i)Σ_{u,v} ζ^{a(u²+v²)}·e_H(φ(u,v))`.** This is the Kronecker–Eisenstein /
  Hecke-character input (C1 → `kg_c1b`). In the repo it is proved only for the C2 class limits `LgG`
  (`MCx.kg_c1b` via `kg_of_lattice`, `cuspP`, `clsG_lim`). For `e_H` there are two options:
  - (α) re-prove C1 for the `Hs`-table: Mellin/theta integrand, cusp limits, the whole C1 tower, many kloc;
  - (β) transfer `kg_c1b` along `e_H = eT`, which **is** heH′.
- Uniqueness does not rescue (b). The constraints are (K′) for `a < p` (`p` equations), (Dist) (`2p`
  equations) and `h2e` (one), on `p²` unknowns, so they do not determine `e`. Even the full set
  {(K′), (Dist), `h2e`, (ORB)} is only known to hold for the true table. *proved (paper)*, counting.
- Half-bypass: (ORB) for `eT` can be obtained from `ell_ORB` plus the **orbit-summed** identity
  `Σ_j eT(σʲv) = Σ_j H(z₂ + iʲw′_v)/ϖ`. That is what `orbHyp_of_cx` consumes. But no proof of the orbit-sum
  form is known that is cheaper than the pointwise one; L1–L4 are pointwise and cheap.

**Verdict:** route (b) does not bypass heH. It moves the identification into (K′), where it costs more.
*proved (paper)*.

**(c) Other routes.**
- (c1) L2 on the `Hs` side, through split-parameter independence `Hs_c = Hs_1`. The `(1−i)`-relation turns
  `Hs(z) + Hs(z+v₀)` into `(1−i)·Hs_{c=1/2}((1−i)z)` termwise; `c`-independence then needs a
  continuous-`z` analogue of `lint_split`. That is more work than L2 at the class-sum level, where the
  points are rational and C2's `lint_split` / `clsG_lim` already exist. Rejected.
- (c2) Theta route: express `eT` through θ-quotients. This needs L1 anyway plus a θ-side distribution
  (`Cx.EllDist`, still a hypothesis). Rejected.
- (c3) Change the CRT labelling instead of the torsion point. `eT`'s labels are fixed by (K′) and (Dist)
  (`φ1`, `φ2`, `dist_Dp`). Only the torsion side is free, so the fix belongs there (§5, S5).

## 5. Recommended route (a) and Lean plan (question 4)

All choice-free, by reindexing with existing templates. Costs are in lines of Lean.

| step | file (new) | statement | templates | est. | risk |
|---|---|---|---|---|---|
| **S1** | `Constructive/CxLgHs.lean` | `Cx.LgC_Hs`: for `r,s < M`, `(r,s) ≠ 0`, `z ≈ (r+si)/M`, `LA k z`: `LgC P r s ≈ ofR(1/M)·conj(Hs k z hz)`. Sub-lemmas `Cls1_Hs1` (`Cls1(1/M²) = (1/M)conj Hs1`) and `dual_Hs2` (`Σ ẑ·Cls1(k,l;1) = −conj Hs2`) | `LgC_sym`, `bzs_sparse`/`bzs_sparseN` (CxDist1), `bzs_esum`, `bzs_negate`, `Hs_neg`-style reindexing (CxSplitHSym), `eQ` periodicity | 0.7–1.0 k | low–med: `inv` (rate) vs `wA` (rational inverse) bookkeeping; the iterated order of `bzs` must match `Hs1` (a, then b) |
| **S2** | `Constructive/CxLgIsog.lean` | `Cx.clsG_isog`: `ClsG(β;y) ≈ (1+i)·Cls1(r′,s′;y/2)`; `Cx.lgG_isog`: `LgG P (2p) b₁ b₂ ≈ (1+i)·LgC P r′ s′` | CxDist4 (`ClsG_lat`, `gS_ifc`, `coset_iff`, `wgt_pi`, `dist_lim`); `rot_sum` (CxDist2) at `π = 1+i` (`a₀ = b₀ = 1`, "p" = 2, Bézout `1·1 + 0·1`) | 0.4–0.7 k | low: `dist_t` is the same proof with one coset instead of `p` |
| **S3** | `Constructive/CxSplitHConj.lean` | `Cx.Hs_conj`: `Hs(conj z) ≈ conj(Hs z)` (+ `la_conj`) | `Hs1_neg`/`Hs2_neg` (CxSplitHSym), `bzs_negate` on one index | 0.15–0.25 k | low |
| **S4** | `Millennium/HeckeC3CxH.lean` | `heH′`: `eTc p r x y ≈ Hs(z₂ + wB p r x y)·viW eh` at all labels, from S1–S3, `Hs_mulI`, `Hs_lat` (re-homed from `HeckeC3CxW` to a neutral file), `h2e_eT`, `eh` | `HeckeC3CxW.Hs_lat`, `HeckeC3Norm.h2e_eT`, `CE.eqv` algebra | 0.25–0.4 k | **medium: import worlds** (needs `HeckeC3Norm` [world N] next to `CxSplitHSym`; the closure check says `CxSplitHSym` pulls in neither `CxEllThInt` nor `CxWeilEdgeLow`, so it is probably compatible, but this is unverified without a build) |
| **S5** | `Millennium/HeckeC3CxTor2.lean` (+ world-O/W copies) | `wB p r x y := ((b₁−b₂−p)/4 − i(b₁+b₂−p)/4)/p` with `ellZ2 + wB ≈ conj(β)/g`; `wB_sig` (σ ↦ −i), `wB_sig2`, `wB_sig3` (from `dlU_sig`, `dlV_sig`); `TorDataB`, `torDataB` (apOrbit at the numerator of `wB`), `orbShapeB_W` (as `orbShape_W`, with the σ- and σ³-terms swapped by `add_comm`) | `HeckeC3CxTor` (`wpt_sig*`, `wq_*`), `HeckeC3CxEll.torData`, `HeckeC3CxW.orbShape_W` | 0.4–0.6 k | low; the alternative is to keep `wpt` and transport `OrbShape` along `τ` (needs `(2±2r)⁻¹ = (2∓2r)·(7p+1)/8 mod p` as data), similar cost |
| S6 | assembly | `sixteen_dvd_birch_orb_cx` with `Hv = HvB`, `Ob = torOrbitB`, `heH := heH′`, `hORB := orbShapeB_W` | existing | 0.1 k | the remaining global inputs (`f0`, `fh`, `eh`, `eT` inverses, `Per2`) are those of C3-6/C3-7 |

**Total ≈ 2.0–3.0 kloc.** Compare: route (b) needs the S5-type work, `Hs`-level (Dist), and a second C1.

- Order: S1 → S3 → S2 → S4, with S5 in parallel.
- **First Lean step: S1, `Cx.LgC_Hs`.** It is the only step that couples C2 and C3 objects. It imports only
  world-neutral modules (`CxClassLimit8`, `CxSplitH`; `CxSplitH` already imports `CxClassLimit2`). Its
  three pieces are each a single reindexing:
  1. sparse progression `a ≡ r (M) ↔ a = r + Ma′`, twice, plus the termwise identity
     `e^{−π|α|²/M²}·wA(α) = (1/M)·conj(cgs(z+γ)·inv(z+γ))`;
  2. finite linearity plus `Σ_{k<M} e(kr/M)·[a ≡ k] = e(ar/M)`;
  3. `λ ↦ −λ` and `conj(ee(x)) = ee(−x)`.

  A sharp first sub-goal: `Cls1_Hs1` at a fixed class with `z` given as an explicit rational `Cx`.

**Risks (overall).**
1. Import compatibility of S4 (above). Mitigation: state heH′ with `Hs` behind a `Prop` bridge, as was done
   for `OrbShape`/`TorData`.
2. In S1, `Hs1` uses the constructive inverse with an `LA` rate, while `Cls1` uses the rational `wA`; their
   agreement at rational points must be proved (`inv_eqv`-type lemma). Routine.
3. S2's `y/2` needs the uniform-modulus pattern of `dist_lim` (`clsG_lim_unif`). Routine.
4. Nothing analytic is open. Every step is a rearrangement of absolutely convergent product-dominated
   series, or a limit statement already in C2.

## 6. Consequences for existing code (no edits made)

- `HeckeC3CxOrb.orbHyp_of_cx`, `sixteen_dvd_birch_orb_cx` and `HeckeC3CxTor.OrbShape` are generic in `Hv`,
  `Ob` and stay valid.
- **`HeckeC3CxW.HvW`/`orbShape_W` and `HeckeC3CxEll.torData` are tied to `wpt`.** With `Hv = HvW` the `heH`
  hypothesis of `sixteen_dvd_birch_orb_cx` is false (§3, row A). The C3-8 assembly cannot be closed with
  the current `wpt`; it needs S5.
- Docstrings that describe `Hv v` as "standing for `H(z₂ + wpt v)`" (`HeckeC3CxOrb`, `HeckeC3CxTor`,
  `HeckeC3CxW`) should be updated when S5 lands.

## 7. Scripts

`scripts/explore/heH/` (mpmath 1.3.0; if it is not installed, set `HEH_MPMATH` to a directory containing the
`mpmath` package; run with `python3 -I`):

| script | what | time |
|---|---|---|
| `heh_common.py` | library: `Hs` (theta form and split series), `X`, the Lean labels (`dlU`, `dlV`, `dlB`, `wpt`, σ, τ), `eLab`/`eT` through L1 | — |
| `heh_check.py [dps] [p …]` | heH candidates A–D and (ORB) with `X(w′)` vs `X(wpt)` at all nonzero labels | ≈ 6 min at 60 dps for the five primes |
| `heh_lgc_def.py` | L1 against the Lean definition of `LgC` (float, all classes p = 17; 45 digits, 6 classes); L2 (definition level and `Hs` level); exact L5 label identities | ≈ 20 s |

## Status update (2026-12-05): done

S1–S5 and S4 are all in main: `CxHsConj` (`Hs_conj`), `CxLgHs`/`CxLgHs2` (`LgC_Hs`), `CxLgIsog` (`lgG_isog`),
`HeckeC3CxB*` (the corrected points `wB`, `orbShapeB_W`), and `HeckeC3HeH` (`eLab_Hs`, `heHB`: heH′ proved).
The final theorem `HeckeC3Cx.sixteen_dvd_birch_uncond` gives `16 ∣ Re S_p` and `Im S_p = 0` for every prime
`p ≡ 1 (mod 8)`, `[propext, Quot.sound]`, with no hypothesis beyond the always-existing data
`p = a₀² + b₀²`, `r² ≡ −1`, `c ≡ 2a₀ (mod p)`.

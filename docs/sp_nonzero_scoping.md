# Scoping: a uniform, choice-free proof of `S_p ≠ 0` for primes `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`

**Status (2026-12-05):** scoping note covering math, numerics and a Lean plan. No Lean was written. Every claim
carries a tag:

- *proved (Lean)*: the named theorem exists and is choice-free;
- *proved (paper)*: a complete argument is in this note or in the cited repo note;
- *numerical*: with the range tested;
- *standard (cite)*: textbook or literature, with a reference;
- *conjectural*: none of the above.

Scripts are in `scripts/explore/sp_nonzero/` (§8). Background: `docs/l4_scoping.md` (route Z and the
integrality probe, §7), `docs/c3prime_scoping.md` (orbit count, Tunnell ⟹ `v₂ = 4`), `docs/c5_scoping.md`
(route C's `p·S_p = (1+i)⁷·τ_p·W`), `docs/heH_scoping.md`, `docs/conjectures.md` (C1, M16).

## 0. Summary and verdict

1. **The target is exactly one 2-adic digit.**
   - Route C gives `16 ∣ S_p` for every prime `p ≡ 1 (8)` (*proved (Lean)*, `sixteen_dvd_birch_uncond`).
   - So `S_p ≠ 0` follows from `S_p ≢ 0 (mod 32)`.
   - Numerically the truth is stronger. On the family, `S_p ≡ 16 (mod 128)` and `S_p/16` is an odd square.
     When `p = x² + 32y²`, `S_p ≡ 0 (mod 64)`. So `S_p mod 32 = 16·[p ≠ x² + 32y²]` holds exactly
     (*numerical*: all 2384 primes `p ≡ 1 (8)` below 10⁵, 1196 of them in the family, 0 failures).
2. **No route has fully identified mathematics that can be formalised at reasonable cost.**
   - **Tunnell (b).** It needs Waldspurger or the Shimura lift. We do not see a constructive route, and it
     would be well over 50 kloc. The repo already has the conditional result `LamP_one_ne_of_Tunnell`.
   - **Zhao's 2-adic theorem (c).** It is published and avoids Waldspurger: Zhao 2001, MPCPS 131, gives the
     `k = 1` case "`v₂(S_p) = 4 ⟺ δ(p) = 1`". **Route C has now formalised Zhao's ingredients 1–3:**
     - Hecke's formula, termwise;
     - μ₄-orbit integrality (Lemma A);
     - the distribution relations.

     What is still missing is Zhao's **step 4**, the argument for the next digit. We have not read that
     paper (it is paywalled). The repo's own probe (`l4_scoping` §7) and this note's probes find no
     local or small-group mechanism for it.
   - **Sharpening route C (a)** is the same problem as (c) in route-C language. The digit is a statement
     about a global partial trace, and it is *equivalent* to the target, not a weaker piece of it.
   - **Other routes (d):**
     - the Guo–Ye–Yin square root `S_p = |t_p|²`;
     - the ring-class (genus) form;
     - Gross's formula;
     - Eisenstein congruences.

     Each either restates the problem or needs Waldspurger-strength input (§6).
3. **Recommendation: route C+ (= Zhao's step 4 on top of route C).** Its cost is 3–8 kloc *after* the
   mathematics is identified. The research risk is **high**: the missing lemma is unknown to us, though it
   exists in the literature.
   - **First step (not Lean):** obtain Zhao 2001 (MPCPS 131, 385–404) and Zhao 2005 (Acta Math. Sinica 21,
     961–976). Run probe P1 (§3.4), which checks whether the digit comes from varying the 2-primary part of
     the torsion point, i.e. the `(1+i)`-distribution relation together with Frobenius at 2.
   - **First Lean step, useful whatever fills the gap:** `HeckeC3Digit`, the "one more digit" form of
     `sixteen_dvd_cxq`: `N·s = (1+i)⁷·z` with `z ≡ (1+i)·unit (mod 2)` gives `s % 32 = 16`. With it, the
     open part becomes a single algebraic statement about route C's `W`. Cost 0.3–0.6 kloc, low risk (§7).
4. **Honest feasibility:** a uniform choice-free proof is **not in reach with currently identified
   mathematics**.
   - The bounded result is done: BSD for all 285 family primes below 20000 (`BSD_Ep1_lt20000`).
   - The conditional result is done: BSD given Tunnell at `p` (`BSD_Ep1_of_Tunnell_ne`).
   - The uniform statement waits on one 2-adic lemma, which is Zhao's.

## 1. The target and its equivalent forms in the repo

**Target (T).** For every prime `p ≡ 1 (mod 8)` with `∀ x y, p ≠ x² + 32y²`: `K41.S p ≠ (0, 0)`.

Consequences once (T) is proved (all *proved (Lean)*):
- `BridgeBSDp1BC.BSD_Ep1_of_S_ne` (needs `hS : K41.S p ≠ (0,0)`) gives `∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`.
- Rank 0 is `rank_Ep1_ne` (second descent).
- `Λ_p(1)` is apart from 0 by `BSDpBirch.LamP_one_apart` (it needs `K41.S p ≠ (0,0)` and `rootNP p = 1`),
  and `LamP_one_zero_iff` gives the converse.

Equivalent and sufficient forms (with `δ(p)`, `π = a₀ + b₀i ≡ 1 (mod 2+2i)` primary, `p = ππ̄`):

| form | relation to (T) | status |
|---|---|---|
| `p ≠ x² + 32y²` ⟺ `P1.Zhao p` (`(−4)^((p−1)/8) ≢ 1`) | hypothesis, two forms | *proved (Lean)*: `BC.zhao_iff` |
| ⟺ `δ(p) = 1` ⟺ `ord₂(π − 1) = 2` ⟺ `a₀ + b₀ ≢ ±1 (8)` | hypothesis, Gaussian form | *proved (paper)* (`l4_scoping` §1); *numerical* `< 10⁵` (F6) |
| `16 ∣ Re S_p`, `Im S_p = 0` | already known, all `p ≡ 1 (8)` | *proved (Lean)*: `sixteen_dvd_birch_uncond` |
| **(T32)** `Re S_p % 32 = 16` | sufficient; the natural target | *numerical* (F3); Lean form in `S_mod32_of_Tunnell` (conclusion) |
| (T128) `S_p ≡ 16 (mod 128)`, `S_p/16` an odd square | stronger, follows from Tunnell | *numerical* (F4) |
| Tunnell at `p`: `K41.S p = predST p` | sufficient | hypothesis `TunO.Tunnell`; `LamP_one_ne_of_Tunnell`, `BSD_Ep1_of_Tunnell_ne` |
| C1 + BC: `S_p ≡ 4h(−4p) (mod 32)` | sufficient | `LamP_one_ne_of_C1`; C1 *numerical* only |
| route-C digit: `ord₂ W = 1/2` in `p·S_p = (1+i)⁷τ_p W` | ⟺ (T32) | *proved (paper)* (§3.1) |
| genus form: `ord₂ s_{ker χ} ≥ 7/2` | ⟺ (T32) for `δ = 1` | *proved (paper)* (§3.3); *numerical* 13 primes ≤ 257 |
| l4's (I1): `ord₂ s_H ≥ 5/2` | ⟺ (T32) for `δ = 1`, given (I2) and (L) | `l4_scoping` §7 |

## 2. Numerical evidence (`sp_mod2k.py`)

Birch's sum is computed by the Lean recursion (`K41.kappa`), re-implemented with a residue table, and is
**independent of Tunnell**. Tunnell's `c = (2B − A)/2` is computed from ternary theta counts and only compared.

Range: all **2384 primes `p ≡ 1 (8)` below 10⁵**, of which 1196 are in the family and 1188 have `e = 1`. The
run took about 6 minutes on one core. The sub-range below 20000 contains 556 primes, 285 of them in the
family.

| # | statement | failures |
|---|---|---|
| F1 | `Im S_p = 0` | 0 |
| F2 | `16 ∣ S_p` | 0 |
| **F3** | **family: `S_p ≡ 16 (mod 32)`** | **0** |
| F4 | family: `S_p ≡ 16 (mod 128)`; `S_p/16` is an odd perfect square (values 1, 9, 25, …, 289) | 0 |
| F5 | `e = 1`: `S_p ≡ 0 (mod 64)` | 0 |
| F6 | `δ(p) = 1 ⟺ p ≠ x² + 32y²` | 0 |
| T | `S_p = c²` (Tunnell, compared) | 0 |
| M16 | `S_p ≡ (h(−4p) + 8(1 − q₄))² (mod 128)` | 0 |

Distributions:
- `v₂(S_p)` on the family is always 4.
- For `e = 1`, `v₂ ∈ {6: 600, 8: 268, 10: 73, 12: 1, ∞: 246}`, where `∞` means `S_p = 0`. The smallest
  cases are `p = 41, 137, 257, 313, 353`, the congruent primes.
- `S_p mod 256` on the family splits 603 : 593 between 16 and 144.

**Is there a finer digit with an elementary governor?** A functional-dependence search covered every set of
at most 3 features among `p mod 16`, `p mod 32`, `q₄`, `h mod 16`, `h mod 32`, `a₀ mod 16`, `b₀ mod 32`:
- **`S_p mod 256`**, equivalently `√(S_p/16) mod 4`: no feature set determines it.
- **`S_p mod 512`**: no feature set determines it.
- **Signed `c/4 mod 4`:** determined by `(q₄, h mod 16)`. This is M16 again, and needs `h mod 16` (16-rank,
  no governing field).

So mod 32 is the right target. Mod 128 is also true, but its proof would have to see the square structure,
and the digit above that needs 16-rank data. *numerical.*

## 3. Route (a): sharpen route C 2-adically

### 3.1 Where route C stops (*proved (paper)*, from `c5_scoping` §0 and §1)

    p·S_p = (1+i)⁷·τ_p·W,   W = W_H − (N(π−1)/16)(1+i) − ((π̄−1)/4)W_π − ((π−1)/4)W_π̄,

- Every `W_•` is a signed sum of μ₄-orbit units `w_O = (1+i)(x_O² − 1)/(x_O² + 1)`. Lemma A gives `ord₂ w_O = 0`.
- `τ_p² = p`, so `τ_p` is a unit.
- So `v₂(S_p) = 7/2 + ord₂ W`.
- Route C shows `ord₂ W ≥ 0`, and since `S_p ∈ ℤ` this gives `v₂(S_p) ≥ 4`.
- **(T32) ⟺ `ord₂ W = 1/2` exactly**, i.e. `W ∈ (1+i)·(unit)`. The value `0` is excluded by `S_p ∈ ℤ`, so
  the content is that `W ≢ 0 (mod 2)`.
- For `δ = 1`, the three correction terms are explicit: `N(π−1)/16` and `(π−1)/4` are units, and l4 3.3a′
  gives `λ_π ∈ 4i·(odd)`. So the question is the value of `W_H = Σ_{O⊂H} w_O` mod 2.

### 3.2 What a finer orbit count can and cannot give

**The field-theoretic setting** (*standard (cite)*: Silverman, *Advanced Topics*, II.5.6; Shimura,
*Arithmetic theory of automorphic functions*, 5.2):
- `x²` is the Weber function of `y² = x³ − x`, so `L := K(x²(E[p])) = K(p)` is the ray class field of
  conductor `p`.
- `L/K` is unramified at 2, and `Gal(L/K) ≅ (O/p)^×/μ₄`.
- The units `w_O` lie in `L`, and `W_H = Tr_{L/J}(w_{O₀})` with `J = L^{H/μ₄} = K(√π, √π̄)`.

**Consequences** (*proved (paper)*, given the standard facts):
- `O_L/2 ≅ 𝔽[ε]/ε²` with `ε = 1 + i`, on each completion.
- The trace is `ε`-linear. So `Tr(a + εb) ≡ tr(ā) + ε·tr(b̄) (mod 2)`, where `tr` is the trace of residue
  fields summed over the places.
- So the digit of (T32) is a **residue-field statement about the second ε-digit of the units `w_O`**,
  summed over the `H`-orbit.
- The decomposition group at 2 is `D = ⟨i, 1+i⟩`. Local traces see only `D`-orbits.

**The obstruction** (*numerical*, `l4_scoping` §7.2 and the subgroup lattice; reproduced in §6.2 here):
- For `δ = 1`, `D ⊄ H`: the class of `1 + i` is not in `H`.
- No subgroup of `H` smaller than `H` gives the bound in general (`p = 17, 89`).
- The sum over `H` of local traces is controlled only by which `D`-orbits lie in `H`. That is decided by the
  quadratic characters `χ_π`, `χ_π̄` of the labels, which is global information.
- So **no refinement of the [i]-orbit or doubling-orbit count can give the digit by itself.** Some global
  identity is needed that turns `Σ_H` into a count.

**Inputs named in the brief, checked one by one:**
- **The mod-2 refinement of (Dist).**
  - (Dist) is exact (an identity of values), so a mod-2 version adds nothing.
  - The quantities it reduces to (`U_π`, i.e. `λ_π`) are already pinned down mod 8: `λ_π ∈ 4i·odd`. That is
    (I2) plus the fact that `λ_π ∈ ℤ[i]`, the latter needing reciprocity for `√π` (`l4_scoping` §7.6).
- **The quartic symbol of 2 or −4**, which is `BC.zhao_iff` / `δ`. It enters only through
  `ord₂(π − 1)`, i.e. through the correction terms. It does not control `W_H`.
- **`h(−4p) mod 8` / mod 16.**
  - Mod 8 is equivalent to BC, which is *proved (Lean)* through `zhao_iff`; the class number itself is not in
    Lean uniformly.
  - It enters (T32) only via C1 (`S_p ≡ 4h (mod 32)`), and C1 is the unproved statement.
  - `h mod 16` governs the digit above (M16). It is not needed for (T32).

**Verdict (a):** the extra input is a global trace congruence for `W_H` mod 2. It is *equivalent* to (T32)
for `δ = 1` (§3.3), not a piece of it. None of the listed choice-free inputs supplies it.

### 3.3 The genus (ring-class) reformulation (*proved (paper)*; *numerical*)

The Hecke character `(Nβ/p) = (xy/p)` is trivial on the rational subgroup `R = {(t, t)}` and on μ₄. So it
factors through

    Cl(O_p) = (O/p)^× / (R·μ₄),   cyclic of order (p − 1)/2,

the ring class group of conductor `p`, on which it is the genus character `χ` of `K(√p)`. Hence

    T(χχ′) = Σ_{t∈Cl(O_p)} χ(t)·F(t) = 2·s_{ker χ} − s_all,     F(t) = s_{t·R·μ₄}.

- The Frobenius at 2 is the class of `1 + i`, which is `x/y = (1+r)/(1−r) = r`. It is **the unique element
  of order 2** of `Cl(O_p)`, and `χ(r) = (r/p) = 1` for `p ≡ 1 (8)`. So 2 splits in `K(√p)` and has residue
  degree 2 in the ring class field.
- `s_all = N(π−1)(1+i)/2` (distribution, `l4_scoping` §7.2) has `ord₂ = 7/2` exactly when `δ = 1`.
- So, for `δ = 1`: **(T32) ⟺ `ord₂ s_{ker χ} ≥ 7/2`**.
  - `s_{ker χ} ∈ K(√p)` has exactly two conjugates, `s_{ker χ}` and `s_all − s_{ker χ}`.
  - This is a statement about one element of a quadratic field in which 2 splits.
  - It is the form closest to Gross's formula (§6.3).
- *Numerical* (`ringclass_probe.py`, exact): for `p ∈ {17, 41, 73, 89, 97, 113, 137, 193, 233, 241}`:
  - `F(t)` has `ord₂ ≥ 3/2`;
  - the local traces `F(t) + F(rt)` have `ord₂ ≥ 5/2`;
  - `s_{ker χ}` has `ord₂ ≥ 7/2` at both conjugates for every `p`;
  - the minima are attained, so all three bounds are sharp.
- The gap is therefore **exactly one ε-digit**, between the local traces (`5/2`) and the genus half-trace
  (`7/2`).

### 3.4 Probe P1 (proposed, not run): the 2-primary part as a second variable

Zhao works with all of `(O/g)^×`, `g = (2+2i)·D`, and he averages over characters with different 2-parts.
Route C has the 2-part fixed at `u₂`.

**An algebraic relation that brings in Frobenius at 2.** The `(1+i)`-distribution relation is
`Σ_{t∈E[1+i]} E(z+t) = (1+i)·E([1+i]z)`. It is algebraic: it is equivalent to the slope identity
`slope(z, t₀) = (1+i)·slope(z, [i]z)` on `y² = x³ − x`, and all 2-torsion `E`-values are 0 (*proved (paper)*:
oddness plus the [i]-action). Summing it over `w ∈ H·P` gives

    s_H(u₂) + s_H(u₂ + t₀) = (1+i)·s_{(1+i)H}([1+i]u₂).

- `s_{(1+i)H} = σ_{1+i}(s_H)` is the Galois conjugate by the Frobenius at 2.
- **For `δ = 1` this is a different coset**, because `1+i ∉ H`.
- So the relation couples `s_H` to its Frobenius conjugate through quantities with a *different* 2-part.

**P1 asks:** do the `s_H(τ)`, for `τ` in `E[(1+i)⁵]`, satisfy a closed linear system whose solution forces
`ord₂ s_H(u₂) ≥ 5/2`?
- This can be tested with the exact machinery of `probe_modl.py`, through its `twopart` argument.
- `E(τ)` is computable from `E(u₂) = (1+i)/2` and the addition law.
- If P1 succeeds, the missing lemma is algebraic and route C+ costs 3–8 kloc. If it fails, the step genuinely
  needs Zhao's Galois-average argument, and the paper has to be read first.

## 4. Route (b): formalise Tunnell's identity

**Mathematics** (*standard (cite)*: Tunnell, Invent. Math. 72 (1983); Waldspurger, J. Math. Pures Appl. 60
(1981); Shimura, Ann. Math. 97 (1973)).
- `S_p = c(p)²`, where `g = η(8z)η(16z)θ(2z)` is the weight-3/2 form whose Shimura lift is the weight-2 form
  of `E` (conductor 32).
- Waldspurger relates the squares of its coefficients to the twisted central values.

**Pieces it would need:**
- half-integral-weight forms on `Γ₀(128)`;
- the Shimura correspondence (via Dirichlet series and the converse theorem, or via theta lifting);
- Waldspurger's formula, or Kohnen–Zagier at level 128, which Tunnell does not use;
- the period normalisation.

**Cost.** We estimate over 50–150 kloc.
- Waldspurger's local computations and the spectral input (the Petersson inner product and Rankin–Selberg
  unfolding) have no constructive route in sight (`theta_correspondence_plan.md` §4).
- The repo has weight-3/2 theta *counts* (`BSDTheta3h1`) but no modular-forms theory at half-integral weight.

**Special-case alternatives:**
- **Guo–Ye–Yin (§6.1).** Waldspurger-free, and covers exactly our `p`. It gives `S_p = |t_p|²` but **not**
  `t_p = ±c` (§6.1). So it gives "a square", not Tunnell's square.
- **Gross's formula (§6.3).** The ternary counts `A` and `B` are theta series of trace-zero lattices in
  Hurwitz-type orders of `B_{2,∞}`, so Tunnell's identity is a Gross–Waldspurger formula. Its proof needs
  Rankin–Selberg and Eichler's basis problem: Waldspurger-strength input, though smaller.
- **No elementary proof** of `S_p = c²`, even for primes `p ≡ 1 (8)`, was found in the literature or
  suggested by the structure.

**Only the mod-32 shadow is needed.** By `cTT_mod8_prime` (*proved (Lean)*), Tunnell mod 32 suffices:
`S_p ≡ c² (mod 32)`.
- A congruence of modular forms (Sturm) would need `S_p` already identified as a weight-3/2 coefficient. That
  is circular (`l4_scoping` §4.4).
- An Eisenstein congruence reaches mod 8 at best (§4.1 there).

**Verdict (b):** infeasible at the scale of this project. It stays as the hypothesis `TunO.Tunnell`.

## 5. Route (c): Zhao's 2-adic theorem

**Statement** (*standard (cite)*, read second-hand: Rhoades arXiv:0706.4344 Thm 6.4; Zhao, MPCPS 131 (2001)).
- For `n = p₁⋯p_k` with every `p_i ≡ 1 (8)`: `ord₂(L(E_n,1)/Ω_n) ≥ 2k`, with equality iff `δ(n)` is odd and
  `G(n)` is odd.
- For `k = 1` this is (T32) with its converse: `v₂(S_p) = 4 ⟺ δ(p) = 1`.
- It is *numerical* in our normalisation for all 1029 primes `< 40000` (`l4_scoping` 3.4), and for `k = 2, 3`
  on 287 composites.

**What it needs** (*standard (cite)*: Coates–Kim–Liang–Zhao arXiv:1303.5218 §§2–4, read in the earlier
scoping), set against what the repo has:

| Zhao ingredient | repo status |
|---|---|
| 1. Hecke/Kronecker: `L(ψ̄χ,1) = g⁻¹Σχ(β)E₁*(β/g)` | **done, termwise and without L-functions**: (K′) and C4 `hecke_Sp`, routed through C1–C3 into `sixteen_dvd_birch_uncond` |
| 2. Averaging over Gaussian divisors `{1, π, π̄, p}` (orthogonality) | **done**: `HeckeC5Split` (`spl`), `hecke_c5_split` |
| 3. 2-integrality of `E₁*` at torsion (bad reduction at 2: the μ₄ gain) | **done**: `LemniscateOddTorsion` (Lemma A), `ell_ORB`, (ORB) orbit units |
| (Dist) at `p` | **done**: `hDp_eT`, `hDpb_eT` |
| 4. **Next digit**: `Ψ₊₊` modulo the next power, where `δ` enters | **missing.** It is equivalent to (T32) (§3.3, `l4_scoping` §7.4). Zhao 2001's argument is unread |
| `λ_π ∈ ℤ[i]`, `λ_π ∈ 4i·odd` for `δ = 1` (for the correction terms) | missing. It needs reciprocity for `√π`, or Kummer theory (1–3 kloc, `l4_scoping` §7.6), or it may be absorbed into step 4 |
| (L): the finite local identity in `J` | missing. 0.3–0.8 kloc, `decide`-able |

**Choice-free feasibility.** Ingredients 1–3 are choice-free in Lean. Step 4 is a congruence about a finite
sum of algebraic numbers. If its proof uses only Galois-equivariance on torsion values (which is elementary
here: Galois commutes with `[i]`, `l4` §7.4) and finite counting, it is choice-free with the same techniques
(explicit inverses, labels mod `p`).
- **The risk** is that the proof uses class field theory for `J = K(√π, √π̄)`, i.e. Shimura reciprocity for
  `√π`. That is constructive in principle but large: 5–15 kloc on top.

**Verdict (c):** this is the right route, and it is route (a) with a literature pointer. Cost and risk are in
§7.

## 6. Route (d): other ideas

### 6.1 Guo–Ye–Yin square root (`gyy_phase.py`; *numerical*)

GYY (arXiv:2505.13133, Thm 1.1; Waldspurger-free, via Hecke, Kronecker's limit formula and the
RVZ factorisation) gives `L(E_p,1) = π|θ_{χ_p}(τ_p)|²/(4√2 p)`.

Normalise `t_p = θ·(π/(√2 ϖ √p))^{1/2}`, so that `|t_p|² = S_p`. Checked for every `p ≡ 1 (8)` below 400, for
both choices of `b`:
- `|t_p| = |c|` exactly;
- but `arg t_p/π` takes values such as 0.211, −0.693, 0.161, −0.067, 0.364, … It is not a fixed root of unity.

So `t_p` is an algebraic CM theta value of absolute value `|c|`. Its 2-adic valuation is again a sum over
torsion. It is the "square-root" analogue of route C, a sum over about `p` terms instead of `(p−1)²/16`
orbits, and nobody knows the next digit there either.
- **Rating:** medium-low. If route C+ is built, GYY becomes a cheap corollary that adds the square structure,
  which would give (T128).

### 6.2 Ring-class subgroup sums (`ringclass_subgroups.py`; *numerical*, exact)

**Table R.** For each divisor `d` of `(p−1)/2`, let `C_d ⊆ Cl(O_p)` be the subgroup of order `d`. The table
gives the minimal `ord₂` of `Σ_{t∈C_d} F(t)`:

| p | δ | entries `d:ord` |
|---|---|---|
| 17 | 1 | 1:3/2 2:5/2 4:7/2 8:7/2 |
| 41 | 0 | 1:3/2 2:5/2 4:5/2 5:5/2 10:7/2 20:9/2 |
| 73 | 1 | 1:3/2 2:5/2 3:3/2 4:5/2 6:5/2 9:5/2 12:5/2 18:7/2 36:7/2 |
| 89 | 1 | 1:3/2 2:5/2 4:5/2 11:5/2 22:7/2 44:7/2 |
| 97 | 1 | 1:3/2 2:5/2 3:3/2 4:5/2 6:5/2 8:7/2 12:5/2 16:7/2 24:7/2 48:7/2 |
| 193 | 1 | … 8:5/2 16:7/2 24:5/2 32:7/2 48:7/2 96:7/2 |
| 241 | 1 | 1:3/2 2:5/2 3:3/2 4:5/2 5:3/2 … 15:3/2 20:7/2 24:5/2 40:7/2 60:7/2 |

**Reading:**
- The local trace (`d = 2`) always gains exactly 1.
- Odd-order subgroups sometimes gain 1:
  - `d = 5` at `p = 41`, and `d = 9, 11, 29, 7, 17`;
  - but not `d = 3`, and not `d = 5` or `d = 15` at `p = 241`.
- `ker χ` (`d = (p−1)/4`) always reaches 7/2.
- There is no rule by subgroup size or 2-part. The gain at `ker χ` is global, which agrees with
  `l4_scoping` §7.2.
- The residues of the `F(t)` mod 2 lie in `𝔽₄`, the residue field of the ring class field at 2. Their
  distribution over `Cl(O_p)` is the mod-2 shadow of Gross's "reduction of CM points to the supersingular
  locus" (§6.3).
- **Possible probe P2:** compute the characteristic polynomial of `F/(1+i)³` mod `(1+i)` (over `𝔽₂`) and
  compare it with the class of the reduction of the conductor-`p` CM points in the Hurwitz order. *conjectural*

### 6.3 Gross's formula / Brandt matrices (rating: Waldspurger-strength)

- `T(χχ′) = Σ_t χ(t)F(t)` is a genus-twisted sum over `Cl(O_p)`.
- Gross (Heights and special values of L-series, 1987), with Gross–Zhang / Zhang for non-prime level,
  expresses such central values as `|Σ_t χ(t)·e_{red(t)}|²` in the Brandt module of `B_{2,∞}`.
- Tunnell's ternary counts are of this type. So "S_p = c²" is a Gross-type identity.
- The proof needs Rankin–Selberg and Jacquet–Langlands (Eichler).
- **Not a shortcut.** Only its *mod-2 shadow* (P2) could be finite and elementary, and nothing indicates
  that it closes.

### 6.4 Gauss / Jacobi-sum evaluation of `S_p` (rating: none)

- Jacobi sums give `a_p` (Frobenius traces), not `L(1)`.
- `S_p` is a central value. No finite character-sum evaluation exists, beyond the Hecke-sum form that route
  C already uses.

### 6.5 Rational modular-symbol / Birch-lemma routes (rating: lowest power only)

- `l4_scoping` 3.5: `S_p = 2T_p − (a_p − 2)`. Averaging over rational characters returns the same unknown.
- `κ mod 8` is not local (`conjectures.md`).
- These routes stop at `16 ∣ S_p`, which is already proved.

## 7. Recommendation, costs and the first Lean step

| route | outline | reuses | new pieces | cost | risk | choice-free |
|---|---|---|---|---|---|---|
| **C+ (a = c)** | route C's `p·S_p = (1+i)⁷τ_pW`, plus Zhao's step 4: `W ≡ (1+i)·unit (mod 2)` for `δ = 1` | all of route C (HeckeC3*, HeckeC5*, CxEll*, LemniscateOddTorsion), `BC.zhao_iff` | `HeckeC3Digit` (0.3–0.6); (L) local identity (0.3–0.8); `λ_π ∈ 4i·odd` (1–3, or absorbed); **step 4 (2–5 if algebraic as in P1; 5–15 if it needs reciprocity for `J`)** | **3–8 kloc** (best), **10–20** (with CFT for `J`) | **high**: the mathematics of step 4 is unread or unidentified | yes, if step 4 is finite and Galois-equivariant; plausible |
| b: Tunnell | Waldspurger / Shimura lift | `BSDTheta3h1`, `cTT_mod8_prime`, `S_mod32_of_Tunnell` | half-integral weight theory, Shimura, Waldspurger | > 50–150 kloc | very high | no constructive route in sight |
| d: GYY | square root of `S_p` | Hecke layer | theta factorisation, then the same step 4 | 5–10 + step 4 | high | yes, analytic layer as in route C |
| d: Gross / Brandt | Brandt-module formula | none | quaternion theta series, Rankin–Selberg | > 30 kloc | very high | doubtful |

**Single best route:** C+.

**First steps, in order:**

1. **(Math, decisive.)** Get Zhao 2001 (MPCPS 131, 385–404) and Zhao 2005 (Acta Math. Sinica 21, 961–976),
   and extract the argument that bounds `Ψ₊₊` to the next power. In parallel, run **probe P1** (§3.4)
   with `probe_modl.py` (`twopart`): does the `(1+i)`-distribution relation, applied over the 2-power torsion
   `E[(1+i)⁵]` together with Frobenius conjugation, force `ord₂ s_H ≥ 5/2`?
   - If yes, step 4 is algebraic (2–5 kloc).
   - If no, step 4 needs the Galois structure of `J`.
2. **(First Lean step, low risk, useful under any outcome.)** `Millennium/HeckeC3Digit.lean`, which refines
   route C's final divisibility lemma (`V5Assembly.sixteen_dvd_cxq`: Tower, `z ∈ B_m`, `N` odd,
   `N·s = (1+i)⁷z ⟹ 16 ∣ s`) by one digit:

       N odd,  N·s = (1+i)⁷·z,  z = (1+i)·u + 2·t  (u, t ∈ B_m),  u·v = 1 + (1+i)·t′  (v, t′ ∈ B_m)
         ⟹  s % 32 = 16.

   - The unit is given as data, so no `∉` and no valuation map are needed.
   - The proof is by contradiction from `32 ∣ s`: `(1+i)·u ∈ 2B_m`, hence `1 ∈ (1+i)B_m`, which fails by the
     same `GaussInvData`/2-torsion-freeness argument that `sixteen_dvd` uses.
   - Then `birch_mod32_of_W`: (T32) for `K41.S p` from "`W = (1+i)u + 2t` with `u` a unit mod `(1+i)`", using
     `c5_out` / `sixteen_dvd_birch_uncond`'s data.
   - After this the uniform theorem is conditional on **one named algebraic statement about `W`**, a sharper
     interface than `TunO.Tunnell`, and it is exactly what step 4 has to deliver.
   - Cost 0.3–0.6 kloc, choice-free.
3. (Optional, parallel.) **Z0**, the local identity (L) with `π` as a parameter (0.3–0.8 kloc, `decide`).

**Feasibility verdict.**
- Every step of route C+ except step 4 is either done or routine.
- Step 4 is one digit, published (Zhao 2001), and Waldspurger-free.
- But our own probes show it is a genuinely global trace congruence. It is equivalent to the target and does
  not decompose into local or orbit pieces.
- Until the argument is in hand, we cannot honestly estimate the uniform theorem better than "3–20 kloc after
  a research step of unknown size".
- The bounded (`p < 20000`) and Tunnell-conditional results remain the current state.

## 8. Scripts (`scripts/explore/sp_nonzero/`)

| script | what it does | run |
|---|---|---|
| `sp_mod2k.py` | Birch sums via the Lean recursion; F1–F6, T, M16; valuation histograms; feature search for higher digits | `python3 -I sp_mod2k.py 100000` (about 6 min; 20000: 14 s) |
| `ringclass_probe.py` | exact `ord₂` of `F(t)`, local traces, `s_{ker χ}` and `s_H` (via `../l4/probe_modl.py`) | `python3 -I ringclass_probe.py 17 41 73` (seconds; `p ≤ 241` in minutes) |
| `ringclass_subgroups.py` | Table R: `ord₂` of the sums over every subgroup `C_d ⊆ Cl(O_p)` | `python3 -I ringclass_subgroups.py 193 233 241 257` (about 2 min) |
| `gyy_phase.py` | GYY normalised theta value `t_p`: `|t_p| = |c|`, phase | `python3 -I gyy_phase.py 400` |

Set `SP_WORKERS` to change the number of worker processes used by the probe scripts (default 2).

## References

- C. Zhao, *A criterion for elliptic curves with second lowest 2-power in L(1)*, MPCPS 131 (2001) 385–404;
  *(II)*, Acta Math. Sinica (Engl.) 21 (2005) 961–976; *… lowest 2-power*, MPCPS 121 (1997) 385–400. Paywalled
  and unread; the statement is restated in Rhoades, arXiv:0706.4344, §6.
- J. Coates, M. Kim, Z. Liang, C. Zhao, arXiv:1303.5218 (Zhao's method for good reduction at 2).
- J. Tunnell, Invent. Math. 72 (1983) 323–334. J.-L. Waldspurger, J. Math. Pures Appl. 60 (1981).
- X. Guo, D. Ye, H. Yin, arXiv:2505.13133 (square-root formula; their introduction notes that for primes
  `p ≡ 1 (8)` it is not even known whether infinitely many are congruent).
- B. Gross, *Heights and the special values of L-series*, CMS Conf. Proc. 7 (1987).
- J. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, II.5 (ray class fields from Weber
  functions).
- P. Barrucand, H. Cohn, J. reine angew. Math. 238 (1969) (BC; in the repo as `BC.zhao_iff`).

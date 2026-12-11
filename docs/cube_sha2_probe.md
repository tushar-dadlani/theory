# 2-Selmer probe: can a 2-descent prove rank 0 for x³ + y³ = p, p ≡ 1 (mod 9)?

Script: `scripts/explore/cubesum/twodescent/sha2_probe.py` (output `sha2_probe.out`, `sha2_probe.json`).
Status: MEASURED (uses |Ш|_an from the BSD formula numerically; nothing here is proved).

**Why.** For p ≡ 1 (mod 9) the √−3 descent only gives rank ≤ 2, because Ш[3] is non-trivial.
E_p has no rational 2-torsion, so Sel₂ = E(Q)/2 ⊕ Ш[2]. At analytic rank 0, Sel₂ = 0 exactly
when |Ш| is odd. In that case a 2-descent alone proves rank 0, with no Coates–Wiles needed.

**The 2-part of the Tamagawa product is fixed.**
- c_p ∈ {1, 3} (type IV), so it is odd.
- c₃ is the same for every p ≡ 1 (mod 9), because p ∈ 1 + 9Z₃ = (Z₃^×)⁶, so all E_p are isomorphic over Q₃.
- Lalg = L(1)/Ω is odd for some p in this class, so c₃ is odd too.
- Hence v₂(|Ш|) = v₂(Lalg).

**Result, all 71 primes p ≡ 1 (mod 9) below 3000** (rounding error 3·10⁻¹³):

| | count |
|---|---|
| L(1) = 0 (rank 2 expected) | 28 |
| analytic rank 0 | 43 |
| — Lalg = 9: \|Ш\| odd, so Sel₂ = 0 and a 2-descent proves rank 0 | 32 (74%) |
| — Lalg = 36: 4 divides \|Ш\|, so a 2-descent fails and a 4-descent is needed | 11 (26%) |

The split does not depend on p mod 27.

**What a Lean 2-descent would need, per prime:**
- the cubic field K = Q(∛(4p)), from the algebra Q[T]/(T³ − 432p²);
- the 2-rank of Cl(K), from a Minkowski-bound certificate;
- O_K^×/O_K^{×2} of dimension 2 (Dirichlet's unit theorem for a complex cubic, a one-off lemma), with one unit shown not to be a ± square by a local test;
- local images at 2, 3, p and ∞.

That is new infrastructure, roughly several kloc for the ideal and class-group certificates. In return it gives about 3/4 of the rank-0 primes p ≡ 1 (mod 9). The analytic half (L(1) ≠ 0) is already decidable for every such prime, from `lam_cube_gap` and `N0_le`.

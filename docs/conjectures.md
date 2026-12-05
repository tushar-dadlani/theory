# Conjecture ledger

The pipeline:
1. **Generate.** Run a data search over formula shapes (`scripts/explore/discover*.py`, `sha2.py`, `conj_classno.py`).
2. **Falsify.** Hold out data the fit never saw; push to larger ranges; test generalisations (more primes, other classes mod 8).
3. **Locate.** Literature check: known, a reformulation, or apparently new.
4. **Rank.** Score on three axes: *useful* (does it unlock a Lean result?), *provable* (is there a route?), *novel*.
5. **Attempt.** Write an informal proof sketch, then a Lean proof (choice-free core plus a classical bridge). Failed
   attempts are recorded with the obstruction, which feeds back into step 1 as a new target.

Status values: `conjectured` → `tested` (held out) → `located` / `new?` → `proving` → `proved (Lean)` or `refuted`.

| id | statement | evidence | literature | useful for | status |
|---|---|---|---|---|---|
| C1 (= D14) | prime `p ≡ 1 (8)`: `S_p ≡ 4·h(−4p) (mod 32)`; false mod 64 | trained `p < 3000`, held out on 240 primes `< 12000`, 0 failures | Zhao / Tian–Yuan–Zhang style; not located | with Barrucand–Cohn: `v₂(S_p) = 4` for `p ≠ x² + 32y²`, so `L(E_p,1) ≠ 0` | tested; **proving**: chain `C1 ⟹ Λ_p(1) ≠ 0` in Lean (`BSDpV2Chain`), Barrucand–Cohn for `p < 20000` (`ClassNoBC4`), `2 ∣ h(−4p)` uniform; C1 itself open |
| C2 | `n = pq ≡ 1 (8)` (`p, q` odd primes): `S_n ≡ 4·h(−4n) (mod 32)` | 137 `n < 5000`, held out on the second half | not located | the same mechanism as C1, so a `pq` family with non-trivial `Ш[2]` | tested |
| C3 | `n = pq ≡ 3 (8)`: `Im S_n ≡ 8·h(−n) (mod 32)` | 143 `n < 5000`, held out | not located | `pq ≡ 3 (8)` with Selmer rank 2 (D10 table: 54 with `e = 2`) | tested |
| C4 | `n = pqr ≡ 1 (8)`: `S_n ≡ 8·h(−4n) (mod 128)` | 156 `n < 9000`, held out | not located | suggests a family `S_n ≡ c_k·h(−4n) (mod 2^{m_k})` | tested, weak (small primes only); `m_k` pattern unclear |
| — | prime `p ≡ 3 (8)`: `Im S_p ≡ 4 (mod 32)` | found as `16h(−p) + 20` with `h(−p)` odd | follows from Tunnell (`S_p/4` an odd square) | — | reformulation |

## Attempts and obstructions
- **C1, termwise route:** fails. `κ mod 8` is not determined by residues (`docs/patterns.md` round 5), so the
  `p ≡ 3 (8)` method (`kap_mod4` table) cannot reach mod 32. Needed: the global correction term in `κ mod 8`,
  or the Hecke/class-number route. **Next generated target:** find `κ(4a/p) mod 8 − table` as a function
  of `(a, p)`, using Dedekind-sum or class-number-type features.
- **C1, global-correction search (round 1): negative.** κ(4a/p) mod 8 is **not** determined by `(a, p) mod 16`
  together with any one of:
  - `(a/p)`;
  - the Dedekind sums `12p·s(4a, p)` and `12p·s(a, p)` mod 8, 16 or 32, or `s(a*, p)`;
  - the position `⌊4a/p⌋`, `⌊8a/p⌋` or `⌊16a/p⌋`.

  The conflict counts fall only as fast as the partition gets finer (p < 400). **Read-out:** a termwise
  formula for κ mod 8 is unlikely. The expected mechanism is an *Eisenstein congruence*: 32a2 ≡ an
  Eisenstein series mod 2^k, so its modular symbols are congruent to generalised Dedekind sums **with
  characters mod 4 and 8**, and only the *sum* `Σ (a/p) κ` needs to match. **Next generated target:**
  fit `Σ_a (a/p) κ(4a/p) mod 32` against character-twisted Dedekind-sum totals, rather than κ termwise.
- **C1, reformulation (classical input):** `h(−4p) = 2·Σ_{0<a<p/4} (a/p)` for `p ≡ 1 (8)` (checked `p < 3000`), so
  **C1 ⟺ `S_p ≡ 8·Σ_{0<a<p/4} (a/p) (mod 32)`**, a statement purely about sums over `a`. The quarter sums
  `q_i = Σ_{a ∈ [ip/4, (i+1)p/4)} (a/p) Re κ(4a/p)` satisfy `q₀ = q₃` and `q₁ = q₂`. But no single quarter is
  congruent to its own Legendre count mod 8, so there is no quarter-by-quarter proof.
- **E1 (structure): `a_p(32a2) ≡ ½(1 + χ₋₄(p))(1 + p) (mod 8)` for every odd prime `p`** (checked `p < 3000`). It is
  ≡ `χ(p) + χ(p)p` mod 4 for each `χ ∈ {1, χ₋₄, χ₈, χ₋₈}`, and no single `χ(p) + ψ(p)p` works mod 8. So
  32a2 is congruent mod 8 to **half the sum of the Eisenstein series `E(1,1)` and `E(χ₋₄, χ₋₄)`**, the expected CM
  shape for `Q(i)`. This is the mechanism C1 should come from: modular symbols mod 8 ≡ ½(Eisenstein symbols),
  whose `(a/p)`-twisted totals are `B_{1,χ}`-type class-number sums. Route for (A): Stevens/Vatsal-style
  "congruence of periods" at the level of `Σ (a/p) κ`, **not** termwise. The termwise search with twisted
  Dedekind sums was inconclusive: the untwisted sum nearly separates every `(a, p)`, so it overfits, and my
  χ₋₄-twisted variants were degenerate.

## Lean status of the C1 chain (2026-12-02)
Everything below is choice-free and registered in `Audit/MillenniumV2`.
- **`ClassNoBC1`:** `classNo N = h(−N)` by reduced forms. `classNo_four_p_even` (uniform): `2 ∣ h(−4p)` for primes
  `p ≡ 1 (4)`. Inversion on reduced forms has exactly two boundary fixed points, `(1,0,p)` and `(2,2,(p+1)/2)`.
- **`ClassNoBC2–4`:** Barrucand–Cohn by a sound Boolean checker, kernel-checked on `[0, 20000)`. That gives
  `bc_lt_20000` and `four_dvd_lt_20000`. Note: `4 ∣ h(−4p)` is **false** for `p ≡ 5 (8)` (`h(−20) = 2`).
- **`BSDpV2Chain`:** `S_mod32_of_C1`, `LamP_one_ne_of_C1` (uniform, given C1 and Barrucand–Cohn), and
  `LamP_one_ne_of_C1_lt20000` (only C1 assumed).
- **Remaining gaps:**
  - (A) C1;
  - uniform Barrucand–Cohn: reduction theory and composition, genus theory, then the quartic step;
  - rank 0 (a second descent) to turn `Λ_p(1) ≠ 0` into BSD.

## What C1 is (2026-12-02): Tunnell mod 32
For primes `p ≡ 1 (8)`, with `h = h(−4p)`, `A = #{x² + 2y² + 8z² = p}` and `B = #{x² + 2y² + 32z² = p}`:
- `A = r₃(p)/3` (D8′, elementary), and `r₃(p) = 12h` (Gauss). So **`A = 4h`**: checked on all 556 primes `< 20000`.
- Tunnell (D5): `S_p = (A − 2B)²/4`. Hence **`S_p = (2h − B)²`**: checked on the first 300 primes.
- **C3′: `B ≡ h(−4p) (mod 8)`**: 556/556 primes `< 20000`. It is false mod 16 (277 failures).
  This is a purely arithmetic statement about the form `x² + 2y² + 32z²` and the class number. It is not located
  in the literature yet, and is genus-theory flavoured.
- With `4 ∣ h`: `(2h − B)² ≡ 4h (mod 32) ⟺ B ≡ h (mod 8)`. So **C1 ⟺ Tunnell's formula (mod 32) + C3′**.

**Update (2026-12-05, `docs/c3prime_scoping.md`): C3′ is proved on paper and is equivalent to Barrucand–Cohn.**
- Orbit count under sign changes (`x` odd): `B ≡ 4(P₂ + P₃₂) (mod 8)` with `P_k = #{x, y > 0 : x² + ky² = p}`;
  `P₂ = 1`, `P₃₂ = e := [p = x² + 32y²]`, so `B ≡ 4(1 + e) (mod 8)`. Barrucand–Cohn is `h ≡ 4(1 + e) (mod 8)`.
  Hence **C3′ ⟺ BC**, and C1 ⟺ Tunnell mod 32 + BC: all of C1's difficulty is the mod-32 part.
- The same count gives `A ≡ 0 (mod 16)` and **`c := (2B − A)/2 ≡ 4(1 + e) (mod 8)`, with no class numbers**
  (re-checked independently on the 186 primes `p ≡ 1 (8)` below 6000). So **Tunnell's identity `S_p = c²` alone gives
  `v₂(S_p) = 4 ⟺ p ≠ x² + 32y²`** (Zhao's `k = 1` statement without Zhao, and without BC). Lean target:
  `LamP_one_ne_of_Tunnell` (about 1–1.7 kloc; needs `isqrtN` correctness, the orbit lemmas, and a choice-free
  Fermat theorem for `x² + 16y²`). The remaining gap is then the Tunnell identity itself (L4).
- Exact formula: the genus of `x² + 2y² + 32z²` has two classes (the other is `2x² + (2y − z)² + 8z²`), one spinor
  genus, and `B = 2h + c` (genus average plus Tunnell's cusp coefficient).

| id | statement | evidence | literature | useful for | status |
|---|---|---|---|---|---|
| C3′ | `B ≡ h(−4p) (mod 8)` | 19552 primes `< 10⁶` | equivalent to Barrucand–Cohn (1969) | — | **proved (paper)**, ⟺ BC |
| M16 | `c ≡ h + 8(1 − (2/p)₄) (mod 16)`, equivalently `B ≡ 3h + 8·[p ≠ x² + 64y²] (mod 16)`; on Birch sums `S_p ≡ (h + 8[p ≠ x² + 64y²])² (mod 128)` | 19552 primes `< 10⁶` (held out above 50000); Birch-sum form `p < 30000` without assuming Tunnell | not located | next level of C1: for `p = x² + 32y²`, `v₂(S_p) ≥ 8 ⟺ h ≡ 8[p ≠ x² + 64y²] (mod 16)` | tested, new? |

**Consequence for the Lean route.** C1 is not cheaper than Tunnell unless "Tunnell mod 32" can be proved without
Waldspurger. Possible ways to do that:
- an Eisenstein congruence for the Birch sum itself (E1);
- a Sturm-bound argument. This still needs `S_n` identified as a coefficient of a weight-3/2 form, i.e. the
  Shimura/Waldspurger link that is blocker L4 in `docs/theta_correspondence_plan.md`.

**Status:** the uniform `v₂(S_p) = 4` theorem is blocked by the same L4 as uniform nonvanishing. The bounded
version is already available directly, since `S_p` can be computed.

**Update (2026-12-03): a route around L4.** Zhao's 2001 "second lowest 2-power" theorem gives exactly
`v₂(S_p) = 4 ⟺ p ≠ x² + 32y²` for primes `p ≡ 1 (8)`, by Hecke's Eisenstein formula over ℤ[i] and 2-integrality of
division values, with no Waldspurger. The reduction is checked numerically on all 1029 such primes below 40000.
See `docs/l4_scoping.md`.
**Probe (2026-12-03, `l4_scoping.md` §7):** the half-digit (I2) follows from μ₄-orbit sums and an elementary lemma on odd
torsion of `y² = x³ − x`, which also gives `v₂(S_p) ≥ 4` for all `p ≡ 1 (8)`. But (I1) needs the full partial trace and is
**equivalent to T1** for `p ≠ x² + 32y²`, so route Z does not yet bound T1. The missing digit is Zhao 2001's actual argument
(paywalled, unread).

Rejected source: arXiv:1504.07507 (math.GM). It contains none of this 2-adic material and claims to settle the
congruent number problem; do not cite it.

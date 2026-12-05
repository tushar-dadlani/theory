# Rank 0 for `E_p : y² = x³ − p²x`, `p ≡ 1 (mod 8)`: a second descent

**Status (2026-12-05).** The scoping is done and the Lean proof has landed (§4). Every claim is tagged:

- *literature*: with a reference. *(search)* means I saw the statement quoted in a search result or
  abstract but did not read the paper;
- *numerical*: with the range tested (`scripts/explore/rank0_p1mod8/numerics.py`, pure Python, about
  1 minute);
- *proved (Lean)*: kernel-checked here, with the guard tier;
- *unverified*: I could not check it.

Background: `docs/conjectures.md` ("Lean status of the C1 chain": "rank 0 (a second descent) to turn
`Λ_p(1) ≠ 0` into BSD"), and `docs/l4_scoping.md` §0 (the target family `p ≡ 1 (8)`, `p ≠ x² + 32y²`,
where `v₂(S_p) = 4` and so `L(E_p, 1) ≠ 0`, Zhao 2001).

## 0. Summary

- **The descent family is exactly the Zhao family.** The family where a classical second descent proves
  `rank E_p(ℚ) = 0` is
  `𝒵 = {p ≡ 1 (8) prime : (−4)^{(p−1)/8} ≢ 1 (mod p)}`.
  - By Barrucand–Cohn this is `{p ≡ 1 (8) : p ≠ x² + 32y²}`, the Zhao/T1 family.
  - Equivalently, it is Razar's criterion: `p ≡ 1 (16)` with `(2/p)₄ = −1`, or `p ≡ 9 (16)` with
    `(2/p)₄ = +1`.
  - The two families **coincide**. Neither contains the other strictly.
- **Proved in Lean, uniformly in `p`, choice-free** (`[propext, Quot.sound]`): for every prime
  `p ≡ 1 (mod 8)` with `(−4)^{(p−1)/8} ≢ 1 (mod p)`, the only rational points of `y² = x³ − p²x` are the
  2-torsion points (`P1.curve_pointsP1`).
  - The classical bridge gives `rank E_p(ℚ) = 0` with a global minimal model (`rank_Ep1`).
  - It also gives BSD (rank part) conditional on `S_p ≠ 0`, or on C1 (`BSD_Ep1_of_S`, `BSD_Ep1_of_C1`).
  - `BSD_Ep17` is unconditional.
- **The descent cannot reach further.** On `𝒵` the 2-primary part of Sha is predicted to be exactly
  `(ℤ/2)²`. Off `𝒵` the 4-descent (= second 2-descent) is never enough: rank-0 curves off `𝒵` have
  `Sha[2^∞] ⊋ (ℤ/2)²`, as the 2-adic valuation of the Tunnell count shows (§2).

## 1. Literature

| claim | source | tag |
|---|---|---|
| For `p ≡ 1 (mod 8)`: 2-Selmer rank of `E_p` is 2 (mod torsion), root number `+1` | standard; e.g. Monsky's matrix, Heath-Brown, *The size of Selmer groups for the congruent number problem* I/II, Invent. Math. 111 (1993), 118 (1994) | *literature* |
| `p ≡ 1 (8)` and `((1+i)/p) = −1` ⇒ `p` not congruent; "already mentioned in Bastien 1915 and Tunnell 1983" | arXiv:1110.5959 (*On congruent primes and class numbers of imaginary quadratic fields*), Lemmas 6.1–6.2 | *literature (search)* |
| Razar: `p ≡ 1 (16)` and 2 not a 4th power mod `p`, or `p ≡ 9 (16)` and 2 a 4th power ⇒ `p` not congruent (and `L(E_p,1) ≠ 0`) | M. Razar, *The non-vanishing of L(1) for certain elliptic curves with no first descents*, Amer. J. Math. 96 (1974) 104–126, as quoted in Evink, arXiv:2105.01450 | *literature (search)* |
| L. Bastien, *Nombres congruents*, Intermédiaire des Math. 22 (1915) 231–232 | cited by the two papers above | *unverified* (not read) |
| J. Lagrange, *Nombres congruents et courbes elliptiques*, Sém. Delange–Pisot–Poitou 16 (1974/75), exp. 16: descents for `n = p, 2p, pq` | cited in the congruent-number literature | *unverified* (not read) |
| Barrucand–Cohn: for `p ≡ 1 (8)`, `p = x² + 32y²` iff `(−4)^{(p−1)/8} ≡ 1 (mod p)`; also `h(−4p) ≡ 0 (8)` iff so | P. Barrucand, H. Cohn, *Note on primes of type x² + 32y², class number, and residuacity*, J. reine angew. Math. 238 (1969) 67–70 | *literature (search)*; the residuacity form is *numerical* below |
| Zhao: `ord₂(L(E_p,1)/Ω) = 2` (minimal) iff `p ≠ x² + 32y²` | Zhao Chunlai, Math. Proc. Camb. Phil. Soc. 131 (2001); see `docs/l4_scoping.md` §0 | *literature, second-hand* |
| Tunnell: `L(E_n,1) = c·(a(n) − 2b(n))²` for odd `n`, with `a(n) = #{x²+2y²+8z² = n}`, `b(n) = #{x²+2y²+32z² = n}` | J. Tunnell, Invent. Math. 72 (1983) 323–334 | *literature* |
| Monsky (4-descent / mock Heegner), Iskra (`p_i ≡ 3 (8)`), Tian–Yuan–Zhang (`n ≡ 5, 6, 7 (8)`, many prime factors) | Math. Z. 204 (1990); Iskra 1996; Cambridge J. Math. 5 (2017) | *literature*. None of these is about `p ≡ 1 (8)` rank 0 beyond `𝒵`. |

Monsky, Lagrange and Bastien do not give a criterion wider than `𝒵` for a single prime `p ≡ 1 (8)`.
I found no classical statement covering primes `p = x² + 32y²` with rank 0. This matches the Sha analysis
in §2. *(search, negative result: not exhaustive)*

## 2. Numerics (`p < 10⁵`, all 2384 primes `p ≡ 1 mod 8`)

*numerical*, `scripts/explore/rank0_p1mod8/numerics.py`:

| set | size |
|---|---|
| Zhao family `p ≠ x² + 32y²` | 1196 |
| `(−4)^{(p−1)/8} ≢ 1 (mod p)` (the Lean hypothesis `Zhao p`) | 1196, **identical set** |
| `1 + i` a non-residue mod `p` (both roots `i`) | identical set |
| `1 + √2` a non-residue mod `p` (both roots) | identical set |
| `(2/p)₄ = −1` | 1202. Zhao ∩ it = 601 (exactly the `p ≡ 1 (16)` part) |
| `p ≡ 9 (16)` | 1196. Zhao ∩ it = 595 |
| `L(E_p, 1) ≠ 0` (Tunnell: `a(p) ≠ 2b(p)`) | 2138 |
| Zhao ⊆ {`L ≠ 0`} | **yes, all 1196** |
| `L ≠ 0` but `p = x² + 32y²` (rank 0 predicted, outside the descent) | 942 (first: 113, 337, 409, 521, 569, …) |
| `L = 0` (analytic rank ≥ 2) | 246, all with `p = x² + 32y²` |

The 2-adic valuations of `a(p) − 2b(p)` are:

- on Zhao: `v₂ = 3` for all 1196 primes, i.e. the minimal value;
- on the 942 other rank-0 primes: `v₂ ∈ {4, 5, 6, 7}`, with counts 600 / 268 / 73 / 1.

Under the BSD formula, with Tamagawa and torsion factors constant in the family, a larger `v₂` means a
larger 2-part of `|Sha|`. So `Sha[2^∞] = (ℤ/2)²` exactly on Zhao (where 2-Selmer forces `Sha[2] ⊇ (ℤ/2)²`),
and it is strictly larger off it. *(BSD-predicted, not proved; the exact power of 2 is not worked out
here.)*

**What this means for the descent.** The 2-Selmer group has rank 2 beyond torsion. Rank 0 forces
`Sha[2] = (ℤ/2)²`, so the second descent has to show that the three non-trivial Selmer classes do not
lift to 4-coverings with points.

- That works exactly when `Sha[2] ⊄ 2·Sha[4]`, i.e. when the Cassels–Tate pairing is non-degenerate on
  `Sha[2]`, i.e. `Sha[2^∞] = (ℤ/2)²`. That is the Zhao family.
- For the 942 primes outside it, `Sha[4] ⊋ Sha[2]` and every Selmer class lifts to an everywhere locally
  soluble 4-covering.
- Those primes need an 8-descent or higher. No uniform classical criterion is known to me. *(unverified
  that none exists)*

## 3. The second descent (the proof formalised)

The Genocchi set-up is as in `BSDpGenocchi`. A rational point with `y ≠ 0` gives a primitive right
triangle `(m² − n², 2mn, m² + n²)` of area `p·□`. The four pairwise coprime factors
`m − n, m + n, m, n` have product `p·r²`, so one of them is `p·□` and the other three are squares.

- `n = p·□`: this descends to a smaller triangle. The step is unchanged from `p ≡ 3 (8)`.
- The other three cases are everywhere locally soluble for `p ≡ 1 (8)`. They are the 3 non-trivial
  Selmer classes. Each one is killed by **one quartic symbol**, `(1+i / p) = −1`. In homogeneous form:
  - `zhao_leg_i`: `p | x² + y²`, `p ∤ y` ⇒ `(y(x+y) / p) = −1`;
  - `zhao_leg_2`: `p | x² − 2y²`, `p ∤ y` ⇒ `(y(x+y) / p) = −1`. This one uses
    `(x + (1+i)y)² ≡ 2(1+i)·y(x+y)`, so `(1+√2 / p) = (1+i / p)`.
- From `(1+i)⁴ = −4` and Euler: `(y(x+y))^{(p−1)/2} ≡ (−4)^{(p−1)/8}`. So `Zhao p` gives
  `zhao_leg_i` directly. It holds because `(y(x+y))⁴ + 4y⁸ = y⁴(x² + y²)(x² + 4xy + 5y²)`.

The three cases:

- **`m = pA²`** (`killA`). The equations are `pA² = B² + D²` and `C² = D² + 2B²`.
  - Write `C = D + 2e` and `f = D + e`. Then `ef = 2b²` with `gcd(e, f) = 1`, so `f ∈ {h², 2h²}` and
    `(f/p) = 1`. Also `pA² = e² + f²`.
  - Every odd prime `ℓ | D` has `pA² ≡ B² (mod ℓ)`, so `(p/ℓ) = 1`. By reciprocity, prime by prime
    (no Jacobi symbol), `(D/p) = 1`.
  - But `zhao_leg_i` with `(x, y) = (−e, f)` gives `(fD/p) = −1`.
- **`m − n = pD²`** (`killB`). The equations are `A² = B² + pD²` and `A² + B² = C²`.
  - `B` is even, and the parametrisation is `A = s² − t²`, `B = 2st`, `C = s² + t²`.
  - The identities `pD² − t⁴ = s²(s² − 6t²)` and `pD² − s⁴ = t²(t² − 6s²)` give `(s/p) = (t/p) = 1`,
    hence `(B/p) = 1`.
  - But `zhao_leg_2` with `(x, y) = (C, B)` gives `(B(s+t)²/p) = −1`.
- **`m + n = pC²`** (`killC`). The equations are `A² = B² + D²` and `A² + B² = pC²`.
  - `A + B = W²`, since `A ± B` are coprime factors of `D²`.
  - Every odd prime `ℓ | A` has `pC² ≡ B²`, so `(A/p) = 1`.
  - But `zhao_leg_i` with `(x, y) = (B, A)` gives `(AW²/p) = −1`.

Only quadratic reciprocity (`QRCF.qr_one_mod4`), Euler's criterion (`CF.euler_leg`), the existence of
`√−1` mod `p`, and Euclid's lemma are used. There is no `ℤ[i]` arithmetic, no class numbers, and no
quartic reciprocity law. The condition is stated as `(−4)^{(p−1)/8} ≢ 1`, which is decidable. Its
equivalence with `p ≠ x² + 32y²` is Barrucand–Cohn and is not formalised (§5).

## 4. Lean (landed)

| file | tier | content |
|---|---|---|
| `lean/TDLean/Millennium/BSDp1Leg.lean` (208 lines) | `[propext, Quot.sound]` | `Zhao p`, `leg_two_p1`, **`zhao_leg_i`**, **`zhao_leg_2`**, `leg_of_cong`, **`leg_dvd_one`** |
| `lean/TDLean/Millennium/BSDp1Kill.lean` (335) | `[propext, Quot.sound]` | Nat helpers, **`killA`, `killB`, `killC`** |
| `lean/TDLean/Millennium/BSDp1Descent.lean` (386) | `[propext, Quot.sound]` | `primP1`, **`triP1`**, `curve_Y_zeroP1`, **`curve_pointsP1`**, `zhao_17`, `curve_points17` |
| `lean/TDLean/Audit/BridgeBSDp1Rank.lean` (136) | classical | `Ep1_affine`, `Ep1_two_torsion`, **`Ep1_rank`**, **`rank_Ep1`**, `rank_Ep17`, and guards for the choice-free core |
| `lean/TDLean/Audit/BridgeBSDp1Final.lean` (81) | classical | **`BSD_Ep1_of_S`**, **`BSD_Ep1_of_C1`**, `BSD_Ep1_of_C1_lt20000`, `S17_ne` (axiom-free kernel evaluation), **`BSD_Ep17`** |

Statements:

```lean
def P1.Zhao (p : ℕ) : Prop := ¬ (p : ℤ) ∣ (-4) ^ ((p - 1) / 8) - 1

theorem P1.curve_pointsP1 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : Zhao p) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - (p : ℤ) ^ 2 * X * Z ^ 2 →
      Y = 0 ∧ (X = 0 ∨ X = (p : ℤ) * Z ∨ X = -(p : ℤ) * Z)

theorem rank_Ep1 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ Module.rank ℤ (Ep p).toAffine.Point = 0

theorem BSD_Ep1_of_S (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p)
    (hS : K41.S p ≠ (0, 0)) : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)

theorem BSD_Ep1_of_C1 (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p) (hC : V2.C1 p)
    (hBC : ClassNo.classNo (4 * p) % 8 = 4) : ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)

theorem BSD_Ep17 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 17) ∧ BSDAt W (Ep 17)
```

## 5. What is left

1. **`Zhao p ↔ p ≠ x² + 32y²`** (Barrucand–Cohn).
   - Cheapest: a kernel check for `p < 20000`, matching `ClassNo.bc_lt_20000`. That is about 100 lines.
     Compute `(−4)^{(p−1)/8} mod p` per prime with `Nat.pow_mod`, split into blocks.
   - Uniform: Gauss's `(2/p)₄ = 1 ⇔ p = x² + 64y²`, plus the `p ≡ 9 (16)` twist. This is elementary via
     `p = a² + b²` and `leg_sum_two_sq`-style arguments. Estimate 1–2 kloc, choice-free.
2. **A uniform `S_p ≠ 0` on `𝒵`** (C1, or Zhao's 2-adic theorem: `docs/l4_scoping.md`). This would make
   `BSD_Ep1_of_S` unconditional on the whole family. It is the large item, estimated at several kloc
   (L4 route).
3. **More instances** of `BSD_Ep1_of_S`: `S_p ≠ 0` by `decide +kernel` (17 takes seconds), plus
   `IsPrime p` and `Zhao p` by `decide`. That is a few lines per prime.
4. **Beyond `𝒵`**: the 942 rank-0 primes below `10⁵` with `p = x² + 32y²` need an 8-descent or higher
   (`Sha[2^∞] ⊋ (ℤ/2)²`). This is research-level and not planned.

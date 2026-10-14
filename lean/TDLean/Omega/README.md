# ω, the matrix multiplication exponent -- formal foundations

The mathematical goal of the `matmul-harness` branch. Search and simulation
(`scripts/matmul/`) support it; the theorems live here.

ω is defined through tensor rank (the standard algebraic-complexity definition):

    R(n) = least number of products in a bilinear algorithm for n×n matrix multiplication
    ω(K) = inf { τ : ∃ C, ∀ n ≥ 1, R(n) ≤ C · n^τ }

That this equals the exponent defined by counting all arithmetic operations is
Strassen's theorem, which is **not** formalised here.

| File | Contents |
|---|---|
| `Basic.lean` | **L0–L1.** `Alg K I J L ι` (bilinear algorithm over any commutative ring, any finite index types); `Valid` (Brent equations, same convention as `Inference.Bilinear`); reindexing, restriction, change of rings; `naive_valid`; `rk` (rank, attained: `exists_valid_rk`); `rk_le_card`, `rk_mono`, **`rk_prod_le`** (Kronecker product: rank is submultiplicative); square `R`, `R_mul_le`, `R_pow_le`; `R_le_of_bilinear` (any certified search result bounds `R` over every ring); `R_two_le_seven` (Strassen) |
| `Symmetry.lean` | **L3.** `Alg.bsum` (the Brent sum), `Alg.cyc` (rotate ⟨n,m,p⟩ → ⟨m,p,n⟩), `rk_cyc`; **`R_le_rk_cube`** (R(nmp) ≤ rk⟨n,m,p⟩³, symmetrisation); **`omega_le_rect`** (an r-product algorithm for ⟨n,m,p⟩ gives ω ≤ 3·log_{nmp} r) |
| `Border.lean` | **L4 (part 1).** `Alg.ApproxValid A h` (coefficients in K[ε]; Brent sums = ε^h·δ + O(ε^{h+1})); preserved by reindexing, restriction, `cyc`, and **`kron`** (error degrees add); **`degen`** (the ε^h coefficient: exact algorithm with r·(h+1)² products, `rk_le_of_approx`); border rank `brk`, `brk_le_rk`; **`omega_le_logb_approx`** (Bini 1980: an approximate algorithm with r products for k×k gives ω ≤ log_k r) |
| `Bini.lean` | `LinApprox` + `linB_sound` (kernel-checkable approximate algorithms with degree-1 coefficients); `omega_le_rect_approx` (symmetrisation for approximate algorithms); `bini322` (Bini–Capovani–Lotti–Romani's 10-product approximate ⟨3,2,2⟩, transcribed from arXiv:1209.2184 App. A.1 and checked by `decide +kernel`; a one-sign mutation is rejected); **`omega_le_bini`** (ω ≤ 3·log₁₂ 10 ≈ 2.7799); **`omega_lt_strassen`** (ω < log₂ 7) |
| `DirectSum.lean` | Direct-sum (block-diagonal) approximate algorithms `ApproxValidBD`: s independent products sharing their multiplications; `restrictBD`; **`kronBD`** (copies multiply, error degrees add); `unitBD` (a scalar products); **`subst`** (run an exact algorithm for ⟨q⟩ on blocks and compute its block products with one direct-sum algorithm whose copies are its terms) |
| `AsymSum.lean` | `exists_powBD`; `omega_le_of_ds` (the combinatorial core: R(q) ≤ a·s^N ⇒ ω ≤ log_{q·n^N}(a·r^N)); **`asymp_sum_square`** (Schönhage's asymptotic sum inequality for equal summands: s copies of ⟨n,n,n⟩ with border rank ≤ r ⇒ s·n^ω ≤ r); **`asymp_sum_rect`** (s copies of ⟨n,m,p⟩ ⇒ s·(nmp)^{ω/3} ≤ r) |
| `AsymSumGeneral.lean` | Masked direct sums `ApproxValidM` (summands of different shapes in one padded format); `restrictDep` (copy-dependent embeddings); `powM` (N-th powers indexed by words, `bsum_powM`: the Brent sum of a power is the product of Brent sums); letter counts `cnt`, `prod_word`; `class_bound` (words of one type ⇒ \|class\|·Π xᵢ^μᵢ ≤ r^N); **`asymp_sum`** (Schönhage 1981: ⊕ᵢ⟨nᵢ,mᵢ,pᵢ⟩ with an approximate algorithm of r products ⇒ Σᵢ (nᵢmᵢpᵢ)^{ω/3} ≤ r) |
| `Schonhage.lean` | `QuadDS` + `quadB_sound` (kernel-checkable approximate direct-sum algorithms with coefficients of degree ≤ 2 in ε); `schonhage` (Schönhage's 17-product approximate algorithm for ⟨4,1,4⟩ ⊕ ⟨1,9,1⟩, checked by `decide +kernel` and mirrored by a Python check of all 2873 coefficient equations); `schonhage_ineq` (16^{ω/3} + 9^{ω/3} ≤ 17); **`omega_lt_schonhage`** (ω < 2.55) |
| `Exponent.lean` | **L2.** `card_mul_le_of_valid` / `rk_ge` (rank ≥ n·m, by a matrix-rank argument); `sq_le_R`; `omega`; **`two_le_omega`**, **`omega_le_three`**, **`omega_le_logb`** (an r-product algorithm for k×k gives ω ≤ log_k r), **`omega_le_logb_two_seven`**, **`omega_lt_three`** |

All theorems hold for every field `K`; every headline depends only on
`propext, Classical.choice, Quot.sound`.

## Where this stands on the ladder to the state of the art

| Level | Content | Status |
|---|---|---|
| L0 | Tensor, rank | **Done** |
| L1 | Submultiplicativity, monotonicity, rank attained | **Done** (cyclic symmetry in `Symmetry.lean`; the transpose symmetry is not needed so far) |
| L2 | 2 ≤ ω ≤ 3, ω ≤ log₂ 7 (Strassen 1969) | **Done** |
| L3 | Rectangular → square: ω ≤ 3·log R(⟨n,m,p⟩)/log(nmp) | **Done** (cyclic symmetry + Kronecker cube) |
| L4 | Border rank (Bini, ≤ 2.78); Schönhage's asymptotic sum inequality (≤ 2.52) | **Done:** Bini's theorem, ω ≤ 2.7799, the general asymptotic sum inequality (`asymp_sum`), and Schönhage's ⟨4,1,4⟩ ⊕ ⟨1,9,1⟩ construction: **ω < 2.55** (`omega_lt_schonhage`). (16^{ω/3} + 9^{ω/3} = 17 at ω ≈ 2.548.) Schönhage's sharper 2.52 uses a more elaborate construction, not formalized |
| L5 | Laser method: Coppersmith–Winograd 2.376 → 2.371339 (uses Behrend / Salem–Spencer sets) | Not started |
| L6 | Group-theoretic: (nmp)^{ω/3} ≤ Σ dᵢ^ω (Cohn–Umans) | Embedding only (`Inference/TPP.lean`); needs L3 + Wedderburn |

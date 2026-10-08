# SAT search for matrix-multiplication schemes

`brent_sat.py` is the **untrusted search** half of the harness. The trusted half is
`lean/TDLean/Inference/Bilinear.lean`.

```sh
python3 scripts/matmul/brent_sat.py N M P R [--timeout S] [--lean OUT.lean --check]
                                            [--no-symmetry] [--proof OUT.drat]
                                            [--seed S] [--json OUT.json]
python3 scripts/matmul/fp_sim.py selftest | score SCHEME | run SCHEME | sweep SCHEME...
```

1. **Encode** the Brent equations for ⟨N,M,P⟩ at rank R over GF(2) as CNF. Products are
   Tseitin-encoded, with `U∧V` shared across output positions. Parities are split into
   XOR chunks of ≤ 4. By default every factor must be nonzero; `--no-symmetry` drops this
   (needed for a clean "rank ≤ R" lower bound).
2. **Solve** with any DIMACS solver (default `kissat`, `brew install kissat`).
3. **Lift** to ℤ by choosing signs for the nonzero coefficients (a second, small SAT
   problem with sequential-counter cardinality constraints). Failure is reported. Lifting
   needs signs only; Hensel lifting is not implemented.
4. **Certify**: `--lean` writes `Bilinear.lean` plus the candidate and `cand_brent`, and
   `--check` compiles it in the Lean kernel.

Python's own checks (`brent_residual`) are a sanity filter, not the guarantee.

## Measured (Apple Silicon, kissat 4.0.4)

| Run | Result | Time |
|---|---|---|
| ⟨2,2,2⟩ rank 7 | SAT → lifted → Lean-certified | 0.1 s solve, ~12 s Lean |
| ⟨2,2,2⟩ rank 6, nonzero factors | UNSAT | 35 s |
| ⟨2,2,2⟩ rank 6, `--no-symmetry` | UNSAT: no scheme with ≤ 6 products over GF(2) | 29 s |
| ⟨3,3,3⟩ rank 27 | SAT → lifted → Lean-certified | 0.1 s solve, ~16 s Lean |
| ⟨3,3,3⟩ rank 23 (Laderman's rank) | UNKNOWN: direct SAT does not finish | timeout at 900 s |

**UNSAT results are the solver's word** until a DRAT proof is checked (`--proof` writes
one; ⟨2,2,2⟩ rank 6 produced 193 MB). No checker is wired in yet.

## Floating point: `fp_sim.py`

Every Lean theorem here is exact over a **ring**; floating point is not one. `fp_sim.py`
measures what that hides, with exact `Fraction` arithmetic and explicit
round-to-nearest-even (fp32, bf16, fp16, fp8 e4m3/e5m2; subnormals; e4m3 saturates). The
self-test checks fp32 and fp16 rounding against the C library on 10⁵ values each.

Model: inputs stored in the given format, products and sums rounded to fp32 (like a
tensor core); the reference is the exact product of the *stored* inputs, so only algorithm
error is measured. A scheme's pre-additions `Σ u·A` are rounded either to the input format
(`preadd=input`: a tensor core only accepts that format) or to fp32 (`preadd=acc`).

`brent_sat.py` now also prints a static score: additions, **growth factor**
`e = max_ab Σ_t |W_tab|·‖U_t‖₁·‖V_t‖₁` (our definition, after Ballard et al.'s stability
parameters), and the multiplier input width int8 data would need. Strassen: 18 additions,
e = 12 (the constant in Higham's `n^log₂12` bound), 9/10/11 bits at 1/2/3 levels.

**Same rank, different schemes.** Five SAT seeds at rank 7 for 2×2:

| seed | additions | growth e | int8 input bits (L=1,2,3) |
|---|---|---|---|
| 1 | 22 | 20 | 10, 12, 14 |
| 2 | 24 | 18 | 10, 12, 14 |
| 3 | 22 | 14 | 10, 12, 14 |
| 4 | 18 | 12 | 9, 10, 11 (Strassen's profile) |
| 5 | 24 | 18 | 10, 12, 14 |

**Measured error** -- max componentwise `|Ĉ−C| / (|A||B|)`, 8×8 (3 recursion levels),
uniform [−1,1] inputs, 5 trials, fp32 accumulation:

| input fmt | classical | Strassen, preadd=input | Strassen, preadd=acc | seed 1 (e=20), input | seed 3 (e=14), input | seed 4 (e=12), input |
|---|---|---|---|---|---|---|
| fp32 | 1.2e-7 | 1.0e-6 | 1.0e-6 | 3.8e-6 | 2.4e-6 | 1.4e-6 |
| fp16 | 8.2e-8 | 1.3e-2 | 6.7e-7 | 1.3e-2 | 1.3e-2 | 1.5e-2 |
| bf16 | 3.6e-8 | 7.2e-2 | 4.8e-7 | 2.8e-1 | 6.3e-2 | 1.0e-1 |
| e4m3 | 0 | 1.2 | 0 | 4.3 | 2.0 | 0.69 |

Wide-range inputs (`±2^U(−8,8)`), same setup: classical stays ~1e-7 in every format;
Strassen reaches 7.1e-4 in **fp32**, 55 in bf16 (preadd=input) and 130 in e4m3. A value
above 1 means the error exceeds `|A||B|` itself. No run overflowed.

What this shows:
1. **Where pre-additions are rounded decides everything.** With fp32 accumulation and
   low-precision inputs, classical matmul is essentially exact (bf16 and e4m3 products are
   exact in fp32), while a fast scheme whose pre-additions are rounded back to the input
   format loses 5-7 orders of magnitude. Kept in fp32 (`preadd=acc`), the loss is ~10×.
2. **Rank is not the whole cost.** Same-rank schemes differ by up to ~6× in error (e4m3: 4.3 vs 0.69), roughly
   but not exactly tracking the growth factor (5 trials; treat as indicative).
3. **Componentwise accuracy is lost even in fp32** on wide-range data: small entries are
   swamped by large ones in the pre-additions. Classical matmul keeps it.

## Next

- Symmetry breaking (lexicographic order on terms) to speed up UNSAT.
- A DRAT/LRAT checker for certified lower bounds.
- Local search / flip graphs for larger formats, where direct SAT stalls.

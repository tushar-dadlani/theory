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

## Streaming the output head: `stream_argmax.py`

Decode-time inference is matrix-**vector**: limited by weight bits crossing the memory
bus, and fast-matmul schemes cannot help (reading n² weights already costs n²). For greedy
decoding the output head only has to **decide an argmax**. So weights stream most
significant bit-plane first; after each step every logit lies in a guaranteed interval;
rows whose upper bound falls below the best lower bound are never fetched again. The
streamed winner is asserted equal to the exact argmax on every run.

Engines: `twos` (two's complement, plane by plane: the hardware baseline); `signmag`
(sign plane first, per-row intervals); `sm-plane` / `sm-prio` (sign-magnitude in
(column, bit) slices, either plane order or ordered by `|x_j|·2^p`, since `x` is known
before `W` is fetched); `-meta` variants store each 32-weight block's bit-length (3 bits,
counted) so known-zero high bits are never fetched. Self-test: plane encodings, the
enclosure at every pruning step, and argmax agreement incl. ties and per-row scales.

Synthetic heads (Gaussian W, int8 x; `margin` plants a winner that many logit standard
deviations ahead). Fraction of weight bits fetched, 8-bit weights:

| V × d | margin | `twos` | `sm-prio-meta` |
|---|---|---|---|
| 2048 × 256 | 0 | 68.6% | -- |
| 2048 × 256 | 8 | 54.5% | -- |
| 512 × 64 | 4 | 53.9% | 39.8% |
| 512 × 256 | 4 | 66.3% | 49.6% |
| 512 × 1024 | 4 | 77.2% | 59.1% |
| 512 × 64 | 16 | -- | 18.0% |
| 512 × 256 | 16 | -- | 26.4% |
| 512 × 1024 | 16 | -- | 37.3% |

What this shows:
1. **It works, soundly, but less than hoped on random data.** Even a winner 8 std ahead
   costs half the bits with plane-by-plane two's complement.
2. **Fixed-point headroom wastes the top planes.** With one scale per matrix, typical
   weights sit near 28/127, so planes 1-3 are near-all zeros or sign bits that prune
   nothing. Block bit-length metadata plus activation-ordered slices recover ~15 points.
3. **Guaranteed bounds get worse with width d.** A sound interval must assume the unread
   bits align with `x`, so its width scales like `Σ|x_j|` while logit gaps scale like
   `‖x‖`: a factor ~√d. Measured: +9-10 points fetched per 4× in d. Extrapolated to
   d ≈ 4096 that is ~68% at margin 4. No bound valid for *every* arrangement of the unread
   bits can beat Cauchy-Schwarz here; beating √d needs either more information or a
   probabilistic guarantee (e.g. a random rotation of W, so unread bits behave like noise
   with probability ≥ 1-δ).
4. **The real question is empirical:** real heads have outlier activation channels (which
   priority order exploits) and peaked next-token distributions (large margins). Use
   `stream_argmax.py real --wfile W.int8 --shape V d --xfile x.int8 [--scales s.f32]`
   (raw row-major int8; per-row float32 scales).

## The head as an analog circuit: `analog_argmax.py`

A **toy** model (every parameter explicit, none calibrated to a device): weights as
conductances in a crossbar (Ohm multiplies, Kirchhoff sums), with static programming
error, per-query read noise, output noise, rail saturation, optional IR drop growing with
array width, and two readouts -- an ADC per row then digital argmax, or an analog
winner-take-all (WTA) with static input offsets. Rails track the logit spread (ideal gain
staging). Noise σ's are relative to the largest weight (or to the rail for output/WTA).
Metrics: error rate vs the exact argmax (Wilson 95% CI) and **regret** = best logit −
chosen logit, in logit standard deviations. 300 queries (3 chips × 100) per row below,
V = 256, nominal margin 0.5.

Self-test: noiseless chains are exact for both readouts; heavy noise does err; regret is
non-negative; and the planted margin equals its nominal value at d = 64 and 1024. That last
check exists because the first version planted margin·√d -- it made wide arrays look
*better*; a mutation test confirms the check catches it.

**Width.** σ_prog = σ_read = 0.05, 6-bit ADC:

| d | error, independent noise | regret | error, IR drop β=0.05 | regret |
|---|---|---|---|---|
| 64 | 45.3% | 0.13 | 43.0% | 0.13 |
| 256 | 43.3% | 0.13 | 43.7% | 0.13 |
| 1024 | 49.0% | 0.16 | 48.7% | 0.18 |
| 4096 | 48.3% | 0.18 | **67.0%** | **0.45** |

Independent noise: flat in d within the CIs (the slight regret drift tracks the largest
weight, which grows like √log(V·d) and sets the noise scale in this model -- not √d).
IR drop, a correlated width-dependent effect, breaks it at d = 4096.

**Readout.** d = 1024, σ_prog = σ_read = 0.01:

| readout | error | regret | bits leaving analog per query |
|---|---|---|---|
| ADC 2 bits | 80.7% | 0.50 | 512 |
| ADC 4 bits | 33.0% | 0.07 | 1024 |
| ADC 6 bits | 19.0% | 0.016 | 1536 |
| ADC 8 bits | 16.3% | 0.013 | 2048 |
| WTA, offset 1% of rail | 13.7% | 0.011 | **8** |
| WTA, offset 5% of rail | 29.3% | 0.064 | 8 |

What this shows:
1. **Random device noise does not pay the √d tax** that guaranteed digital bounds pay
   (stream_argmax.py): it adds in quadrature, like the logit gaps. Correlated effects
   (IR drop) are what scale with array size, so they -- not noise -- set the size limit.
2. **Decide in analog, convert only the answer.** WTA matches an 8-bit ADC per row at
   256× fewer bits out of the analog domain. In analog in-memory compute, conversion is the
   expensive gate; multiplications and additions are nearly free.
3. **Error rate overstates the damage; regret is the metric.** Most "errors" are near-ties
   (regret ≈ 0.01 std), which barely change the model's distribution. A low-resolution ADC
   is what makes regret large, by merging near-tied rows into one code.

## Next

- Symmetry breaking (lexicographic order on terms) to speed up UNSAT.
- A DRAT/LRAT checker for certified lower bounds.
- Local search / flip graphs for larger formats, where direct SAT stalls.

# Matrix-multiplication search harness

The trusted core of a harness for finding faster matrix-multiplication algorithms. The
idea: an **untrusted** search (SAT, flip graphs, RL, LLM-guided) proposes a bilinear
algorithm; a small **trusted** Lean checker accepts or rejects it; accepted algorithms get
their correctness theorems for free.

These files are **not** cross-verification files: no Coq oracle, and not imported by
`TDLean.lean`, so they never enter the audited build.

| File | What it proves |
|---|---|
| `Bilinear.lean` | `Bilinear n m p r` (an algorithm with `r` products); the executable checker `brentB` and its soundness `brentB_sound`; `apply_eq_mul` -- Brent equations ⇒ correct over **every** ring, so block recursion is valid; Strassen and the 2×2 schoolbook algorithm, checked by the kernel |
| `TPP.lean` | The triple product property (Cohn–Umans); executable checker `tppB` + `tppB_sound`; `tpp_embedding` -- under TPP, `A * B` is read off one product in the group algebra R[G], over every ring; `tpp_card_le` -- TPP forces \|G\| ≥ n·m; `tpp_card_le_comm` -- in an abelian group \|G\| ≥ n·m·p, which yields only ω ≤ 3 (the abelian barrier); the abelian axis realisation of ⟨2,2,2⟩ in (ℤ/2)³, and a rejected triple |
| `IntRange.lean` | The integer path. `preadd_abs_le` -- a pre-addition is bounded by `‖U_t‖₁·M`; `strassen_preadd_leaves_int8` -- Strassen's `A₁₁+A₂₂` of int8 values is 254; `naive2_preadd_l1` -- the schoolbook scheme never leaves the input range; `apply_zmod` -- any Brent-valid scheme is exact in `ZMod (2^32)` (int32 wraparound); `scheme_int32_exact` -- and when the true entry fits in int32, the wrapped result determines it |
| `Cost.lean` | A step-counting cost model (`Costed`), exact costs for dot/mat-vec, a query-model lower bound, CRT uniqueness for residue-number-system inference, softmax max-shift |

## Running

```sh
cd lean
./scripts/check_harness.sh                       # all harness files
./scripts/check_harness.sh path/to/Candidate.lean
```

Link an existing build of the pinned mathlib once (0 bytes; `.lake/` is gitignored):

```sh
mkdir -p .lake && ln -s ~/workspace/td-theory-lean/lean/.lake/packages .lake/packages
```

Then the harness modules build with `lake build` (only our files compile, ~4 MB) and can
import each other. `check_harness.sh` refuses to run if mathlib itself would need
rebuilding. Without the link it falls back to compiling each file standalone against
`MATHLIB_ENV` (default `~/workspace/millenium-problems/GHS`), where cross-file imports
don't work. **Never `lake update` here.**

## Submitting a candidate

```lean
import TDLean.Inference.Bilinear   -- or paste the candidate below the file's contents
open TDLean.Inference

def cand : Bilinear 4 4 4 48 where
  U := ...  V := ...  W := ...

theorem cand_brent : cand.Brent := Bilinear.brentB_sound _ (by decide +kernel)
```

With the link in place, `import TDLean.Inference.Bilinear` works from any candidate file
checked by `check_harness.sh`. `brent_sat.py --lean` still writes a self-contained copy,
which works either way.

## Measured

Kernel check of a 4×4 rank-64 table: ~50 s. Cost scales as `n⁶ · r`; 6×6 is ~25 min, so
larger formats need a faster checker (sparse tables or proof by reflection).

## Next

0. Group-theoretic track: non-abelian groups and their character degrees (the Wedderburn
   step that turns `tpp_embedding` into a rank bound); then a search for TPP triples in
   small non-abelian groups, checked by `tppB`.
1. Recursion theorem: rank `r` for `k×k` ⇒ `r^e` multiplications at size `k^e`, exponent `log_k r`.
2. Generalise the coefficient ring (`ℤ` vs `ZMod 2`) and check lifts mod 2 → ℤ.
3. An I/O cost model alongside the multiplication count.
4. A Python bridge that emits candidate certificate files.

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
| `Cost.lean` | A step-counting cost model (`Costed`), exact costs for dot/mat-vec, a query-model lower bound, CRT uniqueness for residue-number-system inference, softmax max-shift |

## Running

```sh
cd lean
./scripts/check_harness.sh                       # all harness files
./scripts/check_harness.sh path/to/Candidate.lean
```

Compiles against an existing build of the pinned mathlib (`MATHLIB_ENV`, default
`~/workspace/millenium-problems/GHS`). **Do not `lake build` here** -- it would fetch a
second ~7 GB mathlib.

## Submitting a candidate

```lean
import TDLean.Inference.Bilinear   -- or paste the candidate below the file's contents
open TDLean.Inference

def cand : Bilinear 4 4 4 48 where
  U := ...  V := ...  W := ...

theorem cand_brent : cand.Brent := Bilinear.brentB_sound _ (by decide +kernel)
```

Cross-file imports need the harness on the module path; until there is a local build, the
simplest route is a scratch copy of `Bilinear.lean` with the candidate appended.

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

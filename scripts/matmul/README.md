# SAT search for matrix-multiplication schemes

`brent_sat.py` is the **untrusted search** half of the harness. The trusted half is
`lean/TDLean/Inference/Bilinear.lean`.

```sh
python3 scripts/matmul/brent_sat.py N M P R [--timeout S] [--lean OUT.lean --check]
                                            [--no-symmetry] [--proof OUT.drat]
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

**UNSAT results are the solver's word** until a DRAT proof is checked (`--proof` writes
one; ⟨2,2,2⟩ rank 6 produced 193 MB). No checker is wired in yet.

## Next

- Symmetry breaking (lexicographic order on terms) to speed up UNSAT.
- A DRAT/LRAT checker for certified lower bounds.
- Local search / flip graphs for larger formats, where direct SAT stalls.

# Retired: this directory now lives in Lean

Every result in `number-theory/` (17 files, 306 results) has been restated over mathlib and
re-proved in Lean 4: `lean/TDLean/NumberTheory/`, one module per file, each result linked
back by an `ORACLE: number-theory/<file>.v : <name>` docstring. The Lean version is the
maintained one; these Rocq files are kept for reference and are not edited further.

- Coverage: `td-mcp coverage number-theory` (306 of 306).
- What the port found: `lean/TDLean/NumberTheory/README.md`. In short, all five `Admitted`
  results here are false as stated (their negations are proved in Lean, with the true
  versions alongside), and `GaussianPrimesCorollary.primes_corollary_of_gaussian_line`,
  closed by `Qed`, is false because it uses one of them.
- Nothing outside this directory imports it. It is still listed in `_CoqProject`, so the
  Rocq build is unchanged; deleting the files is a separate decision.

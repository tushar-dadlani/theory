# Porting a Rocq file to Lean — the procedure

For anyone (person or agent) porting a file from a Rocq directory such as
`spectral-theory/` into `lean/TDLean/`. The Rocq files are never edited.

## Pick

`td-mcp frontier spectral-theory` (or the MCP tool `frontier`) lists the files whose
repository imports are all ported. Only port those: everything a file `Require`s must
already have a Lean module.

## Read first

- `DICTIONARY.md` (this directory): each Rocq foundation notion (`C`, `Cmod`, `is_Cderiv`,
  series, `Cexpf`, integrals, `arc`/`seg`, Rocq stdlib `Un_cv`/`RiemannInt`/`Rpower`, …),
  its mathlib counterpart, the bridge theorem, and whether the bridge is exact, conditional
  or one-way. State results over mathlib's objects, using the bridges; do not re-transcribe.
- `README.md` (this directory), `lean/TDLean/Basic.lean`, `lean/LEDGER.md` §1–2.
- For each `Require Import X.` (the namespace is flat: `X` is the tracked file `*/X.v`), the
  Lean module: `grep -rn "ORACLE.*X.v" lean/TDLean`. Usually `TDLean.Spectral.X`. Import it
  and reuse its definitions. If one is missing, stop and report it.
- Existing coverage of your file: `grep -rn "ORACLE" lean/TDLean | grep <File>.v`. Reuse,
  link, do not duplicate.

## Write

One module per Rocq file, `lean/TDLean/Spectral/<File>.lean`, namespace
`TDLean.Spectral.<File>`, beginning with a `/- -/` header: `ORACLE: spectral-theory/<file>.v`,
what the file actually proves, its mathlib identifications, findings.

1. Every `Theorem/Lemma/Corollary/Proposition/Example/Fact/Remark` gets a Lean counterpart
   whose docstring starts `ORACLE: spectral-theory/<file>.v : <coq_name>.` (Rocq names kept).
   The statement must mean the same. If the Rocq statement is vacuous, trivially true for
   another reason, mis-stated, or a finite check while its name claims more: say so precisely
   and also prove the honest version. If it is false: prove the negation and say so.
2. Where the mathematics is standard, connect to mathlib with bundled identifications
   (`≃`, `≃+*`, `≃*`, `→ₗ`, `IsSelfAdjoint`, `Matrix.IsHermitian`, equalities with mathlib
   functions). These become edges of the theory graph — they are the point of the port.
3. A result that is true but would take disproportionate effort:
   `def <coq_name>_statement : Prop := …` with a docstring starting
   `ORACLE (pending): spectral-theory/<file>.v : <coq_name>.` and the reason. Never `sorry`.
   Coverage counts these as pending, not covered. Keep them rare.
4. Docstrings say what is proved, not the Rocq file's interpretation. Names about RH, ζ's
   zeros, Hilbert–Pólya and the like get exactly the content that is there.

## Rules

- Never `import Mathlib`; import leaf modules. Banned (LEDGER §1, the from-scratch rule):
  `Mathlib.NumberTheory.LSeries.*`, `Mathlib.NumberTheory.ModularForms.JacobiTheta*`,
  `Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`,
  `Mathlib.Analysis.SpecialFunctions.Gamma.Deligne`, `Mathlib.NumberTheory.{Chebyshev,
  PrimeCounting}`, `Mathlib.NumberTheory.ZetaValues`. Use the repository's `TDLean.Zeta.*`,
  `TDLean.PNT.*`, `TDLean.FE.*`, `TDLean.Newman.*`.
- No `sorry`, `axiom`, `native_decide`, `opaque`, `unsafe`, `@[implemented_by]`
  (`scripts/check_sorry.sh`). `decide +kernel` is fine. Lines ≤ 100 characters.
- Touch only your new modules. `TDLean.lean`, `Audit.lean`, the READMEs and `DICTIONARY.md`
  are integrated by the coordinator (report dictionary corrections or additions).

## Verify

From `lean/`: `lake env lean TDLean/Spectral/<F>.lean` (no errors), `lake build
TDLean.Spectral.<F>`, `#print axioms` of the main results from a scratch file in `/tmp`
(expect a subset of `[propext, Classical.choice, Quot.sound]`), `./scripts/check_sorry.sh`.

## Report

Per file: Rocq results vs Lean counterparts (all accounted for), pending ones and why,
mathlib identifications, findings (false / vacuous / mis-stated), axioms. Then a block
`HEADLINES`, one line per module: `<Module> <name> <name> …` (2–5 names as written inside
the module's namespace). The coordinator runs
`scripts/audit_section.py <headlines> TDLean.Spectral "<title>"` to import the modules and
guard the headlines' axioms in `TDLean/Audit.lean`.

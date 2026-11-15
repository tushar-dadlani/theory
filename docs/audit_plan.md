# Audit plan for the Lean towers (November 2026)

Status (2026-11-15): stages A, B, C and E done, with five parallel agents for B, C and E; stage D part 1
(portability, determinism, numeric checks) done; the full build from a fresh clone was skipped by the owner's
decision (estimated one to two days of machine time). The audit is complete as planned otherwise. The proof
database is in `lean/scripts/proofdb/`. Findings: `docs/audit_2026-11.md`. Findings go to `docs/audit_2026-11.md`.

The Riemann hypothesis is open, and this audit does not change that. Its purpose is to check that what the
repository claims about its own results is true.

## Principle

A result is trustworthy when four things hold:

1. Lean's kernel accepts it, using only the axioms we claim.
2. Its statement means what we say it means.
3. Its hypotheses are the ones we say, and are not empty or false.
4. Anyone can rebuild it from the repository.

Each stage checks one of these and produces a written ledger, so that the audit can be run again.

Two measurements shaped the plan.

- Almost every declaration has no axiom check of its own (about 334,000 of 343,000 theorems in the
  Constructive tower, mostly generated certificate pieces). This is acceptable, because `#print axioms`
  covers the whole dependency tree of a theorem. The audit therefore checks that every *headline* theorem is
  checked, rather than trying to cover every lemma.
- Twelve committed generator scripts and one document refer to paths outside the repository, so the
  certificates cannot be regenerated from a clean clone.

## Stages

**A. The trust base.** Does the kernel accept exactly what we claim, with exactly the axioms we claim?

- Headline coverage: every theorem named in `docs/rh_status.md` has an axiom check, and the recorded footprint
  matches the claim (none / `propext` / `propext, Quot.sound`).
- Banned constructs: `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe` (already checked by
  `scripts/check_sorry.sh`), and also `implemented_by`, `@[extern]`, `Lean.ofReduceBool`, `trustCompiler`,
  `debug.skipKernelTC`, and custom macros that could introduce axioms.
- Import graph: PureReal imports only PureReal (apart from the bridge); Constructive does not import the
  mathlib-based areas that use `Classical.choice`; no theorem module imports an audit file.
- Toolchain: the Lean version and the lake manifest are pinned and recorded.

**B. Definition fidelity.** Do the core definitions mean the classical objects?

- A read-through of about fifteen definitions:
  - number systems: Q, R (Cauchy sequences with a rate), Cx with its norm `|Re| + |Im|`;
  - functions: exp, log, π, Γ;
  - ζ: the Euler–Maclaurin continuation and `zeta1 = (s − 1)ζ(s)`;
  - `Xi` (in `w = s/2`) and its derivatives `Xid`, `Xidd`;
  - statements: `RiemannHypothesis`, the zero count, "simple zero", the line function Ξ(t).
- Numerical cross-checks of certified values against an independent library (mpmath).
- Sanity facts (ξ(½ − w) = ξ(w), ξ real on the line, the first zero near 14.1347).
- Non-vacuity of `RiemannHypothesis`: equivalent to the usual statement, with side conditions that exclude no
  part of the critical strip.

**C. Claim ledger and hypotheses.** Does each claimed result have exactly the stated hypotheses, and are the
conditional ones meaningful?

- For every claim: the claim, the Lean name, the printed statement, the axioms, and the label (proved /
  conditional / reformulation / measurement). Mismatches are fixed in the docs, or in Lean when a statement is
  weaker than claimed.
- Hypotheses: "unconditional" results carry no hidden data hypotheses. Conditional ones (`GoodHeights`,
  `BdLowF`, the window hypotheses, the results under RH) are checked for vacuity or excess strength.
  Soundness lemmas of Boolean checks must not be trivially true.
- Total-function tricks (clamping, clamped integrands) agree with the intended function on the stated domain.

**D. Reproducibility and portability.** Can a third party rebuild everything?

- A full build from a fresh clone, with timing (about 80 minutes; it uses the single build slot).
- The external dependencies of the generators move into the repository or are documented. Generators are
  re-run on a sample of certificate families and compared byte for byte.
- The regeneration of each certificate family is documented (script, inputs, kernel time, memory).

**E. Hygiene** (lower priority). Duplicate lemmas, dead modules, name collisions, build-time and memory
hotspots, size of generated files, and stale documents (`rh_routes.md`, the opening of `lean/README.md`, the
older `RiemannHypothesis` definitions in mathlib-based directories).

## Order and deliverable

A, then C, then B, then D, then E. Each stage ends with its ledger committed; fixes are small separate commits.
Findings are ranked by risk to the headline claims and collected in `docs/audit_2026-11.md`. The checking
script of stage A is `lean/scripts/audit_trust.py`.

## Open decisions

1. Depth of stage B: all fifteen definitions in full (recommended), or a sample of the riskiest.
2. The clean build of stage D: skipped (2026-11-15); the estimate is one to two days, not 80 minutes.
3. Parallel agents for stages B and C: approved on 2026-11-15 and used.
4. The axiom-free port: paused during the audit, or interleaved.

# td-theory — The Symbol Construction

This repository started as a machine-checked development in Coq / Rocq of one idea: begin
with the most minimal mathematical object, **a symbol**, and ask what each additional symbol
forces into existence. It is now mainly a **Lean 4 + mathlib** development, `TDLean`, in
[`lean/`](lean). Every Coq/Rocq directory has been migrated to Lean, result by result. The Coq
sources stay in place as the **reference (oracle)**: Lean declarations cite them with
`ORACLE: <file>.v : <name>` lines, and nothing in the Coq tree has been deleted.

## Where to start

| Read | For |
|---|---|
| [`lean/LEDGER.md`](lean/LEDGER.md) | The audit: what is proved in Lean, at which axiom tier, and every discrepancy found in the Coq development |
| [`docs/migration/README.md`](docs/migration/README.md) | Where each Coq directory went in Lean, and the per-result dispositions |
| [`lean/README.md`](lean/README.md) | Toolchain pin, layout and conventions of `TDLean` |
| [`docs/rh_status.md`](docs/rh_status.md) | The Riemann-hypothesis work in the Lean towers, and what it does and does not show |

### What is and is not proved

- **No Millennium Prize problem is proved here**, in Lean or in Coq. The migration found that
  no Coq file proves anything about a Millennium problem; several Coq statements named after
  them are tautologies, definitional, or false (`lean/LEDGER.md`, §3.10 and §3.20).
- **The Riemann hypothesis is open.** The Lean towers hold a verified finite range of zeros,
  classical theorems around RH, and statements proved equivalent to it (`docs/rh_status.md`).
- **BSD**: the conjecture itself (`TDLean.Millennium.BSD.BirchSwinnertonDyer`) is not proved.
  The rank part is proved for particular families of the curves `x³ + y³ = N`; the current
  headlines and their limits are collected in
  [`lean/TDLean/Audit/BSDCubeIndex.lean`](lean/TDLean/Audit/BSDCubeIndex.lean).
- A large share of the Coq development is inconsistent: about 80 axiom sets or closed admits
  prove `False`, each refuted by a named Lean theorem (`docs/migration/README.md`).
- Coq axioms never became Lean axioms or `sorry`. Each was proved, refuted, or carried as an
  explicit, unasserted hypothesis.

## The Lean development (`lean/`)

`lean/TDLean/` has one directory per area. The ported Coq areas are `Foundations/`,
`Symbols/`, `Synthesis/`, `Packages/`, `Category/`, `NumberTheory/`, `Spectral/`,
`Geometry/`, `Complexity/`, `Millennium/`, `AIML/`, `Physics/`, `Cascade/`, `Experiments/`,
`ARC/` and `Biology/`. Lean-only towers include `Constructive/` (choice-free), `PureReal/`
(axiom-free), `PNT/`, `Newman/`, `Zeta/` and `FE/`. Axiom guards live in the modules
themselves and in `lean/TDLean/Audit/`.

Rules every module follows (`lean/LEDGER.md` §1–§2):

- no `sorry`, `axiom`, `opaque`, `unsafe` or `native_decide`;
- every headline has a `#guard_msgs in #print axioms` guard, so a regression fails the build;
- axiom tier L1 (`[propext, Classical.choice, Quot.sound]`) or better. The `Constructive/`
  tower is choice-free and `PureReal/` is axiom-free.

### Building

The toolchain is pinned in `lean/lean-toolchain` (`leanprover/lean4:v4.29.0-rc6`, mathlib
tag `v4.29.0-rc6`). The library is built by glob (`lean/lakefile.toml`); the root
`TDLean.lean` is a registry of imports and is not compiled. Build the modules you need, from
`lean/`:

```sh
cd lean
lake build TDLean.Audit.BSDCubeIndex TDLean.Category.Lawvere   # one or a few modules per call
```

A full build is slow and memory-heavy. `lake build` has no `-j` and uses every core, so on a
shared machine run each build as its own memory-capped service, for example:

```sh
systemd-run --user --unit=td-build --collect --wait -p MemoryMax=20G -p MemorySwapMax=0 \
  --working-directory="$PWD" bash -c 'lake build TDLean.<Module> > build.log 2>&1; echo EXIT $? >> build.log'
```

### Checks

Run these from the repository root after a change:

```sh
(cd lean && ./scripts/check_sorry.sh)     # ban list (sorry, axiom, opaque, unsafe, native_decide, banned imports)
python3 lean/scripts/check_dispositions.py # every Coq result is named by a Lean ORACLE line or has a disposition row
```

`check_dispositions.py` exits non-zero on any gap. As of the closure recorded in
`lean/LEDGER.md` §3.21, 16,127 of the 16,833 Coq results are named by a Lean `ORACLE:` line
and the other 706 have a recorded verdict in `docs/migration/dispositions/`. "Named" means a
Lean declaration cites the result; read the Lean statement and its guard for what is
actually proved.

## The Coq/Rocq reference (oracle)

The Coq directories below are kept unchanged as the reference the Lean port is checked
against. Lean cannot check that a Lean statement matches its Coq oracle (the developments
share no definitions); that link is asserted by hand and recorded in the ledger.

### The construction spine — read these in order

| Dir | Step |
|-----|------|
| [`00-foundations/`](00-foundations) | Before the symbols: axioms, the observer, rays, light, measurement, **witnessing** |
| [`01-symbol-point/`](01-symbol-point) | **1 symbol → the point** (`s ∘ s = s`) |
| [`02-symbol-line/`](02-symbol-line) | **2 symbols → the line** (0/1, OR/AND, the half-step) |
| [`03-symbol-triangle/`](03-symbol-triangle) | **3 symbols → triangle, Fano plane, three number systems** (the triadic core) |
| [`04-symbol-square/`](04-symbol-square) | **4 symbols → square, ℂ, Gaussian integers, the metric** |
| [`05-higher-symbols/`](05-higher-symbols) | **n / 7 / 9 symbols and the towers** |
| [`06-synthesis/`](06-synthesis) | **Synthesis & capstone** — completeness, universal theorem, hard problems as special cases |

### Application areas

| Dir | Theme |
|-----|-------|
| [`number-systems/`](number-systems) | ℕ/ℚ/ℝ interval tower, fields, rings, idempotents, floats, octonions |
| [`geometry-metric/`](geometry-metric) | Euclidean/Riemannian geometry, manifolds, the metric, Pythagoras |
| [`number-theory/`](number-theory) | adelic, p-adic, primes, factorization, Kronecker bridge — **retired**: now in Lean, [`lean/TDLean/NumberTheory/`](lean/TDLean/NumberTheory) |
| [`spectral-theory/`](spectral-theory) | spectral algebra, Dirac, eigen-systems, the standing wave |
| [`category-topos/`](category-topos) | categories, functors, monads, limits, topos |
| [`complexity-sat/`](complexity-sat) | 3-SAT, SAT3, P vs NP |
| [`millennium-problems/`](millennium-problems) | Riemann, Hodge, BSD, Navier–Stokes, Yang–Mills, Poincaré, obstruction groups (none of these problems is proved; see above) |
| [`arc-agi/`](arc-agi) | ARC / ARC-2 benchmark, grammars, solvers, AIMO |
| [`ai-ml/`](ai-ml) | transformers, learning, agents, LLM inversion, language functors |
| [`biology/`](biology) | genetic code, nucleotide spectra, helix, protein primes, drug discovery |
| [`physics/`](physics) | four forces, SU(3), particles, three-body, orbital resonance |
| [`crypto/`](crypto) | RSA, SHA-256, eigen-Merkle, triadic factorizers |

The Lean home of each directory is listed in [`docs/migration/README.md`](docs/migration/README.md).

### Support

| Dir | Contents |
|-----|----------|
| [`lean/`](lean) | The Lean 4 development `TDLean` (main home) |
| [`packages/`](packages) | Shared Coq substrate libraries: `DIM/`, `GHS/`, `Stratum/` |
| [`docs/`](docs) | Prose write-ups (`.md`), conjecture drafts (`.docx`), design notes, migration records |
| [`scripts/`](scripts) | Standalone Python helpers |
| [`mcp/`](mcp) | The Lean library served over MCP (see `mcp/README.md`) |

Every directory has its own `README.md` describing its files.

### Building the Coq development

The Coq development builds under **Rocq 9.1**. Each directory is mapped to the root logical
namespace in `_CoqProject`, so every file is imported by its basename
(e.g. `Require Import Triple.`).

```sh
coq_makefile -f _CoqProject -o Makefile   # regenerate the Makefile (already committed)
make -j                                    # build everything
make -k -j                                 # build as much as possible, keep going past errors
```

**Build status (recorded at the directory reorganization, not re-measured since):**
218 / 397 proof files compiled clean under Rocq 9.1. The remainder are works in progress
with incomplete or erroneous proofs. The reorganization introduced no new build failures
and made 20 previously unbuildable files compile by unifying the import conventions.

## The construction, as the Coq development frames it

This is the narrative the Coq files are organised around. It is a framing, not a list of
results: for what each step actually proves, and where the Coq statements are weaker than
their names, false or inconsistent, see `lean/LEDGER.md` (§3.4, §3.8, §3.15–§3.16).

```
1 symbol  →  a point         existence
2 symbols →  a line          distinction + direction
3 symbols →  a triangle      closure + Fano plane + three number systems
4 symbols →  a square        complex numbers + metric + the critical line
```

### Level 1 — One symbol: the point
A single symbol can only compose with itself: `s ∘ s = s`. Existence without distinction —
a **point**. The natural number **0** lives here.

### Level 2 — Two symbols: the line
A second symbol forces a distinction: `0 = OR` on the 0° horizontal, `1 = AND` on the 90°
vertical. The distance between them is **the line**; its midpoint is the half-step ½.

### Level 3 — Three symbols: the triangle, Fano plane, three number systems
The third symbol is the diagonal at 45°. It forces three axes, the equilateral triangle,
and — with midpoints and center — the **Fano plane** PG(2,2) (7 points). Three number
systems appear: linear (0°), Gaussian (45°), 3-step/modular (90°).

### Level 4 — Four symbols: the square
The fourth symbol is the axis-swap `(x,y) ↦ (y,x)` — multiplication by *i*. It closes the
triangle into a **square** = GF(2)², the observer plane with four spectral cells
(ZERO, REAL, IMAG, DIAG). The Coq development builds ℂ, the Gaussian integers ℤ[i] and the
Euclidean metric `ds² = dx² + dy²` from it, and places the critical line on the DIAG cell.
That placement is a naming convention; it proves nothing about the zeros of ζ.

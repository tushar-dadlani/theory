# The theorem library over MCP

The Lean library served as tools that provers and agents can build on. The design rule:
**the server never vouches for anything; the Lean kernel does.** Lookups are read out of
the compiled Lean environment, new proofs are checked by Lean, and every answer carries a
trust label.

| Label | Meaning |
|---|---|
| `kernel-checked` | Lean accepted it, using only `propext`, `Classical.choice`, `Quot.sound` |
| `sorry` | depends on an unfinished proof |
| `extra-axioms` | depends on another axiom (a new `axiom`, or `native_decide`'s) |
| `evidence` | a Python computation, not a proof (e.g. the Brent pre-check) |
| `error` | Lean rejected it |

## Tools

| Tool | What it does |
|---|---|
| `search(query, kind?, limit?)` | declarations ranked by query words in name / docstring / type |
| `statement(name)` | exact Lean type, docstring, file:line, axioms, trust, `uses`/`used_by`, source |
| `depends(name, direction, depth)` | walk the dependency graph down (`uses`) or up (`used_by`) |
| `check(code)` | compile Lean code against the library; per-declaration axioms and trust. `#eval`/`run_*`/`IO` are refused (they would run programs on this machine) |
| `check_bilinear(n, m, p, U, V, W)` | Brent equations in Python, then a generated Lean certificate checked by `decide +kernel`: the scheme computes A·B over every ring |
| `ladder(key)` | a curated chain of headline results (`ladders.json`) as a graph, edges computed from Lean |
| `rebuild_index()` | re-extract the index after new modules are built |
| `theories(all?)` | the map of theories: ours and the mathlib classes we assume or instantiate; models, results, results for every model |
| `theory(name)` | one theory: extends / ancestors / extended_by, models by role, results holding for every model (inherited: every `CommRing` result holds for every `Field`), results only for some models |
| `connect(from, to, structural_only?)` | cheapest path between two theories / declarations / concepts, hubs like `Real` penalised; Mermaid |
| `neighborhood(name, depth?, per_node?, edges?)` | the graph around a node, edge kinds filterable; Mermaid |
| `coverage(dir?)` | migration progress: Coq results with a Lean counterpart (read from `ORACLE:` links), per directory, or per file with what is missing |
| `frontier(dir, limit?)` | what to port next: Coq files not yet complete whose repository imports all are, most-imported first |

## Running it

One Rust binary, `td-mcp` (`mcp/server`, on the official Rust SDK `rmcp` 3.5):

```sh
cd lean && lake build TDLean.Omega.Schonhage …      # the Lean modules must be compiled first
cd mcp/server && cargo build --release
./target/release/td-mcp index           # → mcp/index.json from the Lean environment (~1 min)
./target/release/td-mcp serve           # the MCP server, stdio
./target/release/td-mcp picture         # → mcp/PICTURE.md
./target/release/td-mcp coq-inventory   # the Coq baseline table below
./target/release/td-mcp coverage [DIR]  # Coq results with a Lean counterpart
./target/release/td-mcp frontier DIR    # Coq files ready to port next
./target/release/td-mcp selftest        # spawns `serve`, calls every tool over MCP
```

`.mcp.json` at the repository root registers the server with Claude Code (via `cargo run
--release`, so it is rebuilt when the source changes); other MCP clients take the same
command. The repository root is `TD_ROOT` if set, else the worktree the binary was built
in. `check` costs one Lean process importing the library (~20 s on an idle machine).

## Files

| File | Role |
|---|---|
| `ExportIndex.lean.body` | Lean meta-program: every `TDLean.*` declaration with type, docstring, lines, `collectAxioms`, direct dependencies, and its place in the theory graph (below) |
| `server/src/index.rs` | runs the exporter (default: all of `lean/TDLean`), adds `used_by` and trust labels; `search`, `statement`, `depends` |
| `server/src/check.rs` | `check` (Lean subprocess, per-run axiom marker, timeout) and `check_bilinear` |
| `server/src/graph.rs` | the theory graph over the index: `theories`, `theory`, `connect`, `neighborhood`, and the overview diagrams |
| `server/src/picture.rs` | ladders as transitively reduced dependency graphs, plus the theory map and area map, Mermaid |
| `server/src/inventory.rs` | per-directory Coq baseline for the migration |
| `server/src/coverage.rs` | `ORACLE:` links parsed from the Lean sources; per Coq file, results covered and missing |
| `server/src/server.rs` | the MCP endpoints |
| `server/src/main.rs` | subcommands, and the `selftest` MCP client |
| `ladders.json` | curated rungs and open problems for the picture |
| `PICTURE.md` | generated dependency diagrams (Mermaid) |

Tested (`selftest`): `check` labels a new proof from the library `kernel-checked`, `sorry`
as `sorry`, `native_decide` as `extra-axioms`, and refuses `#eval`; the axiom report uses a
per-run random marker, so a forged report in the submitted code is ignored.
`check_bilinear` accepts Strassen (kernel-checked certificate) and rejects a one-entry
mutation with the failing equations listed.

## The theory graph

The index records the mathematical structure as Lean itself has it, with no tags to maintain:

| Field | Meaning | Example |
|---|---|---|
| `structure` | a structure/class we define: fields, what it `extends` | `Omega.Alg` (U, V, W) |
| `inhabits.role = construction` | an element of one of our structures | `strassen : Bilinear 2 2 2 7` |
| `inhabits.role = operation` | takes one of our structures to itself | `Alg.kron`, `Alg.cyc`, `Alg.reindex` |
| `inhabits.role = translation` | takes one of our structures to another (`from`) | `LinApprox.toAlg`, `QuadDS.toAlg` |
| `inhabits.role = instance` | a model of a class | `Costed` is a `Monad` |
| `inhabits.role = equiv` / `hom` | a bundled map, `source` → `target` | `primorialRingEquiv : ZMod (∏ p) ≃+* Π p, ZMod p` |
| `assumes` | classes among the instance arguments: holds for every model | `[Field K]` |
| `mentions` | mathlib concepts in the statement | `Complex.re`, `MeasureTheory.volume` |
| `theories` (top level) | every structure/class referenced, ours and mathlib's, closed under `extends` | `Field → CommRing, DivisionRing → …` |

Roles are read from types: a def whose type ends in a structure is classified by whether it
is an instance, a bundled map (mathlib's `…Equiv`/`…Iso`/`Homeomorph`/`…Hom`/`…Map`/`…Embedding`,
by name), or, for our own structures, by its explicit arguments. A mathlib structure that is
neither a class nor a map (a real number is a `Real`) is a value, not a model, and is skipped.
Decidability instances are left out of `assumes`. Axioms are computed with one memo table
shared across declarations (an inductive type and its constructors form one node), falling
back to `collectAxioms` on any other cycle; it agrees with `collectAxioms` on all 966
declarations compared, and the full export takes about a minute (it took 13 without it).

Not yet: a persistent Lean process (each `check` re-imports the library), a `goals` tool
for step-by-step proving, and the `ORACLE:` links as edges of the theory graph.

## Migration: one engine

The Coq development is to move under the same Lean kernel, and the Coq files are to be
retired once their content is in Lean. Baseline (`td-mcp coq-inventory`, comments stripped):

| | files | lines | results | `Admitted` | global `Axiom`/`Parameter` |
|---|---:|---:|---:|---:|---:|
| `main` | 1,406 | 337,671 | 16,961 | 235 | 790 |

Progress (`td-mcp coverage`): **10,083 of 16,961** Coq results have a Lean counterpart.
`number-theory/` is complete and retired (306 of 306; `lean/TDLean/NumberTheory/README.md`).
`spectral-theory/`: 974 of 1,016 files complete, 9,731 results (waves 1–47: the foundation,
identified with mathlib in `lean/TDLean/Spectral/DICTIONARY.md`, then dependency order by
`PORTING.md`; findings in `lean/TDLean/Spectral/README.md`).

Rules, so that the 235 unfinished proofs and 790 assumptions are not silently imported:

1. **Statement first.** Each Coq result is restated over mathlib's objects (ℝ, ℂ, `Matrix`,
   `ZMod`, …) before any proof is attempted; the restatement is reviewed against the Coq
   statement and recorded in `lean/LEDGER.md`.
2. **No axiom crosses over.** A Coq `Axiom`/`Parameter` becomes either a hypothesis
   argument (as `RoundModel` is in `Float/`) or an open target in the ledger; `Admitted`
   becomes an open target. Section `Hypothesis`/`Variable` are ordinary arguments.
3. **Port by dependency, from the leaves.** The index's `uses` edges (and the Coq
   `Require` graph) order the work, so every ported result can use what is below it.
4. **Retire a Coq directory only when** every result in it is either `kernel-checked` in
   Lean, recorded as an open target, or explicitly dropped, and the ledger says so.
   Deleting Coq files is a separate, explicit decision per directory.
5. **Agents do the porting; the kernel judges.** Proposals arrive through `check`; only
   `kernel-checked` results enter the library and the index.

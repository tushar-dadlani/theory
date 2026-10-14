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

## Running it

```sh
cd lean && lake build TDLean.Omega.Schonhage …   # the modules must be compiled first
python3 mcp/build_index.py                         # → mcp/index.json (~1 min)
uv run mcp/selftest.py                             # end-to-end over stdio
```

`.mcp.json` at the repository root registers the server (`uv run mcp/td_server.py`) with
Claude Code; other MCP clients take the same command. `check` costs one Lean process
importing the library (~20 s on an idle machine).

## Files

| File | Role |
|---|---|
| `ExportIndex.lean.body` | Lean meta-program: every `TDLean.*` declaration with type, docstring, lines, `collectAxioms`, direct dependencies |
| `build_index.py` | runs it over the chosen modules (default: Inference, Omega, IO, Float, Fourier), adds `used_by` and trust labels |
| `tdlib.py` | the tool implementations; `python3 mcp/tdlib.py picture` writes `PICTURE.md` |
| `td_server.py` | the MCP server (Python SDK 2.x, `MCPServer`) |
| `ladders.json` | curated rungs and open problems for the picture |
| `PICTURE.md` | generated dependency diagrams (Mermaid) |
| `coq_inventory.py` | per-directory Coq baseline for the migration |
| `selftest.py` | MCP client: lists tools, calls search / statement / ladder / check |

Tested: `check` labels a direct proof `kernel-checked`, `sorry` as `sorry`, `native_decide`
and a declared `axiom` as `extra-axioms`, a false `decide` as `error`, and refuses `#eval`;
the axiom report uses a per-run random marker, so submitted code cannot forge it.
`check_bilinear` accepts Strassen (kernel-checked certificate) and rejects a one-entry
mutation with the failing equations listed.

Not yet: a persistent Lean process (each `check` re-imports the library), a `goals` tool
for step-by-step proving, and the main-branch Lean modules (FE, Zeta, PNT, Newman), which
are not compiled in this worktree.

## Migration: one engine

The Coq development is to move under the same Lean kernel, and the Coq files are to be
retired once their content is in Lean. Baseline (`coq_inventory.py`, comments stripped):

| | files | lines | results | `Admitted` | global `Axiom`/`Parameter` |
|---|---:|---:|---:|---:|---:|
| this branch (`matmul-harness`) | 1,015 | 263,594 | 13,096 | 237 | 808 |
| `td-theory` checkout (`riemann-functional-equation`) | 1,397 | 335,944 | 16,857 | 235 | 790 |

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

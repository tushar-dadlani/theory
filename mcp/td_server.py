# /// script
# requires-python = ">=3.10"
# dependencies = ["mcp>=2,<3"]
# ///
"""MCP server: the TDLean theorem library as tools for provers and agents.

Run:  uv run mcp/td_server.py          (stdio transport)

The Lean kernel is the only judge. Lookups read mcp/index.json, which build_index.py
extracts from the compiled Lean environment; `check` and `check_bilinear` call Lean. Every
result carries a trust label (see tdlib.py).
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import tdlib  # noqa: E402
from mcp.server.mcpserver import MCPServer  # noqa: E402

mcp = MCPServer(
    "td-theory",
    instructions=(
        "A library of Lean 4 + mathlib theorems about matrix multiplication: the exponent ω "
        "(rank, border rank, asymptotic sum inequality, Strassen, Bini, Schönhage ω < 2.55), "
        "I/O lower bounds (Loomis–Whitney, Hong–Kung), floating-point error bounds, and fast "
        "Kronecker/product-group transforms. Use search/statement/depends to find results "
        "and their exact Lean statements; use check to have the Lean kernel verify new "
        "proofs against the library. Trust only labels: 'kernel-checked' means Lean accepted "
        "it with the standard axioms only; 'evidence' is a computation, not a proof."),
)


@mcp.tool()
def search(query: str, kind: str | None = None, limit: int = 10) -> list[dict]:
    """Find declarations by words in their name, docstring or type.

    kind: optional filter, one of "theorem", "def", "inductive".
    Returns name, kind, Lean type, trust label, file, line and the docstring's first paragraph.
    """
    return tdlib.search(query, kind, limit)


@mcp.tool()
def statement(name: str, with_source: bool = True) -> dict:
    """The full record of one declaration: exact Lean type, docstring, module, file:line,
    axioms it depends on, trust label, direct dependencies (`uses`) and dependents
    (`used_by`), and optionally its Lean source. A unique name suffix is enough
    (e.g. "omega_lt_schonhage")."""
    return tdlib.statement(name, with_source)


@mcp.tool()
def depends(name: str, direction: str = "uses", depth: int = 1) -> dict:
    """Walk the dependency graph from a declaration.

    direction: "uses" (what it is built on) or "used_by" (what builds on it).
    depth: number of hops. Returns one layer of declarations per hop.
    """
    return tdlib.depends(name, direction, depth)


@mcp.tool()
def check(code: str, timeout: int = 900) -> dict:
    """Compile Lean 4 code against the library and report what the kernel accepted.

    Without `import` lines, all library modules are imported (names are fully qualified,
    e.g. TDLean.Omega.omega; use `open TDLean.Omega` to shorten). Returns status
    ("ok"/"error"/"timeout"/"refused"), Lean's messages, and for every declaration the
    code adds: its axioms and trust label. "kernel-checked" means accepted using only
    propext, Classical.choice, Quot.sound; `sorry`, `native_decide` and new `axiom`s are
    reported, never hidden. #eval/run_*/IO are refused. A check takes ~20 s or more.
    """
    return tdlib.check(code, timeout)


@mcp.tool()
def check_bilinear(n: int, m: int, p: int, U: list[list[list[int]]], V: list[list[list[int]]],
                   W: list[list[list[int]]], lean: bool = True) -> dict:
    """Verify a bilinear matrix multiplication scheme of rank r = len(U) for an n×m times
    m×p product: product t is (Σ U[t][i][j]·A[i][j]) · (Σ V[t][j][l]·B[j][l]), and
    C[a][b] = Σ_t W[t][a][b] · product_t. Integer coefficients.

    The Brent equations are checked in Python first (failures are listed). If they hold and
    lean=true, a Lean certificate proving `cand.apply A B = A * B` over every ring is
    generated and checked by the kernel; the certificate source is returned.
    """
    return tdlib.check_bilinear(n, m, p, U, V, W, lean)


@mcp.tool()
def ladder(key: str = "omega") -> dict:
    """A curated ladder of headline results as a dependency graph (edges computed from the
    Lean environment), with open rungs marked. Keys: "omega", "io", "float", "fourier".
    Returns the rungs with trust labels, the edges, and a Mermaid diagram."""
    return tdlib.ladder(key)


@mcp.tool()
def rebuild_index() -> str:
    """Re-extract the index from the compiled Lean library (after new modules are built).
    Takes about a minute."""
    r = subprocess.run([sys.executable, str(HERE / "build_index.py")],
                       capture_output=True, text=True)
    return (r.stdout + r.stderr).strip()


if __name__ == "__main__":
    mcp.run()

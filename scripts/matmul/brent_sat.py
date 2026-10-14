#!/usr/bin/env python3
"""
brent_sat.py -- search for bilinear matrix-multiplication algorithms with a SAT solver.

    python3 brent_sat.py N M P R [--solver kissat] [--timeout S] [--lean OUT.lean] [--check]

Pipeline (untrusted search -> trusted check):

  1. ENCODE   The Brent equations for <N, M, P> at rank R, over GF(2), as CNF.
              Unknowns: U[t][i][j], V[t][k][l], W[t][a][b] in {0, 1}. For every
              (i, j, k, l, a, b):
                  XOR_t  U[t][i][j] & V[t][k][l] & W[t][a][b]  =  [j==k and i==a and l==b]
  2. SOLVE    Any DIMACS solver (default kissat). UNSAT means: no rank-R scheme exists
              over GF(2) -- a lower bound for this format, mod 2.
  3. LIFT     Choose a sign for every nonzero coefficient so the same support satisfies
              the Brent equations over Z (a second, small SAT problem). Not every GF(2)
              scheme lifts with signs alone; when it fails, that is reported, not hidden.
  4. CERTIFY  Emit a Lean file -- Bilinear.lean plus the candidate and
              `theorem cand_brent : cand.Brent := brentB_sound _ (by decide +kernel)` --
              and optionally compile it with lean/scripts/check_harness.sh.

Only the standard library is used. Nothing here is trusted: step 4 is the check.
"""
from __future__ import annotations

import argparse
import json
import itertools
import os
import subprocess
import sys
import tempfile
import time
import functools
print = functools.partial(print, flush=True)
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))                  # fp_sim.py (works under python -I too)
ROOT = HERE.parent.parent                      # worktree root
BILINEAR = ROOT / "lean/TDLean/Inference/Bilinear.lean"
CHECK = ROOT / "lean/scripts/check_harness.sh"


# ── CNF builder ─────────────────────────────────────────────────────────────────

class CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int) -> None:
        self.clauses.append(list(lits))

    def and_(self, *xs: int) -> int:
        """Fresh y with y <-> AND(xs)."""
        y = self.new()
        for x in xs:
            self.add(-y, x)
        self.add(y, *(-x for x in xs))
        return y

    def xor_eq(self, xs: list[int], parity: int, chunk: int = 4) -> None:
        """XOR(xs) == parity, split into chunks of at most `chunk` literals."""
        xs = list(xs)
        while len(xs) > chunk:
            head, xs = xs[: chunk - 1], xs[chunk - 1 :]
            y = self.new()                       # y = XOR(head)
            self._xor_direct(head + [y], 0)
            xs.append(y)
        if not xs:
            if parity:
                self.add()                       # 0 == 1: unsatisfiable
            return
        self._xor_direct(xs, parity)

    def _xor_direct(self, xs: list[int], parity: int) -> None:
        # Forbid every assignment of xs whose parity is wrong.
        for bits in itertools.product((0, 1), repeat=len(xs)):
            if sum(bits) % 2 != parity:
                self.add(*(-x if b else x for x, b in zip(xs, bits)))

    def at_most(self, xs: list[int], k: int) -> None:
        """Sinz sequential counter: at most k of xs are true."""
        n = len(xs)
        if k >= n:
            return
        if k == 0:
            for x in xs:
                self.add(-x)
            return
        s = [[self.new() for _ in range(k)] for _ in range(n - 1)]
        self.add(-xs[0], s[0][0])
        for j in range(1, k):
            self.add(-s[0][j])
        for i in range(1, n - 1):
            self.add(-xs[i], s[i][0])
            self.add(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add(-xs[i], -s[i - 1][j - 1], s[i][j])
                self.add(-s[i - 1][j], s[i][j])
            self.add(-xs[i], -s[i - 1][k - 1])
        self.add(-xs[n - 1], -s[n - 2][k - 1])

    def exactly(self, xs: list[int], k: int) -> None:
        if k < 0 or k > len(xs):
            self.add()
            return
        self.at_most(xs, k)
        self.at_most([-x for x in xs], len(xs) - k)

    def dimacs(self) -> str:
        out = [f"p cnf {self.nvars} {len(self.clauses)}"]
        out += [" ".join(map(str, c)) + " 0" for c in self.clauses]
        return "\n".join(out) + "\n"


def solve(cnf: CNF, solver: str, timeout: float | None, proof: str | None = None,
          extra: list[str] | None = None):
    """Return (status, model) with status in {'SAT', 'UNSAT', 'UNKNOWN'}."""
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(cnf.dimacs())
        path = f.name
    cmd = [solver, *(extra or []), path] + ([proof] if proof else [])
    if proof and Path(solver).name == "kissat":
        cmd.insert(1, "--no-binary")             # textual DRAT
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "UNKNOWN", None
    finally:
        os.unlink(path)
    status = "UNKNOWN"
    model: set[int] = set()
    for line in res.stdout.splitlines():
        if line.startswith("s "):
            status = {"s SATISFIABLE": "SAT", "s UNSATISFIABLE": "UNSAT"}.get(line.strip(), "UNKNOWN")
        elif line.startswith("v "):
            model.update(int(x) for x in line[2:].split() if int(x) > 0)
    return status, (model if status == "SAT" else None)


# ── Step 1: the Brent equations over GF(2) ─────────────────────────────────────

def delta(i, j, k, l, a, b) -> int:
    return int(j == k and i == a and l == b)


def encode_gf2(n: int, m: int, p: int, r: int, symmetry: bool = True):
    c = CNF()
    U = [[[c.new() for _ in range(m)] for _ in range(n)] for _ in range(r)]
    V = [[[c.new() for _ in range(p)] for _ in range(m)] for _ in range(r)]
    W = [[[c.new() for _ in range(p)] for _ in range(n)] for _ in range(r)]

    # q[t][i][j][k][l] = U & V, shared across all (a, b).
    q = [[[[[c.and_(U[t][i][j], V[t][k][l]) for l in range(p)] for k in range(m)]
           for j in range(m)] for i in range(n)] for t in range(r)]

    for i, j, k, l, a, b in itertools.product(range(n), range(m), range(m),
                                              range(p), range(n), range(p)):
        terms = [c.and_(q[t][i][j][k][l], W[t][a][b]) for t in range(r)]
        c.xor_eq(terms, delta(i, j, k, l, a, b))

    if symmetry:
        # In a minimal-rank scheme no factor is zero (else drop the product).
        for t in range(r):
            c.add(*(x for row in U[t] for x in row))
            c.add(*(x for row in V[t] for x in row))
            c.add(*(x for row in W[t] for x in row))
    return c, (U, V, W)


def decode(model: set[int], tables) -> tuple:
    return tuple([[[int(x in model) for x in row] for row in mat] for mat in tab]
                 for tab in tables)


def brent_residual(U, V, W, n, m, p, r, mod: int | None):
    """List of equations that fail (over Z, or mod `mod`)."""
    bad = []
    for i, j, k, l, a, b in itertools.product(range(n), range(m), range(m),
                                              range(p), range(n), range(p)):
        s = sum(U[t][i][j] * V[t][k][l] * W[t][a][b] for t in range(r))
        d = delta(i, j, k, l, a, b)
        if (s - d) % mod if mod else s != d:
            bad.append((i, j, k, l, a, b))
    return bad


# ── Step 3: sign lifting GF(2) -> Z ──────────────────────────────────────────────

def lift_signs(U, V, W, n, m, p, r, solver, timeout):
    c = CNF()
    sign = {}                                   # (table, t, x, y) -> var; true = negative

    def sv(tab, t, x, y):
        key = (tab, t, x, y)
        if key not in sign:
            sign[key] = c.new()
        return sign[key]

    for i, j, k, l, a, b in itertools.product(range(n), range(m), range(m),
                                              range(p), range(n), range(p)):
        live = [t for t in range(r) if U[t][i][j] and V[t][k][l] and W[t][a][b]]
        d = delta(i, j, k, l, a, b)
        negs = []
        for t in live:
            s = c.new()                          # s = sign of the product
            c.xor_eq([sv("U", t, i, j), sv("V", t, k, l), sv("W", t, a, b), s], 0)
            negs.append(s)
        # (#pos) - (#neg) = d  with  #pos + #neg = len(live)
        c.exactly(negs, (len(live) - d) // 2)

    status, model = solve(c, solver, timeout)
    if status != "SAT":
        return status, None

    def signed(tab, M):
        return [[[(-1 if sign.get((tab, t, x, y), 0) in model else 1) * M[t][x][y]
                  for y in range(len(M[t][x]))] for x in range(len(M[t]))]
                for t in range(len(M))]
    return "SAT", (signed("U", U), signed("V", V), signed("W", W))


# ── Step 4: the Lean certificate ─────────────────────────────────────────────────

def lean_table(T) -> str:
    def vec(xs):
        return "![" + ", ".join(xs) + "]"
    return vec([vec([vec([str(x) for x in row]) for row in mat]) for mat in T])


def emit_lean(U, V, W, n, m, p, r, path: Path) -> None:
    src = BILINEAR.read_text()
    tail = "end Bilinear\n\nend TDLean.Inference\n"
    assert src.endswith(tail), "Bilinear.lean no longer ends as expected"
    cand = f"""
/-! ## Candidate from scripts/matmul/brent_sat.py: <{n}, {m}, {p}> at rank {r} -/

def cand : Bilinear {n} {m} {p} {r} where
  U := {lean_table(U)}
  V := {lean_table(V)}
  W := {lean_table(W)}

set_option maxRecDepth 100000 in
theorem cand_brent : cand.Brent := brentB_sound _ (by decide +kernel)

theorem cand_correct {{R : Type*}} [Ring R]
    (A : Matrix (Fin {n}) (Fin {m}) R) (B : Matrix (Fin {m}) (Fin {p}) R) :
    cand.apply A B = A * B :=
  apply_eq_mul cand cand_brent A B

"""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(src[: -len(tail)] + cand + tail)


# ── Driver ───────────────────────────────────────────────────────────────────────

def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("n", type=int); ap.add_argument("m", type=int)
    ap.add_argument("p", type=int); ap.add_argument("r", type=int)
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--timeout", type=float, default=None, help="seconds per solver call")
    ap.add_argument("--no-symmetry", action="store_true")
    ap.add_argument("--proof", help="write a DRAT proof here (UNSAT certificate)")
    ap.add_argument("--lean", type=Path, help="emit a Lean certificate file here")
    ap.add_argument("--check", action="store_true", help="compile the Lean file")
    ap.add_argument("--seed", type=int, help="solver seed (kissat --seed=S), for distinct schemes")
    ap.add_argument("--json", type=Path, help="dump the lifted scheme as JSON (for fp_sim.py)")
    args = ap.parse_args()
    n, m, p, r = args.n, args.m, args.p, args.r

    t0 = time.time()
    cnf, tables = encode_gf2(n, m, p, r, symmetry=not args.no_symmetry)
    print(f"<{n},{m},{p}> rank {r}: {cnf.nvars} vars, {len(cnf.clauses)} clauses "
          f"({time.time() - t0:.1f}s to encode)")

    t0 = time.time()
    extra = [f"--seed={args.seed}"] if args.seed is not None else []
    status, model = solve(cnf, args.solver, args.timeout, args.proof, extra)
    print(f"GF(2) solve: {status} ({time.time() - t0:.1f}s)")
    if status == "UNSAT":
        print(f"No rank-{r} scheme for <{n},{m},{p}> over GF(2)"
              + (" (with nonzero-factor constraints)" if not args.no_symmetry else "")
              + (f"; DRAT proof in {args.proof}" if args.proof else ""))
        return 20
    if status != "SAT":
        return 0

    U, V, W = decode(model, tables)
    assert not brent_residual(U, V, W, n, m, p, r, mod=2), "decoder bug: not a GF(2) solution"

    t0 = time.time()
    lstatus, lifted = lift_signs(U, V, W, n, m, p, r, args.solver, args.timeout)
    print(f"sign lift to Z: {lstatus} ({time.time() - t0:.1f}s)")
    if lstatus != "SAT":
        print("This GF(2) scheme does not lift with signs alone (try another solution, "
              "or Hensel lifting).")
        return 0
    U, V, W = lifted
    assert not brent_residual(U, V, W, n, m, p, r, mod=None), "lift bug: not a Z solution"
    nnz = sum(abs(x) for T in (U, V, W) for mat in T for row in mat for x in row)
    print(f"Z scheme verified in Python ({nnz} nonzero coefficients)")

    from fp_sim import Scheme, int8_input_bits, score
    sch = Scheme(f"r{r}" + (f"s{args.seed}" if args.seed is not None else ""), n, m, p, r, U, V, W)
    print(f"score: {score(sch)} | int8-input bits needed at L=1,2,3: "
          f"{[int8_input_bits(sch, L) for L in (1, 2, 3)]}")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps({"name": sch.name, "n": n, "m": m, "p": p, "r": r,
                                         "U": U, "V": V, "W": W}))
        print(f"JSON: {args.json}")

    if args.lean:
        emit_lean(U, V, W, n, m, p, r, args.lean)
        print(f"Lean certificate: {args.lean}")
        if args.check:
            res = subprocess.run([str(CHECK), str(args.lean)], text=True)
            return res.returncode
    return 10


if __name__ == "__main__":
    sys.exit(main())

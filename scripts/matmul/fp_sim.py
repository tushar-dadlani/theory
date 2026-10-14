#!/usr/bin/env python3
"""
fp_sim.py -- what a matmul scheme does in FLOATING POINT, measured exactly.

Everything in Bilinear.lean is exact over a ring. Floating point is not a ring, so this
simulator measures what the ring theorems cannot see: rounding error, where it enters,
and overflow. Standard library only; all arithmetic is exact `Fraction`s rounded
explicitly, so the only rounding is the rounding being modelled.

    python3 fp_sim.py selftest
    python3 fp_sim.py score  SCHEME                       # static: adds, growth, int8 width
    python3 fp_sim.py run    SCHEME [--levels L] [--fmt bf16] [--acc fp32]
                                    [--preadd input|acc] [--dist uniform|wide]
                                    [--trials T] [--seed S]
    python3 fp_sim.py sweep  SCHEME... [--levels 1 2 3] [--fmts fp32 bf16 fp16 e4m3] ...

SCHEME is `classical`, `strassen`, or a JSON file from `brent_sat.py --json`.

Evaluation model (tensor-core-like):
  * inputs are stored in --fmt; the reference is the EXACT product of those stored
    inputs, so input quantisation is excluded and only algorithm error is measured;
  * products and accumulation are rounded to --acc;
  * a scheme's pre-additions  S_t = Σ u·A,  T_t = Σ v·B  are rounded to
      --preadd input : the storage format (a tensor core only takes --fmt inputs), or
      --preadd acc   : the accumulator format (an fp32 CUDA-core path);
  * recombination  C = Σ w·M_t  is in --acc; recursion is on blocks, classical at leaves.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import random
import struct
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


# ── Formats and exact round-to-nearest-even ─────────────────────────────────────

class Overflow(Exception):
    pass


@dataclass(frozen=True)
class Format:
    name: str
    p: int            # significand bits, including the implicit bit
    emin: int         # smallest normal exponent
    emax: int
    maxval: Fraction  # largest finite value
    saturate: bool    # clamp to ±maxval instead of overflowing

    @property
    def u(self) -> Fraction:
        """Unit roundoff 2^-p."""
        return Fraction(1, 2 ** self.p)

    def round(self, x: Fraction) -> Fraction:
        if x == 0:
            return x
        a = abs(x)
        # e = floor(log2 a), exactly.
        e = a.numerator.bit_length() - a.denominator.bit_length()
        if Fraction(2) ** e > a:
            e -= 1
        e = max(e, self.emin)                       # subnormal range: fixed quantum
        q = Fraction(2) ** (e - self.p + 1)
        k = a / q
        n = k.numerator // k.denominator
        frac = k - n
        if frac > Fraction(1, 2) or (frac == Fraction(1, 2) and n % 2 == 1):
            n += 1
        r = n * q
        if r > self.maxval:
            if not self.saturate:
                raise Overflow(f"{self.name}: |{float(x):.3g}| > {float(self.maxval):.3g}")
            r = self.maxval
        return r if x > 0 else -r


def _fmt(name, p, emin, emax, maxval=None, saturate=False) -> Format:
    if maxval is None:
        maxval = (2 - Fraction(1, 2 ** (p - 1))) * Fraction(2) ** emax
    return Format(name, p, emin, emax, Fraction(maxval), saturate)


FORMATS = {
    "fp32": _fmt("fp32", 24, -126, 127),
    "bf16": _fmt("bf16", 8, -126, 127),
    "fp16": _fmt("fp16", 11, -14, 15),
    "e4m3": _fmt("e4m3", 4, -6, 8, maxval=448, saturate=True),   # OCP fp8, saturating
    "e5m2": _fmt("e5m2", 3, -14, 15),
}


# ── Schemes ─────────────────────────────────────────────────────────────────────

@dataclass
class Scheme:
    name: str
    n: int
    m: int
    p: int
    r: int
    U: list   # U[t][i][j]
    V: list   # V[t][k][l]
    W: list   # W[t][a][b]


# The table checked in lean/TDLean/Inference/Bilinear.lean (`strassen`).
STRASSEN = Scheme(
    "strassen", 2, 2, 2, 7,
    U=[[[1, 0], [0, 1]], [[0, 0], [1, 1]], [[1, 0], [0, 0]], [[0, 0], [0, 1]],
       [[1, 1], [0, 0]], [[-1, 0], [1, 0]], [[0, 1], [0, -1]]],
    V=[[[1, 0], [0, 1]], [[1, 0], [0, 0]], [[0, 1], [0, -1]], [[-1, 0], [1, 0]],
       [[0, 0], [0, 1]], [[1, 1], [0, 0]], [[0, 0], [1, 1]]],
    W=[[[1, 0], [0, 1]], [[0, 0], [1, -1]], [[0, 1], [0, 1]], [[1, 0], [1, 0]],
       [[-1, 1], [0, 0]], [[0, 0], [0, 1]], [[1, 0], [0, 0]]],
)


def load_scheme(spec: str) -> Scheme | None:
    if spec == "classical":
        return None
    if spec == "strassen":
        return STRASSEN
    d = json.loads(Path(spec).read_text())
    return Scheme(d.get("name", Path(spec).stem), d["n"], d["m"], d["p"], d["r"],
                  d["U"], d["V"], d["W"])


def score(s: Scheme) -> dict:
    """Static properties of one level of the scheme."""
    def l1(M):
        return sum(abs(x) for row in M for x in row)

    def nnz(M):
        return sum(1 for row in M for x in row if x)

    adds = (sum(nnz(s.U[t]) - 1 for t in range(s.r))
            + sum(nnz(s.V[t]) - 1 for t in range(s.r))
            + sum(max(sum(1 for t in range(s.r) if s.W[t][a][b]) - 1, 0)
                  for a in range(s.n) for b in range(s.p)))
    growth = max(sum(abs(s.W[t][a][b]) * l1(s.U[t]) * l1(s.V[t]) for t in range(s.r))
                 for a in range(s.n) for b in range(s.p))
    ua, vb = max(l1(s.U[t]) for t in range(s.r)), max(l1(s.V[t]) for t in range(s.r))
    return {"rank": s.r, "additions": adds, "growth": growth,
            "max_U_l1": ua, "max_V_l1": vb}


def int8_input_bits(s: Scheme, levels: int) -> int:
    """Signed bit-width a multiplier input needs after `levels` levels of pre-addition,
    starting from int8 (|x| <= 128). Classical: 8."""
    sc = score(s)
    bound = 128 * max(sc["max_U_l1"], sc["max_V_l1"]) ** levels
    return math.ceil(math.log2(bound)) + 1


# ── Evaluation ──────────────────────────────────────────────────────────────────

def classical(A, B, acc: Format):
    n, m, p = len(A), len(B), len(B[0])
    C = [[Fraction(0)] * p for _ in range(n)]
    for a in range(n):
        for b in range(p):
            s = Fraction(0)
            for j in range(m):
                s = acc.round(s + acc.round(A[a][j] * B[j][b]))
            C[a][b] = s
    return C


def blocks(M, k, l):
    """Split M into a k×l grid of equal blocks."""
    bh, bw = len(M) // k, len(M[0]) // l
    return [[[row[j * bw:(j + 1) * bw] for row in M[i * bh:(i + 1) * bh]]
             for j in range(l)] for i in range(k)]


def combine(coeffs, Bs, fmt: Format):
    """Σ c · block, entrywise, rounding after every addition (in index order)."""
    terms = [(c, Bs[i][j]) for i, row in enumerate(coeffs) for j, c in enumerate(row) if c]
    h, w = len(terms[0][1]), len(terms[0][1][0])
    out = [[Fraction(0)] * w for _ in range(h)]
    for x in range(h):
        for y in range(w):
            s = None
            for c, Bk in terms:
                v = c * Bk[x][y]              # c = ±1, ±2, …: exact up to rounding below
                s = fmt.round(v) if s is None else fmt.round(s + v)
            out[x][y] = s
    return out


def fast(A, B, s: Scheme, levels: int, inp: Format, acc: Format, preadd: str):
    if levels == 0:
        return classical(A, B, acc)
    pre = inp if preadd == "input" else acc
    Ab, Bb = blocks(A, s.n, s.m), blocks(B, s.m, s.p)
    M = []
    for t in range(s.r):
        S = combine(s.U[t], Ab, pre)
        T = combine(s.V[t], Bb, pre)
        M.append(fast(S, T, s, levels - 1, inp, acc, preadd))
    h, w = len(M[0]), len(M[0][0])
    C = [[None] * (s.p * w) for _ in range(s.n * h)]
    for a in range(s.n):
        for b in range(s.p):
            blk = combine([[s.W[t][a][b] for t in range(s.r)]], [M], acc)
            for x in range(h):
                for y in range(w):
                    C[a * h + x][b * w + y] = blk[x][y]
    return C


def exact(A, B):
    return [[sum((A[a][j] * B[j][b] for j in range(len(B))), Fraction(0))
             for b in range(len(B[0]))] for a in range(len(A))]


def random_matrix(rows, cols, dist: str, fmt: Format, rng: random.Random):
    def entry():
        if dist == "uniform":
            x = rng.uniform(-1, 1)
        else:  # wide dynamic range: ±2^U(-8, 8)
            x = rng.choice((-1, 1)) * 2 ** rng.uniform(-8, 8)
        return fmt.round(Fraction(x))
    return [[entry() for _ in range(cols)] for _ in range(rows)]


def measure(s: Scheme | None, levels: int, inp: Format, acc: Format, preadd: str,
            dist: str, trials: int, seed: int) -> dict:
    rng = random.Random(seed)
    if s is None:
        N = M = P = 2 ** levels                      # same sizes as a 2×2 scheme
    else:
        N, M, P = s.n ** levels, s.m ** levels, s.p ** levels
    comp, norm, overflows = 0.0, 0.0, 0
    for _ in range(trials):
        A = random_matrix(N, M, dist, inp, rng)
        B = random_matrix(M, P, dist, inp, rng)
        try:
            C = classical(A, B, acc) if s is None else fast(A, B, s, levels, inp, acc, preadd)
        except Overflow:
            overflows += 1
            continue
        X = exact(A, B)
        absAB = exact([[abs(x) for x in r] for r in A], [[abs(x) for x in r] for r in B])
        mA = max(abs(x) for r in A for x in r)
        mB = max(abs(x) for r in B for x in r)
        for a in range(N):
            for b in range(P):
                err = abs(C[a][b] - X[a][b])
                if absAB[a][b]:
                    comp = max(comp, float(err / absAB[a][b]))
                norm = max(norm, float(err / (mA * mB * M)))
    return {"N": N, "componentwise": comp, "normwise": norm, "overflows": overflows,
            "trials": trials}


# ── Self-test ───────────────────────────────────────────────────────────────────

def selftest() -> int:
    rng = random.Random(1)
    fails = 0

    def check(cond, msg):
        nonlocal fails
        if not cond:
            fails += 1
            print("FAIL:", msg)

    # fp32 and fp16 against the C library's conversions (struct 'f' and 'e').
    for fmt, code, lo, hi in ((FORMATS["fp32"], "f", -140, 120),
                              (FORMATS["fp16"], "e", -26, 15)):
        for _ in range(100_000):
            x = rng.choice((-1, 1)) * rng.random() * 2.0 ** rng.randint(lo, hi)
            want = Fraction(struct.unpack(code, struct.pack(code, x))[0])
            got = fmt.round(Fraction(x))
            if got != want:
                check(False, f"{fmt.name} round({x!r}) = {float(got)!r}, C says {float(want)!r}")
                break
    fp16, e4m3 = FORMATS["fp16"], FORMATS["e4m3"]
    check(fp16.maxval == 65504, "fp16 max is 65504")
    check(fp16.round(1 + Fraction(1, 2 ** 11)) == 1, "fp16: 1 + 2^-11 ties to even (1)")
    check(fp16.round(1 + Fraction(3, 2 ** 11)) == 1 + Fraction(4, 2 ** 11), "fp16: 1 + 3*2^-11 ties up to even (1 + 2^-9)")
    check(e4m3.maxval == 448 and e4m3.round(Fraction(1000)) == 448, "e4m3 saturates at 448")
    check(FORMATS["bf16"].round(Fraction(1, 3)) == Fraction(171, 512), "bf16(1/3) = 171/512")
    # With an exact "format", every algorithm must equal the exact product.
    exact_fmt = Format("exact", 10_000, -10_000, 10_000, Fraction(2) ** 10_000, False)
    A = random_matrix(4, 4, "uniform", FORMATS["fp32"], rng)
    B = random_matrix(4, 4, "uniform", FORMATS["fp32"], rng)
    check(classical(A, B, exact_fmt) == exact(A, B), "classical is exact without rounding")
    check(fast(A, B, STRASSEN, 2, exact_fmt, exact_fmt, "input") == exact(A, B),
          "Strassen (2 levels) is exact without rounding")
    print("selftest:", "OK" if fails == 0 else f"{fails} failure(s)")
    return 1 if fails else 0


# ── CLI ─────────────────────────────────────────────────────────────────────────

def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    sp = sub.add_parser("score"); sp.add_argument("scheme")
    for name in ("run", "sweep"):
        q = sub.add_parser(name)
        q.add_argument("schemes", nargs="+" if name == "sweep" else 1)
        q.add_argument("--levels", type=int, nargs="+", default=[1, 2, 3])
        q.add_argument("--fmts", "--fmt", nargs="+", default=["fp32", "bf16", "fp16", "e4m3"])
        q.add_argument("--acc", default="fp32")
        q.add_argument("--preadd", nargs="+", default=["input", "acc"], choices=["input", "acc"])
        q.add_argument("--dist", default="uniform", choices=["uniform", "wide"])
        q.add_argument("--trials", type=int, default=3)
        q.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()

    if args.cmd == "selftest":
        return selftest()
    if args.cmd == "score":
        s = load_scheme(args.scheme)
        sc = score(s)
        print(json.dumps(sc), "| int8-input bits needed at L=1,2,3:",
              [int8_input_bits(s, L) for L in (1, 2, 3)])
        return 0

    schemes = [("classical", None)] + [(sp, load_scheme(sp)) for sp in args.schemes
                                       if sp != "classical"]
    acc = FORMATS[args.acc]
    print(f"dist={args.dist} acc={args.acc} trials={args.trials} seed={args.seed}")
    print(f"{'scheme':>14} {'fmt':>5} {'preadd':>6} {'L':>2} {'N':>3} "
          f"{'componentwise':>14} {'normwise':>10} {'overflow':>8}")
    for fname in args.fmts:
        inp = FORMATS[fname]
        for L in args.levels:
            for label, s in schemes:
                for pre in (args.preadd if s is not None else ["-"]):
                    r = measure(s, L, inp, acc, pre if s else "input", args.dist,
                                args.trials, args.seed)
                    name = s.name if s else label
                    print(f"{name:>14} {fname:>5} {pre:>6} {L:>2} {r['N']:>3} "
                          f"{r['componentwise']:>14.3e} {r['normwise']:>10.3e} "
                          f"{r['overflows']:>4}/{r['trials']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

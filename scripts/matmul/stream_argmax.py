#!/usr/bin/env python3
"""
stream_argmax.py -- stream weights MSB-first and stop once the argmax is decided.

Decode-time inference is a matrix-VECTOR product, limited by how many weight bits cross
the memory bus, not by multiplications. For greedy decoding the output head only has to
DECIDE an argmax, not compute the logits. So stream the head's weights one bit-plane at a
time, most significant first; after each plane every logit lies in a guaranteed
interval; a row whose upper bound falls below the best lower bound can never win, so its
remaining planes are never fetched. Stop when one row is left.

This is the certificate_cost.md lesson ("decide the sign, don't resolve the value")
applied to argmax. Standard library only; all arithmetic exact.

    python3 stream_argmax.py selftest
    python3 stream_argmax.py run   [--V 4096] [--d 512] [--bits 8] [--trials 20]
                                   [--margin M] [--repr twos|signmag] [--seed S]
    python3 stream_argmax.py sweep [--margins 0 0.5 1 2 4 8] [same options]
    python3 stream_argmax.py real  --wfile W.int8 --shape V d --xfile x.int8
                                   [--scales s.f32] [--bits 8] [--repr ...]

Weight representations (B bits, plane 0 = most significant):
  twos    : two's complement. After k planes, every weight's unknown low part is in
            [0, 2^(B-k) - 1] (always non-negative), so
              y_i ∈ y_i^(k) + R_k · [Σ_j min(0, x_j),  Σ_j max(0, x_j)],  R_k = 2^(B-k) - 1.
  signmag : sign plane first, then B-1 magnitude planes. The unknown part of w_ij has the
            sign s_ij of w_ij, so the interval is per row and tighter:
              y_i ∈ y_i^(k) + R_k · [Σ_j min(0, s_ij x_j),  Σ_j max(0, s_ij x_j)].
Per-row positive scales (real int8 checkpoints) multiply both ends.

Scope: greedy (argmax) decoding at the OUTPUT HEAD. Sampling needs probabilities to some
precision, and hidden layers have no decision to make -- both need a different rule.
"""
from __future__ import annotations

import argparse
import itertools
import math
import random
import statistics
import struct
import sys
from fractions import Fraction


# ── Quantisation and bit-planes ─────────────────────────────────────────────────

def quantise(rows, bits):
    """Symmetric per-matrix quantisation to signed `bits`-bit ints in [-(2^(b-1)-1), 2^(b-1)-1]."""
    qmax = 2 ** (bits - 1) - 1
    amax = max(abs(v) for r in rows for v in r) or 1.0
    return [[max(-qmax, min(qmax, round(v / amax * qmax))) for v in r] for r in rows]


def planes(q: int, bits: int, repr_: str):
    """(digit, place value) per plane, MSB first, so that q = Σ digit * place."""
    if repr_ == "twos":
        u = q % (1 << bits)
        return [((u >> (bits - 1 - k)) & 1, -(1 << (bits - 1)) if k == 0 else 1 << (bits - 1 - k))
                for k in range(bits)]
    s = -1 if q < 0 else 1
    m = abs(q)
    return [(1 if s < 0 else 0, 0)] + [((m >> (bits - 2 - k)) & 1, s * (1 << (bits - 2 - k)))
                                       for k in range(bits - 1)]


def remainder_width(k: int, bits: int, repr_: str) -> int:
    """R_k: the unknown part's magnitude is at most R_k after k planes (k >= 1)."""
    return (1 << (bits - k)) - 1


# ── The streaming decision ──────────────────────────────────────────────────────

def stream(Q, x, bits, repr_, scales=None):
    """Stream Q (rows of ints) MSB-first against x; prune rows that cannot win.

    Returns (winner or None on an exact tie, planes_used, bits_fetched, survivors_per_plane).
    """
    V, d = len(Q), len(x)
    sc = scales or [1] * V
    # Per-row digits and place values, precomputed (this is the "memory").
    P = [[planes(q, bits, repr_) for q in row] for row in Q]
    y = [0] * V                                   # value of the planes seen so far
    if repr_ == "twos":
        lo_coef = [sum(min(0, v) for v in x)] * V
        hi_coef = [sum(max(0, v) for v in x)] * V
    else:  # sign known after plane 0: per-row coefficients
        lo_coef, hi_coef = [], []
        for row in Q:
            sx = [(-v if q < 0 else v) for q, v in zip(row, x)]
            lo_coef.append(sum(min(0, t) for t in sx))
            hi_coef.append(sum(max(0, t) for t in sx))

    alive = list(range(V))
    fetched = 0
    survivors = []
    for k in range(bits):
        for i in alive:
            Pi = P[i]
            y[i] += sum(Pi[j][k][0] * Pi[j][k][1] * x[j] for j in range(d))
        fetched += len(alive) * d
        R = remainder_width(k + 1, bits, repr_)
        lo = {i: sc[i] * (y[i] + R * lo_coef[i]) for i in alive}
        hi = {i: sc[i] * (y[i] + R * hi_coef[i]) for i in alive}
        best_lo = max(lo.values())
        alive = [i for i in alive if hi[i] >= best_lo]
        survivors.append(len(alive))
        if len(alive) == 1:
            return alive[0], k + 1, fetched, survivors
    # All planes read: intervals are points; several survivors means an exact tie.
    return (alive[0] if len(alive) == 1 else None), bits, fetched, survivors


def stream_slices(Q, x, bits, order="plane", block=0, scales=None, check=8, truth=None):
    """Sign-magnitude streaming at the granularity of (column j, bit p) slices.

    All signs are fetched first (V·d bits). Then magnitude bits arrive one slice at a
    time -- bit p of column j, for every row still alive -- in either
      order="plane"    : p from high to low, j in index order (= plane-by-plane), or
      order="priority" : by |x_j| · 2^p, largest first (x is known before W is fetched).
    block > 0 stores, per row and per block of `block` columns, the bit-length L of the
    largest magnitude in the block (ceil(log2(bits)) bits of metadata, counted as
    fetched). Bits at or above L are known zero: never fetched, never uncertain.

    For row i the unknown remainder of y_i lies in [-neg_i, +pos_i], where each
    unfetched slice (j, p) contributes 2^p·max(0, c) to pos_i and 2^p·max(0, -c) to neg_i
    with c = s_ij·x_j. Updating these per fetched bit keeps the cost proportional to
    the bits fetched. Returns (winner or None on a tie, bits_fetched, total_bits).
    """
    V, d = len(Q), len(x)
    sc = scales or [1] * V
    mb = bits - 1                                  # magnitude bits
    S = [[(-1 if q < 0 else 1) for q in row] for row in Q]
    M = [[abs(q) for q in row] for row in Q]
    if block:
        nb = (d + block - 1) // block
        L = [[max(M[i][b * block:(b + 1) * block]).bit_length() for b in range(nb)]
             for i in range(V)]
        cap = lambda i, j: L[i][j // block]
        meta = V * nb * math.ceil(math.log2(bits))
    else:
        cap = lambda i, j: mb
        meta = 0
    fetched = V * d + meta                         # signs + metadata
    y = [0] * V
    pos = [0] * V
    neg = [0] * V
    for i in range(V):
        for j in range(d):
            c = S[i][j] * x[j]
            w = (1 << cap(i, j)) - 1               # all unknown magnitude bits set
            if c > 0:
                pos[i] += w * c
            else:
                neg[i] -= w * c
    slices = [(j, p) for p in range(mb - 1, -1, -1) for j in range(d)]
    if order == "priority":
        slices.sort(key=lambda jp: -abs(x[jp[0]]) * (1 << jp[1]))
    alive = list(range(V))
    for n, (j, p) in enumerate(slices, 1):
        xj, bit = x[j], 1 << p
        for i in alive:
            if p >= cap(i, j):
                continue                           # known zero: free
            fetched += 1
            c = S[i][j] * xj * bit
            if c > 0:
                pos[i] -= c
            else:
                neg[i] += c
            if (M[i][j] >> p) & 1:
                y[i] += c
        if n % check == 0 or n == len(slices):
            lo = {i: sc[i] * (y[i] - neg[i]) for i in alive}
            hi = {i: sc[i] * (y[i] + pos[i]) for i in alive}
            if truth is not None:                  # self-test: the enclosure must hold
                for i in alive:
                    assert lo[i] <= truth[i] <= hi[i], f"enclosure broken at row {i}"
            best_lo = max(lo.values())
            alive = [i for i in alive if hi[i] >= best_lo]
            if len(alive) == 1:
                break
    return (alive[0] if len(alive) == 1 else None), fetched, V * d * bits


def exact_argmax(Q, x, scales=None):
    sc = scales or [1] * len(Q)
    vals = [sc[i] * sum(q * v for q, v in zip(row, x)) for i, row in enumerate(Q)]
    best = max(vals)
    winners = [i for i, v in enumerate(vals) if v == best]
    return winners[0] if len(winners) == 1 else None, vals


# ── Synthetic heads ─────────────────────────────────────────────────────────────

def synthetic(V, d, bits, margin, rng):
    """Gaussian head and activation; optionally plant a winner `margin` logit-stds ahead.

    For Gaussian W the logits have std ‖x‖, so adding margin·x/‖x‖ to one row raises its
    logit by margin·‖x‖, i.e. by `margin` standard deviations of the logit distribution.
    """
    x = [rng.gauss(0, 1) for _ in range(d)]
    W = [[rng.gauss(0, 1) for _ in range(d)] for _ in range(V)]
    if margin:
        nx = math.sqrt(sum(v * v for v in x))
        t = rng.randrange(V)
        W[t] = [w + margin * v / nx for w, v in zip(W[t], x)]
    Q = quantise(W, bits)
    xq = quantise([x], 8)[0]                       # int8 activations, kept on chip
    return Q, xq


ENGINES = {
    # name: (representation / order, metadata block size)
    "twos": ("twos", None), "signmag": ("signmag", None),
    "sm-plane": ("plane", 0), "sm-plane-meta": ("plane", 32),
    "sm-prio": ("priority", 0), "sm-prio-meta": ("priority", 32),
}


def run_engine(name, Q, x, bits, scales=None):
    """(winner, planes_used or None, bits_fetched, total_bits, survivors or None)."""
    kind, block = ENGINES[name]
    if block is None:
        got, k, fetched, survivors = stream(Q, x, bits, kind, scales)
        return got, k, fetched, len(Q) * len(x) * bits, survivors
    got, fetched, total = stream_slices(Q, x, bits, kind, block, scales)
    return got, None, fetched, total, None


def run_trials(V, d, bits, margin, repr_, trials, seed):
    rng = random.Random(seed)
    used, frac, undecided = [], [], 0
    surv = [[] for _ in range(bits)]
    for _ in range(trials):
        Q, x = synthetic(V, d, bits, margin, rng)
        want, _ = exact_argmax(Q, x)
        if ENGINES[repr_][1] is not None:
            got, _, fetched, total, _ = run_engine(repr_, Q, x, bits)
            assert got == want, f"UNSOUND: streamed {got}, exact {want}"
            undecided += got is None
            used.append(0)
            frac.append(fetched / total)
            continue
        got, k, fetched, survivors = stream(Q, x, bits, repr_)
        assert got == want, f"UNSOUND: streamed {got}, exact {want}"
        if got is None:
            undecided += 1
        used.append(k)
        frac.append(fetched / (V * d * bits))
        for j in range(bits):
            surv[j].append(survivors[j] if j < len(survivors) else 1)
    return {
        "planes_mean": statistics.mean(used), "planes_max": max(used),
        "bits_fetched": statistics.mean(frac), "bits_fetched_max": max(frac),
        "ties": undecided,
        "survivors": [statistics.mean(s) if s else float("nan") for s in surv],
    }


# ── Real checkpoints ────────────────────────────────────────────────────────────

def read_int8(path, n):
    data = open(path, "rb").read()
    if len(data) != n:
        sys.exit(f"{path}: expected {n} bytes, got {len(data)}")
    return list(struct.unpack(f"{n}b", data))


def read_f32(path, n):
    data = open(path, "rb").read()
    if len(data) != 4 * n:
        sys.exit(f"{path}: expected {4 * n} bytes, got {len(data)}")
    return [Fraction(v) for v in struct.unpack(f"<{n}f", data)]


# ── Self-test ───────────────────────────────────────────────────────────────────

def selftest() -> int:
    rng = random.Random(7)
    fails = 0
    for bits in (4, 6, 8):
        for repr_ in ("twos", "signmag"):
            qmax = 2 ** (bits - 1) - 1
            for _ in range(300):
                q = rng.randint(-qmax, qmax)
                P = planes(q, bits, repr_)
                if sum(dg * pv for dg, pv in P) != q:
                    fails += 1; print("FAIL planes reconstruct", bits, repr_, q); break
                # Enclosure: after k planes, q - partial lies in the claimed range.
                for k in range(1, bits + 1):
                    part = sum(dg * pv for dg, pv in P[:k])
                    rest = q - part
                    R = remainder_width(k, bits, repr_)
                    ok = (0 <= rest <= R) if repr_ == "twos" else (0 <= abs(rest) <= R and rest * q >= 0)
                    if not ok:
                        fails += 1; print("FAIL enclosure", bits, repr_, q, k, rest, R); break
    # Streaming agrees with the exact argmax, including on planted ties.
    for repr_ in ("twos", "signmag"):
        for t in range(40):
            Q, x = synthetic(64, 16, 6, rng.choice((0, 1, 4)), rng)
            if t % 10 == 0:
                Q[1] = list(Q[0])                  # force a possible exact tie
            want, _ = exact_argmax(Q, x)
            got, *_ = stream(Q, x, 6, repr_)
            if got != want:
                fails += 1; print("FAIL argmax", repr_, got, want)
    # Slice engines: enclosure at every check, and the same argmax, incl. ties and scales.
    for order in ("plane", "priority"):
        for block in (0, 4):
            for t in range(40):
                Q, x = synthetic(48, 16, 6, rng.choice((0, 1, 4)), rng)
                if t % 10 == 0:
                    Q[1] = list(Q[0])
                scales = [Fraction(rng.randint(1, 9), 7) for _ in Q] if t % 3 == 0 else None
                want, vals = exact_argmax(Q, x, scales)
                try:
                    got, *_ = stream_slices(Q, x, 6, order, block, scales, check=3, truth=vals)
                except AssertionError as e:
                    fails += 1; print("FAIL", order, block, e); continue
                if got != want:
                    fails += 1; print("FAIL slices argmax", order, block, got, want)
    print("selftest:", "OK" if fails == 0 else f"{fails} failure(s)")
    return 1 if fails else 0


# ── CLI ─────────────────────────────────────────────────────────────────────────

def fmt_row(label, r, bits):
    if all(math.isnan(s) for s in r["survivors"]):     # slice engines: no plane structure
        return (f"{label:>13} {'-':>6} {'-':>4} {100 * r['bits_fetched']:7.2f}% "
                f"{100 * r['bits_fetched_max']:7.2f}% {r['ties']:4d}")
    surv = " ".join(f"{s:7.1f}" for s in r["survivors"][:bits])
    return (f"{label:>13} {r['planes_mean']:6.2f} {r['planes_max']:4d} "
            f"{100 * r['bits_fetched']:7.2f}% {100 * r['bits_fetched_max']:7.2f}% "
            f"{r['ties']:4d}   {surv}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    for name in ("run", "sweep"):
        q = sub.add_parser(name)
        q.add_argument("--V", type=int, default=4096)
        q.add_argument("--d", type=int, default=512)
        q.add_argument("--bits", type=int, default=8)
        q.add_argument("--trials", type=int, default=20)
        q.add_argument("--repr", dest="repr_", nargs="+", default=["twos", "signmag"],
                       choices=list(ENGINES))
        q.add_argument("--seed", type=int, default=0)
        if name == "run":
            q.add_argument("--margin", type=float, default=0.0)
        else:
            q.add_argument("--margins", type=float, nargs="+", default=[0, 0.5, 1, 2, 4, 8])
    q = sub.add_parser("real")
    q.add_argument("--wfile", required=True); q.add_argument("--xfile", required=True)
    q.add_argument("--shape", type=int, nargs=2, required=True, metavar=("V", "d"))
    q.add_argument("--scales"); q.add_argument("--bits", type=int, default=8)
    q.add_argument("--repr", dest="repr_", nargs="+", default=["twos", "signmag"],
                   choices=list(ENGINES))
    args = ap.parse_args()

    if args.cmd == "selftest":
        return selftest()

    header = (f"{'':>13} {'planes':>6} {'max':>4} {'fetched':>8} {'max':>8} {'ties':>4}   "
              "rows alive after plane 1, 2, ...")
    if args.cmd == "real":
        V, d = args.shape
        W = read_int8(args.wfile, V * d)
        Q = [W[i * d:(i + 1) * d] for i in range(V)]
        x = read_int8(args.xfile, d)
        scales = read_f32(args.scales, V) if args.scales else None
        want, _ = exact_argmax(Q, x, scales)
        print(f"real head V={V} d={d} bits={args.bits}; exact argmax = {want}")
        print(header)
        for r in args.repr_:
            got, k, fetched, total, surv = run_engine(r, Q, x, args.bits, scales)
            assert got == want, f"UNSOUND: streamed {got}, exact {want}"
            res = {"planes_mean": k or 0, "planes_max": k or 0, "bits_fetched": fetched / total,
                   "bits_fetched_max": fetched / total, "ties": int(got is None),
                   "survivors": (surv or []) + [float("nan")] * (args.bits - len(surv or []))}
            print(fmt_row(r, res, args.bits))
        return 0

    margins = [args.margin] if args.cmd == "run" else args.margins
    print(f"V={args.V} d={args.d} bits={args.bits} trials={args.trials} seed={args.seed} "
          "(fetched = weight bits read / all weight bits)")
    for m in margins:
        print(f"\nmargin = {m} logit std")
        print(header)
        for r in args.repr_:
            res = run_trials(args.V, args.d, args.bits, m, r, args.trials, args.seed)
            print(fmt_row(r, res, args.bits))
    return 0


if __name__ == "__main__":
    sys.exit(main())

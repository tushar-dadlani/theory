"""Calibration files: run the existing generators with fast coefficients (fastan) and add a profiler line.

    python3 -I gen.py KIND p OUTDIR [--profile] [--d6=E] [--chunk-lists]
      KIND = r0 (certM_gen, p ≡ 5 mod 9), r0b (certM2_gen, p ≡ 2 mod 9), r1 (der_genM, p ≡ 4, 7, 8),
             r2 (der2_gen, p ≡ 1, Λ″), u (rvz_u_gen, p ≡ 1, |Re Λ(1)| ≤ 1/20).

The generators are imported unchanged; only their coefficient source (naive point counts, Simpson G₂) is replaced
by fastan (identical coefficients, `fastan.selftest`), and for r1 the head length comes from margins.plan1 (the
float mirror of der_gen.plan, which matched all 45 committed N0) and is re-checked exactly by der_gen.design.
--d6=E (rank 0 only): scale/rate rationals at denominator 10^E instead of 10^6 (see the doc, §2.1).
With --profile the file gets `set_option profiler true` (threshold 1 s) after the imports, so the build log has
the time of every declaration (which kernel check dominates).
"""
import math
import os
import sys
from fractions import Fraction as F
from math import ceil, floor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, ".."))
sys.path.insert(0, os.path.join(HERE, "..", "..", "rvz"))
import fastan  # noqa: E402

PROFILE = "set_option profiler true\nset_option profiler.threshold 1000\n"


def add_profile(txt):
    lines = txt.split("\n")
    last = max(i for i, ln in enumerate(lines) if ln.startswith("import "))
    lines.insert(last + 1, "\n" + PROFILE)
    return "\n".join(lines)


def chunk_lists(txt, size=1500):
    """Split every `def <name> : List Int :=` literal longer than `size` into chunk defs joined by `++`
    (a 6367-entry literal overflows the elaborator's stack: calibration build BSDCubeDer1021, doc §4)."""
    import re
    out, pos = [], 0
    pat = re.compile(r"((?:set_option [^\n]*\n)*(?:/--[^\n]*-/\n)?)def (\w+) : List Int :=\n  \[([^\]]*)\]", re.S)
    for m in pat.finditer(txt):
        xs = [x.strip() for x in m.group(3).replace("\n", " ").split(",")]
        if len(xs) <= size:
            continue
        out.append(txt[pos:m.start()])
        pre, name = m.group(1), m.group(2)
        parts = [xs[i:i + size] for i in range(0, len(xs), size)]
        for k, ch in enumerate(parts):
            out.append(f"{pre}def {name}_{k} : List Int :=\n  [" + ", ".join(ch) + "]\n\n")
        out.append(f"def {name} : List Int := " + " ++ ".join(f"{name}_{k}" for k in range(len(parts))))
        pos = m.end()
    out.append(txt[pos:])
    return "".join(out)


def main():
    kind, p, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    prof = "--profile" in sys.argv
    X = fastan.scaleX(p)
    T = fastan.Tables(int(45 * X) + 4 * p + 2000)
    import cert_gen
    cert_gen.an_table = lambda q, m: T.an(q, m)
    if kind in ("r0", "r0b"):
        g = __import__("certM_gen" if kind == "r0" else "certM2_gen")
        g.cg.an_table = cert_gen.an_table
        d6 = [int(x.split('=')[1]) for x in sys.argv if x.startswith('--d6=')]
        d = g.design(p, D6=10 ** d6[0]) if d6 else g.design(p)
        txt = g.lean_file(d)
        name = f"BSDCubeCertM{p}" if kind == "r0" else f"BSDCube2CertM{p}"
        info = f"N0={d['N0']} S={float(d['S']):.4f} T={d['T']}"
    elif kind == "r1":
        import der_gen
        import der_genM
        import margins
        a = T.an(p, int(30 * X) + 10)
        L0, L1, L2, _ = fastan.lam_values(p, a)
        I1 = L1 / 2
        N0, _ = margins.plan1(p, a, I1)
        d = der_gen.design(p, N0, a_all=a)
        assert d["Cc"] >= F(3, 10) * F(I1), "exact design misses the 0.3·I′ target"
        d["I1"] = I1
        d["T"] = F(floor(d["Cc"] * 1000), 1000)
        d["dd"] = ceil(1 / (2 * d["T"]))
        txt = der_genM.lean_file(d)
        name = f"BSDCubeDer{p}"
        info = f"N0={N0} Cc={float(d['Cc']):.4f} I1={I1:.4f}"
    elif kind == "r2":
        import der2_gen
        a = T.an(p, int(16 * X * 2 * math.pi / math.sqrt(27) / p * p) + 10)
        L0, L1, L2, _ = fastan.lam_values(p, a)
        der2_gen.an_table = lambda q, m: T.an(q, m)
        der2_gen.values = lambda q, an=None: dict(I2=L2 / 2, L2=L2 / X, L1=L0 / X)
        d = der2_gen.plan(p)
        txt = der2_gen.lean_file(d)
        name = f"BSDCubeDer2nd{p}"
        info = f"N0={d['N0']} Cc={float(d['Cc']):.4f} I2={L2 / 2:.4f}"
    elif kind == "u":
        import rvz_u_gen
        rvz_u_gen.an_list = lambda q, m: T.an(q, m)
        sc, an, M = rvz_u_gen.plan(p)
        txt, inf = rvz_u_gen.lean_file(p, sc, an, M)
        name = f"BSDRVZU{p}"
        info = f"M={M} {inf}"
    else:
        raise SystemExit("unknown kind")
    if "--chunk-lists" in sys.argv:
        txt = chunk_lists(txt)
    if prof:
        txt = add_profile(txt)
    path = os.path.join(outdir, name + ".lean")
    open(path, "w").write(txt)
    print(f"{kind} p={p} {info} -> {path} ({len(txt)} bytes)")


if __name__ == "__main__":
    main()

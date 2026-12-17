#!/usr/bin/env python3
"""Report how far the constructive core is from building without Mathlib.

The core (layer L0-L2 in docs/ARCHITECTURE.md) is the set of modules in CORE_AREAS.
A core module is "clean" when nothing in its import closure comes from Mathlib.
For every core module that is not clean, the script finds the *gateways*: the first
modules on its import paths that import Mathlib directly, or that live outside the core.

Usage (from lean/):  python3 scripts/check_core.py [--strict] [--list]
  --strict  exit 1 if any core module is not clean
  --list    print every gateway edge, not just the top ones
"""
import os, re, sys, collections

CORE_AREAS = ["Core", "PureReal", "Constructive", "TypeSys", "Factor",
              "Dynamics", "Algorithms", "Simulations"]
ROOT = "TDLean"


def load_imports():
    imp = {}
    for dp, _, fs in os.walk(ROOT):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                mod = p[:-5].replace("/", ".")
                imp[mod] = re.findall(r"^import\s+(\S+)", open(p).read(), re.M)
    return imp


def area(mod):
    parts = mod.split(".")
    return parts[1] if len(parts) > 2 else None


def main():
    strict = "--strict" in sys.argv
    full = "--list" in sys.argv
    imp = load_imports()
    in_core = lambda m: area(m) in CORE_AREAS

    tainted = {}

    def is_tainted(m):
        if m.startswith("Mathlib"):
            return True
        if m not in imp:
            return False  # Lean core / Std
        if m in tainted:
            return tainted[m]
        tainted[m] = False
        tainted[m] = any(is_tainted(i) for i in imp[m])
        return tainted[m]

    for m in imp:
        is_tainted(m)

    # Gateway edges: core module -> import that is either Mathlib, or a tainted
    # module outside the core. Core -> tainted core edges are not gateways themselves.
    gate = collections.Counter()
    for m in imp:
        if not in_core(m):
            continue
        for i in imp[m]:
            if i.startswith("Mathlib") or (i in imp and not in_core(i) and tainted.get(i)):
                gate[(m, i)] += 1

    # How many core modules does each gateway edge taint?
    rev = collections.defaultdict(set)
    for m, s in imp.items():
        for i in s:
            rev[i].add(m)

    def reach(m):
        seen, st = {m}, [m]
        while st:
            x = st.pop()
            for y in rev[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        return sum(1 for y in seen if in_core(y))

    print(f"{'area':14} {'modules':>8} {'clean':>8}")
    total = clean = 0
    for a in CORE_AREAS:
        ms = [m for m in imp if area(m) == a]
        c = sum(1 for m in ms if not tainted[m])
        total += len(ms)
        clean += c
        print(f"{a:14} {len(ms):8} {c:8}")
    print(f"{'TOTAL':14} {total:8} {clean:8}")

    srcs = collections.defaultdict(list)
    for (m, i) in gate:
        srcs[m].append(i)
    ranked = sorted(srcs, key=lambda m: -reach(m))
    print(f"\n{len(ranked)} core modules import Mathlib or a Mathlib-dependent non-core module.")
    print("Ranked by how many core modules they taint:")
    for m in ranked if full else ranked[:15]:
        print(f"  {reach(m):5}  {m}  <-  {', '.join(sorted(srcs[m]))}")
    if strict and clean < total:
        sys.exit(1)


if __name__ == "__main__":
    main()

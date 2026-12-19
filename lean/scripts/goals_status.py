#!/usr/bin/env python3
"""Report the goal trees in lean/TDLean/Goals/.

Convention (see lean/TDLean/Goals/PNT.lean): a node is `def <Name> : Prop`; it is closed when the same
file has `theorem <Name>.proof`. An edge `theorem <Name>.of_<child>` closes <Name> once <child> is closed.
Usage: python3 lean/scripts/goals_status.py
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent / "TDLean" / "Goals"
total_open = 0
for f in sorted(root.glob("*.lean")):
    src = f.read_text()
    nodes = re.findall(r"^def (\w+) : Prop", src, re.M)
    proofs = set(re.findall(r"^theorem (\w+)\.proof\b", src, re.M))
    edges = re.findall(r"^theorem (\w+)\.of_(\w+)", src, re.M)
    edge_map = {}
    for parent, child in edges:
        child_name = next((n for n in nodes if n[0].lower() + n[1:] == child), child)
        edge_map.setdefault(parent, []).append(child_name)
    def closed(n, seen=()):
        if n in proofs:
            return True
        if n in seen:
            return False
        return any(all(closed(c, seen + (n,)) for c in [ch]) for ch in edge_map.get(n, []))
    print(f"== {f.stem}")
    for n in nodes:
        how = "proved" if n in proofs else ("reduced to " + ", ".join(edge_map[n]) if n in edge_map else "")
        st = "CLOSED" if closed(n) else "open"
        if not closed(n) and n not in edge_map:
            total_open += 1
        print(f"  [{st:6}] {n}  {how}")
    print(f"  headline {nodes[0] if nodes else '?'}: {'CLOSED' if nodes and closed(nodes[0]) else 'open'}")
print(f"open leaves: {total_open}")
sys.exit(0)

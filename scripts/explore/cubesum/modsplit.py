"""Split a generated certificate module into several Lean modules (docs/bsd_cube_frontier_model.md, rec. 2).

A generated file `<Base>.lean` (any of certM_gen, certM2_gen, der_genM, der2_gen, rvz_u_gen) is a header, a list
of top-level blocks (options, docstring, one declaration) and a footer (`end <namespace>` and the axiom guards).
The blocks are sorted into

  * `<Base>a`: the data (every `def`/`abbrev`) and the cheap theorems that precede the first heavy block;
  * `<Base>b`, `<Base>c`, …: the heavy kernel checks (chunk lemmas `…_<i>` proved by `decide +kernel`, and the
    single heavy checks named by the generator, e.g. the rank-0 head pass `V…`), packed in file order into parts
    of at most `budget` estimated seconds; each part imports only `<Base>a`;
  * `<Base>`: every remaining block (the joins and the final certificate) and the axiom guards; it imports all
    parts, so building it is also the joint-import test of the parts.

Declaration names are those of the monolithic file, so no two parts declare the same name.

    split(txt, base, cost, budget) -> {module_name: text}
    python3 -I modsplit.py FILE.lean OUTDIR [--budget=S] [--parts=K]   (cost: one unit per block)
"""
import math
import re
import sys

DECL = re.compile(r"^(?:noncomputable )?(def|abbrev|theorem|instance|structure)\s+([^\s:({]+)", re.M)


def parse(txt):
    lines = txt.split("\n")
    i_imp = max(i for i, ln in enumerate(lines) if ln.startswith("import "))
    i_pre = max(i for i, ln in enumerate(lines) if ln.startswith("set_option Elab.async false"))
    i_end = max(i for i, ln in enumerate(lines) if ln.startswith("end TDLean."))
    head_comment = "\n".join(lines[:i_imp + 1])
    imports = [ln for ln in lines[:i_imp + 1] if ln.startswith("import ")]
    comment = "\n".join(ln for ln in lines[:i_imp + 1] if not ln.startswith("import "))
    pre = "\n".join(lines[i_imp + 1:i_pre + 1])
    body = "\n".join(lines[i_pre + 1:i_end])
    footer = "\n".join(lines[i_end:])
    blocks = [b.strip("\n") for b in re.split(r"\n\s*\n", body) if b.strip()]
    out = []
    for b in blocks:
        m = DECL.search(b)
        out.append(dict(text=b, kind=m.group(1) if m else None, name=m.group(2) if m else None))
    # merge comment-only / option-only fragments into the next block
    merged, carry = [], ""
    for b in out:
        if b["name"] is None:
            carry += b["text"] + "\n"
            continue
        b["text"] = carry + b["text"]
        carry = ""
        merged.append(b)
    del head_comment
    return comment, imports, pre, merged, footer


def is_heavy(b, extra):
    if b["kind"] != "theorem":
        return False
    if b["name"] in extra:
        return True
    return bool(re.search(r"_\d+$", b["name"])) and "decide +kernel" in b["text"]


def split(txt, base, cost=lambda b: 1.0, budget=None, parts=None, extra=()):
    comment, imports, pre, blocks, footer = parse(txt)
    heavy = [b for b in blocks if is_heavy(b, extra)]
    first = blocks.index(heavy[0])
    data = [b for i, b in enumerate(blocks) if (i < first and b not in heavy) or (b["kind"] in ("def", "abbrev"))]
    local = {b["name"] for b in blocks}
    refs = lambda b: {w for w in re.findall(r"[A-Za-z_][\w.']*", b["text"]) if w in local and w != b["name"]}  # noqa
    while True:  # data may only use data
        names = {b["name"] for b in data}
        bad = [b for b in data if not refs(b) <= names]
        if not bad:
            break
        data = [b for b in data if b not in bad]
    names = {b["name"] for b in data}
    heavy = [b for b in heavy if refs(b) <= names]  # a heavy check that needs more stays in the last module
    rest = [b for b in blocks if b not in heavy and b not in data]
    total = sum(cost(b) for b in heavy)
    if parts is None:
        parts = max(1, math.ceil(total / budget))
    target = total / parts
    groups, acc = [[]], 0.0
    for b in heavy:
        c = cost(b)
        if groups[-1] and acc + c > target * 1.0001 and len(groups) < parts:
            groups.append([])
            acc = 0.0
        groups[-1].append(b)
        acc += c
    letters = "bcdefghijklmnopqrstuvwxyz"
    assert len(groups) <= len(letters)
    mods = {}
    ns_mod = lambda nm: "TDLean.Millennium." + nm  # noqa: E731

    def module(name, imps, blks, role, foot=""):
        hdr = (f"/-\n  TDLean.Millennium.{name} -- {role} of `{base}` (generated; see `{base}`).\n\n"
               f"  Nothing here uses `Classical.choice`.\n-/")
        body = "\n\n".join(b["text"] for b in blks)
        end = footer.split("\n")[0]
        return f"{hdr}\n" + "\n".join(f"import {i}" for i in imps) + f"\n{pre}\n\n{body}\n\n{end}\n{foot}"

    mods[base + "a"] = module(base + "a", [i.split()[1] for i in imports], data, "the data")
    names = []
    for j, g in enumerate(groups):
        nm = base + letters[j]
        names.append(nm)
        lo, hi = g[0]["name"], g[-1]["name"]
        mods[nm] = module(nm, [ns_mod(base + "a")], g, f"kernel checks `{lo}` … `{hi}`")
    main = comment + "\n" + "\n".join(f"import {ns_mod(n)}" for n in names) + f"\n{pre}\n\n" + \
        "\n\n".join(b["text"] for b in rest) + "\n\n" + footer
    mods[base] = main
    info = dict(parts=len(groups), est=[sum(cost(b) for b in g) for g in groups], heavy=len(heavy),
                data=len(data), rest=len(rest))
    return mods, info


def write(mods, outdir):
    import os
    for nm, t in mods.items():
        open(os.path.join(outdir, nm + ".lean"), "w").write(t)


if __name__ == "__main__":
    import os
    path, outdir = sys.argv[1], sys.argv[2]
    budget = [float(a.split("=")[1]) for a in sys.argv if a.startswith("--budget=")]
    parts = [int(a.split("=")[1]) for a in sys.argv if a.startswith("--parts=")]
    base = os.path.basename(path)[:-5]
    mods, info = split(open(path).read(), base, budget=budget[0] if budget else 10, parts=parts[0] if parts else None)
    write(mods, outdir)
    print(base, info)

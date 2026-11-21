import re
D = '/shared/repos/theory/lean/TDLean/Constructive/'
grid = list(map(int, open('/home/dev/pureport/port308/weil/m14/lgen/grid_0.2.txt').read().split()))
def chunks(fam):
    out = []
    for i in range(4):
        src = open(f'{D}CxLiDat{fam}{i}.lean').read()
        for m in re.finditer(r'theorem (CxLiDat\w+)_ok(\d+) : liChunkOK \S+ \S+ \S+ (\d+) (\S+) = true', src):
            pass
        for m in re.finditer(r'theorem (CxLiDat\w+?)_ok(\d+) : liChunkOK (\(invSucc 1\)|\(0 : Q\)) (\S+) (\d+) (\S+) = true', src):
            out.append((m.group(1), m.group(2), int(m.group(5))))
    return out
def gen(fam, v0):
    cs = chunks(fam)
    assert len(cs) == 40, len(cs)
    lst = ",\n   ".join(f"({n}_ps{j}, {s}, {n}_st{j})" for (n, j, s) in cs)
    pf = "⟨rfl, " + ", ⟨rfl, ".join(f"{n}_ok{j}" for (n, j, s) in cs) + ", trivial" + "⟩"*len(cs)
    # fix nesting: each level is s = t ∧ ok ∧ rest -> ⟨rfl, ok, rest⟩
    pf = ""
    for (n, j, s) in cs: pf += f"⟨rfl, rfl, {n}_ok{j}, "
    pf += "trivial" + "⟩"*len(cs)
    return f'''def liCh{fam} : List (List LP × Nat × List (Int × Int)) :=
  [{lst}]

theorem liCh{fam}_ok : liChunksOK {v0} liCh{fam} 0 :=
  {pf}
'''
body = gen('H', '(invSucc 1)') + "\n" + gen('Z', '(0 : Q)')
imports = "\n".join(f"import TDLean.Constructive.CxLiDat{f}{i}" for f in "HZ" for i in range(4))
open('/home/dev/pureport/port308/weil/m14/lgen/pos_body.lean', 'w').write(body)
open('/home/dev/pureport/port308/weil/m14/lgen/pos_imports.lean', 'w').write(imports)
print(body[:600])

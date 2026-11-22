"""Make Audit guard files ConstructiveWave<W>.lean for the CxDH modules from the actual #print axioms output.
usage: mkguards.py probe  -> writes /home/dev/pureport/port308/dh/probe/Axioms.lean (all #print axioms)
       mkguards.py write <axioms-output-file> -> writes the guard files into lean/TDLean/Audit/"""
import re, sys
ROOT = '/shared/repos/theory/lean/TDLean'
MODS = [(1188, 'CxDHConst', 'the Hurwitz constants of the shift 3/4 (zeta(3,3/4), zeta(4,3/4), psi(3/4)+gamma)'),
        (1189, 'CxDHCoef', 'the DH coefficients: kappa, a(n), the coefficients c(n) of -f\'/f and their interval scheme'),
        (1190, 'CxDHArch', 'the DH archimedean term (shift 3/4) and conductor term log(5/pi), closed forms and enclosures'),
        (1191, 'CxDHPair', 'the DH Weil functional and pairing, defined arithmetically; the certificate evaluator'),
        (1192, 'CxDHData', 'the shared DH certificate data: brackets of log n, the tables of c(n) and c(n) n^(-1/2)'),
        (1193, 'CxDHLag1', 'the DH values q_DH(m/36), m = 0..17'),
        (1194, 'CxDHLag2', 'the DH values q_DH(m/36), m = 18..35'),
        (1195, 'CxDHLag3', 'the DH values q_DH(m/36), m = 36..53'),
        (1196, 'CxDHLag4', 'the DH values q_DH(m/36), m = 54..71'),
        (1197, 'CxDHLag5', 'the DH values q_DH(m/36), m = 72..89'),
        (1198, 'CxDHLag6', 'the DH values q_DH(m/36), m = 90..108'),
        (1199, 'CxDHNeg', 'a certified negative value of the DH Weil pairing (dh_wflow_neg, dh_not_pos)')]
DECL = re.compile(r'^(?:private\s+)?(?:noncomputable\s+)?(theorem|def|abbrev|lemma)\s+([^\s(:{\[]+)', re.M)

def names(mod):
    s = open(f'{ROOT}/Constructive/{mod}.lean').read()
    return [m.group(2) for m in DECL.finditer(s)]

if sys.argv[1] == 'probe':
    out = ['\n'.join(f'import TDLean.Constructive.{m}' for _, m, _ in MODS if m in sys.argv[2:] or len(sys.argv) == 2)]
    for _, m, _ in MODS:
        if len(sys.argv) > 2 and m not in sys.argv[2:]: continue
        for n in names(m):
            out.append(f'#print axioms TDLean.Constructive.Cx.{n}')
    open('/home/dev/pureport/port308/dh/probe/Axioms.lean', 'w').write('\n'.join(out) + '\n')
else:
    txt = open(sys.argv[2]).read()
    msgs = {}
    for m in re.finditer(r"'(TDLean\.Constructive\.Cx\.[^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", txt):
        msgs[m.group(1)] = m.group(2)
    bad = [k for k, v in msgs.items() if 'Classical.choice' in v]
    assert not bad, bad
    for w, m, title in MODS:
        ns = names(m)
        if not all(f'TDLean.Constructive.Cx.{n}' in msgs for n in ns): continue
        L = [f'''/-
  TDLean.Audit.ConstructiveWave{w} -- axiom guards for: {title}; the Davenport-Heilbronn control (a function known
  to violate its own RH; shows the Weil-positivity criterion is a real constraint not implied by the functional
  equation; says nothing about zeta)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.{m}

/-! ### W{w}

Whitespace-lax so the guards do not depend on line wrapping. -/
''']
        for n in ns:
            full = f'TDLean.Constructive.Cx.{n}'
            L.append(f"/-- info: '{full}' {msgs[full]} -/\n#guard_msgs (whitespace := lax) in\n#print axioms {full}\n")
        open(f'{ROOT}/Audit/ConstructiveWave{w}.lean', 'w').write('\n'.join(L))
        print('wrote', w, m, len(ns))

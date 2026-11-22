# ---------------- lag files ----------------
# high-precision c(n) and prime terms
mp.mp.dps = 40
KK = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
AA = [0, mp.mpf(1), KK, -KK, mp.mpf(-1)]
cc = [mp.mpf(0)] * (NTAB + 2)
for nn in range(2, NTAB + 1):
    v = AA[nn % 5] * mp.log(nn)
    for dd in range(2, nn // 2 + 1):
        if nn % dd == 0: v -= cc[dd] * AA[(nn // dd) % 5]
    cc[nn] = v
def term(mm, mp1):  # Lean-units prime term pTDH for lag m (u = m/36), index m' (n = m'+1)
    n_ = mp1 + 1
    if n_ == 1: return mp.mpf(0)
    x = mp.log(n_)
    G = sum(mp.mpf(c.numerator) / c.denominator * max(mp.mpf(l.numerator) / l.denominator - x, 0) ** 3 / 6
            for l, c in [(Fr(l_), Fr(c_)) for l_, c_ in lam(mm)])
    return mp.pi * cc[n_] / mp.sqrt(n_) * G
CS = 6
DC = mp.mpf(2) * mp.mpf(10) ** -12
def lmax(mm): return Fr(mm + 72, 36)
def Nw_of(mm):
    lm = lmax(mm)
    for N_ in range(1, NTAB + 1):
        if UI[N_][0] >= lm: return N_
    raise Exception(mm)
def qe(x):
    x = Fr(x); return f'⟨{x.numerator}, {x.denominator}, by decide⟩'
def lamlean(mm):
    out = []
    for l, c in lam(mm):
        l = Fr(l); c = Fr(c)
        cq = {Fr(3): 'mq 3', Fr(-2): '-mq 2', Fr(1, 2): 'invSucc 1'}[c]
        out.append(f'(⟨{l.numerator * (36 // l.denominator)}, 36, by decide⟩, {cq})')
    return '[' + ', '.join(out) + ']'
groups = [(0, 18), (18, 36), (36, 54), (54, 72), (72, 90), (90, MAXLAG + 1)]
NCH = 0
for gi, (a, b) in enumerate(groups):
    w = 1193 + gi; name = f'CxDHLag{gi + 1}'
    P = [f'''/-
  TDLean.Constructive.{name} -- **W{w}: the Davenport–Heilbronn values `q_DH(m/36)` enclosed, `m = {a}, …, {b - 1}`
  (the DH control)**.

{CTRL}

  Per lag `m`: the literal frequency list `dhL_m = cosL 36 m` (`rfl`), the prime sum over `n ≤ Nw` in certified
  segments of at most {CS} terms (one kernel check each, `Cx.dhSeg_cert`), and one check for the conductor and
  digamma terms (`Cx.dhq_lag`). Generator: `/home/dev/pureport/port308/dh/gen/gen_dhdata.py`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHData

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx
''']
    for mm in range(a, b):
        Nw = Nw_of(mm); dd = cut(mm) - Nw
        assert dd >= 0 and Nw <= NTAB
        P.append(f'def dhL_{mm} : List (Q × Q) := {lamlean(mm)}\n')
        P.append(f'theorem dhL_{mm}_eq : cosL 36 dh36 {mm} = dhL_{mm} := rfl\n')
        chunks = []
        st = 0; j = 0
        while st < Nw:
            bsz = min(CS, Nw - st)
            v = sum(term(mm, k) for k in range(st, st + bsz))
            C = (Fr(int(mp.floor((v - DC) * 10 ** 15)), 10 ** 15), Fr(int(mp.ceil((v + DC) * 10 ** 15)), 10 ** 15))
            P.append(f'theorem dhC_{mm}_{j} : InIv (dhPSseg dhL_{mm} {st} {bsz}) {pair(C)} :=\n'
                     f'  dhSeg_cert dhL_{mm} dhPIt dhUI {st} {bsz} (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)\n')
            chunks.append((bsz, C)); st += bsz; j += 1; NCH += 1
        P.append(f'def dhCS_{mm} : List (Nat × (Q × Q)) :=\n  [' + ',\n   '.join(f'({bsz}, {pair(C)})' for bsz, C in chunks) + ']\n')
        hcs = '⟨' + ', '.join(f'dhC_{mm}_{j}' for j in range(len(chunks))) + ', trivial⟩'
        P.append(f'theorem dhLag_{mm} : InIv (dhqN 36 dh36 {mm}) (dhTq {mm}) :=\n'
                 f'  dhq_lag {mm} dhL_{mm} dhL_{mm}_eq {Nw} {dd} {MG[mm]} {qe(lmax(mm))} (by decide) (by decide) (by decide +kernel)\n'
                 f'    (by decide +kernel) dhCS_{mm} rfl {hcs} (by decide +kernel)\n')
    P.append('end Cx\n\nend TDLean.Constructive\n')
    open(OUTDIR + f'/{name}.lean', 'w').write('\n'.join(P))
print('chunks', NCH, file=sys.stderr)


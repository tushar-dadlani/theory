"""Adaptive blocks for the generation-4 checker CxPhiFk (exact mirror mirror_f.py).
usage: gen_f.py cert.json eps out.json [K0] [BL] [Tlim]
cert.json (lp5 output, rationalised by mkcert_f.py): {a, T, K, P, exp: [[beta, c]], pairs: [[beta, omega, c]], pr, eps}"""
import sys, json, math, time
sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g4'); sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g3')
from mirror_f import *
from gen3 import mkG

LL = 762123384785; LH = 762123384786; KL = 1077805226963; KH = 1077805226968   # wpLL, wpLH, wpKL, wpKH (den 2^40)

def mkDF(cj, eps):
    d = D(); d.a = F(cj['a']); d.K = int(cj['K']); d.P = 40; T = F(cj['T']); P = d.P
    d.M = 1; d.NT = 2; d.eT = tm(F(1), 2)
    d.Mp = math.ceil(float(2 * d.a * T)) + 1
    ea = math.exp(float(d.a)); d.eL = F(math.floor(ea * 1e8) - 2, 10 ** 8); d.eH = F(math.ceil(ea * 1e8) + 2, 10 ** 8)
    lpiU = F(114473, 100000); gU = F(57721566490153291, 10 ** 17)
    d.c0L = -lpiU - gU - F(3, 4) * invSucc(d.K)
    d.L = [(-F(b), math.ceil(1 / F(b)), max(1, math.ceil(F(b))), F(c)) for b, c in cj['exp']]
    Y = [(F(w), -F(b), math.ceil(1 / F(b)), max(1, math.ceil(max(F(b), F(w)))), F(c)) for b, w, c in cj['pairs']]
    d.eps = F(eps)
    f = FP(); f.pr = bool(cj['pr'])
    f.eL = math.floor(d.eL * 2 ** P); f.eH = math.ceil(d.eH * 2 ** P)
    f.c0 = math.floor(d.c0L * 2 ** (2 * P)); f.ep = math.ceil(d.eps * 2 ** (2 * P))
    if f.pr: f.kL, f.kH, f.pa, f.dl = KL, KH, F(LL, 2 ** (P + 1)), LH - LL
    else: f.kL, f.kH, f.pa, f.dl = 0, 0, F(0), 0
    return d, Y, T, f

if __name__ == '__main__':
    cj = json.load(open(sys.argv[1])); eps = sys.argv[2]; out = sys.argv[3]
    K0 = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    BL = int(sys.argv[5]) if len(sys.argv) > 5 else 30
    Tlim = F(sys.argv[6]) if len(sys.argv) > 6 else None
    d, Y, T, f = mkDF(cj, eps); g = mkG(K0); P = d.P; S = 2 ** P
    k = 2 ** 20 - 1; dk = 2 ** (P - 19)
    de = copy.copy(d); de.eps = d.eps + F(f.kH, S)          # fkDe: margin eps + kappa_H near 0 and in the tail
    t0 = time.time()
    o0 = chk03(de, Y, k); print('chk0', o0[0], float(o0[1]) if o0[1] is not None else None, flush=True)
    ot = tail3(de, Y, T); print('tail', ot[0], float(ot[1]) if ot[1] is not None else None, flush=True)
    if not (o0[0] and ot[0]): sys.exit(1)
    Tm = math.ceil(T * S); Tend = math.ceil(Tlim * S) if Tlim else Tm
    x = 0; blocks = []; nint = 0; nchk = 0
    L = S // 16; w = S // 64; Lmax = math.floor(F(g.MR) / (d.a + d.a) * S)
    while x < Tend:
        xb = x
        while True:
            E = min(xb + L, Tend); xe = E + dk
            b = fkBlkData(d, g, f, xb, xe)
            pts = []; xx = xb; ww = w; failed = False
            while xx < E and len(pts) < BL:
                while True:
                    x1 = min(xx + ww, E)
                    o, lb = fkChkI(d, g, f, Y, b, xb, xx, x1 + dk); nchk += 1
                    if o: break
                    ww //= 2
                    if ww < 2 ** (P - 22): failed = True; break
                if failed: break
                pts.append(x1); xx = x1; ww = min(ww * 2, S // 2)
            if failed and not pts:
                if L <= 2 ** (P - 16): print('FAIL at', xb / S); sys.exit(1)
                L //= 4; continue
            break
        blocks.append((xb, b, pts)); x = pts[-1]; nint += len(pts); w = ww
        L = min(Lmax, max(2 ** (P - 12), (x - xb) * 2)) if x > xb else L
        if len(blocks) % 10 == 0:
            print('x %.5f blocks %d intervals %d checks %d L %.4f t %d' % (x / S, len(blocks), nint, nchk, L / S, round(time.time() - t0)), flush=True)
    print('DONE blocks', len(blocks), 'intervals', nint, 'checks', nchk, 'time', round(time.time() - t0), 'end', x / S, flush=True)
    json.dump({'cert': cj, 'eps': str(eps), 'K0': K0, 'NR': g.NR, 'MR': g.MR, 'Mp': d.Mp, 'eL': str(d.eL), 'eH': str(d.eH),
               'f': {'eL': f.eL, 'eH': f.eH, 'c0': f.c0, 'ep': f.ep, 'pr': f.pr, 'kL': f.kL, 'kH': f.kH, 'pa': str(f.pa), 'dl': f.dl},
               'blocks': [[xb, [b[0], [str(v) for v in b[1]], [str(v) for v in b[2]], b[3], b[4]], pts] for xb, b, pts in blocks]},
              open(out, 'w'))

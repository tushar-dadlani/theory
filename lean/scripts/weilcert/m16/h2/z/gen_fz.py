"""Adaptive blocks for the mean-zero checker Cx.CxOddFk (exact mirror mirror_fz.py).
usage: gen_fz.py cert.json eps out.json [K0] [BL] [u0num/u0den]
cert.json from mkcert_fz.py. The cover has a breakpoint y = u0 - dk, so the interval [x, u0] is in the near regime and
all later intervals start at x >= u1 = u0 - dk (far regime)."""
import sys, json, math, time, copy
sys.path.insert(0, '/home/dev/pureport/port308/weil/m16/h2/z'); sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g4')
sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g3')
from mirror_fz import *
from gen_f import mkDF
from gen3 import mkG

if __name__ == '__main__':
    cj = json.load(open(sys.argv[1])); eps = sys.argv[2]; out = sys.argv[3]
    K0 = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    BL = int(sys.argv[5]) if len(sys.argv) > 5 else 30
    U0 = F(sys.argv[6]) if len(sys.argv) > 6 else F(1, 4)
    d, Y, T, f = mkDF(cj, eps); g = mkG(K0); P = d.P; S = 2 ** P
    k = 2 ** 20 - 1; dk = 2 ** (P - 19)
    O = OZ(); O.c = int(F(cj['c_odd']) * S); assert F(O.c, S) == F(cj['c_odd'])
    O.u0 = int(U0 * S); O.u1 = O.u0 - dk; O.mw = math.ceil(F(S, O.u1))
    O.s0 = rdn(P, fzS0(d, O, k)); assert fzS0OK(d, O, k), 's0'
    Tm = math.ceil(T * S); O.Tt = math.floor(F(Tm, S)) - 1
    assert fzOK(d, O)
    c0 = F(O.c, S)
    dn = copy.copy(d); dn.eps = d.eps + F(f.kH, S) - O.s0
    dt = copy.copy(d); dt.eps = d.eps + F(f.kH, S) + abs(c0) * invSucc(O.Tt)
    t0 = time.time()
    o0 = chk03(dn, Y, k); print('chk0', o0[0], float(o0[1]) if o0[1] is not None else None, 's0', float(O.s0), flush=True)
    ot = tail3(dt, Y, T); print('tail', ot[0], float(ot[1]) if ot[1] is not None else None, flush=True)
    if not (o0[0] and ot[0]): sys.exit(1)
    x = 0; blocks = []; nint = 0; nchk = 0; Tend = Tm
    yb = O.u0 - dk                     # the forced breakpoint
    L = S // 16; w = S // 64; Lmax = math.floor(F(g.MR) / (d.a + d.a) * S)
    while x < Tend:
        xb = x
        while True:
            E = min(xb + L, Tend)
            if xb < yb: E = min(E, yb)
            xe = E + dk
            b = fkBlkData(d, g, f, xb, xe)
            pts = []; xx = xb; ww = w; failed = False
            while xx < E and len(pts) < BL:
                while True:
                    x1 = min(xx + ww, E)
                    o, lb = fkChkIZ(d, g, f, O, Y, b, xb, xx, x1 + dk); nchk += 1
                    if o: break
                    ww //= 2
                    if ww < 2 ** (P - 24): failed = True; break
                if failed: break
                pts.append(x1); xx = x1; ww = min(ww * 2, S // 2)
            if failed and not pts:
                if L <= 2 ** (P - 18): print('FAIL at', xb / S, flush=True); sys.exit(1)
                L //= 4; continue
            break
        blocks.append((xb, b, pts)); x = pts[-1]; nint += len(pts); w = ww
        L = min(Lmax, max(2 ** (P - 12), (x - xb) * 2)) if x > xb else L
        if len(blocks) % 20 == 0:
            print('x %.5f blocks %d intervals %d checks %d L %.4f t %d' % (x / S, len(blocks), nint, nchk, L / S, round(time.time() - t0)), flush=True)
    print('DONE blocks', len(blocks), 'intervals', nint, 'checks', nchk, 'time', round(time.time() - t0), 'end', x / S, flush=True)
    json.dump({'cert': cj, 'eps': str(eps), 'K0': K0, 'NR': g.NR, 'MR': g.MR, 'Mp': d.Mp, 'eL': str(d.eL), 'eH': str(d.eH),
               'f': {'eL': f.eL, 'eH': f.eH, 'c0': f.c0, 'ep': f.ep, 'pr': f.pr, 'kL': f.kL, 'kH': f.kH, 'pa': str(f.pa), 'dl': f.dl},
               'O': {'c': O.c, 'u0': O.u0, 'u1': O.u1, 'mw': O.mw, 's0': str(O.s0), 'Tt': O.Tt},
               'blocks': [[xb, [b[0], [str(v) for v in b[1]], [str(v) for v in b[2]], b[3], b[4]], pts] for xb, b, pts in blocks]},
              open(out, 'w'))

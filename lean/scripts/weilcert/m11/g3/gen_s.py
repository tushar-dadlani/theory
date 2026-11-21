"""Adaptive blocks for the slope checker CxPhiSlope (exact mirror mirror_s.py).
usage: gen_s.py cert.json eps out.json [K0] [BL] [Tlim] [x0start]"""
import sys, json, math, time, os
sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g3')
from mirror_s import *
from gen3 import mkD, mkG

if __name__ == '__main__':
    cj = json.load(open(sys.argv[1])); eps = sys.argv[2]; out = sys.argv[3]
    K0 = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    BL = int(sys.argv[5]) if len(sys.argv) > 5 else 30
    Tlim = F(sys.argv[6]) if len(sys.argv) > 6 and sys.argv[6] != '-' else None
    x = F(sys.argv[7]) if len(sys.argv) > 7 else F(0)
    d, Y, T = mkD(cj, eps); g = mkG(K0)
    k = 2 ** 20 - 1; dl = invSucc(k) + invSucc(k)
    Lmax = F(g.MR) / (d.a + d.a)
    print('Mp', d.Mp, 'pairs', len(Y), 'exp', len(d.L), flush=True)
    t0 = time.time()
    if x == 0 and Tlim is None:
        o0 = chk03(d, Y, k); print('chk0', o0[0], float(o0[1]) if o0[1] is not None else None, flush=True)
        ot = tail3(d, Y, T); print('tail', ot[0], float(ot[1]) if ot[1] is not None else None, flush=True)
        if not (o0[0] and ot[0]): sys.exit(1)
    blocks = []; nint = 0; Tend = Tlim if Tlim else T; nchk = 0
    L = F(1, 16); w = F(1, 64)
    while x < Tend:
        xb = x; assert pzBOK(d, xb)
        B = pzBlk(d, xb); tb, ok = wtLB(d, xb * xb, g.K0, d.K - g.K0); assert ok; tb = rdn(d.P, tb)
        while True:
            E = min(xb + L, Tend)
            xe = E + dl
            assert psFmOK(d.P, xb, xe, g.K0, d.K - g.K0)
            m = psFm(d.P, xb, xe, g.K0, d.K - g.K0)
            pts = []; xx = xb; ww = w; failed = False
            while xx < E and len(pts) < BL:
                while True:
                    x1 = min(xx + ww, E)
                    o, lb = psChkI(d, g, Y, B, xb, xe, tb, m, xx, x1 + dl); nchk += 1
                    if o: break
                    ww /= 2
                    if ww < F(1, 2 ** 22): failed = True; break
                if failed: break
                pts.append(x1); xx = x1; ww = min(ww * 2, F(1, 2))
            if failed and not pts:
                if L <= F(1, 2 ** 16): print('FAIL at', float(xb)); sys.exit(1)
                L /= 4; continue
            if failed or xx < E:
                # truncate the block at its last breakpoint (m only grows when x_e shrinks)
                pass
            break
        blocks.append((xb, xe, tb, m, B, pts)); x = pts[-1]; nint += len(pts); w = ww
        L = min(Lmax, max(F(1, 2 ** 12), (x - xb) * 2)) if (x - xb) > 0 else L
        if len(blocks) % 10 == 0:
            print('x %.5f blocks %d intervals %d checks %d L %.4f t %d' % (float(x), len(blocks), nint, nchk, float(L), round(time.time() - t0)), flush=True)
    print('DONE blocks', len(blocks), 'intervals', nint, 'checks', nchk, 'time', round(time.time() - t0), flush=True)
    json.dump({'cert': cj, 'eps': str(eps), 'K0': K0, 'NR': g.NR, 'MR': g.MR, 'Mp': d.Mp, 'eL': str(d.eL), 'eH': str(d.eH),
               'blocks': [[str(xb), [str(p) for p in pts]] for xb, xe, tb, m, B, pts in blocks],
               'bdata': [[str(xe), str(tb), str(m), [str(v) for v in B]] for xb, xe, tb, m, B, pts in blocks]}, open(out, 'w'))

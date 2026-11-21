"""Adaptive blocks for the generation-3 checker CxPhiG3 (exact mirror mirror3.py).
usage: gen3.py cert.json eps out.json [K0] [BL] [Tlim]
cert.json: {a, T, K, exp: [[beta, c], ...], pairs: [[beta, omega, c], ...]} (strings or numbers, exact rationals)"""
import sys, json, math, time, os
sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g3')
from mirror3 import *

def mkD(cj, eps):
    d = D(); d.a = F(cj['a']); d.K = int(cj['K']); d.P = 40; T = F(cj['T'])
    d.M = 1; d.NT = 2; d.eT = tm(F(1), 2)
    d.Mp = math.ceil(float(2 * d.a * T)) + 1
    ea = math.exp(float(d.a)); d.eL = F(math.floor(ea * 1e8) - 2, 10 ** 8); d.eH = F(math.ceil(ea * 1e8) + 2, 10 ** 8)
    lpiU = F(114473, 100000); gU = F(57721566490153291, 10 ** 17)
    d.c0L = -lpiU - gU - F(3, 4) * invSucc(d.K)
    d.L = []
    for b, c in cj['exp']:
        b = F(b); d.L.append((-b, math.ceil(1 / b), max(1, math.ceil(b)), F(c)))
    Y = []
    for b, w, c in cj['pairs']:
        b = F(b); w = F(w); Y.append((w, -b, math.ceil(1 / b), max(1, math.ceil(max(b, w))), F(c)))
    d.eps = F(eps)
    return d, Y, T

def mkG(K0):
    g = G(); g.K0 = K0; g.NR = int(os.environ.get('NR', '14')); g.MR = 1; g.eR = F(1, 2 ** 36); g.PB = 0
    assert tm(F(g.MR), g.NR) <= g.eR
    return g

if __name__ == '__main__':
    cj = json.load(open(sys.argv[1])); eps = sys.argv[2]; out = sys.argv[3]
    K0 = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    BL = int(sys.argv[5]) if len(sys.argv) > 5 else 40
    Tlim = F(sys.argv[6]) if len(sys.argv) > 6 else None
    x = F(sys.argv[7]) if len(sys.argv) > 7 else F(0)
    d, Y, T = mkD(cj, eps); g = mkG(K0)
    k = 2 ** 20 - 1; dl = invSucc(k) + invSucc(k)
    print('Mp', d.Mp, 'pairs', len(Y), 'exp', len(d.L), flush=True)
    t0 = time.time()
    if x == 0:
        o0 = chk03(d, Y, k); print('chk0', o0[0], float(o0[1]) if o0[1] is not None else None, flush=True)
        ot = tail3(d, Y, T); print('tail', ot[0], float(ot[1]) if ot[1] is not None else None, flush=True)
        if not (o0[0] and ot[0]): sys.exit(1)
    blocks = []; w = F(1, 64); nint = 0; Tend = Tlim if Tlim else T; nchk = 0
    while x < Tend:
        xb = x
        assert pzBOK(d, xb)
        B = pzBlk(d, xb); tb, ok = wtLB(d, xb * xb, g.K0, d.K - g.K0); assert ok
        blk_pts = []
        while x < Tend and len(blk_pts) < BL:
            while True:
                x1 = min(x + w, Tend)
                if (d.a + d.a) * (x - xb) > g.MR: x1 = None; break
                o, lb = chkI3(d, g, Y, B, xb, tb, x, x1 + dl); nchk += 1
                if o: break
                w /= 2
                if w < F(1, 2 ** 24):
                    if blk_pts: x1 = None; break
                    print('FAIL at', float(x)); sys.exit(1)
            if x1 is None: break
            blk_pts.append(x1); x = x1; nint += 1
            w = min(w * 2, F(1, 2))
        if not blk_pts: print('empty block at', float(x)); sys.exit(1)
        blocks.append((xb, blk_pts))
        if len(blocks) % 20 == 0:
            print('x', float(x), 'blocks', len(blocks), 'intervals', nint, 'checks', nchk, 't', round(time.time() - t0), flush=True)
    print('DONE blocks', len(blocks), 'intervals', nint, 'time', round(time.time() - t0), flush=True)
    json.dump({'cert': cj, 'eps': str(eps), 'K0': K0, 'NR': g.NR, 'MR': g.MR, 'Mp': d.Mp, 'eL': str(d.eL), 'eH': str(d.eH),
               'blocks': [[str(xb), [str(p) for p in pts]] for xb, pts in blocks]}, open(out, 'w'))

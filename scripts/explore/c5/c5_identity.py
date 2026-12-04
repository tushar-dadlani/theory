r"""C5 (docs/c5_scoping.md): exact check, modulo split primes, of the derivation

    Hecke form  ->  chi_pi / chi_pibar split  ->  distribution relations over E[pi], E[pibar]
                ->  mu4-orbit sums  ->   p * S_p = (1+i)^7 * z,

for primes p = 1 (mod 8) (and diagnostics for other p = 1 (mod 4)).

Coordinates.  p = pi*pibar, pi = a0 + b0 i primary.  beta in O/p  <->  (x, y) = (beta mod pi, beta mod pibar)
in F_p^2 (probe_modl.Labels), e(x, y) := E(u2 + [beta] P0), P0 an O-generator of E[p].  Then
   N(beta) = x*y (mod p),   E[pibar] = {x = 0},  E[pi] = {y = 0},
   pibar <-> (c, 0),  pi <-> (0, c),  c = 2*a0 mod p,
   [i] acts as sigma(x, y) = (r x, -r y), r = i mod pi.

Identities checked (each exactly in F_l, both embeddings i -> +-sqrt(-1), several l):
 (HF)   S_p = ((1-i) tau / p) * sum_{x,y != 0} leg(x) leg(y) e(x,y),  tau = sum_a leg(a) zeta^a,
        zeta = e_p(P0,[i]P0)^8 (Weil pairing, the convention of hecke/cusp_modl.py).
 (Dpb)  sum_y e(x, y) = pibar * e(c x, 0)       for every x       (distribution over E[pibar])
 (Dp)   sum_x e(x, y) = pi    * e(0, c y)       for every y       (distribution over E[pi])
 (ORB)  e(v) + e(sv) + e(s^2 v) + e(s^3 v) = 2 w(v),  w = (1+i)(X^2-1)/(X^2+1),  X = x([beta]P0)
 (WSQ)  w^2 = - x((1+i)W) / x(2W)        (group law, not the formula)
 (CHI)  leg(r) = 1 (p = 1 mod 8), leg(c) = 1, pi = 1 (mod 4)
 (SPL)  T(chi chi') = 4 s_H - T(1) - T(chi) - T(chi'),  T(1) = (pi-1)(pibar-1) e(0,0),
        T(chi) = (pibar leg(c) - 1) U_pi,  T(chi') = (pi leg(c) - 1) U_pibar
 (C5)   p S_p = (1+i)^7 z,   z = tau * W,
        W = W_H - (pi-1)(pibar-1)(1+i)/16 - ((pibar-1)/4) W_pi - ((pi-1)/4) W_pibar,
        W_H = sum_{mu4-orbits O in H} w_O,  W_pi = sum_{orbits in E[pi]\0} leg(x) w_O,  W_pibar likewise,
        H = {leg x = leg y = 1}.
 For p = 5 (mod 8) the script reports which of (CHI) fail and the 2-adic valuations of S_p.

usage: python3 c5_identity.py P1 [P2 ...] [--nl K]      (default K = 2 split primes per p)
       python3 c5_identity.py --range LO HI [--mod8 R] [--nl K]
example: python3 c5_identity.py 17 41 73 89 97 113 137 193 233
"""
import sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'l4'))
sys.path.insert(0, os.path.join(HERE, '..', 'hecke'))
from probe_modl import (Torsion, Labels, split_primes, ec_add, ec_mul, ec_i, primary, isprime, v2int)
from cusp_modl import kap, weil


def leg(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1)//2, p) == 1 else -1


def S_exact(p):
    """Birch sum S_p = sum_{0<a<p} (a/p) kappa(4a/p) as a Gaussian integer (x, y)."""
    sx = sy = 0
    for a in range(1, p):
        k = kap(4*a, p); s = leg(a, p); sx += s*k[0]; sy += s*k[1]
    return sx, sy


class C5Data:
    """All e(x,y), X(x,y), w(x,y) for one split prime and one embedding."""
    def __init__(self, p, lrec, sgn):
        self.p = p
        T = Torsion(p, lrec, sgn); self.T = T; l = T.l; self.l = l; r = T.r; self.r = r
        lab = Labels(p); self.lab = lab
        self.a0, self.b0 = primary(p)
        inv = lambda u: pow(u % l, -1, l)
        self.e = {}; self.X = {}; self.w = {}; self.pt = {}
        for x in range(p):
            for y in range(p):
                if x == 0 and y == 0:
                    self.e[(0, 0)] = T.Eu2; continue
                a, b = lab.gauss(x, y)
                W, _ = T.Ew(a, b)
                self.pt[(x, y)] = (a, b, W)
                self.e[(x, y)] = T.e_full(a, b)
                X = W[0]; self.X[(x, y)] = X
                self.w[(x, y)] = (1 + r) * (X*X - 1) * inv(X*X + 1) % l
        self.c = 2*self.a0 % p
        # Weil pairing zeta = e_p(P0,[i]P0)^8
        self.zeta = pow(weil(T.P0, ec_i(T.P0, r, l), p, l), 8, l)
        self.tau = sum(leg(a, p) * pow(self.zeta, a, l) for a in range(1, p)) % l

    def gi(self, u, v):
        """Gaussian integer u + v i in F_l."""
        return (u + v*self.r) % self.l


def check_prime(p, nl=2, verbose=True):
    a0, b0 = primary(p); pr = {}
    Sx, Sy = S_exact(p)
    lab = Labels(p); rp = lab.rp; c = 2*a0 % p
    # (CHI) facts (pure arithmetic)
    pr['leg(r)'] = leg(rp, p); pr['leg(c)'] = leg(c, p)
    # primary pi = 1 mod (2+2i); is it = 1 mod 4 (after possibly multiplying by -1? no: -1 is not = 1 mod 2+2i)
    pr['pi=1(4)'] = ((a0 - 1) % 4 == 0 and b0 % 4 == 0)
    ok = {k: True for k in ['HF', 'Dpb', 'Dp', 'ORB', 'WSQ', 'SPL', 'C5']}
    zeta_ok = True
    for lrec in split_primes(p, nl, seed=11):
        for sgn in (1, -1):
            D = C5Data(p, lrec, sgn); l = D.l; r = D.r; e = D.e; w = D.w
            inv = lambda u: pow(u % l, -1, l)
            G = D.gi
            pi_, pib = G(a0, b0), G(a0, -b0)
            Sl = G(Sx, Sy)
            # (HF) Hecke form
            Tcc = sum(leg(x, p)*leg(y, p)*e[(x, y)] for x in range(1, p) for y in range(1, p)) % l
            hf = (1 - r) * D.tau * inv(p) * Tcc % l
            if hf != Sl:
                ok['HF'] = False
                # brute force zeta: is there any zeta making HF true?
                zeta_ok = False
            # (Dpb), (Dp)
            for x in range(p):
                if sum(e[(x, y)] for y in range(p)) % l != pib * e[(c*x % p, 0)] % l: ok['Dpb'] = False
            for y in range(p):
                if sum(e[(x, y)] for x in range(p)) % l != pi_ * e[(0, c*y % p)] % l: ok['Dp'] = False
            # (ORB) and (WSQ)
            sig = lambda v: (rp*v[0] % p, (-rp*v[1]) % p)
            for v in w:
                v1 = sig(v); v2 = sig(v1); v3 = sig(v2)
                if (e[v] + e[v1] + e[v2] + e[v3]) % l != 2*w[v] % l: ok['ORB'] = False
                if not (w[v1] == w[v] and w[v2] == w[v] and w[v3] == w[v]): ok['ORB'] = False
                a, b, Wp = D.pt[v]
                WM = ec_add(Wp, ec_i(Wp, r, l), l)        # (1+i)W
                W2 = ec_add(Wp, Wp, l)
                if w[v]*w[v] % l != (-WM[0]) * inv(W2[0]) % l: ok['WSQ'] = False
            # (SPL)
            lc = leg(c, p)
            T1 = sum(e[(x, y)] for x in range(1, p) for y in range(1, p)) % l
            Tc = sum(leg(x, p)*e[(x, y)] for x in range(1, p) for y in range(1, p)) % l
            Tcb = sum(leg(y, p)*e[(x, y)] for x in range(1, p) for y in range(1, p)) % l
            sH = sum(e[(x, y)] for x in range(1, p) for y in range(1, p) if leg(x, p) == 1 and leg(y, p) == 1) % l
            Upi = sum(leg(x, p)*e[(x, 0)] for x in range(1, p)) % l
            Upb = sum(leg(y, p)*e[(0, y)] for y in range(1, p)) % l
            if (4*sH - T1 - Tc - Tcb - Tcc) % l: ok['SPL'] = False
            if T1 != (pi_ - 1)*(pib - 1)*e[(0, 0)] % l: ok['SPL'] = False
            if Tc != (pib*lc - 1)*Upi % l: ok['SPL'] = False
            if Tcb != (pi_*lc - 1)*Upb % l: ok['SPL'] = False
            # (C5) final shape, with orbit sums of w (w constant on orbits: sum over all / 4)
            q4 = inv(4)
            WH = sum(w[(x, y)] for x in range(1, p) for y in range(1, p) if leg(x, p) == 1 and leg(y, p) == 1) * q4 % l
            Wpi = sum(leg(x, p)*w[(x, 0)] for x in range(1, p)) * q4 % l
            Wpb = sum(leg(y, p)*w[(0, y)] for y in range(1, p)) * q4 % l
            if p % 8 == 1:
                A1, B1 = a0 - 1, b0                    # pi - 1 ; (pi-1)/4 exact in Z[i]
                assert A1 % 4 == 0 and B1 % 4 == 0
                nrm = (A1*A1 + B1*B1) // 16           # (pi-1)(pibar-1)/16 = N(pi-1)/16
                Wv = (WH - nrm*(1 + r) - G(A1//4, -B1//4)*Wpi - G(A1//4, B1//4)*Wpb) % l
                z = D.tau * Wv % l
                if p * Sl % l != pow(1 + r, 7, l) * z % l: ok['C5'] = False
            else:
                ok['C5'] = None
    v2S = v2int(Sx) if Sy == 0 else None
    res = dict(p=p, p8=p % 8, S=(Sx, Sy), v2S=v2S, pi=(a0, b0), ord_pi_minus_1=None, **pr)
    A1, B1 = a0 - 1, b0
    res['ord(pi-1)'] = (v2int(A1*A1 + B1*B1)) / 2
    res.update(ok)
    return res


if __name__ == '__main__':
    args = sys.argv[1:]
    if not args: print(__doc__.split('usage:')[1].strip()); sys.exit(1)
    nl = 2
    if '--nl' in args:
        k = args.index('--nl'); nl = int(args[k + 1]); del args[k:k + 2]
    if args[0] == '--range':
        lo, hi = int(args[1]), int(args[2]); r8 = int(args[4]) if len(args) > 4 else None
        ps = [q for q in range(lo, hi) if isprime(q) and q % 4 == 1 and (r8 is None or q % 8 == r8)]
    else:
        ps = [int(a) for a in args]
    bad = 0
    for p in ps:
        R = check_prime(p, nl)
        keys = ['HF', 'Dpb', 'Dp', 'ORB', 'WSQ', 'SPL', 'C5']
        flags = ' '.join('%s=%s' % (k, {True: 'ok', False: 'FAIL', None: '-'}[R[k]]) for k in keys)
        print('p=%d (mod 8: %d) S_p=%s v2(S_p)=%s pi=%s ord2(pi-1)=%s leg(r)=%d leg(c)=%d pi=1(4):%s | %s'
              % (p, R['p8'], R['S'][0] if R['S'][1] == 0 else R['S'], R['v2S'], R['pi'], R['ord(pi-1)'],
                 R['leg(r)'], R['leg(c)'], R['pi=1(4)'], flags), flush=True)
        if p % 8 == 1 and not all(R[k] for k in keys): bad += 1
    print('checked %d primes, failures (p = 1 mod 8) %d' % (len(ps), bad))

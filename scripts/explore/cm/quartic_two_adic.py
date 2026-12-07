import sys, cmath, itertools
sys.path.insert(0, '.')
from quartic_gauss import chi2, chiM1, gmul, IU
def cx(z): return complex(z[0], z[1])
def Lam2(e, a, om, x, y):
    if (x + y) % 2 == 0: return 0
    # find k with i^{-k} alpha primary : alpha = u alpha', u = i^k
    for k in range(4):
        u = IU[k]; uinv = (u[0], -u[1])
        ap = gmul(uinv, (x, y))
        if ap[1] % 2 == 0 and (ap[0] + ap[1]) % 4 == 1:
            T = (1, 0)
            for _ in range(a): T = gmul(T, chiM1(*ap))
            for _ in range(e): T = gmul(T, chi2(*ap))
            return cx(T).conjugate() * cx(uinv) * (om ** k)
    raise
def L2hat(e, a, om, g):
    s = 0
    for x in range(8):
        for y in range(8):
            v = Lam2(e, a, om, x, y)
            if v: s += v * cmath.exp(2j * cmath.pi * (x * g[0] + y * g[1]) / 8)
    return s
res = {}
for e, a, om, rp, W1 in itertools.product(range(4), range(2), (1, -1), (1, 3, 5, 7), (1, 1j, -1, -1j)):
    found = []
    for j in range(0, 7):
        hb = (1 - 1j) ** j
        W = W1 ** j
        ok = True; eps = None
        # support check
        for x in range(8):
            for y in range(8):
                b = complex(x, y)
                # is b in (1+i)^j Z[i] ?  b / (1-i)^j gaussian integer
                q = b / hb
                inid = abs(q.real - round(q.real)) < 1e-9 and abs(q.imag - round(q.imag)) < 1e-9
                val = L2hat(e, a, om, (rp * x % 8, rp * y % 8))
                if not inid and abs(val) > 1e-6: ok = False
        if not ok: continue
        for x in range(8):
            for y in range(8):
                d = complex(x, -y)  # delta-bar
                bt = hb * d
                g = (round(bt.real) * rp % 8, round(bt.imag) * rp % 8)
                lhs = hb * L2hat(e, a, om, g) * W * om
                rhs = Lam2(e, a, om, x, y)
                rhs = rhs.conjugate() if rhs else 0
                K = 2 ** j
                if abs(rhs) < 1e-9:
                    if abs(lhs) > 1e-6: ok = False
                else:
                    c = lhs / (8j * K * rhs)
                    if eps is None: eps = c
                    elif abs(c - eps) > 1e-6: ok = False
        if ok and eps is not None:
            found.append((j, complex(round(eps.real, 4), round(eps.imag, 4))))
    res[(e, a, om, rp, W1)] = found
    print(e, a, om, rp, W1, found)

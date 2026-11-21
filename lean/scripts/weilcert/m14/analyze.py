# tables for move14_plan.md: lambda_n (route B), route A comparison and BL split, asymptotics, zero-sum route
import json, glob, sys, mpmath
from mpmath import mp, mpf
mp.dps = 50
B = json.load(open('b1000_100.json')); lamB = [mpf(x) for x in B['lam']]
N = len(lamB)
g = mp.euler; c = (g - 1 - mp.log(2 * mp.pi)) / 2
asym = lambda n: n * mp.log(n) / 2 + c * n
A = {}
for f in sorted(glob.glob('a[14]*_*.json')):
    A[f] = json.load(open(f))
out = {}
def zeros():
    zs = {}
    for f in glob.glob('z_*.txt') + glob.glob('y_*.txt'):
        for line in open(f):
            p = line.split()
            if len(p) == 2: zs[int(p[0])] = mpf(p[1])
    K = 0
    while K + 1 in zs: K += 1
    return [zs[k] for k in range(1, K + 1)]
Z = zeros(); T = Z[-1] if Z else 0
print("contiguous zeros:", len(Z), "T =", mpmath.nstr(T, 8))
def zsum(n):
    s = mpf(0)
    for gm in Z:
        r = mpf(1) / 2 + 1j * gm
        s += 2 * (1 - (1 - 1 / r) ** n).real
    return s
def tail(n):
    # smooth Riemann-von Mangoldt density, both conjugates
    f = lambda t: 2 * (1 - ((1 - 1 / (mpf(1) / 2 + 1j * t)) ** n).real) * mp.log(t / (2 * mp.pi)) / (2 * mp.pi)
    return mp.quad(f, [T, 2 * T, 10 * T, 100 * T, mp.inf])
mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
if mode in ('all', 'table'):
    print("| n | lambda_n | (n/2)log n + c n | diff | lambda_n / asym |")
    for n in (1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 75, 100, 150, 200, 300, 400, 500, 600, 700, 800, 900, 1000):
        L = lamB[n - 1]
        print("| %d | %s | %s | %s | %s |" % (n, mpmath.nstr(L, 15), mpmath.nstr(asym(n), 8), mpmath.nstr(L - asym(n), 6), mpmath.nstr(L / asym(n), 5) if asym(n) > 0 else '-'))
    mn = min(range(N), key=lambda i: lamB[i] / (i + 1))
    print("min lambda_n/n at n=%d: %s" % (mn + 1, mpmath.nstr(lamB[mn] / (mn + 1), 6)))
    d = [lamB[i] - asym(i + 1) for i in range(N)]
    print("diff range n>=10:", mpmath.nstr(min(d[9:]), 6), mpmath.nstr(max(d[9:]), 6))
    print("all positive:", all(x > 0 for x in lamB))
if mode in ('all', 'A'):
    for f, a in A.items():
        la = [mpf(x) for x in a['lam']]
        err = max(abs(la[i] - lamB[i]) for i in range(len(la)))
        print(f, "max |A-B| n<=%d:" % len(la), mpmath.nstr(err, 3))
    a = A[sorted(A)[-1]]
    print("| n | lambda_n | arch = S_inf+1-(n/2)(g+log pi+2log2) | prime part -S_f | arch/lambda |")
    for n in (1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20, 30, 50, 100, 200, 300, 400):
        if n > len(a['lam']): break
        print("| %d | %s | %s | %s | %s |" % (n, mpmath.nstr(mpf(a['lam'][n-1]), 10), mpmath.nstr(mpf(a['arch'][n-1]), 10),
              mpmath.nstr(-mpf(a['Sf'][n-1]), 10), mpmath.nstr(mpf(a['arch'][n-1]) / mpf(a['lam'][n-1]), 6)))
    sf = [mpf(x) for x in a['Sf']]
    print("max |S_f| n<=%d: %s at n=%d" % (len(sf), mpmath.nstr(max(abs(x) for x in sf), 6), 1 + max(range(len(sf)), key=lambda i: abs(sf[i]))))
    neg = [i + 1 for i in range(len(sf)) if mpf(a['arch'][i]) < 0]
    print("arch negative at n:", neg[:20], "count", len(neg))
    negl = [i + 1 for i in range(len(sf)) if -sf[i] < 0]
    print("prime part negative at n (first 30):", negl[:30], "count", len(negl))
if mode in ('all', 'Z') and Z:
    print("| n | lambda_n | zero sum (K zeros) | smooth tail | sum+tail | rel err |")
    for n in (1, 2, 5, 10, 20, 50, 100, 200, 500, 1000):
        s = zsum(n); t = tail(n); L = lamB[n - 1]
        print("| %d | %s | %s | %s | %s | %s |" % (n, mpmath.nstr(L, 10), mpmath.nstr(s, 10), mpmath.nstr(t, 6), mpmath.nstr(s + t, 10), mpmath.nstr((s + t - L) / L, 3)))

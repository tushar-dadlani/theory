# archimedean part A(n) = 1 - (n/2)(gamma + log pi + 2 log 2) + sum_{j=2}^n (-1)^j C(n,j)(1-2^-j) zeta(j)
# and prime part P(n) = lambda_n - A(n) (= -S_f(n) of Bombieri-Lagarias), lambda_n from route B
import json, mpmath
from mpmath import mp, mpf
mp.dps = 420; N = 1000
zt = [0, 0] + [(1 - mpf(2) ** (-j)) * mp.zeta(j) for j in range(2, N + 1)]
cst = (mp.euler + mp.log(mp.pi) + 2 * mp.log(2)) / 2
lam = [mpf(x) for x in json.load(open('b1000_100.json'))['lam']]
A, P = [], []
for n in range(1, N + 1):
    c = mpf(1); s = mpf(0)
    for j in range(1, n + 1):
        c = c * (n - j + 1) / j
        if j >= 2: s += (-1) ** j * c * zt[j]
    a = s + 1 - n * cst; A.append(a); P.append(lam[n - 1] - a)
json.dump({"arch": [mpmath.nstr(x, 25) for x in A], "prime": [mpmath.nstr(x, 25) for x in P]}, open('split1000.json', 'w'))
neg = [n + 1 for n in range(N) if P[n] < 0]
print("prime part negative at", len(neg), "n; first:", neg[:15])
print("min/max prime part:", mpmath.nstr(min(P), 6), mpmath.nstr(max(P), 6))
for n in (100, 200, 300, 400, 500, 600, 700, 800, 900, 1000):
    print(n, mpmath.nstr(lam[n-1], 10), mpmath.nstr(A[n-1], 10), mpmath.nstr(P[n-1], 6))

"""A3 at p = 5: can Lambda(1) of x^3 + y^3 = 5 be certified from the repo's continuation
`SXT.LamX k` (k = -169, minimal model y^2 + y = x^3 - 169, conductor 675) without the FE?

LamX k w = I_c(w) + sum_{k,l<N} kappa_{kl} I^{(q)}_{c'_{kl}}(2 - w)   (BSDSMellin.LamS)
         = (2M/B)^w Gamma(w) sum_n 2 a_n n^{-w}                        (Re w > 3)
with D = 16(4k+1) = -10800, M = 18|D|, N = 8M, p = 2M, q = 3M, B = e^{lB} = pi / 2^{3/2}.

At w = 1: I_c(1) = sum_n c_n (p/(nB)) e^{-nB/p},  c_n = 2 a_n.
The dual coefficients d(m) = KcS * sum_{3a^2+b^2=m} a * Uhat(a mod N, b mod N), where Uhat is a
2D DFT of the weight table TG over (Z/N)^2 (N^2 ~ 2.4e12 entries).

Run: python3 scripts/explore/cubesum/cube5_split.py
"""
from math import exp, pi, sqrt, log

K = -169
D = 16 * (4 * K + 1)
M = 18 * abs(D)
N = 8 * M
P, Q = 2 * M, 3 * M
B = pi / 2 ** 1.5
COND = 675


def ap(p):
    # y^2 + y = x^3 + K over F_p: #E = p + 1 - a_p
    cnt = 1
    sq = {}
    for y in range(p):
        v = (y * y + y) % p
        sq[v] = sq.get(v, 0) + 1
    for x in range(p):
        cnt += sq.get((x * x * x + K) % p, 0)
    return p + 1 - cnt


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def an_table(H):
    a = [0] * (H + 1)
    a[1] = 1
    for p in primes(H):
        bad = COND % p == 0
        app = ap(p)
        # prime powers
        pk = [1, app]
        while p ** len(pk) <= H:
            pk.append(app * pk[-1] - (0 if bad else p) * pk[-2])
        # multiplicative fill
        newa = a[:]
        for m in range(1, H + 1):
            if a[m] == 0 or m % p == 0:
                continue
            e, pe = 1, p
            while m * pe <= H:
                newa[m * pe] = a[m] * pk[e]
                e += 1
                pe *= p
        a = newa
    return a


def main():
    H = 3000
    a = an_table(H)
    print("a_n (n<=20):", a[1:21])
    L1 = 2 * sum(a[n] / n * exp(-2 * pi * n / sqrt(COND)) for n in range(1, H + 1))
    print(f"L(E_5,1) = {L1:.6f}   (scoping doc: 1.03314)")
    head = next(m for m in range(1, H) if
                sum(2 * abs(a[n]) / n * exp(-2 * pi * n / sqrt(COND)) for n in range(m + 1, H + 1)) < L1 / 2)
    print(f"self-dual split (needs FE): head {head} terms for tail < L(1)/2")
    print(f"D = {D}, M = {M}, N = {N} = 2^8 3^5 5^2, p = 2M = {P}, q = 3M = {Q}")
    lam1 = (P / B) * 2 * L1
    print(f"Lambda_k(1) = (2M/B) * 2 L(1) = {lam1:.4e}")
    x = B / P
    print(f"primal decay rate B/p = {x:.3e}; e-folding length p/B = {1 / x:.0f} terms")
    # crude primal head: |c_n| <= 4n  =>  tail <= 4 e^{-Hx}/x^2 (+ lower order); need < lam1/2
    Hx = log(4 / (x * x) / (lam1 / 2))
    print(f"primal head (|c_n|<=4n, tail < Lambda(1)/2): H ~ {Hx / x:.3e}")
    # with the true |a_n| ~ sqrt(n) d(n): still H x >= ~ log(sqrt(H)/x / lam1) + few
    Hx2 = 10.0
    print(f"  optimistic (H x = 10): H ~ {Hx2 / x:.3e}")
    # dual sparsity from the true FE: d(m) != 0 only for m in L Z, L = 192 M^2 / 675
    Ld = 192 * M * M / COND
    print(f"true-FE prediction: d(m) = 0 unless {Ld:.6e} | m; dual decay e^(-{Ld * B / Q:.0f} n)")
    # crude dual bound: |kappa_{kl}| <= |KcS| * |Uhat| <= (N / (8 M^2 sqrt 3)) * N^2
    kc = N / (8 * M * M * sqrt(3))
    dual = kc * N * N * 6 * (Q / B) ** 2
    print(f"crude dual bound (|Uhat| <= N^2): ~ {dual:.2e}  vs Lambda(1) = {lam1:.2e}")
    # smallest period from chiX_congr: 72|E| = 48600 = 8 * 6075
    M2 = 72 * abs(4 * K + 1) // 8
    x2 = B / (2 * M2)
    print(f"smaller modulus N' = 72|E| = {8 * M2}: p/B = {1 / x2:.0f}, primal head ~ {10 / x2:.2e},"
          f" Uhat over {(8 * M2) ** 2:.2e} entries each")


if __name__ == "__main__":
    main()

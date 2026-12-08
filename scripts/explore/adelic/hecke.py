"""Hecke characters of the sextic and quartic twists, their local components, local Gauss sums, and the
local-global assembly of conductor and root number (docs/adelic_scoping.md).

Curves:
* sextic  E_D : y^2 = x^3 + D   over Z[omega]  (D sixth-power-free after reduction);
* quartic E_D : y^2 = x^3 - D x over Z[i]      (D fourth-power-free after reduction).

The global finite character lambda.  For beta in O prime to the bad primes,

    lambda(beta) = psi((beta)) / beta  in mu_w,

with psi((pi)) at split primes from the classical formulas (Ireland-Rosen 18.3 / 18.5; cross-checked against
exact point counts by `check_ap`), psi((p)) = -p at inert p, and psi multiplicative on ideals. lambda is the
finite-adelic part of the Hecke character restricted to O: lambda(u beta) = conj(u) lambda(beta) for units u
(the `lamC_uW` rule), and sum_{beta in O} lambda(beta) beta q^{N beta} = w * theta.  It is the `lamC` of
BSDCubeTable (for the cube sums) and conj(chiD) on primary elements (BSDSChar / BSDQGauss4).

Local components (CRT): for a rational prime l with box modulus q_l = l^n,

    lambda_l(x) = lambda(x e_l + (1 - e_l)),   e_l = 1 mod q_l, 0 mod Q / q_l,

a character of (O/q_l)^x. Conductor exponents, the minimal box q_l, kappa_l = q_l / f_l, the local Gauss sum

    tau_l = (1/N kappa_l) sum_{x mod q_l} lambda_l(x) e(<x, kappa_l>/q_l)
          = sum_{x mod f_l} lambda_l(x) e(Tr(x / (delta f_l))),

and the local transform identity  L_l(gamma) = [kappa_l | gamma] N(kappa_l) conj lambda_l(gamma/kappa_l) tau_l.

Global assembly: Q = prod q_l, kappa = prod kappa_l, f = Q / kappa,

    L_Q(gamma) = [kappa | gamma] N(kappa) conj lambda(gamma/kappa) W,   W = prod_l tau_l lambda_l(f / f_l),
    N_E = |d_K| N(f).
"""
import os
import sys
from math import pi, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "cm"))
from cmring import Ring, factor_int, e  # noqa: E402
from ec import ap as ec_ap, fe_check, an_len_for, primes_upto, legendre  # noqa: E402

RW = Ring("w")
RI = Ring("i")


def reduce_D(kind, D):
    """Remove sixth (sextic) / fourth (quartic) powers."""
    k = 6 if kind == "sextic" else 4
    for p, ex in factor_int(abs(D)).items():
        while ex >= k:
            D //= p ** k
            ex -= k
    return D


class Curve:
    def __init__(self, kind, D):
        self.kind = kind
        self.D0 = D
        self.D = reduce_D(kind, D)
        self.R = RW if kind == "sextic" else RI
        self.model = (0, 0, 0, 0, self.D) if kind == "sextic" else (0, 0, 0, -self.D, 0)
        bad = set(factor_int(abs(self.D)))
        bad |= {2, 3} if kind == "sextic" else {2}
        self.bad = sorted(bad)
        self._psi = {}
        self._lam = {}

    def __repr__(self):
        return f"{self.kind}({self.D})"

    # ------------------------------------------------------------ psi at split primes
    def primary(self, x):
        R = self.R
        for u in R.units:
            a, b = R.mul(u, x)
            if self.kind == "sextic":
                if a % 3 == 2 and b % 3 == 0:          # = 2 mod 3 (Ireland-Rosen)
                    return (a, b)
            else:
                if b % 2 == 0 and (a + b) % 4 == 1:    # = 1 mod (2 + 2i)
                    return (a, b)
        raise ValueError(x)

    def symbol(self, a, P, p, m):
        """(a/P)_m as a unit, for a rational integer a."""
        t = pow(a % p, (p - 1) // m, p)
        for u in self.R.units:
            if self.R.divides(P, (u[0] - t, u[1])):
                return u
        raise ValueError((a, P, p, m))

    def psi_prime(self, p):
        """psi((pi)) for pi = R.prime_above(p), p split and good."""
        if p in self._psi:
            return self._psi[p]
        R = self.R
        P = self.primary(R.prime_above(p))
        if self.kind == "sextic":
            chi = self.symbol(4 * self.D, P, p, 6)
            v = R.mul(R.conj(chi), P)
            v = (-v[0], -v[1])
        else:
            chi = self.symbol(self.D, P, p, 4)
            v = R.mul(R.conj(chi), P)
        self._psi[p] = v
        return v

    def trace(self, x):
        return 2 * x[0] if self.R.name == "i" else 2 * x[0] - x[1]

    def ap_char(self, p):
        if p in self.bad:
            return None
        if self.R.split_type(p) == "inert":
            return 0
        return self.trace(self.psi_prime(p))

    def check_ap(self, pmax):
        """a_p from psi vs exact point counts, good p <= pmax. Returns the number of checks."""
        n = 0
        for p in primes_upto(pmax):
            if p in self.bad:
                continue
            A = ec_ap(self.model, p)
            assert A == self.ap_char(p), (self, p, A, self.ap_char(p))
            n += 1
        return n

    # ------------------------------------------------------------ lambda
    def psi_ideal(self, beta):
        R = self.R
        u, fac = R.factor(beta)
        v = (1, 0)
        for pe, ex, p, kind in fac:
            assert p not in self.bad, (beta, p)
            if kind == "inert":
                f = (-p, 0)
            else:
                f = self.psi_prime(p)
                if pe != R.prime_above(p):
                    f = R.conj(f)
            v = R.mul(v, R.pow(f, ex))
        return v

    def lam(self, beta):
        """lambda(beta) = psi((beta))/beta (a unit), beta prime to the bad primes."""
        if beta in self._lam:
            return self._lam[beta]
        R = self.R
        v = R.div(self.psi_ideal(beta), beta)
        assert R.is_unit(v), (beta, v)
        self._lam[beta] = v
        return v


# ---------------------------------------------------------------- local components

GEN = {2: 16, 3: 27}       # generous box moduli at 2 and 3 (conductor exponents are found, not assumed)


class Local:
    """The local datum at a rational prime l: lambda_l on O/q_l, conductor, kappa_l, tau_l."""

    def __init__(self, C, l, Qgen):
        R = C.R
        self.C, self.l, self.R = C, l, R
        qg = GEN.get(l, l)
        self.qg = qg
        rest = Qgen // qg
        el = rest * pow(rest, -1, qg) % Qgen          # = 1 mod qg, = 0 mod rest
        self.Qgen, self.el = Qgen, el
        self.tab = {}
        for a in range(qg):
            for b in range(qg):
                x = (a, b)
                if R.norm(x) % l == 0:
                    continue
                bt = R.sred((a * el + 1 - el, b * el), Qgen)
                self.tab[x] = C.lam(bt)
        self.kind = R.split_type(l)
        self._conductor()

    def val(self, x):
        """lambda_l(x) (0 on non-units), x any element."""
        return self.tab.get(self.R.red(x, self.qg), None)

    def trivial_on(self, mod):
        """lambda_l = 1 on all units x = 1 mod `mod` (mod | qg)."""
        R = self.R
        for x, v in self.tab.items():
            if v != (1, 0) and R.divides(mod, R.sub(x, (1, 0))):
                return False
        return True

    def _conductor(self):
        R, l = self.R, self.l
        if self.kind == "ramified":
            a = 0
            vp = R.varpi
            while not self.trivial_on(R.pow(vp, a)):
                a += 1
            self.exps = (a,)
            self.f = R.pow(vp, a)
            n = (a + 1) // 2
        elif self.kind == "inert":
            a = 0
            while not self.trivial_on((l ** a, 0)):
                a += 1
            self.exps = (a,)
            self.f = (l ** a, 0)
            n = a
        else:
            assert self.qg == l
            pi_ = R.prime_above(l)
            pb = R.conj(pi_)
            a = 0 if self.trivial_on(pb) else 1          # trivial on 1 + pibar: unramified at pi
            b = 0 if self.trivial_on(pi_) else 1
            self.exps = (a, b)
            self.f = R.mul(R.pow(pi_, a), R.pow(pb, b))
            n = max(a, b)
        self.n = n
        self.q = l ** n
        self.kappa = R.div((self.q, 0), self.f)
        self.Nf = R.norm(self.f)
        # local conductor exponent of E at l: N_l = |d_K|_l^{-1} N(f_l)
        self.Nl = self.Nf * (abs(R.dK) if l == R.ram else 1)

    # ------------------------------------------------------------ Gauss sums
    def L(self, g):
        """L_l(gamma) = sum_{x mod q_l} lambda_l(x) e(<x, gamma>/q_l)."""
        R, q = self.R, self.q
        s = 0
        for a in range(q):
            for b in range(q):
                v = self.val((a, b))
                if v is None:
                    continue
                s += R.toC(v) * e(R.pair((a, b), g) / q)
        return s

    def tau(self):
        if not hasattr(self, "_tau"):
            self._tau = self.L(self.kappa) / self.R.norm(self.kappa) if self.q > 1 else 1
        return self._tau

    def check_local_identity(self, gammas):
        """L_l(gamma) = [kappa|gamma] N kappa conj lambda_l(gamma/kappa) tau_l. Returns #checks (asserts)."""
        R = self.R
        t = self.tau()
        Nk = R.norm(self.kappa)
        n = 0
        for g in gammas:
            lhs = self.L(g) if self.q > 1 else 1
            if R.divides(self.kappa, g):
                v = self.val(R.div(g, self.kappa)) if self.q > 1 else (1, 0)
                rhs = 0 if v is None else Nk * R.toC(R.conj(v)) * t
            else:
                rhs = 0
            assert abs(lhs - rhs) < 1e-6 * max(1, abs(rhs)), (self.C, self.l, g, lhs, rhs)
            n += 1
        return n


class Assembly:
    """All local data of a curve and the global assembly."""

    def __init__(self, C):
        self.C = C
        R = C.R
        Qgen = 1
        for l in C.bad:
            Qgen *= GEN.get(l, l)
        self.Qgen = Qgen
        self.loc = {l: Local(C, l, Qgen) for l in C.bad}
        self.Q = 1
        self.kappa = (1, 0)
        self.f = (1, 0)
        for l, Lc in self.loc.items():
            self.Q *= Lc.q
            self.kappa = R.mul(self.kappa, Lc.kappa)
            self.f = R.mul(self.f, Lc.f)
        self.Nf = R.norm(self.f)
        self.N = abs(R.dK) * self.Nf
        # W = prod tau_l lambda_l(f / f_l)
        W = 1
        self.cross = {}
        for l, Lc in self.loc.items():
            if Lc.q == 1:
                continue
            co = R.div(self.f, Lc.f)
            v = Lc.val(co)
            self.cross[l] = v
            W *= Lc.tau() * R.toC(v)
        self.W = W

    def lam_prod(self, beta):
        """prod_l lambda_l(beta) over the minimal boxes (None if not a unit)."""
        R = self.C.R
        v = (1, 0)
        for l, Lc in self.loc.items():
            if Lc.q == 1:
                continue
            x = Lc.val(beta)
            if x is None:
                return None
            v = R.mul(v, x)
        return v

    def check_product(self, betas):
        """lambda(beta) = prod_l lambda_l(beta) (global character = product of the local ones)."""
        n = 0
        for b in betas:
            if any(self.C.R.norm(b) % l == 0 for l in self.C.bad):
                continue
            assert self.C.lam(b) == self.lam_prod(b), (self.C, b)
            n += 1
        return n

    def global_L(self, g):
        """L_Q(gamma) = sum_{beta mod Q} lambda(beta) e(<beta, gamma>/Q), lambda by factoring each beta."""
        R, Q, C = self.C.R, self.Q, self.C
        s = 0
        for a in range(Q):
            for b in range(Q):
                beta = (a, b)
                if any(R.norm(beta) % l == 0 for l in C.bad if self.loc[l].q > 1):
                    continue
                bt = R.sred(beta, Q)
                # beta must be prime to the bad primes where lambda is unramified too (they are not in Q):
                # move it by a multiple of Q that is a unit at those primes.
                bt = self._shift(bt)
                s += R.toC(C.lam(bt)) * e(R.pair(beta, g) / Q)
        return s

    def _shift(self, bt):
        R, C = self.C.R, self.C
        extra = [l for l in C.bad if self.loc[l].q == 1]
        k = 0
        while any(R.norm(bt) % l == 0 for l in extra):
            k += 1
            bt = (bt[0] + self.Q * k, bt[1])
        return bt

    def check_global_identity(self, gammas):
        R = self.C.R
        Nk = R.norm(self.kappa)
        n = 0
        for g in gammas:
            lhs = self.global_L(g)
            if R.divides(self.kappa, g):
                gp = self._shift(R.div(g, self.kappa))
                ok = all(R.norm(gp) % l for l in self.C.bad if self.loc[l].q > 1)
                rhs = Nk * R.toC(R.conj(self.C.lam(gp))) * self.W if ok else 0
            else:
                rhs = 0
            assert abs(lhs - rhs) < 1e-6 * max(1, abs(rhs)), (self.C, g, lhs, rhs)
            n += 1
        return n


# ---------------------------------------------------------------- L-series and the numerical FE

def an_list(C, N, M):
    """[a_0..a_M] from psi; a_p = 0 at p | N (CM: bad reduction is additive)."""
    an = [0] + [1] * M
    for p in primes_upto(M):
        if N % p == 0:
            A, good = 0, 0
        else:
            A = C.ap_char(p)
            if A is None:          # p | D but unramified (e.g. D = 16 mod 64 at 2): inert, a_p = 0
                assert C.R.split_type(p) == "inert", (C, p)
                A = 0
            good = 1
        pk = [1, A]
        q = p
        while q * p <= M:
            pk.append(A * pk[-1] - good * p * pk[-2])
            q *= p
        for m in range(p, M + 1, p):
            k, t = 0, m
            while t % p == 0:
                t //= p
                k += 1
            an[m] *= pk[k]
    return an


def fe(C, N):
    M = an_len_for(N)
    an = an_list(C, N, M)
    return fe_check(an, N)


# ---------------------------------------------------------------- classical local root numbers, l >= 5

def rohrlich(C, l):
    """Rohrlich (1993), l >= 5, potentially good reduction: e = 12/gcd(v_l(Delta), 12);
    eps_l = (-1/l) for e = 2, 6; (-3/l) for e = 3; (-2/l) for e = 4; 1 for e = 1.  (cited)"""
    v = 0
    t = abs(C.D)
    while t % l == 0:
        t //= l
        v += 1
    vd = 2 * v if C.kind == "sextic" else 3 * v
    from math import gcd
    ee = 12 // gcd(vd, 12)
    if ee == 1:
        return 1
    if ee in (2, 6):
        return legendre(-1, l)
    if ee == 3:
        return legendre(-3, l)
    return legendre(-2, l)

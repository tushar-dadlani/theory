# DH control: core definitions (mpmath). f(s) = sum a(n) n^-s, a = (1, k, -k, -1, 0) periodic mod 5.
import mpmath as mp
mp.mp.dps = 30
K = (mp.sqrt(10-2*mp.sqrt(5))-2)/(mp.sqrt(5)-1)
A = [0, 1, K, -K, -1]  # a(n) for n mod 5
def f(s):
    s = mp.mpc(s)
    return mp.power(5, -s)*(mp.zeta(s, mp.mpf(1)/5) + K*mp.zeta(s, mp.mpf(2)/5) - K*mp.zeta(s, mp.mpf(3)/5) - mp.zeta(s, mp.mpf(4)/5))
def gam(s):  # (5/pi)^{(s+1)/2} Gamma((s+1)/2)
    return mp.power(5/mp.pi, (s+1)/2)*mp.gamma((s+1)/2)
def Lam(s): return gam(s)*f(s)
def Z(t):   # real on the line
    s = mp.mpf(0.5)+1j*mp.mpf(t)
    v = Lam(s)
    return v

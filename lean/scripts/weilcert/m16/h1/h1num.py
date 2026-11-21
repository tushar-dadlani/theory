# H1 numerics: fixed-mesh Toeplitz sequence q_d(m) -- arithmetic side (fcols) vs zero side, sections, symbol.
import sys, numpy as np
sys.path.insert(0, '/home/dev/pureport/port308/weil/m16'); import fcols
from scipy.linalg import eigh, toeplitz
from scipy.integrate import quad
d = float(sys.argv[1]); K = int(sys.argv[2]); ks = [int(x) for x in sys.argv[3].split(',')]
g = np.load('zeros.npy'); T = g[-1]
H = lambda t: d*d*np.sinc(t*d/2/np.pi)**4          # = |hat_d^(t)|^2, hat height 1, half-width d
def qz(m):
    s = 2*np.sum(H(g)*np.cos(m*d*g))
    tail = 2*quad(lambda t: H(t)*np.cos(m*d*t)*np.log(t/2/np.pi)/2/np.pi, T, np.inf, limit=2000)[0]
    return s + tail
o = fcols.cols(d, K); qa = o['inf'] + sum(o['pp'].values()); M = o['M']
qzz = np.array([qz(m) for m in range(K)])
tailb = 2*quad(lambda t: H(t)*np.log(t/2/np.pi)/2/np.pi, T, np.inf)[0]
print('d=%g K=%d zeros=%d T=%.1f  |tail| bound %.2e' % (d, K, len(g), T, tailb))
for m in list(range(0, min(K, 6))) + [K//2, K-1]:
    print('  m=%3d  q_arith=% .12e  q_zeros=% .12e  diff=% .1e' % (m, qa[m], qzz[m], qa[m]-qzz[m]))
print('  max|diff| = %.2e, max|q| = %.3e' % (np.max(np.abs(qa-qzz)), np.max(np.abs(qa))))
for k in ks:
    w, V = eigh(toeplitz(qa[:k]), toeplitz(M[:k]))
    v = V[:, 0]; nrm = v @ toeplitz(M[:k]) @ v
    P = np.exp(1j*d*np.outer(g, np.arange(k))) @ v       # P_v(e^{i d gamma})
    zs = 2*np.sum(H(g)*np.abs(P)**2)/nrm
    print('  k=%3d a=%.2f lam_min=%.4e  lam_1=%.3e  zero-side Rayleigh(v)=%.4e  (rel diff %.1e)' % (k, (k+1)*d/2, w[0], w[1], zs, (zs-w[0])/w[0]))
# symbol: Fejer-smoothed q on the circle vs Fejer-smoothed wrapped zero measure
L = K
th = np.linspace(0, np.pi, 2001)
mm = np.arange(1, L); fej = (1-mm/L)
Sa = qa[0] + 2*np.cos(np.outer(th, mm)) @ (fej*qa[1:L])
Sz = qzz[0] + 2*np.cos(np.outer(th, mm)) @ (fej*qzz[1:L])
print('  Fejer symbol (L=%d): min arith %.3e, min zeros %.3e, max|diff| %.1e, max %.3e' % (L, Sa.min(), Sz.min(), np.abs(Sa-Sz).max(), Sa.max()))

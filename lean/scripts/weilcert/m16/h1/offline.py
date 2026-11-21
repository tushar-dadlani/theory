# H1: what an off-line zero does to the fixed-mesh sequence (zero side only; fake zeros injected).
import numpy as np
from scipy.linalg import eigvalsh, toeplitz
g = np.load('zeros.npy'); d = 1.0
H = lambda z: d*d*(np.sin(z*d/2)/(z*d/2))**4
def q(m, fake):   # fake: list of complex gamma (Im<0 <-> Re rho>1/2); add full quadruples
    s = 2*np.sum(H(g)*np.cos(m*d*g)).astype(complex)
    for z in fake:
        for w in (z, -z, np.conj(z), -np.conj(z)): s += H(w)*np.exp(1j*m*d*w)
    return s.real
for fake, lab in [([], 'true zeros (3000)'), ([200.3-0.05j], 'fake t=200.3, beta=0.55'),
                  ([200.3-0.05j, 200.3+2*np.pi-0.05j], 'fake aliased pair t, t+2pi/d, beta=0.55')]:
    qs = np.array([q(m, fake) for m in range(1601)])
    out = []
    for k in [50, 200, 400, 800, 1600]:
        out.append('k=%d: %.2e' % (k, eigvalsh(toeplitz(qs[:k]))[0]))
    print(lab, '| max|q(m)| m<=1600: %.2e |' % np.abs(qs).max(), ' '.join(out))
# residue of the class at the top pole, and the angle lemma
for z1 in [200.3-0.05j, 14.13-0.499j]:
    cls = [z1 + 2*np.pi*k/d for k in range(-3, 4) if abs((z1 + 2*np.pi*k/d).real) >= 14]
    S = sum(w**-4 for w in cls)
    print('z1=%s: sin^4 factor %.3e, class sum of gamma^-4 = %.3e%+.3ei, max |arg gamma^-4| = %.4f rad' %
          (z1, abs(np.sin(z1*d/2))**4, S.real, S.imag, max(abs(np.angle(w**-4)) for w in cls)))
# radial limit (1-x) G(x p1) -> class residue, G = sum_gamma H/(1 - z w_gamma), for a single fake top zero
z1 = 200.3-0.05j; p1 = np.exp(-1j*d*z1)
allg = np.concatenate([g, -g]).astype(complex); allg = np.concatenate([allg, [z1, -z1, np.conj(z1), -np.conj(z1)]])
for x in [1-1e-4, 1-1e-6, 1-1e-8, 1-1e-10]:
    Gv = np.sum(H(allg)/(1 - x*p1*np.exp(1j*d*allg)))
    print('1-x=%.0e (1-x)G(x p1) = %.4e%+.4ei   residue H(z1) = %.4e%+.4ei' % (1-x, ((1-x)*Gv).real, ((1-x)*Gv).imag, H(z1).real, H(z1).imag))

# zero side of q_DH and of the negative vector; compares with the arithmetic side.
import sys, json, glob; sys.path.insert(0, '.')
import numpy as np, warnings; warnings.filterwarnings('ignore')
on = np.array(json.load(open('online_300.json')))
off = []
for fn in sorted(glob.glob('off_*_*.json')):
    off += [complex(float(x), float(y)) for x, y in json.load(open(fn))]
off = np.array(off)
gam_on = on.astype(complex)
gam_off = np.concatenate([(off.imag - 1j*(off.real-0.5)), (off.imag + 1j*(off.real-0.5))])
def H(z): return 16*np.sin(z/2)**4/z**4
def qz(u, T=1e9):
    g1 = gam_on[gam_on.real <= T]; g2 = gam_off[gam_off.real <= T]
    return 2*np.sum(H(g1)*np.cos(g1*u)).real + 2*np.sum(H(g2)*np.cos(g2*u)).real
print('online zeros', len(on), 'offline rho (sigma>1/2)', len(off))
for r in off: print('  rho = %.12f + %.12fi' % (r.real, r.imag))
from arith import QA
qa = QA(int(3e6))
print('u    q_arith          q_zero(T=300)     diff     diff/q0')
q0 = qa.q(0)
for u in [0, 0.5, 1, 2, 3, 4, 6, 8, 10, 12]:
    a = qa.q(u); z = qz(u); print('%-4g %.12e %.12e %.2e %.2e' % (u, a, z, a-z, (a-z)/q0))
# tail estimate of the zero side beyond 300 (on-line density, |cos|<=1): sum 2 H(t) ~ int 2*(3/8)*16/t^4 dN
tail = sum(2*6/t**4*np.log(5*t/(2*np.pi))/(2*np.pi)*1.0 for t in np.arange(300, 1e5, 1.0))
print('on-line tail bound beyond T=300 (avg sin^4 = 3/8): %.2e' % tail)
# the negative vector
d = json.load(open(sys.argv[1])); den = d['den']; n = d['n']; c = np.array(d['c_times_1e6'])/1e6
us = np.arange(n)/den
def A(z): return np.sum(c*np.exp(1j*z*us))
onv = sum(2*H(g)*abs(A(g))**2 for g in gam_on.real)
offv = sum(2*(H(g)*A(g)*A(-g)).real for g in gam_off)
print('vector: value(arith, mp) =', d['value'])
print('  zero side: on-line part (>=0) = %.6e, off-line part = %.6e, total = %.6e' % (onv, offv, onv+offv))
for r in off:
    g1 = r.imag - 1j*(r.real-0.5); g2 = r.imag + 1j*(r.real-0.5)
    v = 2*(H(g1)*A(g1)*A(-g1)).real + 2*(H(g2)*A(g2)*A(-g2)).real
    print('  quartet rho=%.6f+%.6fi contributes %.4e' % (r.real, r.imag, v))

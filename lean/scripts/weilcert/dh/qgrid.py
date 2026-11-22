# q_DH(u) on a grid from the arithmetic side; saves npz.
import sys; sys.path.insert(0, '.')
import numpy as np, time
from arith import *
N = int(float(sys.argv[1])); umax = float(sys.argv[2]); h = float(sys.argv[3])
t0 = time.time(); qa = QA(N); print('sieve', time.time()-t0, flush=True)
us = np.arange(0, umax+1e-9, h)
inf = np.zeros_like(us); pr = np.zeros_like(us)
for i, u in enumerate(us): inf[i], pr[i] = qa.parts(u)
q = inf-pr
np.savez('qarith_%s.npz' % sys.argv[1], u=us, q=q, inf=inf, pr=pr)
print('q(0)=', q[0])
for u in range(0, int(umax)+1):
    i = int(round(u/h)); print(u, q[i], q[i]/q[0])
print('max |q|/q0 on (0.3,]:', np.max(np.abs(q[us > 0.3]))/q[0], 'first u with |q|>q0:', us[(np.abs(q) > q[0]) & (us > 0.3)][:3])
print('first u with q>q0:', us[(q > q[0]) & (us > 0.3)][:3])

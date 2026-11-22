import sys, json, glob; sys.path.insert(0, '.')
import numpy as np
exec(open('zside.py').read().split("print('online zeros'")[0])
q0 = qz(0)
us = np.arange(0, 120, 0.005)
on2 = gam_on; off2 = gam_off
Hon = 2*H(on2); Hoff = 2*H(off2)
qv = np.array([np.sum(Hon*np.cos(on2*u)).real + np.sum(Hoff*np.cos(off2*u)).real for u in us])
m = us > 0.3
i1 = np.argmax((qv > q0) & m); i2 = np.argmax((np.abs(qv) > q0) & m)
print('q0', q0, 'first u with q>q0:', us[i1], qv[i1]/q0, ' first u with |q|>q0:', us[i2], qv[i2]/q0)
for U in [10, 20, 30, 40, 50, 60, 80, 100, 120]:
    s = (us <= U) & m; print('max |q|/q0 on [0.3,%d]: %.3f' % (U, np.max(np.abs(qv[s]))/q0))
# contribution of the 85.7 quartet alone, envelope
r = 0.808517182457+85.699348485378j
g1 = r.imag-1j*(r.real-0.5)
print('|2H(gamma)| for 85.7:', abs(2*H(g1)), 'envelope ~ |2H| e^{0.3085u}: u where it reaches q0:', np.log(q0/abs(2*H(g1)))/0.308517)

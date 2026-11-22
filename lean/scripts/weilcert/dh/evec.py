import numpy as np, sys
d = np.load(sys.argv[1]); q = d['q']; h = d['u'][1]-d['u'][0]
L = float(sys.argv[2]); n = int(sys.argv[3]); k = int(round(L/(n-1)/h)); s = k*h
M = np.array([[q[abs(i-j)*k] for j in range(n)] for i in range(n)])
w, V = np.linalg.eigh(M); c = V[:, 0]
print('lam_min/q0', w[0]/q[0], 'next', w[1]/q[0], w[2]/q[0])
us = np.arange(n)*s
for t in [10, 20, 40, 60, 80, 85.7, 90, 100, 114.16, 130, 150]:
    A = np.sum(c*np.exp(1j*t*us)); print('t=%g |A|=%.3g' % (t, abs(A)))
ts = np.linspace(0, np.pi/s, 2000); A = np.abs(np.exp(1j*np.outer(ts, us))@c)
print('peak |A| at t=', ts[np.argmax(A)], A.max())

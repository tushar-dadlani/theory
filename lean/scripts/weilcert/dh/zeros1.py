import sys; sys.path.insert(0,'.')
from dhcore import *
mp.mp.dps = 20
print('f(1/2)=', f(0.5), 'Lam on real axis:', [mp.nstr(Lam(x),5) for x in [-1.9,-0.5,0,0.25,0.5,0.75,1,2,3]])
for z0 in [0.808517+85.699348j, 0.650830+114.163343j, 0.574356+166.479306j, 0.724258+176.702461j]:
    try:
        r = mp.findroot(f, mp.mpc(z0))
        print('zero', mp.nstr(r, 12), abs(f(r)), ' mirror', mp.nstr(abs(f(1-mp.conj(r))),3))
    except Exception as e: print('fail', z0, e)

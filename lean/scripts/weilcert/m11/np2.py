import sys; sys.path.insert(0,'/tmp/m11')
import mpmath as mp, m11
for A in [0.372,0.375,0.378]:
    print(A,'arch only k79',mp.nstr(m11.scan(mp.mpf(A),79,False)[0],6),flush=True)

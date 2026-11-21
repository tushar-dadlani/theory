import sys; sys.path.insert(0,'/tmp/m11')
import mpmath as mp, m11
for A in [0.4,0.5,0.6]:
    print(A,'with primes',mp.nstr(m11.scan(mp.mpf(A),79,True)[0],6),'arch only',mp.nstr(m11.scan(mp.mpf(A),79,False)[0],6),flush=True)

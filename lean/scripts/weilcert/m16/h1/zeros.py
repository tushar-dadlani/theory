# H1 numerics: first N zeta zeros (imag parts) via mpmath, parallel; writes zeros.npy
import sys, numpy as np, mpmath as mp
from multiprocessing import Pool
def z(n):
    mp.mp.dps = 18
    return float(mp.zetazero(n).imag)
if __name__ == '__main__':
    N = int(sys.argv[1])
    with Pool(6) as p: g = p.map(z, range(1, N+1), chunksize=20)
    np.save('zeros.npy', np.array(g)); print(len(g), g[-1])

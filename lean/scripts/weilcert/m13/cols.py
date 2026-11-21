# Move 13: per-place columns of the Weil form on the hat basis of PWL(A) (Toeplitz, mesh d = 2A/(k+1)).
import sys, json, time; sys.path.insert(0,'/home/dev/pureport/port308/weil')
import mpmath as mp, weil
mp.mp.dps = 30
def cols(A, k):
    A = mp.mpf(A); d = 2*A/(k+1)
    N = int(mp.exp(2*A)) + 2
    lam = weil.vonmangoldt(N)
    out = {'A': str(A), 'k': k, 'M': [], 'pole': [], 'logpi': [], 'arch': [], 'pp': {}}
    pps = [n for n in range(2, N+1) if lam[n] != 0 and mp.log(n) < 2*A]
    for n in pps: out['pp'][str(n)] = []
    for j in range(k):
        D = j*d
        out['M'].append(str(weil.G(d, D, 0)))
        out['pole'].append(str(weil.h_term(d, D)))
        out['logpi'].append(str(-weil.G(d, D, 0)*mp.log(mp.pi)))
        out['arch'].append(str(weil.arch_u(d, D)))
        for n in pps:
            L = mp.log(n)
            out['pp'][str(n)].append(str(-lam[n]/mp.sqrt(n)*(weil.G(d, D, L) + weil.G(d, D, -L))))
    return out
if __name__ == '__main__':
    k = int(sys.argv[1])
    for A in sys.argv[2:]:
        t = time.time(); o = cols(A, k)
        json.dump(o, open(f'cols_{A}_{k}.json', 'w'))
        print(A, k, round(time.time()-t, 1), list(o['pp']), flush=True)

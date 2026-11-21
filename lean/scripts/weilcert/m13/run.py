import sys, json; sys.path.insert(0,'/home/dev/pureport/port308/weil/m13')
from multiprocessing import Pool
import mpmath as mp
def job(args):
    A, k = args
    import cols, eig, os
    fn = f'/home/dev/pureport/port308/weil/m13/cols_{A}_{k}.json'
    if not os.path.exists(fn): json.dump(cols.cols(A, k), open(fn, 'w'))
    o = eig.load(A, k)
    Ss = {'inf': set(), '2': {2}, '3': {3}, '23': {2, 3}, 'full': {2, 3, 5, 7}}
    names = list(Ss); cs = [eig.col(o, Ss[s]) for s in names]
    # variant: p = 2 with first power only
    c2a = eig.col(o, set()); 
    if '2' in o['pp']: c2a = [c2a[j] + mp.mpf(o['pp']['2'][j]) for j in range(k)]
    names.append('2first'); cs.append(c2a)
    c23a = eig.col(o, {3})
    if '2' in o['pp']: c23a = [c23a[j] + mp.mpf(o['pp']['2'][j]) for j in range(k)]
    names.append('2first3'); cs.append(c23a)
    names.append('inf_nopole'); cs.append(eig.col(o, set(), pole=False))
    r, M = eig.eig(o, cs)
    res = {'A': A, 'k': k, 'pp': list(o['pp'])}
    for nm, x in zip(names, r):
        res[nm] = {'e': mp.nstr(x['e'], 10), 'o': mp.nstr(x['o'], 10)}
    # place energies at the full-form even ground state v (v^T M v = 1)
    v = r[names.index('full')]['v']
    def en(c): Q = eig.toe(c); return mp.nstr((v.T*Q*v)[0], 10)
    zero = [mp.mpf(0)]*k
    parts = {'pole': [mp.mpf(x) for x in o['pole']], 'logpi': [mp.mpf(x) for x in o['logpi']], 'arch': [mp.mpf(x) for x in o['arch']]}
    for n, vv in o['pp'].items(): parts['n'+n] = [mp.mpf(x) for x in vv]
    res['energy_full_gs'] = {nm: en(c) for nm, c in parts.items()}
    return res
if __name__ == '__main__':
    k = int(sys.argv[1]); As = sys.argv[2:]
    with Pool(4) as P:
        for res in P.imap(job, [(A, k) for A in As]):
            print(json.dumps(res), flush=True)

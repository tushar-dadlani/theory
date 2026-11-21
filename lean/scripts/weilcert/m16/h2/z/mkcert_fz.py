"""Rationalise an lp_odd6* solution to a dyadic certificate with the odd atom (den 2^cb for c, 2^40 for c_odd).
usage: mkcert_fz.py lp.json out.json [cb]"""
import sys, json
from fractions import Fraction as F
j = json.load(open(sys.argv[1])); cb = int(sys.argv[3]) if len(sys.argv) > 3 else 30
def dy(x, b): return F(round(x * 2 ** b), 2 ** b)
exp = []; pairs = []
for b, w, c in j['atoms']:
    cq = dy(c, cb)
    if cq == 0: continue
    bq = F(b).limit_denominator(64); wq = F(w).limit_denominator(64)
    assert (bq.denominator & (bq.denominator - 1)) == 0 and (wq.denominator & (wq.denominator - 1)) == 0
    if w == 0: exp.append([str(bq), str(cq)])
    else: pairs.append([str(bq), str(wq), str(cq)])
codd = dy(j['c_odd'], 40)
json.dump({'a': j['a'], 'T': j['T'], 'K': j['K'], 'pr': 1, 'exp': exp, 'pairs': pairs, 'c_odd': str(codd)}, open(sys.argv[2], 'w'))
print('exp', len(exp), 'pairs', len(pairs), 'c_odd', codd, float(codd))

"""gen_tabm.py C : print the moment-table block for centre C (replaces `tabC<C>_ok` by decide over 2000 pieces).
Moments momS k f datP<C> = Σ (6j+3)^k * f(piece j) as Z pairs <Σ x·a, Σ x·b>, k = 0..40, six component functions;
each checked by its own `decide +kernel`, so no single kernel check holds all 41 degrees at once."""
import re,sys,os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
from paths import TDLEAN
c=sys.argv[1]; L=f'{TDLEAN}/PureReal'
ent=[]
z=r'⟨(\d+), (\d+)⟩'
pat=re.compile(r'^\s*\((\d+), \('+z+', '+z+r'\), \('+z+', '+z+r'\), \('+z+', '+z+r'\)\),?\]?\s*$')
for i in range(10):
    for line in open(f'{L}/PThP{c}_{i}.lean'):
        m=pat.match(line)
        if m:
            g=list(map(int,m.groups())); ent.append((g[0],[(g[1+2*t],g[2+2*t]) for t in range(6)]))
assert len(ent)==2000, len(ent)
assert [e[0] for e in ent]==list(range(2000))
F=['p.2.1.1','p.2.1.2','p.2.2.1.1','p.2.2.1.2','p.2.2.2.1','p.2.2.2.2']
K=40
mom={}
for k in range(K+1):
    for t in range(6):
        P=N=0
        for j,v in ent:
            x=(6*j+3)**k; P+=x*v[t][0]; N+=x*v[t][1]
        mom[k,t]=(P,N)
o=[]
o.append(f'/-- **The stored moments of centre {c}**, degrees `0 … 40` (each entry checked below). -/')
o.append(f'def mTC{c} : List (CQ × CQ × CQ) := [')
rows=[]
for k in range(K+1):
    q=lambda t: f'momQ {k} ⟨{mom[k,t][0]}, {mom[k,t][1]}⟩'
    rows.append(f'  (({q(0)}, {q(1)}), ({q(2)}, {q(3)}), ({q(4)}, {q(5)}))')
o.append(',\n'.join(rows)+']')
o.append('')
for k in range(K+1):
    for t in range(6):
        o.append(f'theorem mzC{c}_{k}_{t} : zB (momS {k} (fun p => {F[t]}) datP{c}) ⟨{mom[k,t][0]}, {mom[k,t][1]}⟩ = true := by decide +kernel')
    o.append(f'theorem hmC{c}_{k} : momT {k} datP{c} = nthM mTC{c} {k} := momT_lit '+' '.join(f'mzC{c}_{k}_{t}' for t in range(6)))
o.append('')
o.append(f'theorem pcC{c}_0 : pratCoef datP{c} 0 = pratCoefM (nthM mTC{c}) 0 := pratCoef_zeroM hmC{c}_0')
for k in range(1,K+1):
    o.append(f'theorem pcC{c}_{k} : pratCoef datP{c} {k} = pratCoefM (nthM mTC{c}) {k} := pratCoef_stepM pcC{c}_{k-1} hmC{c}_{k}')
o.append('')
o.append('set_option maxRecDepth 100000 in')
o.append(f'theorem tabC{c}_ok : tabOK datP{c} tabC{c} tolC = true := tabOK_ofM pcC{c}_40 (by decide +kernel)')
print('\n'.join(o))

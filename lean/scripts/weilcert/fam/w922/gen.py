import re,sys
sys.path.insert(0,'/home/dev/pureport/port308/weil/fam/w913')
from conv import blocks
lim,_=blocks('CxWeilLim.lean'); zer,_=blocks('CxWeilZeros.lean'); good,_=blocks('CxWeilGood.lean'); lan,_=blocks('CxWeilLandau.lean')
src={}
for d in (lim,zer,good,lan): src.update(d)
names=['tfW_hz4','windW','wFh_resp','botW_pt','botW_bd','rightW_k','kW','windW_lim','kW_pos','windW_lim_ex',
 'windW_zeros','zerosW_lim','zerosW_pi','windW_lim_z','weil_explicit']
new={n:('g'+n if not n.startswith('tfW') else 'gW'+n[3:]) for n in names}
out=[]
for n in names:
    t=src[n]
    t=re.sub(r'\{A : Nat\}','{Asep : Nat}',t)
    t=re.sub(r'invSucc A\)','invSucc Asep)',t)
    t=re.sub(r'^((?:theorem|def|abbrev) )'+re.escape(n)+r'\b', lambda m: m.group(1)+'@@'+new[n]+'@@ (A : AdmW)', t, count=1, flags=re.M)
    for o in sorted(names,key=len,reverse=True):
        t=re.sub(r'(?<![@\w.])'+re.escape(o)+r'(?![\w@])', '('+new[o]+' A)', t)
    t=t.replace('@@','')
    reps=[('tfWEnt','(adWEnt A)'),('tfHEnt','A.ent'),('edgeF_loc','(gedgeF_loc A)'),('edgeF_dec','(gedgeF_dec A)'),
      ('edgeF_int','gedgeF_int A'),('wFh_split','gwFh_split A'),('windh_sym','gwindh_sym A'),('windh_tfW','gwindh_W A')]
    for a,b in reps: t=t.replace(a,b)
    t=re.sub(r'\bedgeF\b','(gedgeF A)',t)
    t=re.sub(r'\bWArith\b','(gWArith A)',t)
    t=re.sub(r'\btfW\b','(adW A)',t)
    t=re.sub(r'\btfH\b','A.H',t)
    t=re.sub(r'\bCW\b','A.CH',t)
    out.append(t)
open('body.lean','w').write('\n'.join(out))

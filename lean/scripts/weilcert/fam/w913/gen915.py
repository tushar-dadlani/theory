import re
from conv import blocks
a,_=blocks('CxPsiSwap.lean'); b,_=blocks('CxPsiLink.lean')
src={}; src.update(a); src.update(b)
names=['wsF','wsF_loc','ws_tpb','ws_sum','psi_swap','psiD_loc','psiD_dec','psi_pt','wPsi_split']
new={n:'g'+n for n in names}
ext={'wPsi':'gwPsi','wInt0':'gwInt0','w0_loc':'gw0_loc','w0_dec':'gw0_dec','psiW_loc':'gpsiW_loc','psiW_dec':'gpsiW_dec','tfW_rE_bd3':'gW_rE_bd3'}
allm=dict(new); allm.update(ext)
out=[]
for n in names:
    t=src[n]
    t=re.sub(r'^((?:theorem|def|abbrev) )'+re.escape(n)+r'\b', lambda m: m.group(1)+'@@'+new[n]+'@@ (A : AdmW)', t, count=1, flags=re.M)
    for o in sorted(allm,key=len,reverse=True):
        t=re.sub(r'(?<![@\w.])'+re.escape(o)+r'(?![\w@])', '('+allm[o]+' A)', t)
    t=t.replace('@@','')
    for x,y in [('tfW_rE_bd0','(adW_rE_bd0 A)'),('tfWEnt','(adWEnt A)')]: t=t.replace(x,y)
    t=re.sub(r'\btfW\b','(adW A)',t)
    t=re.sub(r'\bCW\b','A.CH',t)
    out.append(t)
open('body915.lean','w').write('\n'.join(out))

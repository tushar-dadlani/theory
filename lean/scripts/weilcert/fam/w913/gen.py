import re
from conv import blocks
psi,_=blocks('CxWeilPsi.lean'); ter,_=blocks('CxWeilTerms.lean'); pol,_=blocks('CxWeilPole.lean'); ari,_=blocks('CxWeilArith.lean')
src={}
for d in (psi,ter,pol,ari): src.update(d)
names=['tfW_rE_bd3','P1_uc','QfE','QfE_loc','psiW_split','psiW_loc','psiW_bd','psiW_dec','wPsi',
 'w0_loc','w0_dec','wInt0','w1_pt','wLogPi','pol_loc','pol_dec','wPole',
 'tfW_hz','GP','GP_resp','GP_odd','ucs_tk','cif0','cif1','ucs_GP','cifP','GP_rE','right_W','GP_hz_bd','bottom_W','wPole_val',
 'edgeF','edgeG','edgeF_pt','lam_loc','lam_dec','edgeG_loc','edgeG_dec','edgeF_loc','edgeF_dec']
new={n:('g'+n if not n.startswith('tfW') else 'gW'+n[3:]) for n in names}
sections={'tfW_rE_bd3':'The weight on the right edge','P1_uc':'The digamma term','w0_loc':'The log pi term','pol_loc':'The pole term',
 'tfW_hz':'The pole term by residues','edgeF':'The arithmetic side'}
out=[]
for n in names:
    t=src[n]
    if n in ('P1_uc','psiW_split','psiW_loc'):
        t=re.sub(r'\bA\b','Aa',t)
    # header
    t=re.sub(r'^((?:theorem|def|abbrev) )'+re.escape(n)+r'\b', lambda m: m.group(1)+'@@'+new[n]+'@@ (A : AdmW)', t, count=1, flags=re.M)
    for o in sorted(names,key=len,reverse=True):
        t=re.sub(r'(?<![@\w.])'+re.escape(o)+r'(?![\w@])', '('+new[o]+' A)', t)
    t=t.replace('@@','')
    reps=[('tfW_refl','adW_refl A'),('tfW_rE_bd0','adW_rE_bd0 A'),('tfW_rE_bd ','adW_rE_bd A '),('tfW_rE t','adW_rE A t'),
      ('tfWEnt','(adWEnt A)'),('tfHEnt','A.ent'),('wFh_split','gwFh_split A'),('wpF_sum','gwpF_sum A'),('wpF_loc','gwpF_loc A'),
      ('wpF_tpb','(gwpF_tpb A)')]
    for a,b in reps: t=t.replace(a,b)
    t=re.sub(r'\btfW\b','(adW A)',t)
    t=re.sub(r'\btfH\b','A.H',t)
    t=re.sub(r'\bCW\b','A.CH',t)
    if n in sections: out.append('/-! ## '+sections[n]+' -/\n')
    out.append(t)
open('body.lean','w').write('\n'.join(out))

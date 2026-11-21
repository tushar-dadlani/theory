import mpmath as mp
mp.mp.dps=40
S=10**15
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def pp(n):
    for p in range(2,n+1):
        if isprime(p):
            k=n
            while k%p==0: k//=p
            if k==1: return p
    return None
ln=[]
for m in range(1,20):
    v=mp.log(m+1); lo=int(mp.floor(v*S)); hi=lo+1
    ln.append(f"  | {m} => (⟨{lo}, wcS, by decide⟩, ⟨{hi}, wcS, by decide⟩)")
out=[]
out.append("/-- The brackets of `log n`, `n = m + 1 ≤ 20`. -/\ndef lnI2 : Nat → Q × Q\n"+"\n".join(ln)+"\n  | _ => (0, 0)\n")
# per-m term theorems
terms=[]
for m in range(0,20):
    n=m+1; p=pp(n)
    if p is None:
        out.append(f"theorem vm{m} : R.Eqv (R.vonM {n}) (R.ofQ 0) :=\n  vonM_zero {n} (by decide +kernel)\n")
        out.append(f"theorem pt{m}_in : InIv (pT1r S1 {m}) (0, 0) := pT_zero S1 {m} vm{m}\n")
        out.append(f"theorem gp{m} : Eqv (gwPrimeT S1.adm {m}) (ofR (pT1r S1 {m})) := gp_zero S1 {m} vm{m}\n")
        terms.append((m,"(0, 0)"))
    else:
        out.append(f"theorem vm{m} : R.Eqv (R.vonM {n}) (R.lnat {p-1}) :=\n  vonM_pp {n} {p} (by decide) (by decide +kernel) (by decide)\n")
        out.append(f"theorem ln{m}c : lnatOK {m} (lnI2 {m}).1 (lnI2 {m}).2 = true := by decide +kernel\n")
        if p-1!=m:
            out.append(f"theorem lp{m}c : lnatOK {p-1} (lnI2 {p-1}).1 (lnI2 {p-1}).2 = true := by decide +kernel\n" if False else "")
        out.append(f"theorem iq{m}c : negLoOK (invSucc 1 * (lnI2 {m}).2) = true ∧ negHiOK (invSucc 1 * (lnI2 {m}).1) = true :=\n  ⟨by decide +kernel, by decide +kernel⟩\n")
        out.append(f"theorem sg{m}c : (mnegOK (lnI2 {m}) && slGsOK S1.L (lnI2 {m})) = true := by decide +kernel\n")
        out.append(f"theorem pt{m}_in : InIv (pT1r S1 {m}) (pT1I S1 (lnI2 {p-1}) (lnI2 {m})) :=\n  pT_in S1 {m} (vm_in vm{m} (lnat_in ln{p-1}c)) (lnat_in ln{m}c) iq{m}c sg{m}c\n")
        out.append(f"theorem gp{m} : Eqv (gwPrimeT S1.adm {m}) (ofR (pT1r S1 {m})) := gp_sgn S1 {m} (lnat_in ln{m}c) sg{m}c\n")
        terms.append((m,f"(pT1I S1 (lnI2 {p-1}) (lnI2 {m}))"))
# sum
s="(0, 0)"; pf="pt0_in"
for m,iv in terms[1:]:
    s=f"iva ({s}) {iv}"; pf=f"iva_spec ({pf}) pt{m}_in"
out.append(f"/-- The interval of `Σ_{{m ≤ 19}}` of the prime terms. -/\nabbrev pr1I : Q × Q := iva (0, 0) (0, 0)\n" if False else "")
out.append(f"abbrev pr1I : Q × Q :=\n  {s.replace('iva ((0, 0)) (0, 0)','(0, 0)')}\n")
out.append(f"theorem pr1_in : InIv (psRw (pT1r S1) 19) pr1I :=\n  {pf}\n")
gl=" ".join(f"| {m} => fun _ => gp{m}" for m in range(20))
out.append("theorem gp_all : ∀ m, m ≤ 19 → Eqv (gwPrimeT S1.adm m) (ofR (pT1r S1 m))\n  "+"\n  ".join(f"| {m}, _ => gp{m}" for m in range(20))+"\n  | _ + 20, h => absurd h (by omega)\n")
open('/home/dev/pureport/port308/weil/fam/w919/body.lean','w').write("\n".join(x for x in out if x))
# numeric target
c={1:3.5,2:-2,3:0.5}
def g(L): return sum(cj*max(l-L,0)**3/6 for l,cj in c.items())
tot=0
for m in range(1,20):
    n=m+1;p=pp(n)
    if p: tot+= mp.log(p)/mp.sqrt(n)*mp.pi*g(mp.log(n))
print("sum pT1r =",tot, " (-2x =",-2*tot,")")

def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def pp(n):
    for p in range(2,n+1):
        if isprime(p):
            k=n
            while k%p==0: k//=p
            if k==1: return p
    return None
M=11
out=[]; terms=[]
for m in range(0,M+1):
    n=m+1; p=pp(n)
    if p is None:
        out.append(f"theorem ptH{m}_in : InIv (pT1r SH {m}) (0, 0) := pT_zero SH {m} vm{m}\n")
        out.append(f"theorem gpH{m} : Eqv (gwPrimeT SH.adm {m}) (ofR (pT1r SH {m})) := gpS_zero SH {m} vm{m}\n")
        terms.append((m,"(0, 0)"))
    else:
        out.append(f"theorem sgH{m}c : (mnegOK (lnI2 {m}) && slGsOK SH.L (lnI2 {m})) = true := by decide +kernel\n")
        out.append(f"theorem ptH{m}_in : InIv (pT1r SH {m}) (pT1I SH (lnI2 {p-1}) (lnI2 {m})) :=\n  pT_in SH {m} (vm_in vm{m} (lnat_in ln{p-1}c)) (lnat_in ln{m}c) iq{m}c sgH{m}c\n")
        out.append(f"theorem gpH{m} : Eqv (gwPrimeT SH.adm {m}) (ofR (pT1r SH {m})) := gp_sgn SH {m} (lnat_in ln{m}c) sgH{m}c\n")
        terms.append((m,f"(pT1I SH (lnI2 {p-1}) (lnI2 {m}))"))
s="(0, 0)"; pf="ptH0_in"
for m,iv in terms[1:]:
    s=f"iva ({s}) {iv}"; pf=f"iva_spec ({pf}) ptH{m}_in"
out.append(f"abbrev prHI : Q × Q :=\n  {s}\n")
out.append(f"theorem prH_in : InIv (psRw (pT1r SH) {M}) prHI :=\n  {pf}\n")
out.append(f"theorem gpH_all : ∀ m, m ≤ {M} → Eqv (gwPrimeT SH.adm m) (ofR (pT1r SH m))\n  "+"\n  ".join(f"| {m}, _ => gpH{m}" for m in range(M+1))+f"\n  | _ + {M+1}, h => absurd h (by omega)\n")
open('body929.lean','w').write("\n".join(out))

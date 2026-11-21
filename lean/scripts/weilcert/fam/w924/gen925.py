def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def pp(n):
    for p in range(2,n+1):
        if isprime(p):
            k=n
            while k%p==0: k//=p
            if k==1: return p
    return None
M=6
out=[]; terms=[]
for m in range(0,M+1):
    n=m+1; p=pp(n)
    if p is None:
        out.append(f"theorem ptZ{m}_in : InIv (pT1r S0 {m}) (0, 0) := pT_zero S0 {m} vm{m}\n")
        out.append(f"theorem gpZ{m} : Eqv (gwPrimeT S0.adm {m}) (ofR (pT1r S0 {m})) := gpS_zero S0 {m} vm{m}\n")
        terms.append((m,"(0, 0)"))
    else:
        out.append(f"theorem sgZ{m}c : (mnegOK (lnI2 {m}) && slGsOK S0.L (lnI2 {m})) = true := by decide +kernel\n")
        out.append(f"theorem ptZ{m}_in : InIv (pT1r S0 {m}) (pT1I S0 (lnI2 {p-1}) (lnI2 {m})) :=\n  pT_in S0 {m} (vm_in vm{m} (lnat_in ln{p-1}c)) (lnat_in ln{m}c) iq{m}c sgZ{m}c\n")
        out.append(f"theorem gpZ{m} : Eqv (gwPrimeT S0.adm {m}) (ofR (pT1r S0 {m})) := gp_sgn S0 {m} (lnat_in ln{m}c) sgZ{m}c\n")
        terms.append((m,f"(pT1I S0 (lnI2 {p-1}) (lnI2 {m}))"))
s="(0, 0)"; pf="ptZ0_in"
for m,iv in terms[1:]:
    s=f"iva ({s}) {iv}"; pf=f"iva_spec ({pf}) ptZ{m}_in"
out.append(f"abbrev pr0I : Q × Q :=\n  {s}\n")
out.append(f"theorem pr0_in : InIv (psRw (pT1r S0) {M}) pr0I :=\n  {pf}\n")
out.append(f"theorem gpZ_all : ∀ m, m ≤ {M} → Eqv (gwPrimeT S0.adm m) (ofR (pT1r S0 m))\n  "+"\n  ".join(f"| {m}, _ => gpZ{m}" for m in range(M+1))+f"\n  | _ + {M+1}, h => absurd h (by omega)\n")
open('body925.lean','w').write("\n".join(out))

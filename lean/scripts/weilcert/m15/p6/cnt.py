from fractions import Fraction as Fr
def dq(Gf):
    out=[]
    for (c,s,i,j) in Gf:
        if s>0: out.append((c*s,s-1,i,j))
        out.append((c,s,i+1,j)); out.append((c,s,i,j+1))
    return out
def norm(L):
    d={}
    for (c,s,i,j) in L:
        k=(s,min(i,j),max(i,j)); d[k]=d.get(k,0)+c
    return [(c,)+k for k,c in d.items() if c!=0]
E=[(1,0,0,1),(1,1,1,1),(-1,1,0,2)]
L=E; NL=norm(E)
for n in range(8):
    print(n,len(L),len(NL), NL if n==3 else "")
    L=dq(L); NL=norm(dq(NL))

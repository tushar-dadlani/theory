"""conv.py: parse a CxZetaSeg piece (constructive Q literals) into pure-tower data."""
import re, sys
from fractions import Fraction as F
D2 = 2**80
def split_top(s):
    """split s on commas at depth 0 of ⟨⟩ () brackets"""
    out=[]; dep=0; cur=''
    for ch in s:
        if ch in '⟨(': dep+=1
        elif ch in '⟩)': dep-=1
        if ch==',' and dep==0: out.append(cur.strip()); cur=''
        else: cur+=ch
    if cur.strip(): out.append(cur.strip())
    return out
def qval(t):
    t=t.strip()
    m=re.fullmatch(r'\((-?\d+) : Q\)',t)
    if m: return F(int(m.group(1)))
    m=re.fullmatch(r'dy \(?(-?\d+)\)?',t)
    if m: return F(int(m.group(1)),D2)
    m=re.fullmatch(r'⟨(-?\d+), (\d+), by decide⟩',t)
    if m: return F(int(m.group(1)),int(m.group(2)))
    if t=='invSucc 1': return F(1,2)
    raise ValueError(t)
def plit(x):
    x=F(x)
    a,b=abs(x.numerator),x.denominator
    core=f"(Q.frac (Z.ofNat {a}) {b-1})"
    return core if x>=0 else f"(-{core})"
def parse_list(text, name):
    i=text.index(f"def {name} : List")
    j=text.index("[",i)+1
    # find matching ]
    dep=0;k=j
    while True:
        ch=text[k]
        if ch=='[': dep+=1
        if ch==']':
            if dep==0: break
            dep-=1
        k+=1
    return split_top(text[j:k])
def strip_br(t):
    t=t.strip()
    assert t[0] in '⟨(' and t[-1] in '⟩)'
    return t[1:-1]
def piece(path, nm):
    text=open(path).read()
    T=qval(re.search(rf'abbrev t{nm} : Q := (.*)',text).group(1))
    sa=qval(re.search(rf'abbrev sa{nm} : Q := (.*)',text).group(1))
    sb=qval(re.search(rf'abbrev sb{nm} : Q := (.*)',text).group(1))
    if f"def ds{nm} : List TD := [" in text:
        ds=[ [x for x in split_top(strip_br(e))] for e in parse_list(text, f"ds{nm}")]
        bs=[ [split_top(strip_br(p)) for p in split_top(strip_br(e))] for e in parse_list(text, f"bs{nm}")]
    else:  # chunked
        ds=[]; bs=[]; j=0
        while f"def ds{nm}_{j} : List TD" in text:
            ds+= [split_top(strip_br(e)) for e in parse_list(text, f"ds{nm}_{j}")]
            bs+= [[split_top(strip_br(p)) for p in split_top(strip_br(e))] for e in parse_list(text, f"bs{nm}_{j}")]
            j+=1
    D=[(qval(a),qval(b),int(k),qval(c),qval(d)) for a,b,k,c,d in ds]
    B=[((qval(p[0][0]),qval(p[0][1])),(qval(p[1][0]),qval(p[1][1]))) for p in bs]
    return T,sa,sb,D,B
if __name__=='__main__':
    T,sa,sb,D,B=piece(sys.argv[1],sys.argv[2])
    print(T,sa,sb,len(D),len(B)); print(D[1]); print(B[1])

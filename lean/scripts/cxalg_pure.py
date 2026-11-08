"""cxalg.py FILE: for every constructive `theorem N (vars : Cx) : Eqv (L) (R) := ⟨RE.eqv ...⟩` print a pure
CE.eqvQ version.  Usage: cxalg.py Constructive/X.lean [names...]"""
import re, sys
src = open(sys.argv[1]).read()
want = set(sys.argv[2:])
def toks(s):
    out=[]; i=0
    while i < len(s):
        c=s[i]
        if c.isspace(): i+=1; continue
        if s.startswith('ofR (R.ofQ', i):
            j=i+len('ofR (R.ofQ'); d=1; k=j
            while d>0:
                if s[k]=='(': d+=1
                elif s[k]==')': d-=1
                k+=1
            inner=s[j:k-1].strip()
            out.append(('C',inner)); i=k; continue
        if c in '()+*-': out.append((c,c)); i+=1; continue
        m=re.match(r"[A-Za-z_][A-Za-z0-9_'.]*", s[i:])
        if m: out.append(('V',m.group(0))); i+=m.end(); continue
        raise ValueError(s[i:i+20])
    return out
class P:
    def __init__(s,t,vs): s.t=t; s.i=0; s.vs=vs
    def peek(s): return s.t[s.i][0] if s.i<len(s.t) else None
    def expr(s):
        a=s.term()
        while s.peek()=='+': s.i+=1; a=f'(.add {a} {s.term()})'
        return a
    def term(s):
        a=s.un()
        while s.peek()=='*': s.i+=1; a=f'(.mul {a} {s.un()})'
        return a
    def un(s):
        if s.peek()=='-': s.i+=1; return f'(.neg {s.un()})'
        return s.atom()
    def atom(s):
        k,v=s.t[s.i]; s.i+=1
        if k=='(':
            a=s.expr(); assert s.t[s.i][0]==')'; s.i+=1; return a
        if k=='C': return f'(.ofQ {v})'
        if k=='V':
            if v not in s.vs: raise ValueError('unknown var '+v)
            return f'(.var {s.vs.index(v)})'
        raise ValueError(k)
def one(s):
    s=s.strip()
    if s[0]=='(':
        d=0
        for j,c in enumerate(s):
            if c=='(': d+=1
            elif c==')':
                d-=1
                if d==0: break
        return s[1:j], s[j+1:]
    m=re.match(r"[A-Za-z_][A-Za-z0-9_'.]*", s)
    return m.group(0), s[m.end():]
def split2(s):
    a,rest=one(s); b,rest2=one(rest)
    assert rest2.strip()=='', rest2
    return a,b
pat=re.compile(r'theorem (\S+) ((?:\([^)]*: Cx\)\s*)+):\s*Eqv (.*?) :=\s*\n\s*⟨RE\.eqv', re.S)
for m in pat.finditer(src):
    name=m.group(1)
    if want and name not in want: continue
    vs=[]
    for g in re.findall(r'\(([^)]*): Cx\)', m.group(2)): vs+=g.split()
    try:
        L,R=split2(m.group(3))
        cl=P(toks(L),vs).expr(); cr=P(toks(R),vs).expr()
    except Exception as e:
        print(f'-- SKIP {name}: {e}'); continue
    vl=', '.join(vs); sig=' '.join(vs)
    ren={'I':'I_','C':'C_','Q':'Q_'}  # avoid clash with C.I
    vs2=[ren.get(v,v) for v in vs]
    sig=' '.join(vs2); vl=', '.join(vs2)
    def rn(x):
        for a,b in ren.items(): x=re.sub(r'\b'+a+r'\b',b,x)
        return x
    print(f"def {name}L : CE := {cl}\ndef {name}R : CE := {cr}\n\ntheorem {name} ({sig} : C) : Eqv ({rn(L)}) ({rn(R)}) := by\n  have e : Eqv ({name}L.toC [{vl}]) ({name}R.toC [{vl}]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)\n  exact e\n")

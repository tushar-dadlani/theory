# Regenerates the cell lists of CxJgEData (W1095) and the chain of CxJgEChain (W1096) from cells.txt (output of gen.py).
# Prints the Lean lines for the cell theorems and the chain theorems; module headers were written by hand.
import ast
from fractions import Fraction as Fr
l=open('cells.txt').read().split('\n'); c1=ast.literal_eval(l[0]); c2=ast.literal_eval(l[1])
def nat(q): v=Fr(q)*16384; assert v.denominator==1; return v.numerator
def cells(tag,L,mu,cs):
    return "\n".join(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem jk{tag}c{i} : jkCell {L} {mu} (jkDy {nat(x)}) (jkDy {nat(h)}) = true := by decide +kernel\n" for i,(x,h) in enumerate(cs))
def chain(tag,L,mu,cs):
    out=[]; n=len(cs); end=nat(Fr(cs[-1][0])+Fr(cs[-1][1]))
    for i in reversed(range(n)):
        a=nat(cs[i][0]); b=nat(cs[i][1])
        hdr=f"theorem jk{tag}r{i} (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy {a})) t → R.Le t (R.ofQ (jkDy {end})) →\n    R.Le (R.ofQ {mu}) (jeG M t {L}) :="
        cell=f"jk_cell' {L} (a := {a}) (b := {b}) jk{tag}c{i} M hM"
        out.append(hdr+(f"\n  {cell}\n" if i==n-1 else f"\n  jk_join ({cell}) (jk{tag}r{i+1} M hM) (by decide)\n"))
    return "\n".join(out)
print(cells("A","(jeGDn 3 jeE)","(invSucc 3)",c1)); print(cells("B","jeE","0",c2))
print(chain("A","(jeGDn 3 jeE)","(invSucc 3)",c1)); print(chain("B","jeE","0",c2))

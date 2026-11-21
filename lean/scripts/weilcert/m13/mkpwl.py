# emit a PWL instance: hats of half-width d = 2a/(k+1) on the grid, coefficients c; knots with nonzero jumps only.
# usage: mkpwl.py NAME anum aden "c0,c1,..." aname
import sys
from fractions import Fraction as F
name, an, ad, cs, aname = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), [int(x) for x in sys.argv[4].split(',')], sys.argv[5]
a = F(an, ad); k = len(cs); d = 2*a/(k+1)
jump = [0]*(k+2)
for i, ci in enumerate(cs):
    jump[i] += ci; jump[i+1] -= 2*ci; jump[i+2] += ci
knots = [(-a + j*d, jump[j]) for j in range(k+2) if jump[j] != 0]
assert sum(j for _, j in knots) == 0 and sum(x*j for x, j in knots) == 0
def q(v):
    v = F(v); return f"⟨{v.numerator}, {v.denominator}, by decide⟩"
L = ', '.join(f"({q(x)}, {q(j)})" for x, j in knots)
def tree0(i):
    if i == len(knots): return ".const 0"
    return f".add (.const {q(knots[i][1])}) ({tree0(i+1)})"
def tree1(i):
    if i == len(knots): return ".const 0"
    return f".add (.mul (.const {q(knots[i][1])}) (.const {q(knots[i][0])})) ({tree1(i+1)})"
n = len(knots)
print(f"""/-- The knots of `{name}` (slope jumps of `Σ c_i·hat_i`, hats of half-width {d} centred on the grid, c = {cs}). -/
def {name}K : List (Q × Q) := [{L}]

/-- **`{name}` is in the class `PWL {aname}`.** -/
def {name} : PWL {aname} where
  K := {name}K
  s0 := CE.eqv [] (e1 := {tree0(0)}) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  s1 := CE.eqv [] (e1 := {tree1(0)}) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  sup := by
    intro p hp
    simp only [{name}K, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with {' | '.join(['rfl']*n)} <;> decide
""")

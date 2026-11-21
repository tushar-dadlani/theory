"""Component RE trees for Cx expressions, following the Lean definitions (Complex.lean):
add: componentwise; neg: componentwise; mul: (ar*br + -(ai*bi), ar*bi + ai*br); ofR x = (x, 0); cI = (0,1)."""
def C(q): return ("(.const (%s))" % q)
class Z:
    def __init__(s, re, im): s.re, s.im = re, im
    def __add__(s, o): return Z(f"(.add {s.re} {o.re})", f"(.add {s.im} {o.im})")
    def __neg__(s): return Z(f"(.neg {s.re})", f"(.neg {s.im})")
    def __mul__(s, o): return Z(f"(.add (.mul {s.re} {o.re}) (.neg (.mul {s.im} {o.im})))",
                                f"(.add (.mul {s.re} {o.im}) (.mul {s.im} {o.re}))")
def ofRq(q): return Z(C(q), C(0))
cI = Z(C(0), C(1))
def ctr(x, y): return Z(C(x), C(y))
def pair(re, im): return Z(re, im)
def V(i): return f"(.var {i})"

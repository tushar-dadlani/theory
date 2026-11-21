# tiny helper: build RE/CE trees as strings
def v(i): return f"(.var {i})"
def c(q): return f"(.const {q})"
def add(a,b): return f"(.add {a} {b})"
def mul(a,b): return f"(.mul {a} {b})"
def neg(a): return f"(.neg {a})"
if __name__=="__main__":
    k,s,a,b=v(0),v(1),v(2),v(3)
    hr=add(mul(a,a),neg(mul(b,b))); hi=add(mul(a,b),mul(b,a))
    re=add(add(mul(k,hr),neg(mul(c(0),hi))),s)
    im=add(add(mul(k,hi),mul(c(0),hr)),c(0))
    e1=add(mul(re,re),mul(im,im))
    X=add(mul(k,add(mul(a,a),mul(b,b))),s)
    e2=add(mul(X,X),neg(mul(mul(mul(c("(mq 4)"),k),s),mul(b,b))))
    print("e1:",e1); print("e2:",e2)

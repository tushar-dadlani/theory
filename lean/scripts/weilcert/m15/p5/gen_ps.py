# generate show-term and RE exprs for joPs c x 5 with given coefficient strings
def pw_lean(d):
    s="R.ofQ 1"
    for _ in range(d): s=f"{s} * x"
    return s
def pw_re(d):
    s=".const 1"
    for _ in range(d): s=f".mul ({s}) (.var 0)"
    return s
def gen(name,coefs,target_lean,target_re):
    # coefs: list of 6 Q-term strings
    terms=[f"R.ofQ ({coefs[d]}) * ({pw_lean(d)})" for d in range(6)]
    show=terms[0]
    for t in terms[1:]: show=f"{show} + {t}"
    re_terms=[f".mul (.const ({coefs[d]})) ({pw_re(d)})" for d in range(6)]
    e1=re_terms[0]
    for t in re_terms[1:]: e1=f".add ({e1}) ({t})"
    return f"""theorem {name} (x : R) : R.Eqv (joPs {name.replace('jo_Ps_','jc').upper() if False else ''}PLACE x 5) ({target_lean}) := by
  show R.Eqv ({show}) _
  exact RE.eqv [x] (e1 := {e1})
    (e2 := {target_re}) fun v => by joqr
"""
n1=gen("jo_Ps_n1",["-(invSucc 3)","1","0","0","0","0"],"x + -R.ofQ (invSucc 3)",".add (.var 0) (.neg (.const (invSucc 3)))").replace("PLACE","jcN1")
c1=gen("jo_Ps_c1",["0","-(mq 15 * invSucc 7)","mq 15 * invSucc 3","-1","0","0"],
 "-(x * x * x) + R.ofQ (mq 15 * invSucc 3) * (x * x) + -(R.ofQ (mq 15 * invSucc 7) * x)",
 ".add (.add (.neg (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.mul (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.var 0)))) (.neg (.mul (.const (mq 15 * invSucc 7)) (.var 0)))").replace("PLACE","jcC1")
print(n1); print(c1)

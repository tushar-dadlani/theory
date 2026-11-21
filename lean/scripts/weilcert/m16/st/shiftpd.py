# Positive-definiteness of q on finite sets of real shifts, arithmetic side (qref.npz, d = 1).
# lambda_min(Q, G): Q = [q(u_i - u_j)], G = [g(u_i - u_j)] (g = cubic B-spline, L2 Gram of the hat translates),
# = min W(f*f~)/||f||^2 over f = sum c_i hat(. - u_i).  Numeric (float64, Galerkin).
import numpy as np, scipy.linalg as sl
D=np.load('/home/dev/pureport/port308/weil/m16/st/qref.npz'); us,qa,qz=D['us'],D['qa'],D['qz']
grid=us[us<12-1e-9]; qg=qa[:len(grid)]; qzg=qz[:len(grid)]
def qof(x,src):
    k=np.rint(np.abs(x)/0.01).astype(int); return src[k]
def B(x):
    x=np.abs(x); r=np.zeros_like(x); m1=x<=1; m2=(x>1)&(x<=2)
    r[m1]=2/3-x[m1]**2+x[m1]**3/2; r[m2]=(2-x[m2])**3/6; return r
def lam(sh,src=qg):
    X=sh[:,None]-sh[None,:]; Q=qof(X,src); G=B(X)
    e=sl.eigh(Q,G,eigvals_only=True); eq=np.linalg.eigvalsh(Q)
    return e[0],e[1],eq[0],np.linalg.cond(G)
print('q0=%.6e'%qg[0])
print('two-point sets {0,u}: min over u of lambda_min(Q,G)  (Q alone: q0-|q(u)|)')
best=(9,0)
for u in np.arange(0.01,11.99,0.01):
    l=lam(np.array([0,u]))[0]
    if l<best[0]: best=(l,u)
print('  min %.4e at u=%.2f'%best)
print('lattice/sub-lattice shift sets in [0,L]: lambda_min(Q,G) (arith) [zero side] , cond(G)')
for dl in [1.0,0.5,0.25,0.1]:
    for L in [1,2,4,6,8,10,11]:
        sh=np.round(np.arange(0,L+1e-9,dl),2)
        if len(sh)<2: continue
        a=lam(sh); b=lam(sh,qzg)
        print('  delta=%.2f L=%4.1f n=%3d  lmin %.4e  l2 %.4e  [zero %.4e]  minEig(Q) %.3e cond %.1e'%(dl,L,len(sh),a[0],a[1],b[0],a[2],a[3]))
rng=np.random.default_rng(1)
print('random shift sets (n points uniform on 0.01-grid in [0,L]), worst of 200 draws:')
for L in [4,8,11]:
    for n in [3,6,12,24]:
        w=9
        for t in range(200):
            sh=np.unique(np.round(rng.uniform(0,L,n),2))
            if len(sh)<2: continue
            w=min(w,lam(sh)[0])
        print('  L=%d n=%d worst lmin %.4e'%(L,n,w))

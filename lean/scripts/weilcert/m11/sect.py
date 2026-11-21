import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil')
import mpmath as mp, weil
mp.mp.dps=30
def mats(A,k,pole=True):
    d=mp.mpf(2)*A/(k+1)
    lam=weil.vonmangoldt(int(mp.exp(2*A))+3)
    col=[]
    for j in range(k):
        D=j*d
        v=weil.W_entry(d,D,lam)
        if not pole: v-=weil.h_term(d,D)
        col.append(v)
    Q=mp.matrix(k,k); M=mp.matrix(k,k)
    for i in range(k):
        for j in range(k):
            Q[i,j]=col[abs(i-j)]; M[i,j]=weil.G(d,(i-j)*d,0)
    return Q,M
def geig(Q,M,B):
    # restrict to columns of B
    Qb=B.T*Q*B; Mb=B.T*M*B
    L=mp.cholesky(Mb); Li=mp.inverse(L); E,_=mp.eigsy(Li*Qb*Li.T); return sorted(E)[0]
for A in [float(x) for x in sys.argv[2:]]:
    k=int(sys.argv[1])
    for pole in (True,False):
        Q,M=mats(mp.mpf(A),k,pole)
        I=mp.eye(k)
        h=k//2
        Be=mp.matrix(k,h+1); Bo=mp.matrix(k,h)
        for j in range(h+1):
            Be[j,j]=1; Be[k-1-j,j]=1
        for j in range(h):
            Bo[j,j]=1; Bo[k-1-j,j]=-1
        print(A,'pole' if pole else 'nopole','all',mp.nstr(geig(Q,M,I),6),'even',mp.nstr(geig(Q,M,Be),6),'odd',mp.nstr(geig(Q,M,Bo),6),flush=True)

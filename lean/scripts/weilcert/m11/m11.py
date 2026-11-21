import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil')
import mpmath as mp, weil, time
mp.mp.dps=30
def scan(A,k,primes=True):
    d=mp.mpf(2)*A/(k+1)
    lam=weil.vonmangoldt(int(mp.exp(2*A))+3) if primes else [mp.mpf(0)]*3
    col=[weil.W_entry(d,j*d,lam) for j in range(k)]
    Q=mp.matrix(k,k); M=mp.matrix(k,k)
    for i in range(k):
        for j in range(k):
            Q[i,j]=col[abs(i-j)]; M[i,j]=weil.G(d,(i-j)*d,0)
    # generalized eig: L^-1 Q L^-T
    L=mp.cholesky(M); Li=mp.inverse(L)
    S=Li*Q*Li.T
    E,V=mp.eigsy(S)
    return sorted(E)
if __name__=='__main__':
    lam=weil.vonmangoldt(10)
    print('hat check', weil.W_entry(mp.mpf(1),0,lam))
    for A in [float(x) for x in sys.argv[2:]]:
        k=int(sys.argv[1]); t=time.time()
        E=scan(mp.mpf(A),k)
        print(A,k,mp.nstr(E[0],8),mp.nstr(E[1],6),mp.nstr(E[-1],6),round(time.time()-t,1),flush=True)

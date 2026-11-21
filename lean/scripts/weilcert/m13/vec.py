# best odd vector for W_S on k hats at support A, rounded to small integers
import sys, json, os; sys.path.insert(0,'/home/dev/pureport/port308/weil/m13')
import cols, eig, mpmath as mp
A, k, S, scale = sys.argv[1], int(sys.argv[2]), set(int(x) for x in sys.argv[3].split(',') if x), int(sys.argv[4])
fn=f'cols_{A}_{k}.json'
if not os.path.exists(fn): json.dump(cols.cols(A,k),open(fn,'w'))
o=eig.load(A,k); c=eig.col(o,S); Q=eig.toe(c); M=eig.toe([mp.mpf(x) for x in o['M']])
h=k//2; Bo=mp.matrix(k,h)
for j in range(h): Bo[j,j]=1; Bo[k-1-j,j]=-1
Mb=Bo.T*M*Bo; L=mp.cholesky(Mb); Li=mp.inverse(L); E,V=mp.eigsy(Li*(Bo.T*Q*Bo)*Li.T)
i0=min(range(len(E)),key=lambda i:E[i]); v=Bo*(Li.T*V[:,i0])
mx=max(abs(x) for x in v); ci=[int(mp.nint(x/mx*scale)) for x in v]
cv=mp.matrix(ci); r=(cv.T*Q*cv)[0]/(cv.T*M*cv)[0]
print(A,k,S,'lam',mp.nstr(E[i0],6),'c',ci,'rounded quotient',mp.nstr(r,6))

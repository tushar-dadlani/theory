# best odd vector for W_inf on k hats at A, restricted to c piecewise linear in the index with given nodes
import sys, json, numpy as np, itertools
sys.path.insert(0,'/home/dev/pureport/port308/weil/m13')
import eig
A, k = sys.argv[1], int(sys.argv[2])
o = eig.load(A, k); c = np.array([float(x) for x in eig.col(o, set())]); M = np.array([float(x) for x in o['M']])
toe = lambda v: np.array([[v[abs(i-j)] for j in range(k)] for i in range(k)])
Q = toe(c); Mm = toe(M); h = (k-1)//2
def basis(nodes):  # nodes: increasing indices in [0,h), centre h has value 0
    ns = list(nodes)+[h]; B = []
    for j in range(len(nodes)):
        v = np.zeros(k)
        for i in range(h+1):
            if i <= ns[0] and j == 0: v[i] = 1.0 if i == ns[0] else 1.0  # constant extension left of first node
            for t in range(len(ns)-1):
                if ns[t] <= i <= ns[t+1]:
                    s = (i-ns[t])/(ns[t+1]-ns[t])
                    if t == j: v[i] = 1-s
                    if t+1 == j: v[i] = s
        for i in range(h): v[k-1-i] = -v[i]
        v[h] = 0; B.append(v)
    return np.array(B).T
def best(nodes):
    B = basis(nodes); Qb = B.T@Q@B; Mb = B.T@Mm@B
    L = np.linalg.cholesky(Mb); Li = np.linalg.inv(L); E, V = np.linalg.eigh(Li@Qb@Li.T)
    return E[0], B@(Li.T@V[:, 0]), B, Li.T@V[:, 0]
if __name__ == '__main__':
    nodes = [int(x) for x in sys.argv[3].split(',')]; sc = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    e, v, B, y = best(nodes)
    y = y/np.abs(y).max()*sc; yi = np.round(y)
    vi = B@yi; r = (vi@Q@vi)/(vi@Mm@vi)
    print('lam %.5g rounded %.5g nodes' % (e, r), nodes, 'vals', [int(t) for t in yi])

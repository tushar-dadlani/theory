import sys
def jumps(c):
    n=len(c); a=[0]*(n+2)
    for i,ci in enumerate(c):
        a[i]+=ci; a[i+1]-=2*ci; a[i+2]+=ci
    return a
for c in [[-10,-10,-9,-5,0,5,9,10,10],[10,5,-2,0,0,0,2,-5,-10],[-10,-2,3,-2,0,2,-3,2,10]]:
    a=jumps(c); print(c, a, 'nz', sum(1 for x in a if x))

import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m13'); import eig, mpmath as mp
o=eig.load('0.40',79)
r,M=eig.eig(o,[eig.col(o,set()),eig.col(o,{2})])
for x in r: print(mp.nstr(x['e'],6),mp.nstr(x['o'],6))

import sys, json; sys.path.insert(0,'/home/dev/pureport/port308/weil/m13')
import cols, eig, mpmath as mp, os
for A in sys.argv[2:]:
  for k in [int(x) for x in sys.argv[1].split(',')]:
    fn=f'cols_{A}_{k}.json'
    if not os.path.exists(fn): json.dump(cols.cols(A,k),open(fn,'w'))
    o=eig.load(A,k); r,M=eig.eig(o,[eig.col(o,set()),eig.col(o,{2}),eig.col(o,{2,3})])
    print(A,k,'inf e/o',mp.nstr(r[0]['e'],5),mp.nstr(r[0]['o'],5),'| +2 e/o',mp.nstr(r[1]['e'],5),mp.nstr(r[1]['o'],5),'| +23 e/o',mp.nstr(r[2]['e'],5),mp.nstr(r[2]['o'],5),flush=True)

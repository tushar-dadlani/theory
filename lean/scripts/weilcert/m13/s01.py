import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil'); import weil, mpmath as mp
mp.mp.dps=25; lam=weil.vonmangoldt(30); z=[mp.mpf(0)]*3
for D in [0,0.5,1]:
    full=weil.W_entry(mp.mpf(1),mp.mpf(D),lam); inf=weil.W_entry(mp.mpf(1),mp.mpf(D),z)
    print(D,'full',mp.nstr(full,12),'inf',mp.nstr(inf,12),'Lean full',mp.nstr(mp.pi*full,12))

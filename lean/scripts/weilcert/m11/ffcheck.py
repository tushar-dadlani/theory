import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil')
import mpmath as mp, weil
mp.mp.dps=20
for d,D in [(0.15,0),(0.1,0.1),(0.12,0.05)]:
    # f = hat_d(x) + hat_d(x-D) restricted: G = f*f~ entries: W(f*f~) = 2W(d,0)+2W(d,D)
    lam=weil.vonmangoldt(5)
    Wpy=2*weil.W_entry(mp.mpf(d),0,lam)+2*weil.W_entry(mp.mpf(d),mp.mpf(D),lam)
    a=(2*d+D)/2   # f supported in [-d, D+d]: length 2d+D -> centre it, a = d + D/2
    H=lambda t: (d**2*mp.sinc(d*t/2)**4)*abs(1+mp.exp(-1j*D*t))**2
    Om=lambda t: mp.re(mp.digamma(0.25+0.5j*t))-mp.log(mp.pi)
    qh=lambda t: 2*mp.re(mp.exp((0.5+1j*t)*2*a)/(0.5+1j*t)+mp.exp((-0.5+1j*t)*2*a)/(-0.5+1j*t))
    I=mp.quad(lambda t: H(t)*(Om(t)+qh(t)),mp.linspace(0,400,401))*2/(2*mp.pi)
    print(d,D,'Gram',mp.nstr(Wpy,10),'Fourier',mp.nstr(I,10))

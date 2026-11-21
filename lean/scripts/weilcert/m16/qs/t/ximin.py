import mpmath as mp
mp.mp.dps=20
def xi(s): return 0.5*s*(s-1)*mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)
best=None
for i in range(0,21):
  for j in range(0,41):
    s=mp.mpf(0.5)+i*0.05+1j*(-4+j*0.2)+mp.mpf(1e-9)*1j
    v=abs(xi(s))
    if best is None or v<best[0]: best=(v,s)
print("min|xi| on [1/2,3/2]x[-4,4] (s-plane):",best)
# P_k contour constants: on Re w=1/4: |3-iz|=|3-2iy|>=3 ; check far part

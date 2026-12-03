import cmath, math, sys
from zhao import sums, S, isprime
W = 2.6220575542921198  # lemniscate constant = int_1^oo (x^3-x)^(-1/2) dx
for p in [17, 41, 73, 89, 97, 113]:
    (a, b), t = sums(p)
    sp = cmath.sqrt(p); spi = cmath.sqrt(complex(a, b)); spb = cmath.sqrt(complex(a, -b))
    print(p, (a, b), 'S_p=', S(p))
    print('  4 L_p sqrt p/W =', 4*t['p']*sp/W)
    print('  4 L_1/W        =', 4*t['1']/W)
    print('  4 L_pi sqrt(pi)/W =', 4*t['pi']*spi/W, ' 4 L_pib sqrt(pib)/W =', 4*t['pib']*spb/W)
    print('  16 Psi/W  (Psi = sum over H)', 16*t['H']/W, ' check', 4*(t['1']+t['pi']+t['pib']+t['p'])/W)

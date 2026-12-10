"""Step 3 of docs/cube_l1_mod3_probe.md: test the predicted residues against the data.

Prediction (from the collapse, hecke.py, and the 3-adic lemma, exact3.py):  with #B0 = (p^2 - 1)/3,
    Lalg(E_p)    = -p^{1/3} S_p    /(2p),  S_p    = -4 #B0 (mod P)   =>  Lalg(E_p)    = -(p^2 - 1)/3       (mod 3)
    Lalg(E_p^2)  = -p^{2/3} S_p^2  /(2p),  S_p^2  = -4 #B0 (mod P)   =>  Lalg(E_p^2)  = -(p^2 - 1)/(3p)    (mod 3)
(p^{1/3} = p (mod P) since x^3 = x on the residue field F_3).  For p = 2, 5 (mod 9), 3 does not divide (p^2-1)/3,
so neither value is 0 mod 3.  Equivalently Lalg(E_p) = 1 (p = 5 mod 9), 2 (p = 2 mod 9).
Data: lvalues.json (Dirichlet series, all p < 5000) and hecke.json (torsion formula, both twists, p < 700 + extras).
Run: python3 -I mod3_summary.py
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
lv = json.load(open(os.path.join(HERE, "lvalues.json")))
hk = json.load(open(os.path.join(HERE, "hecke.json")))

bad = [r["p"] for r in lv if (r["Lalg"] - (-(r["p"] ** 2 - 1) // 3)) % 3]
print(f"E_p   : {len(lv)} primes p = 2,5 mod 9, 5 <= p < 5000; Lalg = -(p^2-1)/3 mod 3 fails at: {bad}")
print(f"        v3(Lalg) = 0 at all: {all(r['v3'] == 0 for r in lv)}")
bad2 = []
for r in hk:
    p = r["p"]
    L2 = round(r["Lalg_p2"])
    pred = (-((p * p - 1) // 3) * pow(p, -1, 3)) % 3
    if L2 % 3 != pred:
        bad2.append(p)
print(f"E_p^2 : {len(hk)} primes (torsion formula); Lalg = -(p^2-1)/(3p) mod 3 fails at: {bad2}")
for r9 in (2, 5):
    print(f"  p = {r9} mod 9: Lalg(E_p) mod 3 = {sorted({r['mod3'] for r in lv if r['r9'] == r9})}, "
          f"Lalg(E_p^2) mod 3 = {sorted({round(r['Lalg_p2']) % 3 for r in hk if r['r9'] == r9})}")
# p = 8 mod 9 control: chi(omega) = 1, collapse unavailable, L(E_p,1) = 0 (root number -1)

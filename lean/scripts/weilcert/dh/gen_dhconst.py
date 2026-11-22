"""Write CxDHConst.lean: zeta(3,3/4), zeta(4,3/4), S' = psi(3/4)+gamma, and the tail certificate of (k+3/4)^-4.
Adapted from /home/dev/pureport/port308/weil/tele/{emitq,gen_quarter}.py (offset 1 -> 3: y = 4j+7)."""
import sys, math
sys.path.insert(0, '/home/dev/pureport/port308/dh/gen')
from fractions import Fraction as Fr
import mpmath as mp
from tailcert import formal_F, make_T, padd, psub, pmul, ppow, pcomp, ptrim, peval
mp.mp.dps = 50
OUT = sys.argv[1]
N, K = 20, 10; E = K + 1

def horner_nat(c, v='m'):
    c = ptrim(c)
    if not c: return '0'
    e = str(c[-1])
    for x in reversed(c[:-1]): e = f'({e} * {v} + {x})'
    return e
def horner_int(c, v='y'):
    c = ptrim(c)
    if not c: return '0'
    f = lambda x: f'({x})' if x < 0 else str(x)
    e = f(c[-1])
    for x in reversed(c[:-1]): e = f'({e} * {v} + {f(x)})'
    return e

def build(kind, eps):
    if kind[0] == 'z':
        s = kind[1]; fco = {s: 1}
    else:
        fco = {l + 1: -Fr(-1, 4) ** l for l in range(1, 80)}
    a = formal_F(fco, K + 2)
    out = {}
    y = [4 * N + 7, 4]; y4 = [4 * N + 11, 4]; jp2 = [N + 2, 1]
    for sign, tag in ((1, 'U'), (-1, 'L')):
        P, d = make_T(a, K, sign * eps, E)
        Py = pcomp(P, y); Py4 = pcomp(P, y4)
        yE = ppow(y, E); y4E = ppow(y4, E)
        if kind[0] == 'z':
            n1 = [4 ** s]; g1 = pmul([d], pmul(ppow(y, E - s), y4E)); g2 = yE; g3 = y4E
        else:
            n1 = [1]; g1 = pmul([d], pmul(ppow(y, E - 1), y4E)); g2 = pmul(yE, jp2); g3 = pmul(y4E, jp2)
        lhs = padd(pmul(n1, g1), pmul(Py4, g2)); rhs = pmul(Py, g3)
        R = ptrim(psub(rhs, lhs) if sign > 0 else psub(lhs, rhs))
        ok = all(c >= 0 for c in R)
        res = dict(P=P, d=d, R=R, ok=ok)
        if sign > 0:
            res['ok'] = ok and all(c >= 0 for c in Py); res['Py'] = Py
        else:
            C = 1
            while True:
                R2 = ptrim(psub(pmul([C * d], yE), pmul(Py, [1, 1])))
                if all(c >= 0 for c in R2): break
                C *= 2
            res['C'] = C; res['R2'] = R2
        out[tag] = res
    return out

def search(kind):
    best = None
    for k in range(-6, 60):
        eps = Fr(2) ** (-k); o = build(kind, eps)
        if o['U']['ok'] and o['L']['ok']: best = (eps, o)
    return best

def Tval(P, d, j):
    y = 4 * j + 7; return Fr(peval(P, y), d * y ** E)

def tsum(kind):
    if kind[0] == 'z':
        s = kind[1]; return sum(Fr(4 ** s, (4 * k + 3) ** s) for k in range(N + 1))
    return sum(Fr(1, (k + 1) * (4 * k + 3)) for k in range(N + 1))

def lean_cert(name, kind, eps, o, tname):
    L = []
    for tag in ('U', 'L'):
        r = o[tag]; P, d = r['P'], r['d']
        pn, cn = f'dhp{tag}{name}', f'dhc{tag}{name}'
        L.append(f'/-- {"Upper" if tag=="U" else "Lower"} certificate numerator, in `y = 4j+7`. -/')
        L.append(f'def {pn} (y : Int) : Int := {horner_int(P)}')
        L.append(f'def {cn} (j : Nat) : Q := ⟨{pn} ((4 * j + 7 : Nat) : Int), {d} * (4 * j + 7) ^ {E},')
        L.append(f'  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩')
        Y = f'(4 * ({N} + m) + 7)'; Y4 = f'(4 * ({N} + m) + 11)'; J2 = f'({N} + m + 2)'
        if kind[0] == 'z':
            s = kind[1]
            G = f'{d} * {Y} ^ {E} * {Y4} ^ {E}'
            g1 = f'{d} * {Y} ^ {E - s} * {Y4} ^ {E}'; g2 = f'{Y} ^ {E}'; g3 = f'{Y4} ^ {E}'
            Gpos = 'Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))'
        else:
            G = f'{d} * {Y} ^ {E} * {Y4} ^ {E} * {J2}'
            g1 = f'{d} * {Y} ^ {E - 1} * {Y4} ^ {E}'; g2 = f'{Y} ^ {E} * {J2}'; g3 = f'{Y4} ^ {E} * {J2}'
            Gpos = 'Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))) (Nat.succ_pos _)'
        lem = 'q3_le' if tag == 'U' else 'q3_ge'
        L.append(f'theorem {cn}_step (m : Nat) :')
        if tag == 'U':
            L.append(f'    Q.Le ({tname} ({N} + m + 1) + {cn} ({N} + m + 1)) ({cn} ({N} + m)) :=')
        else:
            L.append(f'    Q.Le ({cn} ({N} + m)) ({tname} ({N} + m + 1) + {cn} ({N} + m + 1)) :=')
        tdef = tname.split()[0]
        L.append(f'  {lem} ({G}) ({g1}) ({g2}) ({g3})')
        L.append(f'    ({Gpos})')
        L.append(f'    (by first | (simp only [{tdef}]; done) | (simp only [{tdef}]; ring)) (by first | (simp only [{cn}]; done) | (simp only [{cn}]; ring)) (by first | (simp only [{cn}]; done) | (simp only [{cn}]; ring))')
        L.append(f'    (le_of_sub_eq_nat {horner_nat(r["R"])}')
        L.append(f'      (by simp only [{tdef}, {cn}, {pn}]; push_cast; ring))')
        if tag == 'U':
            L.append(f'theorem {cn}_nn (m : Nat) : Q.Le 0 ({cn} ({N} + m)) :=')
            L.append(f'  tq_nonneg_of (le_of_sub_eq_nat {horner_nat(r["Py"])} (by simp only [{cn}, {pn}]; push_cast; ring))')
        else:
            L.append(f'theorem {cn}_small (m : Nat) : Q.Le ({cn} ({N} + m)) ⟨{r["C"]}, m + 1, Nat.succ_pos m⟩ :=')
            L.append(f'  q_le_frac (le_of_sub_eq_nat {horner_nat(r["R2"])} (by simp only [{cn}, {pn}]; push_cast; ring))')
        L.append('')
    return '\n'.join(L)

# crude-bound polynomials
def crude_z_base():  # 16 (j+1)(j+2) <= 2 (4j+7)^2 : difference
    return ptrim(psub(pmul([2], ppow([7, 4], 2)), pmul([16], pmul([1, 1], [2, 1]))))
def crude_S():  # [ (j+2) + 2 (j+2)(4j+7) ] (j+1) <= 2 (j+2)(4j+7)(j+2)
    a = pmul(padd([2, 1], pmul([2], pmul([2, 1], [7, 4]))), [1, 1])
    b = pmul([2], pmul(pmul([2, 1], [7, 4]), [2, 1]))
    return ptrim(psub(b, a))
cz = crude_z_base(); cs = crude_S()
assert all(c >= 0 for c in cz) and all(c >= 0 for c in cs), (cz, cs)
def hpoly(c, v='j'):
    c = ptrim(c); terms = []
    for i, x in enumerate(c):
        if x == 0: continue
        terms.append(f'{x}' if i == 0 else (f'{x} * {v}' if i == 1 else f'{x} * {v} * {v}'))
    return ' + '.join(reversed(terms))

HEAD = r'''/-
  TDLean.Constructive.CxDHConst -- **W1188: `ζ(3, 3/4)`, `ζ(4, 3/4)` and `S′ = ψ(3/4) + γ` as named constructive
  reals with certified enclosures (the Davenport–Heilbronn control, step 1)**.

  CONTROL, NOT PROGRESS ON RH. Moves W1188–W1192 build a control experiment on the Davenport–Heilbronn function
  `f(s) = Σ a(n) n^{−s}`, `a = (1, κ, −κ, −1, 0)` periodic mod 5, a function KNOWN TO VIOLATE ITS OWN Riemann
  hypothesis (zeros off the line, e.g. near `0.8085 + 85.699i`). It has a functional equation of ζ's kind but no
  Euler product. The control shows that the Weil-positivity criterion of moves 16–18 is a real constraint which the
  functional equation alone does not imply. It says nothing about ζ; RH stays open.

  The Γ-factor of `f` is `Γ((s+1)/2)` (odd character), so its archimedean term involves `ψ(3/4 + it/2)` where ζ has
  `ψ(1/4 + it/2)`; this module supplies the constants of the shift `3/4` (the analogue of `CxQuarterConst`, W883):
  * **`Cx.dhur3 e = ζ(e+2, 3/4) = Σ_{k≥0} (k + 3/4)^{−(e+2)}`** (terms `dhT3 e k = 4^{e+2}/(4k+3)^{e+2}`, a `TSer`);
  * **`Cx.dhDig3 = Σ_{k≥0} (1/(k+1) − 1/(k+3/4))`** (`= ψ(3/4) + γ = π/2 − 3 log 2`), as `−Σ dsT3 k`,
    `dsT3 k = 1/((k+1)(4k+3))`;
  * enclosures `dhur3_1_in`, `dhur3_2_in`, `dhDig3_in` (width about `10⁻¹⁵`) and the tail certificate
    **`Cx.dhcUZ4`** of `Σ (k+3/4)^{−4}` used for the digamma series; the exact sum of 21 terms plus a telescoping
    certificate `T(j) = P(4j+7)/(d (4j+7)^{11})`, each step a polynomial identity in `m` with natural remainder
    (generator `/home/dev/pureport/port308/dh/gen/gen_dhconst.py`, adapted from `weil/tele/gen_quarter.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQuarterConst

namespace TDLean.Constructive

open Q

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Cx

/-! ## The terms -/

/-- `(k + 3/4)^{−(e+2)} = 4^{e+2}/(4k+3)^{e+2}`. -/
def dhT3 (e k : Nat) : Q := ⟨((4 ^ (e + 2) : Nat) : Int), (4 * k + 3) ^ (e + 2), Nat.pow_pos (Nat.succ_pos _)⟩

theorem dh3_crude_nat (j : Nat) : ∀ e, 4 ^ (e + 2) * ((j + 1) * (j + 2)) ≤ 2 * (4 * (j + 1) + 3) ^ (e + 2)
  | 0 => Nat.le.intro (k := CZB) (by ring)
  | e + 1 => by
    have ih := dh3_crude_nat j e
    calc 4 ^ (e + 1 + 2) * ((j + 1) * (j + 2)) = 4 * (4 ^ (e + 2) * ((j + 1) * (j + 2))) := by ring
      _ ≤ (4 * (j + 1) + 3) * (2 * (4 * (j + 1) + 3) ^ (e + 2)) := Nat.mul_le_mul (by omega) ih
      _ = 2 * (4 * (j + 1) + 3) ^ (e + 1 + 2) := by ring

theorem dh3_nonneg (e k : Nat) : Q.Le 0 (dhT3 e k) := tq_nonneg_of (Int.natCast_nonneg _)

theorem dh3_crude (e j : Nat) : Q.Le (dhT3 e (j + 1) + wtw (j + 1)) (wtw j) := by
  have h := dh3_crude_nat j e
  have h2 : (4 ^ (e + 2) * (j + 1 + 1) + 2 * (4 * (j + 1) + 3) ^ (e + 2)) * (j + 1) ≤
      2 * ((4 * (j + 1) + 3) ^ (e + 2) * (j + 1 + 1)) := by
    calc _ = 4 ^ (e + 2) * ((j + 1) * (j + 2)) + 2 * (4 * (j + 1) + 3) ^ (e + 2) * (j + 1) := by ring
      _ ≤ 2 * (4 * (j + 1) + 3) ^ (e + 2) + 2 * (4 * (j + 1) + 3) ^ (e + 2) * (j + 1) :=
        Nat.add_le_add_right h _
      _ = _ := by ring
  unfold Q.Le; simp only [add_num, add_den, dhT3, wtw]
  have h3 := Int.ofNat_le.2 h2
  push_cast at h3 ⊢; exact h3

def dhS3 (e : Nat) : TSer := ⟨dhT3 e, dh3_nonneg e, dh3_crude e⟩

/-- **The Hurwitz zeta value `ζ(e+2, 3/4) = Σ_{k≥0} (k + 3/4)^{−(e+2)}`**. -/
def dhur3 (e : Nat) : R := (dhS3 e).toR

/-- `1/((k+1)(4k+3))`. -/
def dsT3 (k : Nat) : Q := ⟨1, (k + 1) * (4 * k + 3), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩

/-- `dsT3 k = 1/(k + 3/4) − 1/(k+1)`. -/
theorem ds3_term (k : Nat) : Q.Eqv (dsT3 k) (⟨4, 4 * k + 3, Nat.succ_pos _⟩ + -invSucc k) := by
  unfold dsT3; tlq

theorem ds3_crude (j : Nat) : Q.Le (dsT3 (j + 1) + wtw (j + 1)) (wtw j) := by
  unfold Q.Le; simp only [add_num, add_den, dsT3, wtw]
  apply le_of_sub_eq_nat (CSP); push_cast; ring

def dsS3 : TSer := ⟨dsT3, fun _ => tq_nonneg_of (by show (0 : Int) ≤ 1; decide), ds3_crude⟩

/-- **`S′ = Σ_{k≥0} (1/(k+1) − 1/(k+3/4))`** (`= ψ(3/4) + γ`), as `−Σ dsT3 k`. -/
def dhDig3 : R := -dsS3.toR

'''.replace('CZB', hpoly(cz)).replace('CSP', hpoly(cs))

def main():
    pieces = [HEAD]
    for name, kind, tname, Rn, ex in (('Z3', ('z', 3), 'dhT3 1', 'dhur3 1', mp.zeta(3, mp.mpf(3) / 4)),
                                      ('Z4', ('z', 4), 'dhT3 2', 'dhur3 2', mp.zeta(4, mp.mpf(3) / 4)),
                                      ('S', ('S',), 'dsT3', None, -(mp.pi / 2 - 3 * mp.log(2)))):
        eps, o = search(kind)
        pieces.append(f'/-! ## Certificates for `{tname}` from `N = {N}` (ε = {eps}) -/\n')
        pieces.append(lean_cert(name, kind, eps, o, tname))
        q = tsum(kind); sc = 10 ** 17
        lo = q + Tval(o['L']['P'], o['L']['d'], N); hi = q + Tval(o['U']['P'], o['U']['d'], N)
        l = math.floor(lo * sc); h = math.ceil(hi * sc)
        assert mp.mpf(l) / sc <= ex <= mp.mpf(h) / sc, (name, l, h, ex)
        print(name, l, h, (h - l) / sc, file=sys.stderr)
        S = 'dhS3 ' + tname.split()[1] if kind[0] == 'z' else 'dsS3'
        lo_ = f'⟨{l}, {sc}, by decide⟩'; hi_ = f'⟨{h}, {sc}, by decide⟩'
        core = (f'  ⟨R.le_trans (R.ofQ_le (by decide +kernel)) (({S}).le_lo dhcL{name}_step dhcL{name}_small),\n'
                f'   R.le_trans (({S}).le_up dhcU{name}_step dhcU{name}_nn) (R.ofQ_le (by decide +kernel))⟩\n')
        if Rn:
            nm = 'dhur3_' + tname.split()[1] + '_in'
            pieces.append(f'/-- **`{Rn} ∈ [{l}, {h}]·10⁻¹⁷`.** -/\n'
                          f'theorem {nm} : R.Le (R.ofQ {lo_}) ({Rn}) ∧ R.Le ({Rn}) (R.ofQ {hi_}) :=\n' + core)
        else:
            pieces.append(f'theorem dsS3_in : R.Le (R.ofQ {lo_}) dsS3.toR ∧ R.Le dsS3.toR (R.ofQ {hi_}) :=\n' + core)
            nlo = f'⟨-{h}, {sc}, by decide⟩'; nhi = f'⟨-{l}, {sc}, by decide⟩'
            pieces.append(f'/-- **`S′ ∈ [−{h}, −{l}]·10⁻¹⁷`** (`S′ = π/2 − 3 log 2 ≈ −0.5087`). -/\n'
                          f'theorem dhDig3_in : R.Le (R.ofQ {nlo}) dhDig3 ∧ R.Le dhDig3 (R.ofQ {nhi}) :=\n'
                          f'  ⟨R.le_trans (fun n => R.le_refl (R.ofQ {nlo}) n) (R.neg_le_neg dsS3_in.2),\n'
                          f'   R.le_trans (R.neg_le_neg dsS3_in.1) (fun n => R.le_refl (R.ofQ {nhi}) n)⟩\n')
    pieces.append('end Cx\n\nend TDLean.Constructive\n')
    open(OUT, 'w').write('\n'.join(pieces))
main()

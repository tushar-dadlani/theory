"""Generate the choice-free certificate `Λ_p'(1)` apart from 0 for x³ + y³ = p, p ≡ 4, 7, 8 (mod 9) prime, long
heads: `lean/TDLean/Millennium/BSDCubeDer<p>.lean` instantiating `BSDCubeDerM.cube_der_apartCM` (p ≡ 4, 8) or
`cube_der_apartKM` (p ≡ 7). Same data as der_gen.py (scale, tables `TabsE`, head `N0`), with

* the head coefficients as a Braun tree `trD<p>` checked by `TbOKXR` (zeros off n ≡ 1 mod 3, coprime splits
  `stD<p>`, theta rows with the fast symbol `chiXM p w`, `w = wS p`), as certM_gen.py;
* the rational check `CcE ≥ T` in pieces of `CH` terms (`LwE_ge_step`, `CcE_of_Lw`, checkpoints rounded down
  to denominator 10¹²).

Run: python3 -I der_genM.py p [outdir] [--frac=F] [--k=K] [--chunk] [--fast]
  --frac=F  target CcE ≥ F·I'(1) (default 0.3; 0.05 per docs/bsd_cube_frontier_model.md §2.3);
  --k=K     ε = 1/(K + 1) in the tables (default 10⁴; 10⁶ raises the loss floor by 0.03–0.2);
  --chunk   the `List Int` literals of U, L in chunks of CHUNK entries joined by `++` (a 6367-entry literal
            overflows the elaborator's stack, BSDCubeDer1021);
  --fast    the table check `TbOKF` of `BSDCubeApFast` (character formula at the primes) and
            `cube_der_apartCF/KF`; declarations `…DF<p>`, module `BSDCubeDerF<p>` (implies --chunk).
  d["stage"] = S (certF_gen.py --stage=S): the kernel checks that contain `pwQ r n` with n > S (the U/L chunks,
            `hUe`, the last Cc check) go through `BSDCubeDerStage.stage_ok`, evaluating `pwQ r S, pwQ r 2S, …`
            first; without it `n ≳ 6500` overflows the kernel's stack (BSDCubeDerF1151, N0 = 6578).
  d["tel3"] = j (certF_gen.py --tel3=j): the tables `TabsE3` of order j of BSDCubeApFast4 (`cube_der_apartCF3/KF3`).
  Without the flags the output is the committed one.
"""
import os
import sys
from fractions import Fraction as F
from math import ceil, floor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from der_gen import plan, qlit, wrap_ints, K, TB, D, BT  # noqa: E402
from cert_gen import IQ, ILO  # noqa: E402
from certM_gen import split, braun, mbs, FAST_ENTRIES  # noqa: E402
import apfast  # noqa: E402

CH = 250            # head terms per rational check
ROWBUDGET = 4000    # theta rows per table chunk
ENTRIES = 300       # entries per table chunk
TBS = 400           # entries per streamed U, L chunk
CHUNK = 1500        # entries per `List Int` literal with --chunk


def int_lists(name, xs, chunk):
    """`def name : List Int := [...]`, or (chunk) chunk defs joined by `++`."""
    pre = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n"
    import certM_gen
    if not chunk or (len(xs) <= CHUNK and not certM_gen.COMPACT):
        return None
    parts = [xs[i:i + CHUNK] for i in range(0, len(xs), CHUNK)]
    out = []
    for j, ch in enumerate(parts):
        if certM_gen.COMPACT:  # the `listZ%` literal of BSDCubeTreeLit
            lit = "listZ% \"" + " ".join(str(x) for x in ch) + "\""
            out.append(f"{pre}def {name}_{j} : List Int := {lit}\n")
            continue
        out.append(f"{pre}def {name}_{j} : List Int :=\n{wrap_ints(ch)}\n")
    out.append(f"def {name} : List Int := " + " ++ ".join(f"{name}_{j}" for j in range(len(parts))) + "\n")
    return "\n".join(out)


def wS(p):
    for j in range(p - 1, -1, -1):
        if (j * j + j + 1) % p == 0:
            return j
    return 0


def checkpoints(d):
    p, N0 = d["p"], d["N0"]
    A, U, L = d["A"], d["U"], d["L"]
    eH, eL = d["eH"], d["eL"]
    Um = lambda m: IQ * (eH * F(1, m + 1))  # noqa: E731
    iLo = lambda m: ILO * (eL * F(1, m + 1))  # noqa: E731

    def hd(m):
        t = A[m]
        return t * (Um(m) * F(U[m], D)) if t < 0 else t * (iLo(m) * F(L[m], D))
    bnd = list(range(CH, N0, CH)) + [N0]
    xs = []
    s = hd(0)
    for m in range(1, bnd[0] + 1):
        if A[m] != 0:
            s += hd(m)
    xs.append(F(floor(s * D), D))
    for i in range(1, len(bnd)):
        s = xs[-1]
        for m in range(bnd[i - 1] + 1, bnd[i] + 1):
            if A[m] != 0:
                s += hd(m)
        xs.append(F(floor(s * D), D))
    a, b = d["a"], d["b"]
    r = F(a, a + b + 1)
    Kt = F(a + b + 1, b + 1)
    At = BT * (IQ * eH) * Um(N0 + 1)
    tail = Kt * At * r ** (N0 + 2)
    T = F(floor((xs[-1] - tail) * 1000), 1000)
    assert T > 0
    return bnd, xs, T


def lean_file(d, fast=False, chunk=False):
    if fast:
        with apfast.compact():
            return _lean_file(d, fast=fast, chunk=chunk)
    return _lean_file(d, fast=fast, chunk=chunk)


def _lean_file(d, fast=False, chunk=False):
    p, N0, M = d["p"], d["N0"], d["M"]
    chunk = chunk or fast
    S = d.get("stage", 0)

    def dec(n, bases):
        """`(by decide +kernel)` for a check containing `pwQ b n'` (n' ≤ n), staged at multiples of S."""
        st = [f"decide (Q.Le 0 (pwQ {b} {j}))" for j in range(S, n, S) for b in bases] if S else []
        if not st:
            return "(by decide +kernel)"
        return f"(stage_ok (a := {' && '.join(st)}) (by decide +kernel))"
    kC = -(27 * p * p + 1) // 4
    isK = p % 9 == 7
    sc = f"scK {p} h5D{p}" if isK else f"scC {p} h5D{p}"
    V = "GQValidK" if isK else "GQValidC"
    apart = "cube_der_apartKM" if isK else "cube_der_apartCM"
    rr = f"(rr {d['a']} {d['b']})"
    g = f"gD{p}"
    w0 = wS(p)
    bnd, xs, T = checkpoints(d)
    dd = ceil(1 / (2 * T))
    assert F(1, dd + 1) <= T + T
    sp = [split(m + 1) for m in range(N0 + 1)]
    tbl = d["A"]
    for m in range(N0 + 1):
        if sp[m]:
            u, v = sp[m], (m + 1) // sp[m]
            assert tbl[m] == tbl[u - 1] * tbl[v - 1]
    if fast:
        sp, pdF = apfast.fast_data(4 * kC + 1, tbl)
        apart = apart[:-1] + "F"
    T2 = "2" if d.get("tel2") else ""   # second-order tables (BSDCubeApFast3, `--tel2`)
    if d.get("tel3") is not None:       # dyadic tables of order j (BSDCubeApFast4, `--tel3=j`)
        T2 = "3"
    kj = f"{d['k']} {d['tel3']}" if T2 == "3" else f"{d['k']}"
    apart += T2
    out = []
    w = out.append
    w(f"""/-
  TDLean.Millennium.BSDCubeDer{p} -- **`x³ + y³ = {p}`: the certificate `Λ_{p}'(1) ≠ 0`** (choice-free).

  Generated by `scripts/explore/cubesum/der_genM.py {p}{d.get('flags', '')}`. An instance of the generic certificate of `BSDCubeDerM`
  (`{apart}`) for `y² + y = x³ − {-kC}` (`4k + 1 = −27·{p}²`, the minimal model of `x³ + y³ = {p}`,
  conductor `{d['N']}`, scale `{sc.split()[0]}`, root number `−1`):

  * `{g}`: `e^ℓ ∈ [{float(d['eL']):.6f}, {float(d['eH']):.6f}]`, `r = {d['a']}/{d['a'] + d['b'] + 1} ≥ e^{{−λ₀}}`,
    `e₀ = {float(d['e0']):.8f} ≤ e^{{−λ₀}}`, `ε = 1/{d['k'] + 1}`;
  * the tables `UD{p}`, `LD{p}` (`m ≤ {M}`, denominators `10¹²`, `TabsE{T2}`), the head `a₁, …, a_{N0 + 1}` as the tree
    `trD{p}` ({"`TbOKF`: zeros, coprime splits and prime powers `stD" + str(p) + "`, the character formula at the primes `pdD" + str(p) + "`" if fast else f"`TbOKXR`: zeros, coprime splits `stD{p}`, theta rows of `chiXM {p} {w0}`, `wS {p} = {w0}`"});
  * `CcD{p}_ge`: `CcE ≥ {T}` (numerically `CcE ≈ {float(d['Cc']):.4f}`, `I'(1) ≈ {d['I1']:.4f}`), checked in
    {len(bnd)} pieces from checkpoints; so **`LamD{p}_der_apart`**: `Λ_{p}'(1) = LamPED ({sc}) (−1) aₙ (1)` is
    apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.{("BSDCubeApFast" + {"": "", "2": "3", "3": "4"}[T2]) if fast else "BSDCubeDerM"}{chr(10) + "import TDLean.Millennium.BSDCubeDerStage" if S else ""}

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

{f"theorem isPrimeD{p} : IsPrime {p} := primeF_ok (by decide +kernel)" if fast else f"""theorem isPrimeD{p} : IsPrime {p} := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> first | (left; rfl) | (right; rfl) | exact absurd hd (by decide)⟩"""}

theorem h5D{p} : 5 ≤ {p} := by decide

theorem p9D{p} : {p} % 9 = {p % 9} := rfl

theorem hkD{p} : 4 * ({kC} : ℤ) + 1 = Ec {p} := by decide

{"" if fast else f"theorem hwD{p} : wS {p} = {w0} := by decide +kernel"}

/-- Joining two consecutive chunks of a kernel check. -/
theorem joinD{p} {{P : ℕ → Prop}} {{B L : ℕ}} (h1 : ∀ m, m < B → P m) (h2 : ∀ i, i < L → P (B + i)) :
    ∀ m, m < B + L → P m := fun m hm =>
  (Nat.lt_or_ge m B).elim (h1 m) fun h => by
    have h3 := h2 (m - B) (by omega)
    rwa [Nat.add_sub_of_le h] at h3

/-- The rational data of the scale. -/
def {g} : GQ := ⟨{qlit(d['eL'])}, {qlit(d['eH'])}, {qlit(d['fL'])}, {qlit(d['fH'])}, {d['Ki']}⟩

set_option maxRecDepth 100000 in
theorem VD{p} : {V} {p} h5D{p} {g} where
  hEh0 := by decide +kernel
  hEh := by decide +kernel
  hFl := by decide +kernel
  hFh0 := by decide +kernel
  hFh := by decide +kernel
  hEl := by decide +kernel
  eL0 := by decide +kernel
  eH0 := by decide +kernel
  fL0 := by decide +kernel
  fH0 := by decide +kernel
  hinv := by decide +kernel

/-- `n/10¹²`. -/
def qDD{p} (n : Int) : Q := ⟨n, 1000000000000, by decide⟩

def e0D{p} : Q := {qlit(d['e0'])}

set_option maxRecDepth 100000 in
/-- `e^{{−q₀}} ≤ r`. -/
theorem hGD{p} : R.Le (GkE {g} 1) (R.ofQ {rr}) :=
  Gk1_leE {g} _ (K := {K}) (by decide +kernel) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `e₀ ≤ e^{{−λ₀}}`. -/
theorem he0D{p} : R.Le (R.ofQ e0D{p}) (R.exp (-R.exp (LbPE ({sc}) 0))) :=
  e0E ({sc}) {g} VD{p}.ok (qbU * {g}.fH) e0D{p} (K := {K}) (by decide +kernel) (Q.le_refl _)
    (by unfold e0D{p}; decide +kernel) (by unfold e0D{p}; decide)

{int_lists(f"UD{p}n", d['U'], chunk) or f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The upper table (numerators over `10¹²`). -/
def UD{p}n : List Int :=
{wrap_ints(d['U'])}"""}

{int_lists(f"LD{p}n", d['L'], chunk) or f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The lower table (numerators over `10¹²`). -/
def LD{p}n : List Int :=
{wrap_ints(d['L'])}"""}

def UD{p} : List Q := UD{p}n.map qDD{p}
def LD{p} : List Q := LD{p}n.map qDD{p}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `a₁, …, a_{N0 + 1}` of `y² + y = x³ − {-kC}` (Braun tree). -/
def trD{p} : BTM ℤ := {braun(tbl)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The coprime splits (`0`: rows or zero). -/
def stD{p} : BTM ℕ := {braun(sp)}
{f"""
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The prime data `(a, b, w)`: `π = a + bω` primary of norm `n`, `n ∣ w² + w + 1`, `n ∣ a + bw`. -/
def pdD{p} : BTM (ℤ × ℤ × ℤ) := {braun([apfast.pd_lit(x) for x in pdF])}
""" if fast else ""}
/-- The head as a list. -/
abbrev AD{p} : List ℤ := trD{p}.toL {N0 + 1}
""")

    def chunked(name, pred, bounds, total):
        nch = len(bounds) - 1
        for c in range(nch):
            A0, Ln = bounds[c], bounds[c + 1] - bounds[c]
            w("set_option maxRecDepth 100000 in")
            if c == 0:
                w(f"theorem {name}_{c} : ∀ m, m < {Ln} → {pred('m')} := by decide +kernel\n")
            else:
                w(f"theorem {name}_{c} : ∀ i, i < {Ln} → {pred(f'({A0} + i)')} := by decide +kernel\n")
        w("set_option maxHeartbeats 4000000 in")
        w(f"theorem {name} : ∀ m, m < {total} → {pred('m')} := by")
        P = f"(P := fun m => {pred('m')})"
        w(f"  have H0 := {name}_0")
        for c in range(1, nch):
            w(f"  have H{c} := joinD{p} {P} H{c - 1} {name}_{c}")
        w(f"  exact H{nch - 1}")
        w("")

    def even_bounds(n, step):
        return list(range(0, n, step)) + [n]

    def row_bounds():
        b, acc, cnt = [0], 0, 0
        for m in range(N0 + 1):
            n = m + 1
            cost = (2 * mbs(n) + 1) if (n % 3 == 1 and sp[m] == 0 and not fast) else 0
            if (acc + cost > ROWBUDGET or cnt >= (FAST_ENTRIES if fast else ENTRIES)) and m > b[-1]:
                b.append(m)
                acc, cnt = 0, 0
            acc += cost
            cnt += 1
        return b + [N0 + 1]

    propU = lambda m: (f"Q.Le (lgQ UD{p} ({m} + 1) + invSucc {m} * (pwQ {rr} ({m} + 1) + invSucc {d['k']} * "  # noqa
                       f"(UmE {g} {m} * pwQ {rr} ({m} + 1)))) (lgQ UD{p} {m})")
    propL = lambda m: (f"Q.Le (lgQ LD{p} {m}) (lgQ LD{p} ({m} + 1) + invSucc ({m} + 1) * (pwQ e0D{p} ({m} + 2) + "  # noqa
                       f"-(invSucc {d['k']} * (UmE {g} ({m} + 1) * pwQ {rr} ({m} + 2)))))")
    def streamed(name, pred, proof, bounds, total):
        nch = len(bounds) - 1
        for c in range(nch):
            A0, Ln = bounds[c], bounds[c + 1] - bounds[c]
            w("set_option maxRecDepth 100000 in")
            w(f"theorem {name}_{c} : ∀ i, i < {Ln} → {pred(f'({A0} + i)')} :=")
            w(f"  {proof(Ln, A0)}\n")
        w("set_option maxHeartbeats 4000000 in")
        w(f"theorem {name} : ∀ m, m < {total} → {pred('m')} := by")
        P = f"(P := fun m => {pred('m')})"
        w(f"  have H0 : ∀ m, m < {bounds[1]} → {pred('m')} := fun m hm => by")
        w(f"    have h := {name}_0 m hm")
        w("    rwa [Nat.zero_add] at h")
        for c in range(1, nch):
            w(f"  have H{c} := joinD{p} {P} H{c - 1} {name}_{c}")
        w(f"  exact H{nch - 1}")
        w("")

    propU = lambda m: f"PU{T2} {g} {rr} {kj} UD{p} {m}"  # noqa: E731
    propL = lambda m: f"PL{T2} {g} {rr} e0D{p} {kj} LD{p} {m}"  # noqa: E731
    streamed(f"tUD{p}", propU, lambda Ln, A0: f"chkU{T2}_ok {g} {rr} {kj} UD{p} {Ln} {A0} {dec(A0 + 1, [rr])}",
             even_bounds(M, TBS), M)
    streamed(f"tLD{p}", propL,
             lambda Ln, A0: f"chkL{T2}_ok {g} {rr} e0D{p} {kj} LD{p} {Ln} {A0} {dec(A0 + 2, [rr, f'e0D{p}'])}",
             even_bounds(M, TBS), M)
    w(f"""set_option maxRecDepth 100000 in
theorem tabsD{p} : TabsE{T2} {g} {rr} e0D{p} {kj} UD{p} LD{p} {M} where
  hU := tUD{p}
  hUe := {dec(M + 1, [rr])[1:-1] if S else "by decide +kernel"}
  hL := tLD{p}
  hLe := by decide +kernel
""")
    if fast:
        chunked(f"htbD{p}", lambda m: f"TbOKF (4 * ({kC} : ℤ) + 1) trD{p} stD{p} pdD{p} {m}", row_bounds(), N0 + 1)
    else:
        chunked(f"htbD{p}", lambda m: f"TbOKXR {p} {w0} trD{p} stD{p} {m}", row_bounds(), N0 + 1)
    # checkpoints
    for i, x in enumerate(xs):
        w(f"def XD{p}_{i} : Q := {qlit(x)}\n")
    args = f"{g} UD{p} LD{p} AD{p}"
    w("set_option maxRecDepth 100000 in")
    w(f"theorem lwD{p}_0 : Q.Le XD{p}_0 (LwE {args} {bnd[0]}) := by unfold XD{p}_0; decide +kernel\n")
    for i in range(1, len(bnd)):
        Nk, kk = bnd[i - 1], bnd[i] - bnd[i - 1]
        w("set_option maxRecDepth 100000 in")
        dr = f"(UD{p}.drop {Nk + 1}) (LD{p}.drop {Nk + 1}) (AD{p}.drop {Nk + 1}) {Nk + 1} {kk}"
        w(f"theorem lwFD{p}_{i} : Q.Le XD{p}_{i} (LwS {g} {dr} XD{p}_{i - 1}) := by")
        w(f"  unfold XD{p}_{i} XD{p}_{i - 1}; decide +kernel\n")
        w(f"theorem lwD{p}_{i} : Q.Le XD{p}_{i} (LwE {args} {bnd[i]}) :=")
        w(f"  LwE_ge_stepS (N := {Nk}) (k := {kk}) lwD{p}_{i - 1} lwFD{p}_{i}\n")
    last = len(bnd) - 1
    w(f"""set_option maxRecDepth 100000 in
/-- **The rational check** `CcE ≥ {T}` (in {len(bnd)} pieces). -/
theorem CcD{p}_ge : Q.Le {qlit(T)} (CcE {g} {d['a']} {d['b']} 12 UD{p} LD{p} AD{p} {N0}) :=
  CcE_of_Lw lwD{p}_{last} (by unfold XD{p}_{last}; {"exact " + dec(N0 + 2, [rr])[1:-1] if S else "decide +kernel"})

/-- **`Λ_{p}'(1)` is apart from `0`**: `Λ_{p} = LamPE ({sc}) (−1) aₙ`, `aₙ = aₙ(y² + y = x³ − {-kC})`. -/
def LamD{p}_der_apart : Apart0 (LamPED ({sc}) (-1) (CF.aN (SX.WXc ({kC}))) (a_kX_bd _) oneB) :=
  {apart} {"" if fast else f"isPrimeD{p} "}h5D{p} {"" if fast else f"hwD{p} hkD{p} "}(a_kX_bd _) VD{p} hGD{p} he0D{p} (by unfold e0D{p}; decide) tabsD{p}
    trD{p} stD{p} {f"pdD{p} " if fast else ""}{N0} (Nat.le_refl _) htbD{p} CcD{p}_ge (d := {dd}) (by decide)

end TDLean.Millennium.BSD.SX.CS.AD
""")
    for nm, ax in [(f"isPrimeD{p}", "[propext, Quot.sound]" if fast else "[propext]"), (f"tabsD{p}", "[propext, Quot.sound]"),
                   (f"htbD{p}", "[propext, Quot.sound]"), (f"CcD{p}_ge", "[propext, Quot.sound]"),
                   (f"LamD{p}_der_apart", "[propext, Quot.sound]")]:
        w(f"/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.{nm}' depends on axioms: {ax} -/")
        w("#guard_msgs (whitespace := lax) in")
        w(f"#print axioms TDLean.Millennium.BSD.SX.CS.AD.{nm}\n")
    txt = "\n".join(out)
    if fast:  # `…D<p>` → `…DF<p>`, module `BSDCubeDerF<p>`
        import re
        txt = re.sub(rf"D{p}(?![0-9])", f"DF{p}", txt)
        txt = apfast.noncomp(re.sub(rf"BSDCubeDer{p}(?![0-9])", f"BSDCubeDerF{p}", txt))
    return txt


if __name__ == "__main__":
    flags = [a for a in sys.argv[1:] if a.startswith("--")]
    sys.argv = [a for a in sys.argv if not a.startswith("--")]
    frac = [float(a.split("=")[1]) for a in flags if a.startswith("--frac=")]
    kk = [int(a.split("=")[1]) for a in flags if a.startswith("--k=")]
    fast, chunk = "--fast" in flags, "--chunk" in flags
    p = int(sys.argv[1])
    assert p % 9 in (4, 7, 8)
    d = plan(p, frac=frac[0] if frac else 0.3, k=kk[0] if kk else 10000)
    d["flags"] = "".join(" " + a for a in flags)
    print(f"p={p} N={d['N']} N0={d['N0']} Lw={float(d['Lw']):.4f} Cc={float(d['Cc']):.4f} I1={d['I1']:.4f}")
    if len(sys.argv) > 2:
        path = f"{sys.argv[2]}/BSDCubeDer{'F' if fast else ''}{p}.lean"
        open(path, "w").write(lean_file(d, fast=fast, chunk=chunk))
        print("wrote", path)

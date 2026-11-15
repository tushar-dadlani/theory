#!/usr/bin/env python3
"""W780: the assembly module CxRolle515U (RQ515 and TQ515 from the segment certificates CxXiLd_*).

usage: genlogd_asm.py [--out OUT] [--roots ROOTS]
  OUT   : the output directory of genlogd.py (default as there: $GENLOGD_OUT, else lean/.lake/gen/logd); the module
          is written to OUT/CxRolle515U.lean
  ROOTS : the _roots.json written by `genlogd.py plan` (default OUT/_roots.json); it records, per root, the leaves
          and the number of kernel calls, which only enter the counts printed in the module's header
"""
import sys, os, json, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import genlogd
from genlogd import plan, g12, YTOP
_ap = argparse.ArgumentParser(); _ap.add_argument('--out', default=None); _ap.add_argument('--roots', default=None)
_a = _ap.parse_args()
if _a.out: genlogd.set_out(_a.out)
OUT = genlogd.OUT
roots = json.load(open(_a.roots or OUT + '/_roots.json'))
ps = plan(); R = [p['nm'] for p in ps if p['kind'] != 'top']; T = [p['nm'] for p in ps if p['kind'] == 'top']
def merge(names, Pp, st):
    body = f"sg{names[-1]}"
    for n in reversed(names[:-1]): body = f"(seg_merge (P := {Pp}) {st} sg{n}\n    {body})"
    return body
ncall = sum(roots[n]['calls'] for n in R + T); nleaf = sum(len(roots[n]['leaves']) for n in R + T)
doc = f"""/-
  TDLean.Constructive.CxRolle515U -- **W780: the two conditions `RQ515` and `TQ515` of W775 proved; `N′ = 21`
  for `ξ′` at height `51.5`, without hypotheses.**

  * `Cx.ldRe_515`: `Re ξ′/ξ(1 + iy) ≥ 1/64` for `0 ≤ y ≤ 103/4`, merged from the {len(R)} segments `CxXiLd_R0`, …,
    `CxXiLd_R{len(R) - 1}` (one expansion of `(s − 1) ζ(s)` each, centres `2 + i t`);
  * `Cx.ldIm_515`: `Im ξ′/ξ(x + 103i/4) ≥ 1/64` for `1/4 ≤ x ≤ 1`, merged from the 2 segments `CxXiLd_TL`,
    `CxXiLd_TR` (centres on `Im s = 103/2`);
  * **`Cx.rq515 : RQ515`**, **`Cx.tq515 : TQ515`**;
  * **`Cx.bdqd515`**: the Rolle box conditions for `ξ` on `r₅₁₅ = [−1/2, 1] × [−103/4, 103/4]` (`ξ′/ξ` points
    outwards on the four sides), an instance of the hypothesis of `Cx.rolle_box` (W774);
  * **`Cx.xid_count515U`**: the winding number of `ξ′` round `∂r₅₁₅` is `2πi·21`, that is `N′ = N + 1` with
    `N = 20` (W576);
  * `Cx.cdXid515U`: count data `CData xidEnt r₅₁₅` with `N′ = 21`; `Cx.rolle_515U`: the Rolle sample of `Ξ′` below
    `51.5` (W767) has at most `21` sign changes; `Cx.xid_deficit515U`: its deficit is `2`.

  The certificates: {len(R) + len(T)} expansions, {nleaf} leaves, about {ncall} kernel calls (`scripts/genlogd.py`).

  Scope: one rectangle of bounded height. `N′ = N + 1` here is the count of zeros of `ξ′` in a box that contains
  all `20` zeros of `ξ` up to that height, which were already known to lie on the critical line (W581); it says
  nothing above the height `51.5`, and nothing about `ζ′` to the left of the line (the box of Speiser's theorem is
  a different one). Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRolle515
""" + "".join(f"import TDLean.Constructive.CxXiLd_{n}\n" for n in R + T) + f"""
namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V SV.cnt)

namespace Cx

-- As in `CxRolle515`: notations, so that every occurrence is the same term; the kernel must never evaluate `GLA`.
local notation "c515x" => 2048 * (GLA (26 + 26) + 1)
local notation "cd515" => (2 * (2048 * (GLA (26 + 26) + 1)) + 2) * (63 + 1)

/-- **`Re ξ′/ξ(1 + iy) ≥ 1/64` for `0 ≤ y ≤ 103/4`** (wherever `ξ` is apart from `0`). -/
theorem ldRe_515 : ∀ y : R, R.Le (R.ofQ (0 : Q)) y → R.Le y (R.ofQ {g12(105472)}) → LdRe 1 63 y :=
  {merge(R, 'LdRe 1 63', 'ldRe_stable')}

/-- **`Im ξ′/ξ(x + 103i/4) ≥ 1/64` for `1/4 ≤ x ≤ 1`** (wherever `ξ` is apart from `0`). -/
theorem ldIm_515 : ∀ x : R, R.Le (R.ofQ {g12(1024)}) x → R.Le x (R.ofQ {g12(4096)}) → LdIm {YTOP} 63 x :=
  {merge(T, f'LdIm {YTOP} 63', 'ldIm_stable')}

/-- **The right-edge condition of W775.** -/
theorem rq515 : RQ515 := fun y h0 h2 =>
  have hf := rlow515 (R.le_trans (R.ofQ_le (by decide)) h0) h2
  ⟨hf, ldRe_515 y h0 (R.le_trans h2 (R.ofQ_le (by decide))) ⟨_, hf⟩⟩

/-- **The top-side condition of W775.** -/
theorem tq515 : TQ515 := fun x h0 h2 =>
  have hf := top_low_all (R.le_trans (R.ofQ_le (by decide)) h0) h2
  ⟨hf, ldIm_515 x (R.le_trans (R.ofQ_le (by decide)) h0) (R.le_trans h2 (R.ofQ_le (by decide))) ⟨_, hf⟩⟩

/-- **The Rolle box conditions for `ξ` on `r₅₁₅`**: `ξ′/ξ` points outwards on the four sides. -/
theorem bdqd515 : BdQd r515 Xi Xid c515x 63 := bdqd_515 rq515 tq515

/-- **`N′ = 21`**: the winding number of `ξ′` round `∂r₅₁₅` is `2πi·21` (`N′ = N + 1`, `N = 20`). -/
theorem xid_count515U : Eqv (xidCount r515_bd cd515) (c2pi * ofR (R.ofQ (mq 21))) := xid_count515 bdqd515

/-- **Count data for `ξ′` at height `51.5`** (`N′ = 21`). -/
def cdXid515U : CData xidEnt r515 := cdXid515 rq515 tq515

/-- The Rolle sample of `Ξ′` below `51.5` has at most `21` sign changes. -/
theorem rolle_515U : SV.V sample51.dsigns ≤ 21 := rolle_515 rq515 tq515

/-- The deficit of the Rolle sample is `2`: `D′ + 19 = 21`. -/
theorem xid_deficit515U : sample51.ddeficit cdXid515U + 19 = 21 := xid_deficit515 rq515 tq515

end Cx

end TDLean.Constructive
"""
open(OUT + '/CxRolle515U.lean', 'w').write(doc)
print(len(R), len(T), nleaf, ncall)

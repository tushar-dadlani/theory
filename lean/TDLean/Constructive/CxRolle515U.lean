/-
  TDLean.Constructive.CxRolle515U -- **W780: the two conditions `RQ515` and `TQ515` of W775 proved; `N′ = 21`
  for `ξ′` at height `51.5`, without hypotheses.**

  * `Cx.ldRe_515`: `Re ξ′/ξ(1 + iy) ≥ 1/64` for `0 ≤ y ≤ 103/4`, merged from the 35 segments `CxXiLd_R0`, …,
    `CxXiLd_R34` (one expansion of `(s − 1) ζ(s)` each, centres `2 + i t`);
  * `Cx.ldIm_515`: `Im ξ′/ξ(x + 103i/4) ≥ 1/64` for `1/4 ≤ x ≤ 1`, merged from the 2 segments `CxXiLd_TL`,
    `CxXiLd_TR` (centres on `Im s = 103/2`);
  * **`Cx.rq515 : RQ515`**, **`Cx.tq515 : TQ515`**;
  * **`Cx.bdqd515`**: the Rolle box conditions for `ξ` on `r₅₁₅ = [−1/2, 1] × [−103/4, 103/4]` (`ξ′/ξ` points
    outwards on the four sides), an instance of the hypothesis of `Cx.rolle_box` (W774);
  * **`Cx.xid_count515U`**: the winding number of `ξ′` round `∂r₅₁₅` is `2πi·21`, that is `N′ = N + 1` with
    `N = 20` (W576);
  * `Cx.cdXid515U`: count data `CData xidEnt r₅₁₅` with `N′ = 21`; `Cx.rolle_515U`: the Rolle sample of `Ξ′` below
    `51.5` (W767) has at most `21` sign changes; `Cx.xid_deficit515U`: its deficit is `2`.

  The certificates: 37 expansions, 110 leaves, about 3029 kernel calls (`scripts/genlogd.py`).

  Scope: one rectangle of bounded height. `N′ = N + 1` here is the count of zeros of `ξ′` in a box that contains
  all `20` zeros of `ξ` up to that height, which were already known to lie on the critical line (W581); it says
  nothing above the height `51.5`, and nothing about `ζ′` to the left of the line (the box of Speiser's theorem is
  a different one). Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRolle515
import TDLean.Constructive.CxXiLd_R0
import TDLean.Constructive.CxXiLd_R1
import TDLean.Constructive.CxXiLd_R2
import TDLean.Constructive.CxXiLd_R3
import TDLean.Constructive.CxXiLd_R4
import TDLean.Constructive.CxXiLd_R5
import TDLean.Constructive.CxXiLd_R6
import TDLean.Constructive.CxXiLd_R7
import TDLean.Constructive.CxXiLd_R8
import TDLean.Constructive.CxXiLd_R9
import TDLean.Constructive.CxXiLd_R10
import TDLean.Constructive.CxXiLd_R11
import TDLean.Constructive.CxXiLd_R12
import TDLean.Constructive.CxXiLd_R13
import TDLean.Constructive.CxXiLd_R14
import TDLean.Constructive.CxXiLd_R15
import TDLean.Constructive.CxXiLd_R16
import TDLean.Constructive.CxXiLd_R17
import TDLean.Constructive.CxXiLd_R18
import TDLean.Constructive.CxXiLd_R19
import TDLean.Constructive.CxXiLd_R20
import TDLean.Constructive.CxXiLd_R21
import TDLean.Constructive.CxXiLd_R22
import TDLean.Constructive.CxXiLd_R23
import TDLean.Constructive.CxXiLd_R24
import TDLean.Constructive.CxXiLd_R25
import TDLean.Constructive.CxXiLd_R26
import TDLean.Constructive.CxXiLd_R27
import TDLean.Constructive.CxXiLd_R28
import TDLean.Constructive.CxXiLd_R29
import TDLean.Constructive.CxXiLd_R30
import TDLean.Constructive.CxXiLd_R31
import TDLean.Constructive.CxXiLd_R32
import TDLean.Constructive.CxXiLd_R33
import TDLean.Constructive.CxXiLd_R34
import TDLean.Constructive.CxXiLd_TL
import TDLean.Constructive.CxXiLd_TR

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V SV.cnt)

namespace Cx

-- As in `CxRolle515`: notations, so that every occurrence is the same term; the kernel must never evaluate `GLA`.
local notation "c515x" => 2048 * (GLA (26 + 26) + 1)
local notation "cd515" => (2 * (2048 * (GLA (26 + 26) + 1)) + 2) * (63 + 1)

/-- **`Re ξ′/ξ(1 + iy) ≥ 1/64` for `0 ≤ y ≤ 103/4`** (wherever `ξ` is apart from `0`). -/
theorem ldRe_515 : ∀ y : R, R.Le (R.ofQ (0 : Q)) y → R.Le y (R.ofQ (⟨105472, 4096, by decide⟩ : Q)) → LdRe 1 63 y :=
  (seg_merge (P := LdRe 1 63) ldRe_stable sgR0
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR1
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR2
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR3
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR4
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR5
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR6
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR7
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR8
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR9
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR10
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR11
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR12
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR13
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR14
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR15
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR16
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR17
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR18
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR19
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR20
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR21
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR22
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR23
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR24
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR25
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR26
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR27
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR28
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR29
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR30
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR31
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR32
    (seg_merge (P := LdRe 1 63) ldRe_stable sgR33
    sgR34))))))))))))))))))))))))))))))))))

/-- **`Im ξ′/ξ(x + 103i/4) ≥ 1/64` for `1/4 ≤ x ≤ 1`** (wherever `ξ` is apart from `0`). -/
theorem ldIm_515 : ∀ x : R, R.Le (R.ofQ (⟨1024, 4096, by decide⟩ : Q)) x → R.Le x (R.ofQ (⟨4096, 4096, by decide⟩ : Q)) → LdIm ⟨103, 4, by decide⟩ 63 x :=
  (seg_merge (P := LdIm ⟨103, 4, by decide⟩ 63) ldIm_stable sgTL
    sgTR)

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

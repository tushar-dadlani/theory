/-
  TDLean.Constructive.CxWeilP310 -- **W967: the certificate data for the rung `a = 3/10`** (move 11).

  Third-generation certificate checked by the second-order slope checker (`Cx.psChkB`, W965): support `a = 3/10`, `K = 639`
  Weierstrass terms (`K₀ = 10` per interval), 4 exponential extension atoms (`Cx.p310X`) and 29 oscillatory
  pairs (`Cx.p310Y`; LP solution in the exact Lean form, coefficients rounded to `10⁻⁴`), margin `ε = 1/1000`, cover of
  `[0, 340]` in 227 blocks / 1694 chunks / 1694 intervals, tail `u ≥ 340`. Parameters `Cx.p310D`, `Cx.p310G`; the block and
  chunk checks are in `Cx.CxWeilP310B1`…, the assembly in `Cx.CxWeilP310Fin`. Generator: `/home/dev/pureport/port308/weil/m11/g3/`
  (`mkcert3.py`, `gen_s.py` with the exact mirror `mirror_s.py`, `mkrungS.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiSlope

namespace TDLean.Constructive

open Q

namespace Cx

abbrev p310a : Q := (⟨3, 10, by decide⟩ : Q)
abbrev p310lpi : Q := ⟨114473, 100000, by decide⟩

def p310X : List WbX :=
  [⟨(⟨-63, 25, by decide⟩ : Q), 1, 3, (⟨1359, 2500, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-25, 1, by decide⟩ : Q), 1, 25, (⟨-308367, 5000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-55, 1, by decide⟩ : Q), 1, 55, (⟨-1872017, 10000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-256, 1, by decide⟩ : Q), 1, 256, (⟨9129481, 10000, by decide⟩ : Q), by decide, by decide⟩]

def p310Y : List WbY :=
  [⟨(⟨21, 2, by decide⟩ : Q), (⟨-1, 4, by decide⟩ : Q), 4, 11, (⟨-1, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨35, 3, by decide⟩ : Q), (⟨-1, 4, by decide⟩ : Q), 4, 12, (⟨-1, 2500, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨77, 6, by decide⟩ : Q), (⟨-1, 4, by decide⟩ : Q), 4, 13, (⟨-19, 1250, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14, 1, by decide⟩ : Q), (⟨-1, 4, by decide⟩ : Q), 4, 14, (⟨-508, 625, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨28, 3, by decide⟩ : Q), (⟨-17, 27, by decide⟩ : Q), 2, 10, (⟨-1, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21, 2, by decide⟩ : Q), (⟨-17, 27, by decide⟩ : Q), 2, 11, (⟨9, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨35, 3, by decide⟩ : Q), (⟨-17, 27, by decide⟩ : Q), 2, 12, (⟨67, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨77, 6, by decide⟩ : Q), (⟨-17, 27, by decide⟩ : Q), 2, 13, (⟨-303, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14, 1, by decide⟩ : Q), (⟨-17, 27, by decide⟩ : Q), 2, 14, (⟨-10533, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7, 6, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 2, (⟨7, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7, 3, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 3, (⟨1, 625, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7, 2, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 4, (⟨1, 1250, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14, 3, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 5, (⟨17, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨35, 6, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 6, (⟨1, 1250, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7, 1, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 7, (⟨17, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨49, 6, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 9, (⟨7, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨28, 3, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 10, (⟨-61, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21, 2, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 11, (⟨-591, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨35, 3, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 12, (⟨-1993, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨77, 6, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 13, (⟨-8283, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14, 1, by decide⟩ : Q), (⟨-100, 63, by decide⟩ : Q), 1, 14, (⟨10521, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7, 6, by decide⟩ : Q), (⟨-4, 1, by decide⟩ : Q), 1, 4, (⟨1681, 1000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7, 3, by decide⟩ : Q), (⟨-4, 1, by decide⟩ : Q), 1, 4, (⟨2837, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7, 2, by decide⟩ : Q), (⟨-4, 1, by decide⟩ : Q), 1, 4, (⟨12659, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14, 3, by decide⟩ : Q), (⟨-4, 1, by decide⟩ : Q), 1, 5, (⟨5749, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨35, 6, by decide⟩ : Q), (⟨-4, 1, by decide⟩ : Q), 1, 6, (⟨11591, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7, 1, by decide⟩ : Q), (⟨-4, 1, by decide⟩ : Q), 1, 7, (⟨2171, 5000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨49, 6, by decide⟩ : Q), (⟨-4, 1, by decide⟩ : Q), 1, 9, (⟨11329, 10000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14, 1, by decide⟩ : Q), (⟨-4, 1, by decide⟩ : Q), 1, 14, (⟨7703, 1000, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩]

def p310D : PxPar where
  a := p310a
  K := 639
  L := p310X
  P := 40
  NT := 2
  M := 1
  M' := 205
  eT := ⟨1, 2, by decide⟩
  eL := (⟨67492939, 50000000, by decide⟩ : Q)
  eH := (⟨134985883, 100000000, by decide⟩ : Q)
  c0L := -p310lpi + -uQ + -(mq 3 * invSucc 3 * invSucc 639)
  ε := (⟨1, 1000, by decide⟩ : Q)

def p310G : PyPar := ⟨10, 14, 1, ⟨1, 2 ^ 36, by decide⟩, 0⟩

end Cx

end TDLean.Constructive

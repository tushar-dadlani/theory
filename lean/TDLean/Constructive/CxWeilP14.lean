/-
  TDLean.Constructive.CxWeilP14 -- **W955: the certificate data for the rung `a = 1/4`** (move 11).

  Second-generation certificate (fast checker `Cx.pyChkB`, W952): support `a = 1/4`, `K = 639` Weierstrass terms
  (`K₀ = 10` per interval), 10 exponential extension atoms (`Cx.p14X`, LP solution in the exact Lean form, coefficients
  rounded to `10⁻⁴`), margin `ε = 1/250`, cover of `[0, 240]` in 244 blocks, tail `u ≥ 240`. Parameters `Cx.p14D`,
  `Cx.p14G`; the block checks are in `Cx.CxWeilP14B1`…, the assembly in `Cx.CxWeilP14Fin`.
  Generator: `/home/dev/pureport/port308/weil/m11/r14/` (`lpcert.py`, `gen.py` with the exact mirror
  `../fast/mirror2.py`, `mkrung.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilCut

namespace TDLean.Constructive

open Q

namespace Cx

abbrev p14a : Q := (⟨1, 4, by decide⟩ : Q)
abbrev p14lpi : Q := ⟨114473, 100000, by decide⟩

def p14X : List WbX :=
  [⟨(⟨-1, 1, by decide⟩ : Q), 1, 1, (⟨73, 2000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-25, 18, by decide⟩ : Q), 1, 2, (⟨-183, 500, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-27, 14, by decide⟩ : Q), 1, 2, (⟨8883, 5000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-158, 59, by decide⟩ : Q), 1, 3, (⟨-42573, 10000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-119, 32, by decide⟩ : Q), 1, 4, (⟨75567, 10000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-7, 1, by decide⟩ : Q), 1, 7, (⟨-190663, 10000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-10, 1, by decide⟩ : Q), 1, 10, (⟨52809, 10000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-14, 1, by decide⟩ : Q), 1, 14, (⟨792383, 10000, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-27, 1, by decide⟩ : Q), 1, 27, (⟨-127138, 625, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-138, 1, by decide⟩ : Q), 1, 138, (⟨2192931, 5000, by decide⟩ : Q), by decide, by decide⟩]

def p14D : PxPar where
  a := p14a
  K := 639
  L := p14X
  P := 40
  NT := 352
  M := 121
  M' := 121
  eT := ⟨1, 2 ^ 40, by decide⟩
  eL := (⟨128402539, 100000000, by decide⟩ : Q)
  eH := (⟨8025159, 6250000, by decide⟩ : Q)
  c0L := -p14lpi + -uQ + -(mq 3 * invSucc 3 * invSucc 639)
  ε := (⟨1, 250, by decide⟩ : Q)

def p14G : PyPar := ⟨10, 16, 1, ⟨1, 2 ^ 40, by decide⟩, 222⟩

end Cx

end TDLean.Constructive

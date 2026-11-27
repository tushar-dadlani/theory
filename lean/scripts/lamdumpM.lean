/-
  Dump the stored centre values of `Cx.CxLamModel` (W1401): one line `P i j a b c d e f` per centre `i`
  (`b = 3/2, 9/2, 15/2`) and piece `j` of the 1000-piece grid (`G₀, G₁, G₂` rounded at scale `10²⁰`), then a
  compiled pre-check line `C ok`. Usage (from `lean/`): `lake env lean scripts/lamdumpM.lean > lamM.txt`.
-/
import TDLean.Constructive.CxLamModel
namespace TDLean.Constructive
open Q
namespace Cx
def rnd20M (q : Q) : Int := if q.num ≥ 0 then (q.num * 10^20 + q.den / 2) / q.den else -((-q.num * 10^20 + q.den / 2) / q.den)
def pdM (b : Q) (j : Nat) : PD :=
  let m := kMid j
  let u0 := bG0L b m; let u1 := bG1L b m; let u2 := bG2L b m
  (j, (rnd20M u0.1, rnd20M u0.2.1), (rnd20M u1.1, rnd20M u1.2.1), (rnd20M u2.1, rnd20M u2.2.1))
def lamDumpM : IO Unit := do
  let mut ok := true
  for (i, b) in [(0, (⟨3, 2, by decide⟩ : Q)), (1, ⟨9, 2, by decide⟩), (2, ⟨15, 2, by decide⟩)] do
    for j in List.range 1000 do
      let p := pdM b j
      IO.println s!"P {i} {j} {p.2.1.1} {p.2.1.2} {p.2.2.1.1} {p.2.2.1.2} {p.2.2.2.1} {p.2.2.2.2}"
      if !(chkK b p) then ok := false
  IO.println s!"C {if ok then "ok" else "fail"}"
#eval lamDumpM
end Cx
end TDLean.Constructive

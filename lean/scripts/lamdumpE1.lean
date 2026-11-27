/-
  Dump the error certificate of `Cx.CxLamEval1` (W1400): one line `E j e` per piece of the 1000-piece grid (the
  error `pKk(m)·(2/5)δ⁵` rounded up at scale `10²⁰`), then a compiled pre-check line `C ok`. Usage (from `lean/`):
  `lake env lean scripts/lamdumpE1.lean > lamE1.txt`, then `python3 scripts/gen_lamcertE1.py lamE1.txt`.
-/
import TDLean.Constructive.CxLamEval1
namespace TDLean.Constructive
open Q
namespace Cx
def up20K (q : Q) : Int := q.num * 10^20 / q.den + 1
def errK20 (j : Nat) : Int := up20K (pKk (kMid j) * (kdel * kdel * kdel * kdel * kdel) * (invSucc 4 + invSucc 4))
def lamDumpE1 : IO Unit := do
  for j in List.range 1000 do
    IO.println s!"E {j} {errK20 j}"
  let eok := (List.range 1000).all fun j => errOKk (j, errK20 j)
  IO.println s!"C {if eok then "ok" else "fail"}"
  IO.println s!"S {(List.range 1000).foldl (fun s j => s + errK20 j) 0}"
#eval lamDumpE1
end Cx
end TDLean.Constructive

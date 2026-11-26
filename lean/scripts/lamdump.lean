/-
  Dump the certificate data of `Cx.CxLamEval` (W1399): one line `E j e` per piece (the error `pK5(m)·(2/5)δ⁵`
  rounded up at scale `10²⁰`) and one line `V i j re im` per centre `lb_i` and piece (the ball centre of the
  midpoint term `T_j`, rounded to nearest at scale `10²⁰`). Compiled evaluation; the kernel re-checks every
  entry. Usage (from `lean/`): `lake env lean scripts/lamdump.lean > lamdata.txt`, then
  `python3 scripts/gen_lamcert.py lamdata.txt`.
-/
import TDLean.Constructive.CxLamEval
namespace TDLean.Constructive
open Q
namespace Cx
def up20L (q : Q) : Int := q.num * 10^20 / q.den + 1
def rnd20L (q : Q) : Int := (q.num * 10^20 + q.den / 2) / q.den
def lamDump : IO Unit := do
  for j in List.range 500 do
    IO.println s!"E {j} {up20L (pK5 (lMid j) * (ldel * ldel * ldel * ldel * ldel) * (invSucc 4 + invSucc 4))}"
  for (i, b) in [(0, lb0), (1, lb1), (2, lb2), (3, lb3), (4, lb4)] do
    for j in List.range 500 do
      let u := bT5 b (lMid j)
      IO.println s!"V {i} {j} {rnd20L u.1} {rnd20L u.2.1}"
  -- compiled pre-check of every kernel check (a line `C ok` or `C fail ...`)
  let eok := (List.range 500).all fun j =>
    errOK5 (j, up20L (pK5 (lMid j) * (ldel * ldel * ldel * ldel * ldel) * (invSucc 4 + invSucc 4)))
  let vok := [lb0, lb1, lb2, lb3, lb4].all fun b => (List.range 500).all fun j =>
    let u := bT5 b (lMid j); valOK b (j, (rnd20L u.1, rnd20L u.2.1))
  IO.println s!"C {if eok && vok then "ok" else s!"fail {eok} {vok}"}"
#eval lamDump
end Cx
end TDLean.Constructive

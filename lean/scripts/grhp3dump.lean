import TDLean.Millennium.GRHp3EvalG
open TDLean.Millennium.BSD.MCx TDLean.Constructive TDLean.Constructive.Cx Q

def myCeil (x : Q) : Int := -((-(x.num * (10 ^ 20 : Int))) / (x.den : Int))
def myRound (x : Q) : Int := (x.num * (10 ^ 20 : Int) * 2 + (x.den : Int)) / (2 * (x.den : Int))

def errOf (j : Nat) : Int :=
  myCeil (pKG (lMid j) * (ldel * ldel * ldel * ldel * ldel) * (invSucc 4 + invSucc 4)) + 1

def valOf (b : Q) (j : Nat) : Int × Int × Int :=
  let u := bTG b (lMid j)
  (myRound u.1, myRound u.2.1, myCeil u.2.2)

def bs : List Q := [gb0, gb1, gb2, gb3, gb4, gb5, gb6, gb7]

def main (args : List String) : IO Unit := do
  let w := args.headD "E"
  if w == "E" then
    IO.println "E"
    for j in List.range 500 do
      IO.println s!"{j} {errOf j}"
  else
    let i := w.toNat!
    let b := bs.getD i 0
    IO.println s!"V {i}"
    for j in List.range 500 do
      let v := valOf b j
      IO.println s!"{j} {v.1} {v.2.1} {v.2.2}"

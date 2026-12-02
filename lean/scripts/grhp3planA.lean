import TDLean.Millennium.GRHp3SymG
open TDLean.Millennium.BSD.MCx TDLean.Constructive TDLean.Constructive.Cx Q

def myCeil (x : Q) : Int := -((-(x.num * (10 ^ 20 : Int))) / (x.den : Int))
def myRound (x : Q) : Int := (x.num * (10 ^ 20 : Int) * 2 + (x.den : Int)) / (2 * (x.den : Int))
def rnd30 (x : Q) : Q := ⟨(x.num * (10 ^ 30 : Int) * 2 + (x.den : Int)) / (2 * (x.den : Int)), 10 ^ 30, by decide⟩
def fl (x : Q) : Float := Float.ofInt (myRound (x * ⟨1, 10 ^ 4, by decide⟩)) / 1e16

def errOf2 (N : Q) (j : Nat) : Int :=
  myCeil (pK2G N (lMid j) * (ldel * ldel * ldel * ldel * ldel) * (invSucc 4 + invSucc 4)) + 1

def chkOf (b : Q) (j : Nat) : PD :=
  let m := lMid j
  let g0 := bG0G b m
  let g1 := bG1G b m
  let g2 := bG2G b m
  (j, (myRound g0.1, myRound g0.2.1), (myRound g1.1, myRound g1.2.1), (myRound g2.1, myRound g2.2.1))

def showQ (q : Q) : String := s!"(⟨{q.num}, {q.den}, by decide⟩ : Q)"

def main (args : List String) : IO Unit := do
  let w := args.headD "E"
  let N : Q := mq 3
  let b : Q := 0
  if w == "E" then
    for j in List.range 500 do
      IO.println s!"{j} {errOf2 N j}"
  else if w == "V" then
    for j in List.range 500 do
      let p := chkOf b j
      IO.println s!"{p.1} {p.2.1.1} {p.2.1.2} {p.2.2.1.1} {p.2.2.1.2} {p.2.2.2.1} {p.2.2.2.2}"

import TDLean.Millennium.GRHp3FineSymG
open TDLean.Millennium.BSD.MCx TDLean.Constructive TDLean.Constructive.Cx Q

def myCeil (x : Q) : Int := -((-(x.num * (10 ^ 20 : Int))) / (x.den : Int))
def myRound (x : Q) : Int := (x.num * (10 ^ 20 : Int) * 2 + (x.den : Int)) / (2 * (x.den : Int))

def errOf2 (N : Q) (j : Nat) : Int :=
  myCeil (pK2F N (kMid j) * (kdel * kdel * kdel * kdel * kdel) * (invSucc 4 + invSucc 4)) + 1

def chkOf (b : Q) (j : Nat) : PD :=
  let m := kMid j
  let g0 := bG0F b m
  let g1 := bG1F b m
  let g2 := bG2F b m
  (j, (myRound g0.1, myRound g0.2.1), (myRound g1.1, myRound g1.2.1), (myRound g2.1, myRound g2.2.1))

def main (args : List String) : IO Unit := do
  let w := args.headD "E"
  let x := (args.getD 1 "13").toNat!
  let lo := (args.getD 2 "0").toNat!
  let hi := (args.getD 3 "1000").toNat!
  if w == "E" then
    for j in (List.range 1000).filter (fun j => lo ≤ j ∧ j < hi) do
      IO.println s!"{j} {errOf2 (mq x) j}"
  else
    let b : Q := ⟨x, 2, by decide⟩
    for j in (List.range 1000).filter (fun j => lo ≤ j ∧ j < hi) do
      let p := chkOf b j
      IO.println s!"{p.1} {p.2.1.1} {p.2.1.2} {p.2.2.1.1} {p.2.2.1.2} {p.2.2.2.1} {p.2.2.2.2}"

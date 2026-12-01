import TDLean.Millennium.GRHp3SymG
open TDLean.Millennium.BSD.MCx TDLean.Constructive TDLean.Constructive.Cx Q

def rndS (S : Nat) (x : Q) : Q := ⟨(x.num * ((S + 1 : Nat) : Int) * 2 + (x.den : Int)) / (2 * (x.den : Int)), S + 1, Nat.succ_pos S⟩
def ceilS (S : Nat) (x : Q) : Int := -((-(x.num * (S : Int))) / (x.den : Int))
def fl (x : Q) : Float := Float.ofInt ((x.num * (10 ^ 15 : Int)) / (x.den : Int)) / 1e15

def parseE (l : String) : Nat × Int :=
  match l.splitOn " " with
  | [a, b] => (a.toNat!, b.toInt!)
  | _ => (0, 0)

def parseV (l : String) : PD :=
  match l.splitOn " " with
  | [a, b, c, d, e, f, g] => (a.toNat!, (b.toInt!, c.toInt!), (d.toInt!, e.toInt!), (f.toInt!, g.toInt!))
  | _ => (0, (0, 0), (0, 0), (0, 0))

def showQ (q : Q) : String := s!"(⟨{q.num}, {q.den}, by decide⟩ : Q)"

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let b : Q := ofInt (args.getD 1 "0").toInt!
  let N : Q := mq 3
  let rho : Q := mq 2
  let K : Nat := 50
  let Y : Q := 1
  let eL := (← IO.FS.lines (dir ++ "/planA_E.out")).toList.filter (· ≠ "")
  let vL := (← IO.FS.lines (dir ++ "/planA_V.out")).toList.filter (· ≠ "")
  let psE := eL.map parseE
  let ps := vL.map parseV
  IO.println s!"len {psE.length} {ps.length} runE {runE2G N psE 0} runK {runKG b ps 0}"
  let MT := lmRows ps 0 (K + 1)
  IO.FS.writeFile (dir ++ "/planA_MT.out") (toString MT)
  let P := pratCoefTG MT K
  let tab : List CQ := P.map fun c => (rndS (10 ^ 30 - 1) c.1, rndS (10 ^ 30 - 1) c.2)
  let tolE := bndP rho (addP P (negP tab))
  let tol : Q := ⟨ceilS (10 ^ 30) tolE + 1, 10 ^ 30, by decide⟩
  IO.println s!"tol {fl tolE} TOL {tol.num}"
  let tabS := String.intercalate ", " (tab.map fun c => s!"({showQ c.1}, {showQ c.2})")
  IO.FS.writeFile (dir ++ "/planA_tab.out") tabS
  let Em := EmG1G psE ps rho K
  IO.println s!"Em {fl Em}  sumE {sumE psE}"
  let Eb : Q := ⟨ceilS (10 ^ 12) (Em + tol) + 1, 10 ^ 12, by decide⟩
  IO.println s!"EB {Eb.num} {Eb.den} ok {decide (Q.Le (Em + tol) Eb)}"
  -- tiles on the right edge, t ∈ [0, Y], width 1/8
  for i in List.range 8 do
    let a : Q := ⟨i, 8, by decide⟩
    let c : Q := ⟨i + 1, 8, by decide⟩
    let u0 : CQ := (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b)
    let r := (c + -a) * invSucc 1
    let c0 := tileCG tab u0
    let D := tileDG tab u0 r Eb
    IO.println s!"R {i} c0 {fl c0.1} {fl c0.2} D {fl D} ctr {tileCtrG N b rho u0 r}"
  for i in List.range 6 do
    let a : Q := invSucc 3 + ⟨i, 8, by decide⟩
    let c : Q := invSucc 3 + ⟨i + 1, 8, by decide⟩
    let u0 : CQ := ((a + c) * invSucc 1 + -invSucc 3, Y + -b)
    let r := (c + -a) * invSucc 1
    let c0 := tileCG tab u0
    let D := tileDG tab u0 r Eb
    IO.println s!"T {i} c0 {fl c0.1} {fl c0.2} D {fl D} ctr {tileCtrG N b rho u0 r}"

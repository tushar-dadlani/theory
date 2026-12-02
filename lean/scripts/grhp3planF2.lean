import TDLean.Millennium.GRHp3FineSymG
open TDLean.Millennium.BSD.MCx TDLean.Constructive TDLean.Constructive.Cx Q

def rndS (S : Nat) (x : Q) : Q := ⟨(x.num * ((S + 1 : Nat) : Int) * 2 + (x.den : Int)) / (2 * (x.den : Int)), S + 1, Nat.succ_pos S⟩
def ceilS (S : Nat) (x : Q) : Int := -((-(x.num * (S : Int))) / (x.den : Int))
def flE (x : Q) : String := toString (Float.ofInt ((x.num * (10 ^ 18 : Int)) / (x.den : Int)) / 1e18)

def parseE (l : String) : Nat × Int :=
  match l.splitOn " " with
  | [a, b] => (a.toNat!, b.toInt!)
  | _ => (0, 0)

def parseV (l : String) : PD :=
  match l.splitOn " " with
  | [a, b, c, d, e, f, g] => (a.toNat!, (b.toInt!, c.toInt!), (d.toInt!, e.toInt!), (f.toInt!, g.toInt!))
  | _ => (0, (0, 0), (0, 0), (0, 0))

def showQ (q : Q) : String := s!"(⟨{q.num}, {q.den}, by decide⟩ : Q)"

/-- args: dir x(=2b) N tag ; then tile specs from file dir/tiles_<tag>.in lines "R a_num a_den c_num c_den" or "T ..." -/
def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let x := (args.getD 1 "3").toNat!
  let Nn := (args.getD 2 "5").toNat!
  let tag := args.getD 3 "B0"
  let b : Q := ⟨x, 2, by decide⟩
  let N : Q := mq Nn
  let rho : Q := ⟨5, 2, by decide⟩
  let K : Nat := 60
  let Y : Q := ⟨47, 5, by decide⟩
  let eL := ((← IO.FS.lines (dir ++ "/planF_E_0.out")).toList ++ (← IO.FS.lines (dir ++ "/planF_E_500.out")).toList).filter (· ≠ "")
  let vL := ((← IO.FS.lines (dir ++ "/planF_V_0.out")).toList ++ (← IO.FS.lines (dir ++ "/planF_V_250.out")).toList ++
    (← IO.FS.lines (dir ++ "/planF_V_500.out")).toList ++ (← IO.FS.lines (dir ++ "/planF_V_750.out")).toList).filter (· ≠ "")
  let psE := eL.map parseE
  let ps := vL.map parseV
  IO.println s!"len {psE.length} {ps.length} runE {runE2F N psE 0} runK {runKF b ps 0}"
  let MT := lmRows ps 0 (K + 1)
  IO.FS.writeFile (dir ++ s!"/planB_MT_{tag}.out") (toString MT)
  for k in List.range 10 do
    IO.FS.writeFile (dir ++ s!"/planF_MB_{k}.out") (toString (lmRows ((ps.drop (100 * k)).take 100) 0 (K + 1)))
  let P := pratCoefTF MT K
  let tab : List CQ := P.map fun c => (rndS (10 ^ 30 - 1) c.1, rndS (10 ^ 30 - 1) c.2)
  let tolE := bndP rho (addP P (negP tab))
  let tol : Q := ⟨ceilS (10 ^ 30) tolE + 1, 10 ^ 30, by decide⟩
  let tabS := String.intercalate ", " (tab.map fun c => s!"({showQ c.1}, {showQ c.2})")
  IO.FS.writeFile (dir ++ s!"/planB_tab_{tag}.out") tabS
  let Em := EmG1F psE ps rho K
  let Eb : Q := ⟨ceilS (10 ^ 12) (Em + tol) + 1, 10 ^ 12, by decide⟩
  IO.println s!"TOL {tol.num} EB {Eb.num} Em {flE Em} sumE {sumE psE}"
  let tl := (← IO.FS.lines (dir ++ s!"/tiles_{tag}.in")).toList.filter (· ≠ "")
  let mut out := ""
  for l in tl do
    match l.splitOn " " with
    | [k, an, ad, cn, cd] =>
      let a : Q := ⟨an.toInt!, ad.toNat! - 1 + 1, Nat.succ_pos _⟩
      let c : Q := ⟨cn.toInt!, cd.toNat! - 1 + 1, Nat.succ_pos _⟩
      let r := (c + -a) * invSucc 1
      let u0 : CQ := if k == "R" then (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b)
        else ((a + c) * invSucc 1 + -invSucc 3, Y + -b)
      let c0 := tileCF tab u0
      let D := tileDF tab u0 r Eb
      out := out ++ s!"{k} {an} {ad} {cn} {cd} {flE c0.1} {flE c0.2} {flE D} {tileCtrF N b rho u0 r}\n"
    | _ => pure ()
  IO.FS.writeFile (dir ++ s!"/planB_tiles_{tag}.out") out

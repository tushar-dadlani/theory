/-
  TDLean.Simulations.Matching -- running the verified deferred-acceptance engine.

  The engine (`TDLean.Algorithms.Matching.GaleShapley`) is proved to stop within `n²` proposals
  and to return a stable perfect matching that is best for every proposer among all stable
  matchings, for every input; no proposer can gain by misreporting
  (`TDLean.Algorithms.Matching.StrategyProof`). These `#eval`s run it:

  1. the classic 3×3 market with three stable matchings (proposer-optimal, receiver-optimal and
     one in between), found here by brute force and compared with the two versions of the
     algorithm;
  2. 100 pseudo-random 6×6 markets (a linear congruential generator, so every run prints the
     same numbers): each output is checked with the independent checker `isStable`, and against
     all 720 perfect matchings by brute force (stable ones counted, proposer-optimality
     observed); then every agent tries every adjacent-swap misreport: no proposer ever gains
     (`galeShapley_strategyproof`), while a few receivers do;
  3. a small school-choice market with names: the step-by-step proposal trace, the result, and
     the checker explaining why a hand-made "everyone near their first choice" assignment is
     unstable.

  The theorems make the checks in (2) redundant; the point of running them is to see the
  guarantees in action, and to exercise the checker that anyone can apply to a matching produced
  elsewhere.
-/
import TDLean.Algorithms.Matching.GaleShapley
import TDLean.Algorithms.Matching.StrategyProof
import TDLean.Algorithms.Matching.Input

namespace TDLean.Simulations.Matching

open TDLean.Algorithms.Matching TDLean.Dynamics

/-! ## Display helpers -/

def nameOf (names : List String) (i : Nat) : String := names.getD i s!"#{i}"

def showAssign {n : Nat} (pn rn : List String) (f : Fin n → Fin n) : String :=
  String.intercalate ", " ((List.finRange n).map fun m => s!"{nameOf pn m.val}–{nameOf rn (f m).val}")

def showPairs {n : Nat} (pn rn : List String) (l : List (Fin n × Fin n)) : String :=
  String.intercalate ", " (l.map fun (m, w) => s!"({nameOf pn m.val}, {nameOf rn w.val})")

/-- The proposals made by deferred acceptance, step by step. -/
def traceAux {n : Nat} (P : Prefs n) (pn rn : List String) : Nat → State n → List String
  | 0, _ => []
  | k + 1, s =>
    match findFin (canPropose s) with
    | none => [s!"    no free proposer can propose: stop after {proposals s} proposals"]
    | some m =>
      let w := target P s m
      let verdict :=
        match s.holds w with
        | none => "accepted (was free)"
        | some m' =>
          if accepts P w m (s.holds w) then s!"accepted, {nameOf pn m'.val} is released"
          else s!"rejected (keeps {nameOf pn m'.val})"
      s!"    {nameOf pn m.val} → {nameOf rn w.val}: {verdict}" :: traceAux P pn rn k (propose P s m)

def trace {n : Nat} (P : Prefs n) (pn rn : List String) : String :=
  String.intercalate "\n" (traceAux P pn rn (n * n + 1) (State.init n))

/-! ## Brute force over all perfect matchings -/

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p => (List.range (p.length + 1)).map fun i => p.insertIdx i x

def allMatchings (n : Nat) : List (Matching n) :=
  (perms (List.range n)).filterMap fun l => Matching.ofList? l

def stableMatchings {n : Nat} (P : Prefs n) : List (Matching n) :=
  (allMatchings n).filter fun μ => isStable P μ

/-- `μ` is at least as good as `ν` for every proposer. -/
def proposerBetter {n : Nat} (P : Prefs n) (μ ν : Matching n) : Bool :=
  allFin fun m => decide ((P.pRank m (μ.pr m)).val ≤ (P.pRank m (ν.pr m)).val)

/-! ## 1. The classic 3×3 market -/

/-- Proposers A, B, C and receivers X, Y, Z with cyclic preferences:
A: X > Y > Z, B: Y > Z > X, C: Z > X > Y; X: B > C > A, Y: C > A > B, Z: A > B > C. -/
def classic : Option (Prefs 3) :=
  Prefs.ofLists? 3 [[0, 1, 2], [1, 2, 0], [2, 0, 1]] [[1, 2, 0], [2, 0, 1], [0, 1, 2]]

def classicReport : String :=
  match classic with
  | none => "invalid profile"
  | some P =>
    let pn := ["A", "B", "C"]
    let rn := ["X", "Y", "Z"]
    let st := stableMatchings P
    String.intercalate "\n" <|
      [ "Classic 3×3 market",
        s!"  proposer-proposing deferred acceptance: {showAssign pn rn (galeShapley P).pr}" ++
          s!"  (stable: {isStable P (galeShapley P)}, proposals: {proposals (finalState P)})",
        s!"  receiver-proposing deferred acceptance: {showAssign pn rn (galeShapleyRecv P).pr}" ++
          s!"  (stable: {isStable P (galeShapleyRecv P)})",
        s!"  all stable matchings by brute force ({st.length} of {(allMatchings 3).length}):" ] ++
      st.map (fun μ => s!"    {showAssign pn rn μ.pr}" ++
        (if proposerBetter P (galeShapley P) μ then "" else "  <- beats proposer-optimal?!")) ++
      [ s!"  proposer-proposing result is best for every proposer among them: " ++
          s!"{st.all fun μ => proposerBetter P (galeShapley P) μ}" ]

/-- info:
Classic 3×3 market
  proposer-proposing deferred acceptance: A–X, B–Y, C–Z  (stable: true, proposals: 3)
  receiver-proposing deferred acceptance: A–Z, B–X, C–Y  (stable: true)
  all stable matchings by brute force (3 of 6):
    A–X, B–Y, C–Z
    A–Y, B–Z, C–X
    A–Z, B–X, C–Y
  proposer-proposing result is best for every proposer among them: true
-/
#guard_msgs (whitespace := lax) in
#eval IO.println classicReport

/-! ## 2. One hundred random 6×6 markets -/

/-- A linear congruential generator (the constants of the C standard's example `rand`). -/
def lcg (s : Nat) : Nat := (1103515245 * s + 12345) % 2147483648

/-- A pseudo-random permutation of `pool` (Fisher–Yates), and the next seed. -/
def shuffle : Nat → List Nat → Nat → List Nat × Nat
  | 0, _, s => ([], s)
  | k + 1, pool, s =>
    let s' := lcg s
    let i := (s' / 65536) % pool.length
    let r := shuffle k (pool.eraseIdx i) s'
    (pool.getD i 0 :: r.1, r.2)

/-- `count` random permutations of `0, …, n-1`. -/
def randRows (n : Nat) : Nat → Nat → List (List Nat) × Nat
  | 0, s => ([], s)
  | c + 1, s =>
    let p := shuffle n (List.range n) s
    let r := randRows n c p.2
    (p.1 :: r.1, r.2)

/-- The preference lists of a random `n × n` market. -/
def randomLists (n seed : Nat) : List (List Nat) × List (List Nat) :=
  let a := randRows n n seed
  let b := randRows n n a.2
  (a.1, b.1)

/-- A random `n × n` market from a seed. -/
def randomPrefs (n seed : Nat) : Option (Prefs n) :=
  Prefs.ofLists? n (randomLists n seed).1 (randomLists n seed).2

/-- Swap entries `i` and `i + 1` of a list. -/
def swapAdj (l : List Nat) (i : Nat) : List Nat :=
  match l.drop i with
  | a :: b :: rest => l.take i ++ b :: a :: rest
  | _ => l

/-- Try every adjacent-swap misreport by every agent; count those that get the liar a strictly
better partner (by his or her true preferences): `(proposer gains, receiver gains)`. -/
def misreportGains (n : Nat) (props recvs : List (List Nat)) : Nat × Nat :=
  match (Prefs.ofLists? n props recvs : Option (Prefs n)) with
  | none => (0, 0)
  | some P =>
    let μ := galeShapley P
    let tries := (List.finRange n).flatMap fun a => (List.range (n - 1)).map fun i => (a, i)
    let pg := tries.filter fun (m, i) =>
      match (Prefs.ofLists? n (props.set m.val (swapAdj (props.getD m.val []) i)) recvs :
          Option (Prefs n)) with
      | none => false
      | some P' => decide ((P.pRank m ((galeShapley P').pr m)).val < (P.pRank m (μ.pr m)).val)
    let rg := tries.filter fun (w, i) =>
      match (Prefs.ofLists? n props (recvs.set w.val (swapAdj (recvs.getD w.val []) i)) :
          Option (Prefs n)) with
      | none => false
      | some P' => decide ((P.rRank w ((galeShapley P').rp w)).val < (P.rRank w (μ.rp w)).val)
    (pg.length, rg.length)

structure Stats where
  valid : Nat := 0
  stable : Nat := 0
  optimal : Nat := 0
  props : List Nat := []
  nStable : List Nat := []
  pGain : Nat := 0
  rGain : Nat := 0

def runOne (st : Stats) (seed : Nat) : Stats :=
  match randomPrefs 6 seed with
  | none => st
  | some P =>
    let μ := galeShapley P
    let sm := stableMatchings P
    let lies := misreportGains 6 (randomLists 6 seed).1 (randomLists 6 seed).2
    { valid := st.valid + 1,
      stable := st.stable + (if isStable P μ then 1 else 0),
      optimal := st.optimal + (if sm.all fun ν => proposerBetter P μ ν then 1 else 0),
      props := proposals (finalState P) :: st.props,
      nStable := sm.length :: st.nStable,
      pGain := st.pGain + lies.1,
      rGain := st.rGain + lies.2 }

def histogram (l : List Nat) : String :=
  let keys := (List.range ((l.foldl max 0) + 1)).filter fun k => l.contains k
  String.intercalate ", " (keys.map fun k => s!"{k}: {l.count k}")

def randomReport : String :=
  let st := (List.range 100).foldl (fun st i => runOne st (2026 + 7919 * i)) {}
  String.intercalate "\n"
    [ "100 random 6×6 markets (LCG seeds 2026 + 7919·i)",
      s!"  valid profiles generated:              {st.valid}",
      s!"  outputs passing the checker isStable:  {st.stable}",
      s!"  outputs proposer-optimal (vs all 720): {st.optimal}",
      s!"  proposals made: min {st.props.foldl min 36}, max {st.props.foldl max 0}, " ++
        s!"total {st.props.foldl (· + ·) 0} (bound n² = 36 per market)",
      s!"  number of stable matchings per market (count: markets): {histogram st.nStable}",
      s!"  misreports tried (each agent swaps two adjacent entries of its list): 3000 per side",
      s!"    proposers who gained by lying: {st.pGain} (Dubins–Freedman: always 0)",
      s!"    receivers who gained by lying: {st.rGain} (no such theorem for the receiving side)" ]

/-- info:
100 random 6×6 markets (LCG seeds 2026 + 7919·i)
  valid profiles generated:              100
  outputs passing the checker isStable:  100
  outputs proposer-optimal (vs all 720): 100
  proposals made: min 6, max 21, total 1131 (bound n² = 36 per market)
  number of stable matchings per market (count: markets): 1: 36, 2: 38, 3: 17, 4: 4, 5: 4, 6: 1
  misreports tried (each agent swaps two adjacent entries of its list): 3000 per side
    proposers who gained by lying: 0 (Dubins–Freedman: always 0)
    receivers who gained by lying: 6 (no such theorem for the receiving side)
-/
#guard_msgs (whitespace := lax) in
#eval IO.println randomReport

/-! ## 3. School choice with names -/

def students : List String := ["Ana", "Ben", "Chloe", "Dev"]
def schools : List String := ["Hill", "Lake", "Park", "River"]

/-- Students rank schools; schools rank students by priority (one seat each). -/
def schoolMarket : Option (Prefs 4) :=
  Prefs.ofLists? 4
    [ [1, 0, 2, 3],    -- Ana:   Lake, Hill, Park, River
      [1, 2, 0, 3],    -- Ben:   Lake, Park, Hill, River
      [0, 1, 3, 2],    -- Chloe: Hill, Lake, River, Park
      [1, 0, 3, 2] ]   -- Dev:   Lake, Hill, River, Park
    [ [3, 0, 2, 1],    -- Hill:  Dev, Ana, Chloe, Ben
      [2, 1, 3, 0],    -- Lake:  Chloe, Ben, Dev, Ana
      [1, 0, 2, 3],    -- Park:  Ben, Ana, Chloe, Dev
      [0, 2, 1, 3] ]   -- River: Ana, Chloe, Ben, Dev

def schoolReport : String :=
  match schoolMarket with
  | none => "invalid profile"
  | some P =>
    let naive : List Nat := [1, 2, 0, 3]   -- Ana–Lake, Ben–Park, Chloe–Hill, Dev–River
    let naiveCheck : String :=
      match (Matching.ofList? naive : Option (Matching 4)) with
      | none => "not a perfect matching"
      | some ν =>
        s!"{showAssign students schools ν.pr}\n    checker: stable = {isStable P ν}; " ++
          s!"blocking pairs: {showPairs students schools (blockingPairs P ν)}"
    String.intercalate "\n"
      [ "School choice (students propose)",
        trace P students schools,
        s!"  result: {showAssign students schools (galeShapley P).pr}",
        s!"  checker on the result: stable = {isStable P (galeShapley P)}",
        s!"  a hand-made assignment: {naiveCheck}" ]

/-- info:
School choice (students propose)
    Ana → Lake: accepted (was free)
    Ben → Lake: accepted, Ana is released
    Ana → Hill: accepted (was free)
    Chloe → Hill: rejected (keeps Ana)
    Chloe → Lake: accepted, Ben is released
    Ben → Park: accepted (was free)
    Dev → Lake: rejected (keeps Chloe)
    Dev → Hill: accepted, Ana is released
    Ana → Park: rejected (keeps Ben)
    Ana → River: accepted (was free)
    no free proposer can propose: stop after 10 proposals
  result: Ana–River, Ben–Park, Chloe–Lake, Dev–Hill
  checker on the result: stable = true
  a hand-made assignment: Ana–Lake, Ben–Park, Chloe–Hill, Dev–River
    checker: stable = false; blocking pairs: (Ben, Lake), (Dev, Hill), (Dev, Lake)
-/
#guard_msgs (whitespace := lax) in
#eval IO.println schoolReport

/-! ## Checking an outside matching

`checkList P l` runs the certified checker on any list `l` (student `i` gets school `l[i]`);
`checkList_sound` says a `true` answer means a stable perfect matching. -/

/-- info: [true, false, false] -/
#guard_msgs in
#eval match schoolMarket with
  | none => []
  | some P => [checkList P (galeShapley P).toList, checkList P [1, 2, 0, 3], checkList P [0, 0, 1, 2]]

/-- A kernel-checked certificate: the deferred-acceptance result of the school market
(Ana–River, Ben–Park, Chloe–Lake, Dev–Hill) is a stable perfect matching. By
`checkLists_sound`, this one `decide` is a proof of stability; no trust in the algorithm, the
simulation or the program that produced the assignment is needed. -/
theorem school_result_stable : checkLists 4
    [[1, 0, 2, 3], [1, 2, 0, 3], [0, 1, 3, 2], [1, 0, 3, 2]]
    [[3, 0, 2, 1], [2, 1, 3, 0], [1, 0, 2, 3], [0, 2, 1, 3]]
    [3, 2, 1, 0] = true := by decide

/-- ... and the hand-made assignment is not. -/
theorem school_naive_unstable : checkLists 4
    [[1, 0, 2, 3], [1, 2, 0, 3], [0, 1, 3, 2], [1, 0, 3, 2]]
    [[3, 0, 2, 1], [2, 1, 3, 0], [1, 0, 2, 3], [0, 2, 1, 3]]
    [1, 2, 0, 3] = false := by decide

end TDLean.Simulations.Matching

/-
  TDLean.PureReal.PRamNotRam -- **H470: certified NON-Ramanujan graphs, with no axioms at all** (move 10 of
  `docs/rh_status.md`, item (4): negative instances for testing any proposed RH mechanism on the graph side).

  A violating certificate is a rational vector `v` of length `n` with `Σ v = 0` and `‖Av‖² > 4q‖v‖²`
  (`Ram.witChk`, decidable). **`Ram.notRam_of_witness`**: `witChk N q v = true → ¬ Ramanujan N q`.
  Instances (integer witnesses found by `/home/dev/pureport/port308/ram/witness.py`, checked by the kernel):
  * `Ram.cube_notRam`: the cube graph `Q₃` (bipartite, `q = 2`; the parity vector);
  * `Ram.k4k4_notRam`: two disjoint copies of `K₄` (disconnected, `q = 2`; `±1` on the components);
  * `Ram.c20_notRam`: the circulant `C₂₀(±1, ±2)` (`q = 3`; a rounded eigenvector of `λ = 2cos(π/10) + 2cos(π/5) ≈ 3.52 > 2√3`);
  * `Ram.a5bad_notRam`: the quartic Cayley graph of `A₅` for the generators `(0 1 2 3 4)`, `(1 2 4)`; its partner
    for `(0 1 2 3 4)`, `(2 3 4)` (same group, same degree) is certified Ramanujan (`Ram.a5b_ram`, `PRamA5b`).

  Guards: `TDLean/Audit/PureRealWave570.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamCayley
import TDLean.PureReal.PRamPack

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-- Integer vectors in zigzag form. -/
def zv (l : List Nat) : List Q := l.map (fun z => zq (dz z))

def qeqb (a b : Q) : Bool := zeqb (a.num * b.den) (b.num * a.den)
def qltb (a b : Q) : Bool := Nat.blt ((a.num * b.den).p + (b.num * a.den).n) ((b.num * a.den).p + (a.num * b.den).n)

theorem qeqb_sound {a b : Q} (h : qeqb a b = true) : Q.Eqv a b := zeqb_sound h
theorem qltb_sound {a b : Q} (h : qltb a b = true) : Q.Lt a b := Nat.le_of_ble_eq_true h

/-- **A violating certificate**: length `n`, `Σ v = 0`, `4q‖v‖² < ‖Av‖²`. -/
def witChk (N : List (List Nat)) (q : Nat) (v : List Q) : Bool :=
  Nat.beq v.length N.length && qeqb (sumQ v) 0 &&
    qltb (zq (Z.ofNat (4 * q)) * sqSum v) (sqSum (applyA (adjRows N) v))

/-- **A violating certificate refutes the Ramanujan property.** -/
theorem notRam_of_witness {N : List (List Nat)} {q : Nat} {v : List Q} (h : witChk N q v = true) :
    ¬ Ramanujan N q := fun hR => by
  have h1 := band h
  have h2 := band h1.1
  exact Q.not_lt_of_le (hR v (Nat.eq_of_beq_eq_true h2.1) (qeqb_sound h2.2)) (qltb_sound h1.2)

def cubeN : List (List Nat) := [[1,2,4],[0,3,5],[3,0,6],[2,1,7],[5,6,0],[4,7,1],[7,4,2],[6,5,3]]
def cubeW : List Q := zv [2,1,1,2,1,2,2,1]
def k4k4N : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[5,6,7],[4,6,7],[4,5,7],[4,5,6]]
def k4k4W : List Q := zv [2,2,2,2,1,1,1,1]
def c20N : List (List Nat) := [[1,2,18,19],[2,3,19,0],[3,4,0,1],[4,5,1,2],[5,6,2,3],[6,7,3,4],[7,8,4,5],[8,9,5,6],[9,10,6,7],[10,11,7,8],[11,12,8,9],[12,13,9,10],[13,14,10,11],[14,15,11,12],[15,16,12,13],[16,17,13,14],[17,18,14,15],[18,19,15,16],[19,0,16,17],[0,1,17,18]]
def c20W : List Q := zv [39600,35320,27600,17160,5040,7559,19439,29399,36479,39999,39599,35319,27599,17159,5039,7560,19440,29400,36480,40000]
def a5badGens : List Perm := [[1,2,3,4,0],[0,2,4,3,1]]
def a5badN : List (List Nat) := [[1,2,3,4],[5,0,6,7],[0,8,9,10],[11,7,4,0],[9,12,0,3],[8,1,13,14],[15,14,7,1],[3,16,1,6],[2,5,17,18],[19,4,10,2],[17,20,2,9],[21,3,22,12],[4,23,11,22],[24,18,14,5],[6,25,5,13],[26,6,27,16],[7,21,15,27],[28,10,18,8],[13,29,8,17],[23,9,30,20],[10,31,19,30],[16,11,32,33],[34,33,12,11],[12,19,34,35],[36,13,37,25],[14,26,24,37],[25,15,38,39],[32,39,16,15],[31,17,40,29],[18,36,28,40],[41,35,20,19],[20,28,41,42],[43,27,33,21],[22,44,21,32],[45,22,35,23],[30,46,23,34],[29,24,47,48],[38,48,25,24],[49,37,39,26],[27,50,26,38],[47,42,29,28],[51,30,42,31],[40,52,31,41],[50,32,53,44],[33,45,43,53],[44,34,54,46],[35,51,45,54],[55,40,48,36],[37,56,36,47],[56,38,57,50],[39,43,49,57],[46,41,58,52],[42,55,51,58],[54,57,44,43],[58,53,46,45],[52,47,59,56],[48,49,55,59],[53,59,50,49],[59,54,52,51],[57,58,56,55]]
def a5badW : List Q := zv [104879,109679,58799,115199,95759,66599,105359,119999,35159,49679,23039,95999,76559,33959,62399,89279,103919,600,2399,2039,24480,89039,66599,18719,8760,19679,36359,77519,62760,59760,36360,77520,62759,59759,8759,19680,66600,18720,2040,24479,89040,89280,103920,599,2400,33960,62400,96000,76560,49680,23040,105360,120000,35160,66600,115200,95760,58800,109680,104880]

theorem cube_notRam : ¬ Ramanujan cubeN 2 := notRam_of_witness (v := cubeW) (by decide +kernel)
theorem k4k4_notRam : ¬ Ramanujan k4k4N 2 := notRam_of_witness (v := k4k4W) (by decide +kernel)
theorem c20_notRam : ¬ Ramanujan c20N 3 := notRam_of_witness (v := c20W) (by decide +kernel)

theorem a5bad_graphEq : nllEqb (cayley a5badGens 30) a5badN = true := by decide +kernel

/-- **The quartic Cayley graph of `A₅` for `(0 1 2 3 4)`, `(1 2 4)` is not Ramanujan.** -/
theorem a5bad_notRam : ¬ Ramanujan (cayley a5badGens 30) 3 := by
  rw [nllEqb_sound _ _ a5bad_graphEq]; exact notRam_of_witness (v := a5badW) (by decide +kernel)

theorem cube_graph : regChk cubeN 3 = true ∧ symChk cubeN = true := ⟨by decide +kernel, by decide +kernel⟩
theorem k4k4_graph : regChk k4k4N 3 = true ∧ symChk k4k4N = true := ⟨by decide +kernel, by decide +kernel⟩
theorem c20_graph : regChk c20N 4 = true ∧ symChk c20N = true := ⟨by decide +kernel, by decide +kernel⟩
theorem a5bad_graph : regChk a5badN 4 = true ∧ symChk a5badN = true := ⟨by decide +kernel, by decide +kernel⟩

end Ram

end TDLean.PureReal

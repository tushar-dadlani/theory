/-
  TDLean.PureReal.PRamPack -- **H404: packed integer matrices for large kernel certificates, with no axioms at all**
  (move 9 of `docs/rh_status.md`, stage 2).

  `Ram.zMat`: rows as lists of zigzag naturals (fast to elaborate, linear access). `Ram.unpackMat`: a row of `k`
  integers is stored as one natural number: entry `j` occupies bits `[B·j, B·(j+1))` in zigzag form
  (`2x` for `x ≥ 0`, `2|x| − 1` for `x < 0`). `Ram.unpackMat k B rows` decodes. Large literal matrices elaborate
  quickly in this form, and the kernel decodes them with accelerated `Nat` division. Nothing is proved about the
  decoding: the decoded matrix is what the certificate is about.

  Guards: `TDLean/Audit/PureRealWave504.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamanujan

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-- Zigzag decoding: `2x ↦ x`, `2x + 1 ↦ −(x + 1)`. -/
def dz (z : Nat) : Z :=
  match Nat.beq (z % 2) 0 with
  | true => ⟨z / 2, 0⟩
  | false => ⟨0, z / 2 + 1⟩

/-- `k` entries of `B` bits each from `x` (least significant first). -/
def unpackRow (W : Nat) : Nat → Nat → List Z
  | 0, _ => []
  | k + 1, x => dz (x % W) :: (match x / W with | 0 => unpackRow W k 0 | y + 1 => unpackRow W k (y + 1))

/-- A matrix given by rows of zigzag naturals. -/
def zMat (rows : List (List Nat)) : List (List Z) := rows.map (fun r => r.map dz)

/-- A matrix of rows of `k` entries of `B` bits (the `match` forces each quotient, so the
  kernel never rebuilds a chain of divisions). -/
def unpackMat (k B : Nat) (rows : List Nat) : List (List Z) :=
  let W := 2 ^ B
  rows.map (fun x => unpackRow W k x)

end Ram

end TDLean.PureReal

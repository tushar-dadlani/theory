/-
  TDLean.Constructive.CxZFDegree -- **W296b: the degree of the model is `O(log S)` at precision `z = S + 2`**.

  The polynomial bounds of `CxASize` (`Cx.PolyB`) with the precision growing with the box: `bpC (S+2) S ≤ c(S+2)^e`
  (`Cx.pbz_C`), hence `blen (bpC (S+2) S) ≤ blen c + e·blen(S+2)` (`Cx.blen_polyB`), and the degree
  **`D = bpD (S+2) S ≤ a_D·blen(S+2) + b_D`** (`Cx.degZ_le`), with `a_D, b_D` explicit.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxASize
import TDLean.Constructive.CxZFChoice

namespace TDLean.Constructive

open Q

namespace Cx

open PolyB

def pz2 : PolyB (fun S => 2 * (S + 2) + 2) := (((const 2).mul lin).add (const 2)).mono fun S => Nat.le_refl _

def pbz_8 : PolyB (fun S => 8 * (2 * (S + 2) + 2) * (2 * (S + 2) + 2)) :=
  ((const 8).mul (pz2.mul pz2)).mono fun S => Nat.le_of_eq (by ring)

def pbz_16 : PolyB (fun S => 16 * ((2 * (S + 2) + 2) * (2 * (S + 2) + 2))) :=
  ((const 16).mul (pz2.mul pz2)).mono fun S => Nat.le_refl _

def pbz_Z : PolyB (fun S => 8 * (2 * (S + 2) + 2) * (2 * (S + 2) + 2) * (bpX S * bpX S)) :=
  pbz_8.mul (pb_X.mul pb_X)

def pbz_Y : PolyB (fun S => 16 * ((2 * (S + 2) + 2) * (2 * (S + 2) + 2)) * (bpX S * bpX S) * 1200 ^ bpB (S + 2) S) :=
  ((pbz_16.mul (pb_X.mul pb_X)).mul (blenPow 1200 5 pbz_Z)).mono fun S =>
    Nat.mul_le_mul_left _ (pow_B (S + 2) S (by decide))

def pbz_A0 : PolyB (fun S => bpA0 (S + 2) S) :=
  (((((const 4).mul (blenPow 3 5 pbz_Z)).mul pbz_8).mul
    ((blenPow (32 * (eN1 + 1)) 5 pbz_Z).mul (blenPow (32 * (eN1 + 1)) 5 pbz_Z))).mul (const 32)).mono fun S => by
    have h32 := pow_B (S + 2) S (y := 32 * (eN1 + 1)) (by omega)
    unfold bpA0
    exact Nat.mul_le_mul_right 32 (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (pow_B (S + 2) S (by decide))))
      (Nat.mul_le_mul h32 h32))

def pbz_EL : PolyB (fun S => E1 ^ (80 * (bpL1 (S + 2) S + 2))) :=
  ((blenPow E1 80 pbz_Y).mul (const (E1 ^ (80 * 2)))).mono fun S => Nat.le_of_eq (by
    unfold bpL1; rw [Nat.mul_add, Nat.pow_add])

def pbz_C : PolyB (fun S => bpC (S + 2) S) :=
  ((((((((pb_S1.mul pb_emK).mul (const 17)).mul (const 4)).mul pbz_A0).mul pbz_EL).add
    (((const 4).mul pbz_A0).mul pbz_EL)).add pb_S).add (const 2)).mono fun S => by unfold bpC; exact Nat.le_refl _

/-- `n < 2^k` gives `blen n ≤ k` (for `k ≥ 1`). -/
theorem blen_le_of_lt {n k : Nat} (hk : 1 ≤ k) (h : n < 2 ^ k) : blen n ≤ k := by
  show n.log2 + 1 ≤ k
  by_cases h0 : n = 0
  · subst h0; simp [Nat.log2_zero]; omega
  · have := (Nat.log2_lt h0).mpr h; omega

theorem blen_mono {a b : Nat} (h : a ≤ b) : blen a ≤ blen b :=
  blen_le_of_lt (by show 1 ≤ b.log2 + 1; omega) (Nat.lt_of_le_of_lt h (lt_blen b))

/-- **`blen` of a polynomially bounded function.** -/
theorem blen_polyB {f : Nat → Nat} (P : PolyB f) (S : Nat) : blen (f S) ≤ blen P.c + P.e * blen (S + 2) := by
  have h1 := P.le S
  have h2 : P.c * (S + 2) ^ P.e < 2 ^ (blen P.c + P.e * blen (S + 2)) := by
    rw [Nat.pow_add, Nat.mul_comm P.e, Nat.pow_mul]
    have a1 := lt_blen P.c
    have a2 : (S + 2) ^ P.e ≤ (2 ^ blen (S + 2)) ^ P.e := Nat.pow_le_pow_left (Nat.le_of_lt (lt_blen _)) _
    have a3 : 0 < (2 ^ blen (S + 2)) ^ P.e := Nat.pow_pos (Nat.pow_pos (by decide))
    calc P.c * (S + 2) ^ P.e ≤ P.c * (2 ^ blen (S + 2)) ^ P.e := Nat.mul_le_mul_left _ a2
      _ < 2 ^ blen P.c * (2 ^ blen (S + 2)) ^ P.e := Nat.mul_lt_mul_of_pos_right a1 a3
  exact blen_le_of_lt (by have := Nat.le_add_right 1 (blen P.c - 1 + P.e * blen (S + 2)); show 1 ≤ P.c.log2 + 1 + _; omega)
    (Nat.lt_of_le_of_lt h1 h2)

/-- The degree as a linear function of `blen (bpC z S)`. -/
theorem bpD_eq (z S : Nat) : bpD z S = (8 * E1 + 7) * 16 * (1 + 80 * bE * ((168 * eB (9 + 1) + 1) * ((8 * E1 + 7) * 16))) *
    blen (bpC z S) + ((8 * E1 + 7) * 16 * (80 * bE * (bpa + (168 * eB (9 + 1) + 1) * 5 + 24)) + 2) := by
  unfold bpD bpr bpr1 bpm bpb' bpβ; generalize E1 = E; generalize eB (9 + 1) = c; generalize blen (bpC z S) = b
  generalize bE = e; generalize bpa = a; ring

/-- The factor of `blen (bpC z S)` in the degree, and the constant term. -/
abbrev kDz : Nat := (8 * E1 + 7) * 16 * (1 + 80 * bE * ((168 * eB (9 + 1) + 1) * ((8 * E1 + 7) * 16)))
abbrev b0Dz : Nat := (8 * E1 + 7) * 16 * (80 * bE * (bpa + (168 * eB (9 + 1) + 1) * 5 + 24)) + 2

theorem degZ_le_gen (P : PolyB (fun S => bpC (S + 2) S)) (S : Nat) :
    bpD (S + 2) S ≤ kDz * P.e * blen (S + 2) + (kDz * blen P.c + b0Dz) := by
  rw [bpD_eq]
  have h := Nat.mul_le_mul_left kDz (blen_polyB P S)
  show kDz * blen (bpC (S + 2) S) + b0Dz ≤ _
  generalize blen (bpC (S + 2) S) = b at *
  generalize P.e = e at *; generalize blen P.c = c at *; generalize blen (S + 2) = l at *; generalize kDz = k at *
  generalize b0Dz = b0 at *
  have e1 : k * (c + e * l) = k * c + k * e * l := by ring
  omega

/-- **The degree is logarithmic**: `bpD (S+2) S ≤ a_D·blen(S+2) + b_D`, `a_D = k·e`, `b_D = k·blen c + b₀`. -/
theorem degZ_le (S : Nat) : bpD (S + 2) S ≤ kDz * pbz_C.e * blen (S + 2) + (kDz * blen pbz_C.c + b0Dz) :=
  degZ_le_gen pbz_C S

end Cx

end TDLean.Constructive

/-
  TDLean.PureReal.PRamPaley -- **H401: Paley graphs are Ramanujan, certified by the kernel, with no axioms at all**
  (move 9 of `docs/rh_status.md`, stage 2).

  `Ram.paley p`: vertices `0, …, p−1`, `i ~ j` when `j − i` is a nonzero square mod `p` (for `p ≡ 1 mod 4` this is
  symmetric and `(p−1)/2`-regular, so `q = (p−3)/2`). For `p = 13, 17, 29, 37` the kernel checks regularity, symmetry
  and the Bareiss certificate of `M = c·11ᵀ + 4q·I − AᵀA` (`Ram.ramChk`, one kernel call each), so
  **`Ram.paley13_ram` … `Ram.paley37_ram`**: every nontrivial eigenvalue `λ` has `|λ| ≤ 2√q`, in the quadratic-form
  statement `Ram.Ramanujan`. (The eigenvalues are `(−1 ± √p)/2`; the bound is classical.)

  Guards: `TDLean/Audit/PureRealWave501.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamanujan

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-- The squares mod `p`. -/
def sqList (p : Nat) : List Nat := (List.range p).map (fun y => y * y % p)

def isQR (p x : Nat) : Bool := (sqList p).any (fun s => Nat.beq s x)

/-- **The Paley graph** on `ℤ/p`. -/
def paley (p : Nat) : List (List Nat) :=
  (List.range p).map (fun i => (List.range p).filter (fun j => !(Nat.beq i j) && isQR p ((j + p - i) % p)))

theorem paley13_graph : regChk (paley 13) 6 = true ∧ symChk (paley 13) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem paley17_graph : regChk (paley 17) 8 = true ∧ symChk (paley 17) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem paley29_graph : regChk (paley 29) 14 = true ∧ symChk (paley 29) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem paley37_graph : regChk (paley 37) 18 = true ∧ symChk (paley 37) = true := ⟨by decide +kernel, by decide +kernel⟩

theorem paley13_chk : ramChk (paley 13) 5 2 = true := by decide +kernel
theorem paley17_chk : ramChk (paley 17) 7 3 = true := by decide +kernel
theorem paley29_chk : ramChk (paley 29) 13 5 = true := by decide +kernel
theorem paley37_chk : ramChk (paley 37) 17 7 = true := by decide +kernel

/-- **The Paley graph on `ℤ/13` is Ramanujan** (`6`-regular, `q = 5`). -/
theorem paley13_ram : Ramanujan (paley 13) 5 := ramChk_sound paley13_chk
/-- **The Paley graph on `ℤ/17` is Ramanujan** (`8`-regular, `q = 7`). -/
theorem paley17_ram : Ramanujan (paley 17) 7 := ramChk_sound paley17_chk
/-- **The Paley graph on `ℤ/29` is Ramanujan** (`14`-regular, `q = 13`). -/
theorem paley29_ram : Ramanujan (paley 29) 13 := ramChk_sound paley29_chk
/-- **The Paley graph on `ℤ/37` is Ramanujan** (`18`-regular, `q = 17`). -/
theorem paley37_ram : Ramanujan (paley 37) 17 := ramChk_sound paley37_chk

end Ram

end TDLean.PureReal

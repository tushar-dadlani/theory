/-
  TDLean.Dual.Segment -- **Dual boundary emergence, phase B: a concrete two-ended completion**.

  The positive rationals `x = (a+1)/(b+1)` drawn on the segment by `t = x/(1+x)` (`seg a b = (a+1)/(a+b+2)`),
  in the constructive rationals `Q` of `TDLean.Constructive`:
  * `seg_recip`: the **reciprocal** `x ↦ 1/x` (swap `a, b`) is the **reflection** `D t = 1 − t`;
    `D_zero`, `D_one`, `D_invol`: `D` exchanges the endpoints `z = 0` and `ω = 1` and is an involution;
    `D_cont`: `D` is an isometry.
  * `seg_pos`, `seg_lt_one`: embedded points lie strictly between the endpoints; `zero_lt_one` (`z` apart from `ω`).
  * `seg_mono`, `seg_reflect`: `t` is an **order embedding** of the positive rationals.
  * `bwd_lim`, `fwd_lim`: **complementary limits** with an explicit rate: `2⁻ⁿ ↦ 1/(2ⁿ+1) ≤ 1/(k+1)` and
    `1 − 2ⁿ/(2ⁿ+1) ≤ 1/(k+1)` for `n ≥ k`.
  * `seg_lo`, `seg_hi`, `seg_D_i`: as an `NbSpace` the segment receives `k ↦ 2ᵏ` with its two ends converging to
    `0` and `1`, and `D (2ᵏ) = 2⁻ᵏ`; `seg_lift`: the canonical continuous map from E₂ (`Dual.Ends`), `lo ↦ 0`, `hi ↦ 1`.

  `z = 0` is the inverse-path boundary and is not claimed to be an additive zero: the segment's own addition is
  not the multiplicative structure being completed. `ω = 1` is a boundary point of the picture, not "∞" as a number.
-/
import TDLean.Dual.Ends
import TDLean.Core.Ring
import TDLean.Constructive.Rat

namespace TDLean.Dual

open TDLean.Constructive
open TDLean.Constructive.Q (invSucc)

/-- `t = x/(1+x)` at `x = (a+1)/(b+1)`. -/
def seg (a b : Nat) : Q := ⟨((a + 1 : Nat) : Int), a + b + 2, by omega⟩

/-- The reflection `D t = 1 − t`. -/
def D (t : Q) : Q := 1 + -t

theorem one_num : (1 : Q).num = 1 := rfl
theorem one_den : (1 : Q).den = 1 := rfl
theorem zero_num : (0 : Q).num = 0 := rfl
theorem zero_den : (0 : Q).den = 1 := rfl

/-- **Reciprocal is reflection**: `1 − t(x) = t(1/x)`. -/
theorem seg_recip (a b : Nat) : Q.Eqv (D (seg a b)) (seg b a) := by
  unfold Q.Eqv D seg; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, one_num, one_den]; first | iring | (push_cast; iring)

theorem D_invol (t : Q) : Q.Eqv (D (D t)) t := by
  unfold Q.Eqv D; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, one_num, one_den]; first | iring | (push_cast; iring)

theorem D_zero : Q.Eqv (D 0) 1 := by decide
theorem D_one : Q.Eqv (D 1) 0 := by decide
theorem zero_lt_one : Q.Lt 0 1 := by decide

theorem seg_pos (a b : Nat) : Q.Lt 0 (seg a b) := by
  unfold Q.Lt seg; simp only [zero_num, zero_den]; push_cast; omega

theorem seg_lt_one (a b : Nat) : Q.Lt (seg a b) 1 := by
  unfold Q.Lt seg; simp only [one_num, one_den]; push_cast; omega

/-- The positive rational `(a+1)/(b+1)`. -/
def frac (a b : Nat) : Q := ⟨((a + 1 : Nat) : Int), b + 1, by omega⟩

theorem seg_mono {a b c d : Nat} (h : Q.Lt (frac a b) (frac c d)) : Q.Lt (seg a b) (seg c d) := by
  unfold Q.Lt frac seg at *; push_cast at *
  have e1 : ((a : Int) + 1) * ((c : Int) + d + 1 + 1) = ((a : Int) + 1) * ((c : Int) + 1) + ((a : Int) + 1) * ((d : Int) + 1) := by iring
  have e2 : ((c : Int) + 1) * ((a : Int) + b + 1 + 1) = ((a : Int) + 1) * ((c : Int) + 1) + ((c : Int) + 1) * ((b : Int) + 1) := by iring
  rw [e1, e2]; omega

theorem seg_reflect {a b c d : Nat} (h : Q.Lt (seg a b) (seg c d)) : Q.Lt (frac a b) (frac c d) := by
  unfold Q.Lt frac seg at *; push_cast at *
  have e1 : ((a : Int) + 1) * ((c : Int) + d + 1 + 1) = ((a : Int) + 1) * ((c : Int) + 1) + ((a : Int) + 1) * ((d : Int) + 1) := by iring
  have e2 : ((c : Int) + 1) * ((a : Int) + b + 1 + 1) = ((a : Int) + 1) * ((c : Int) + 1) + ((c : Int) + 1) * ((b : Int) + 1) := by iring
  rw [e1, e2] at h; omega

/-! ### The two paths -/

/-- `t(2ⁿ)` and `t(2⁻ⁿ)`. -/
def fwdP (n : Nat) : Q := seg (2 ^ n - 1) 0
def bwdP (n : Nat) : Q := seg 0 (2 ^ n - 1)

theorem two_pow_ge (n : Nat) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

/-- **Inverse path → z = 0**: `t(2⁻ⁿ) ≤ 1/(k+1)` for `n ≥ k`. -/
theorem bwd_lim {k n : Nat} (h : k ≤ n) : Q.Le (bwdP n) (invSucc k) := by
  have := two_pow_ge n
  unfold Q.Le bwdP seg invSucc; push_cast; omega

/-- **Forward path → ω = 1**: `1 − t(2ⁿ) ≤ 1/(k+1)` for `n ≥ k`. -/
theorem fwd_lim {k n : Nat} (h : k ≤ n) : Q.Le (D (fwdP n)) (invSucc k) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (seg_recip _ _)) (bwd_lim h)

/-! ### As a neighbourhood space, and the map from E₂ -/

def segS : NbSpace Q where
  nb := fun c k x => Q.Le (Q.abs (x + -c)) (invSucc k)
  refl := fun c k => by
    unfold Q.Le Q.abs invSucc; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den]
    rw [show c.num * (c.den : Int) + -c.num * (c.den : Int) = 0 by iring]
    have := Int.natCast_nonneg (c.den * c.den)
    show ((0 : Nat) : Int) * _ ≤ _; omega

/-- The embedding `k ↦ t(2ᵏ)` of the progression. -/
def iP : Int → Q
  | .ofNat n => fwdP n
  | .negSucc n => bwdP (n + 1)

theorem abs_sub_zero_le {x b : Q} (h0 : 0 ≤ x.num) (h : Q.Le x b) : Q.Le (Q.abs (x + -0)) b := by
  unfold Q.Le Q.abs at *; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, zero_num, zero_den] at *
  rw [show x.num * ((1 : Nat) : Int) + -0 * (x.den : Int) = x.num by omega, Int.natAbs_of_nonneg h0]
  simp only [Int.one_mul, Int.mul_one, Nat.one_mul, Nat.mul_one, Int.natCast_one] at *; exact h

theorem abs_sub_one_le {x b : Q} (h1 : Q.Le x 1) (h : Q.Le (D x) b) : Q.Le (Q.abs (x + -1)) b := by
  unfold Q.Le Q.abs D at *; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, one_num, one_den] at *
  simp only [Int.one_mul, Int.mul_one, Nat.one_mul, Nat.mul_one, Int.natCast_one] at *
  rw [show (((x.num + -1 * (x.den : Int)).natAbs : Nat) : Int) = (x.den : Int) + -x.num by omega]
  exact h

/-- **Inverse end**: `t(2ᵏ) → 0` as `k → −∞`. -/
theorem seg_lo : TendsLo segS iP 0 := fun k => ⟨k + 1, fun j hj => by
  cases j with
  | ofNat n => exact absurd hj (by have : Int.ofNat n = (n : Int) := rfl; omega)
  | negSucc n =>
    have hk : k ≤ n + 1 := by have : Int.negSucc n = -((n : Int) + 1) := rfl; omega
    refine abs_sub_zero_le ?_ (bwd_lim hk)
    show (0 : Int) ≤ ((0 + 1 : Nat) : Int); omega⟩

/-- **Forward end**: `t(2ᵏ) → 1` as `k → +∞`. -/
theorem seg_hi : TendsHi segS iP 1 := fun k => ⟨k, fun j hj => by
  cases j with
  | ofNat n =>
    have hk : k ≤ n := by have : Int.ofNat n = (n : Int) := rfl; omega
    exact abs_sub_one_le (Q.le_of_lt (seg_lt_one _ _)) (fwd_lim hk)
  | negSucc n => exact absurd hj (by have : Int.negSucc n = -((n : Int) + 1) := rfl; omega)⟩

/-- **The reflection extends inversion on the embedded progression**: `D t(2ᵏ) = t(2⁻ᵏ)`. -/
theorem seg_D_i (k : Int) : Q.Eqv (D (iP k)) (iP (-k)) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact seg_recip 0 0
    | succ n => exact seg_recip _ _
  | negSucc n => exact seg_recip _ _

/-- **`D` is an isometry**, hence continuous. -/
theorem D_cont : Cont segS segS D := fun c k => ⟨k, fun x hx => by
  change Q.Le (Q.abs (D x + -D c)) (invSucc k)
  change Q.Le (Q.abs (x + -c)) (invSucc k) at hx
  unfold Q.Le Q.abs D at *; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, one_num, one_den] at *
  simp only [Int.one_mul, Int.mul_one, Nat.one_mul, Nat.mul_one, Int.natCast_one] at *
  have e : ((x.den : Int) + -x.num) * (c.den : Int) + -((c.den : Int) + -c.num) * (x.den : Int)
      = -(x.num * c.den + -c.num * x.den) := by iring
  rw [e, Int.natAbs_neg]; exact hx⟩

/-- **The canonical continuous map E₂ → segment**, `fin k ↦ t(2ᵏ)`, `lo ↦ 0`, `hi ↦ 1`. -/
theorem seg_lift : Cont endsS segS (lift iP 0 1) := ends_lift seg_lo seg_hi

end TDLean.Dual

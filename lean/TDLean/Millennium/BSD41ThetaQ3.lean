import TDLean.Millennium.BSD41ThetaQ2
import TDLean.Millennium.BSDThetaCoeff
import TDLean.Constructive.CxBSD41Q4

/-!
# BSD rank 2, `y² = x³ − 1681x`: the coefficients `c41 n = χ₄₁(n) aₙ(32a2)` are the lattice coefficients,
choice-free

* **`c41`**: `c41 n = χ₄₁(n mod 41) · aₙ(y² = x³ − x)` (`Cx.chi41v` the Legendre symbol mod 41, `CF.aN CF.W32`);
* `c41L_eq_tcP`: the lattice coefficient `c41L n = Σ_{a²+b²=n} T41(a, b)·a` (`CxBSD41Defs`) is
  `χ₄₁(n) · Σ_{α primary, Nα = n} Re α = χ₄₁(n) CF.tcP n` (termwise: on the circle `a² + b² = n`,
  `T41(a, b) = [a + bi primary] χ₄₁(a² + b²)` and `a² + b² ≡ n mod 41`);
* **`c41_eq_L`**: `c41 (m+1) = c41L (m+1)` (Hecke's `aₙ(W32) = thetaCoeff n = tcP n`, `CF.aN_W32_eq`);
* **`c41_bd : CBd c41 6`**: `|c41 n| ≤ 6n` (`Cx.c41L_lin`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- **The coefficients of `y² = x³ − 1681x`**: `χ₄₁(n) aₙ(y² = x³ − x)`. -/
def c41 (n : Nat) : Int := chi41v (n % 41) * CF.aN CF.W32 n

theorem cs_tcS41 (f : Nat → Int) : ∀ N, chIsum f N = CF.tcS f N
  | 0 => rfl
  | N + 1 => by
    show chIsum f N + f N = CF.tcS f N + f N
    rw [cs_tcS41 f N]

theorem sqmod41 (x y : Int) (n : Nat) (hN : x * x + y * y = (n : Int)) :
    (((x % 164).toNat % 41) * ((x % 164).toNat % 41) + ((y % 164).toNat % 41) * ((y % 164).toNat % 41)) % 41
      = n % 41 := by
  have ha : (((x % 164).toNat % 41 : Nat) : Int) = x % 41 := by omega
  have hb : (((y % 164).toNat % 41 : Nat) : Int) = y % 41 := by omega
  generalize (x % 164).toNat % 41 = a at ha ⊢
  generalize (y % 164).toNat % 41 = b at hb ⊢
  have key : ((a : Int) * a + (b : Int) * b) % 41 = (n : Int) % 41 := by
    rw [ha, hb, ← hN]
    have ex := Int.ediv_add_emod x 41
    have ey := Int.ediv_add_emod y 41
    generalize x / 41 = qx at ex
    generalize x % 41 = rx at ex ⊢
    generalize y / 41 = qy at ey
    generalize y % 41 = ry at ey ⊢
    rw [← ex, ← ey]
    have e : (41 * qx + rx) * (41 * qx + rx) + (41 * qy + ry) * (41 * qy + ry) =
        (rx * rx + ry * ry) + 41 * (41 * qx * qx + 2 * qx * rx + 41 * qy * qy + 2 * qy * ry) := by ring
    rw [e, Int.add_mul_emod_self_left]
  have kA : ((a * a : Nat) : Int) = (a : Int) * a := Int.natCast_mul a a
  have kB : ((b * b : Nat) : Int) = (b : Int) * b := Int.natCast_mul b b
  rw [← kA, ← kB] at key
  generalize a * a = A at key ⊢
  generalize b * b = B at key ⊢
  omega

theorem term41 (n : Nat) (x y : Int) :
    (if x * x + y * y = (n : Int) then T41 (x % 164).toNat (y % 164).toNat * x else 0) =
      chi41v (n % 41) * CF.tcQw n (fun x _ => x) x y := by
  unfold CF.tcQw
  by_cases hN : x * x + y * y = (n : Int)
  · rw [if_pos hN]
    have hN2 : x ^ 2 + y ^ 2 = (n : Int) := by rw [← hN]; ring
    unfold T41 P41 C41
    rw [sqmod41 x y n hN]
    by_cases hp : y % 2 = 0 ∧ (x + y) % 4 = 1
    · have c1 : (x % 164).toNat % 4 % 2 = 1 := by have := hp.1; have := hp.2; omega
      have c2 : (y % 164).toNat % 4 % 2 = 0 := by have := hp.1; have := hp.2; omega
      have c3 : ((x % 164).toNat % 4 + (y % 164).toNat % 4) % 4 = 1 := by have := hp.1; have := hp.2; omega
      rw [if_pos ⟨c1, c2, c3⟩, if_pos ⟨hp.1, hp.2, hN2⟩]
      ring
    · have c : ¬ ((x % 164).toNat % 4 % 2 = 1 ∧ (y % 164).toNat % 4 % 2 = 0 ∧
          ((x % 164).toNat % 4 + (y % 164).toNat % 4) % 4 = 1) := fun h => by
        have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2
        exact hp ⟨by omega, by omega⟩
      rw [if_neg c, if_neg (fun h => hp ⟨h.1, h.2.1⟩)]
      ring
  · rw [if_neg hN]
    have hN2 : ¬ (y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int)) := fun h =>
      hN (by rw [← h.2.2]; ring)
    rw [if_neg hN2, Int.mul_zero]

/-- **The lattice coefficient is the twisted theta coefficient**: `c41L n = χ₄₁(n) · tcP n`. -/
theorem c41L_eq_tcP (n : Nat) : c41L n = chi41v (n % 41) * CF.tcP n := by
  unfold c41L CF.tcP CF.tcBox
  rw [← CF.tcS_mul, cs_tcS41]
  refine CF.tcS_congr _ fun i _ => ?_
  rw [← CF.tcS_mul, cs_tcS41]
  refine CF.tcS_congr _ fun j _ => ?_
  exact term41 n _ _

/-- **`c41 (m+1) = c41L (m+1)`.** -/
theorem c41_eq_L (m : Nat) : c41 (m + 1) = c41L (m + 1) := by
  unfold c41
  rw [CF.aN_W32_eq _ (Nat.succ_pos m), CF.thetaCoeff_eq_tcP, c41L_eq_tcP]

/-- **`|c41 n| ≤ 6n`**, i.e. `CBd c41 6`. -/
theorem c41_bd : CBd c41 6 := fun m => by
  rw [c41_eq_L]; exact c41L_lin (m + 1)

end TDLean.Millennium.BSD.MCx

/-
  TDLean.Constructive.CxZFNat -- **W296c: integer facts for the parameter choice**.

  * `Cx.pow_ge_cube`: `8(u+1)³ ≤ 2^u` for `u ≥ 30`; `Cx.cube_le_pow`: `c u³ ≤ 2^u` for `u ≥ 2 blen c + 30`.
  * `Cx.pow_blen_pred`: `2^(blen n − 1) ≤ n` for `n ≥ 1`.
  * `Cx.big_le`: with `D ≤ dL`, `M + 1 ≤ mL`: `2(116 + 8(M+1)(D+3))(4M + 12) ≤ C L³`, `C = 2(116 + 8m(d+3))(4m + 8)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFDegree

namespace TDLean.Constructive

namespace Cx

/-- Induction from `m` upwards (Mathlib's `Nat.le_induction`, from core `Nat.le` induction). -/
private theorem le_induction' {m : Nat} {P : ∀ n, m ≤ n → Prop} (base : P m (Nat.le_refl m))
    (succ : ∀ n hmn, P n hmn → P (n + 1) (Nat.le_succ_of_le hmn)) : ∀ n hmn, P n hmn := by
  intro n hmn
  induction hmn with
  | refl => exact base
  | step h ih => exact succ _ h ih

theorem pow_ge_cube : ∀ u, 30 ≤ u → 8 * ((u + 1) * (u + 1) * (u + 1)) ≤ 2 ^ u := by
  intro u hu
  induction u, hu using le_induction' with
  | base => decide
  | succ u hu ih =>
    rw [Nat.pow_succ]
    -- `(u+2)³ ≤ 2(u+1)³` for `u ≥ 30`
    have k1 : (u + 1) * (u + 1) * 31 ≤ (u + 1) * (u + 1) * (u + 1) := Nat.mul_le_mul_left _ (by omega)
    have k2 : u + 1 ≤ (u + 1) * (u + 1) := Nat.le_mul_self _
    have e : (u + 1 + 1) * (u + 1 + 1) * (u + 1 + 1) = (u + 1) * (u + 1) * (u + 1) + 3 * ((u + 1) * (u + 1)) + 3 * (u + 1) + 1 := by
      iring
    rw [e]
    generalize (u + 1) * (u + 1) * (u + 1) = Z at *
    generalize (u + 1) * (u + 1) = Y at *
    omega

theorem cube_mono {a b : Nat} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

/-- **`c u³ ≤ 2^u` for `u ≥ 2 blen c + 30`.** -/
theorem cube_le_pow (c u : Nat) (hu : 2 * blen c + 30 ≤ u) : c * (u * u * u) ≤ 2 ^ u := by
  obtain ⟨v, rfl⟩ : ∃ v, u = blen c + v := ⟨u - blen c, by omega⟩
  have hv : 30 ≤ v := by omega
  have h1 : (blen c + v) * (blen c + v) * (blen c + v) ≤ (2 * v) * (2 * v) * (2 * v) := cube_mono (by omega)
  have h2 : (2 * v) * (2 * v) * (2 * v) ≤ 8 * ((v + 1) * (v + 1) * (v + 1)) := by
    have := cube_mono (show v ≤ v + 1 by omega)
    have e : (2 * v) * (2 * v) * (2 * v) = 8 * (v * v * v) := by iring
    omega
  have h3 := pow_ge_cube v hv
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_of_lt (lt_blen c)) (Nat.le_trans h1 (Nat.le_trans h2 h3))

/-- `2^(blen n − 1) ≤ n` for `n ≥ 1`. -/
theorem pow_blen_pred {n : Nat} (hn : 1 ≤ n) : 2 ^ (blen n - 1) ≤ n := by
  show 2 ^ (n.log2 + 1 - 1) ≤ n
  rw [show n.log2 + 1 - 1 = n.log2 by omega]
  exact Nat.log2_self_le (by omega)

/-- **The size condition is cubic in `L`.** -/
theorem big_le {D M d m L : Nat} (hL : 1 ≤ L) (hD : D ≤ d * L) (hM : M + 1 ≤ m * L) :
    2 * (116 + 8 * (M + 1) * (D + 3)) * (4 * M + 12) ≤
      2 * (116 + 8 * m * (d + 3)) * (4 * m + 8) * (L * L * L) := by
  have hD3 : D + 3 ≤ (d + 3) * L := by
    have : 3 ≤ 3 * L := by omega
    have e : (d + 3) * L = d * L + 3 * L := by iring
    omega
  have hM4 : 4 * M + 12 ≤ (4 * m + 8) * L := by
    have : 8 ≤ 8 * L := by omega
    have e : (4 * m + 8) * L = 4 * (m * L) + 8 * L := by iring
    omega
  have hq : 116 + 8 * (M + 1) * (D + 3) ≤ (116 + 8 * m * (d + 3)) * (L * L) := by
    have a1 : 8 * (M + 1) * (D + 3) ≤ 8 * (m * L) * ((d + 3) * L) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hM) hD3
    have a2 : 116 ≤ 116 * (L * L) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have e : (116 + 8 * m * (d + 3)) * (L * L) = 116 * (L * L) + 8 * (m * L) * ((d + 3) * L) := by iring
    omega
  calc 2 * (116 + 8 * (M + 1) * (D + 3)) * (4 * M + 12)
      ≤ 2 * ((116 + 8 * m * (d + 3)) * (L * L)) * ((4 * m + 8) * L) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq) hM4
    _ = 2 * (116 + 8 * m * (d + 3)) * (4 * m + 8) * (L * L * L) := by iring

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxHoloBudget -- **W439: the budget for a holomorphic function with a monic model**.

  Every parameter of `Cx.holo_pt` as an explicit function of the centre index `z` (`‖F(z₀)‖ ≥ 1/(z+1)`), the bound
  `X` (`‖F‖ ≤ X` on the Taylor disc of index `m'`) and the gap `1/(F+1)`, with `G = 2z+2`, `X₁ = X+1`:
  `B + 1 = 5·blen(8G²X₁²)`, `L₁ = blen(16G²X₁²1200^B)`, `A₀ = 4·3^B·8G²(F+1)^{2B}·32`, `L₀ = m + L₁`,
  `A = A₀E₁^{80(L₀+2)}` (`e = 1/A`), the degree `N = zDeg m' X (A−1)` (so `2c_R + (4m'+4)^{−N} ≤ 1/A`, `Cx.z_budget`),
  `w = blen(12N e_B)`, `K = 7w − 1`.  The loop `A → N → m → A` closes since `N ≤ β + 80 b_E m` (`Cx.hb_N`), with
  `m = a + b + 10` (`Cx.lin_pow`).  **Doubling the gap at least doubles `A`** (`Cx.hbA_dbl`), which gives the
  precision schedule of the Hurwitz construction.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHoloPt

namespace TDLean.Constructive

open Q

namespace Cx

def hbB (z X : Nat) : Nat := 5 * blen (8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1))) - 1
def hbL1 (z X : Nat) : Nat := blen (16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X)
def hbA0 (F z X : Nat) : Nat :=
  4 * 3 ^ hbB z X * (8 * (2 * z + 2) * (2 * z + 2)) * ((F + 1) ^ hbB z X * (F + 1) ^ hbB z X) * 32
def hbβ (F z X m' : Nat) : Nat := blen (zAc m' X * 2 * hbA0 F z X * E1 ^ (80 * (hbL1 z X + 2)))
def hbm (F z X m' : Nat) : Nat := (168 * eB (9 + 1) + 1) * (80 * bE) + ((168 * eB (9 + 1) + 1) * hbβ F z X m' + 168 * eB (9 + 1) + 15) + 10
def hbL0 (F z X m' : Nat) : Nat := hbm F z X m' + hbL1 z X
def hbA (F z X m' : Nat) : Nat := hbA0 F z X * (E1 ^ (40 * (hbL0 F z X m' + 2)) * E1 ^ (40 * (hbL0 F z X m' + 2)))
/-- The degree minus one (so the degree `hbd + 1` is a successor). -/
def hbd (F z X m' : Nat) : Nat := Nat.log2 (zAc m' X * (2 * (hbA F z X m' - 1) + 1 + 1))
def hbw (F z X m' : Nat) : Nat := blen (3 * ((hbd F z X m' + 1) * (4 * eB (9 + 1))))
def hbK (F z X m' : Nat) : Nat := 7 * hbw F z X m' - 1

theorem hbB_succ (z X : Nat) : hbB z X + 1 = 5 * blen (8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1))) := by
  unfold hbB; have := blen_pos (8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1))); omega

theorem hbB_pos (z X : Nat) : 4 ≤ hbB z X := by
  have := blen_pos (8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1))); have := hbB_succ z X; omega

/-- Jensen's count: `8G²X₁²3^{B+1} + 1 ≤ 4^{B+1}`. -/
theorem hb_hB (z X : Nat) : 8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)) * 3 ^ (hbB z X + 1) + 1 ≤ 4 ^ (hbB z X + 1) := by
  have hZ := lt_blen (8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)))
  rw [hbB_succ]
  generalize 8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)) = Z at hZ ⊢
  generalize blen Z = b at hZ ⊢
  rw [Nat.pow_mul, Nat.pow_mul]
  have h1 : 1 ≤ (3 ^ 5) ^ b := Nat.one_le_pow _ _ (by decide)
  have h2 : (Z + 1) * (3 ^ 5) ^ b ≤ 2 ^ b * (3 ^ 5) ^ b := Nat.mul_le_mul_right _ hZ
  have h3 : 2 ^ b * (3 ^ 5) ^ b ≤ (4 ^ 5) ^ b := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  have e : (Z + 1) * (3 ^ 5) ^ b = Z * (3 ^ 5) ^ b + (3 ^ 5) ^ b := by iring
  omega

/-- The `λ` inequality: `16G²X₁²·1200^B·4^m ≤ 49^B·4^{L₀}`. -/
theorem hb_hlam (F z X m' : Nat) : 16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X * 4 ^ hbm F z X m' ≤
    49 ^ hbB z X * 4 ^ hbL0 F z X m' := by
  have hY := lt_blen (16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X)
  unfold hbL0 hbL1 at *
  generalize 16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X = Y at hY ⊢
  generalize blen Y = L at hY ⊢
  have h4 : 2 ^ L ≤ 4 ^ L := Nat.pow_le_pow_left (by decide) _
  have h49 : 1 ≤ 49 ^ hbB z X := Nat.one_le_pow _ _ (by decide)
  calc Y * 4 ^ hbm F z X m' ≤ 4 ^ L * 4 ^ hbm F z X m' := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt hY) h4)
    _ = 1 * 4 ^ (hbm F z X m' + L) := by rw [Nat.pow_add, Nat.one_mul, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ h49

theorem hbA0_pos (F z X : Nat) : 1 ≤ hbA0 F z X := by
  unfold hbA0
  have h1 : 1 ≤ 3 ^ hbB z X := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ (F + 1) ^ hbB z X := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h3 : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) := Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (by omega)) (by omega))
  exact Nat.le_trans (by decide : 1 ≤ 4 * 1 * 1 * (1 * 1) * 32) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_refl 4) h1) h3) (Nat.mul_le_mul h2 h2)) (Nat.le_refl 32))

theorem hbA_pos (F z X m' : Nat) : 1 ≤ hbA F z X m' := by
  unfold hbA
  have h := Nat.one_le_pow (40 * (hbL0 F z X m' + 2)) E1 (Nat.succ_pos _)
  exact Nat.le_trans (by decide : 1 ≤ 1 * (1 * 1)) (Nat.mul_le_mul (hbA0_pos F z X) (Nat.mul_le_mul h h))

theorem hbA_succ (F z X m' : Nat) : hbA F z X m' - 1 + 1 = hbA F z X m' := Nat.sub_add_cancel (hbA_pos F z X m')

theorem hb_hdom (F z X m' : Nat) : hbA F z X m' ≤ (hbA F z X m' - 1 + 1) * (hbA F z X m' - 1 + 1) := by
  rw [hbA_succ]; exact Nat.le_mul_of_pos_left _ (hbA_pos F z X m')

theorem hbA0_ge (F z X : Nat) : 8 * (2 * z + 2) * (2 * z + 2) ≤ hbA0 F z X := by
  have e : hbA0 F z X = (8 * (2 * z + 2) * (2 * z + 2)) * (4 * 3 ^ hbB z X * ((F + 1) ^ hbB z X * (F + 1) ^ hbB z X) * 32) := by
    unfold hbA0; iring
  rw [e]; refine Nat.le_mul_of_pos_right _ ?_
  have h1 : 1 ≤ 3 ^ hbB z X := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ (F + 1) ^ hbB z X := Nat.one_le_pow _ _ (Nat.succ_pos _)
  exact Nat.le_trans (by decide : 1 ≤ 4 * 1 * (1 * 1) * 32) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 4) h1)
    (Nat.mul_le_mul h2 h2)) (Nat.le_refl 32))

theorem hbA_ge0 (F z X m' : Nat) : hbA0 F z X ≤ hbA F z X m' := by
  unfold hbA
  have h := Nat.one_le_pow (40 * (hbL0 F z X m' + 2)) E1 (Nat.succ_pos _)
  exact Nat.le_mul_of_pos_right _ (Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h h))

theorem hb_hE (F z X m' : Nat) : 2 * (2 * z + 2) ≤ hbA F z X m' - 1 + 1 := by
  rw [hbA_succ]
  have h1 : 2 * (2 * z + 2) ≤ 8 * (2 * z + 2) * (2 * z + 2) := by
    have : 2 * z + 2 ≤ (2 * z + 2) * (2 * z + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have e : 8 * (2 * z + 2) * (2 * z + 2) = 8 * ((2 * z + 2) * (2 * z + 2)) := by iring
    omega
  exact Nat.le_trans h1 (Nat.le_trans (hbA0_ge F z X) (hbA_ge0 F z X m'))

/-- The algebra behind `hbA_eq`, with every quantity abstract. -/
private theorem hbA_alg (z a p q : Nat) : z * (2 * (a * (p * q))) = z * 2 * a * p * q := by iring

theorem hbA_eq (F z X m' : Nat) : zAc m' X * (2 * (hbA F z X m' - 1) + 1 + 1) =
    (zAc m' X * 2 * hbA0 F z X * E1 ^ (80 * (hbL1 z X + 2))) * E1 ^ (80 * hbm F z X m') := by
  have h := hbA_pos F z X m'
  have e : 2 * (hbA F z X m' - 1) + 1 + 1 = 2 * hbA F z X m' := by omega
  rw [e]; unfold hbA hbL0
  rw [← Nat.pow_add]
  have e2 : 40 * (hbm F z X m' + hbL1 z X + 2) + 40 * (hbm F z X m' + hbL1 z X + 2) = 80 * (hbL1 z X + 2) + 80 * hbm F z X m' := by as_aux_lemma => iring
  rw [e2, Nat.pow_add]; exact hbA_alg _ _ _ _

/-- **The degree is linear in `m`**: `hbd ≤ β + 80 b_E m`. -/
theorem zAc_pos (m' X : Nat) (hX : 1 ≤ X) : 1 ≤ zAc m' X := by
  unfold zAc; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hX) (by omega)) (by omega)

theorem hb_N (F z X m' : Nat) (hX : 1 ≤ X) : hbd F z X m' ≤ hbβ F z X m' + 80 * bE * hbm F z X m' := by
  have hC := mul_pow_le (zAc m' X * 2 * hbA0 F z X * E1 ^ (80 * (hbL1 z X + 2))) E1 bE (80 * hbm F z X m') bE_spec
  rw [← hbA_eq] at hC
  have hpos : zAc m' X * (2 * (hbA F z X m' - 1) + 1 + 1) ≠ 0 := by
    have h1 : 1 ≤ zAc m' X * (2 * (hbA F z X m' - 1) + 1 + 1) := Nat.mul_pos (zAc_pos m' X hX) (by omega)
    omega
  obtain ⟨k, hkd⟩ : ∃ k, k = blen (zAc m' X * 2 * hbA0 F z X * E1 ^ (80 * (hbL1 z X + 2))) + bE * (80 * hbm F z X m') := ⟨_, rfl⟩
  rw [← hkd] at hC
  have hk : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.pow_pos (n := k) (by decide : 0 < 2); omega
  have := (Nat.log2_lt hpos).mpr (Nat.lt_of_le_of_lt hC hk)
  have e : bE * (80 * hbm F z X m') = 80 * bE * hbm F z X m' := by iring
  unfold hbd hbβ; omega


/-- **The loop closes**: `N + 1 ≤ 2^m` and `14w ≤ 2^m`. -/
theorem hb_lin (F z X m' : Nat) (hX : 1 ≤ X) :
    hbd F z X m' + 1 + 1 ≤ 2 ^ hbm F z X m' ∧ 14 * hbw F z X m' ≤ 2 ^ hbm F z X m' := by
  have hp := lin_pow ((168 * eB (9 + 1) + 1) * (80 * bE)) ((168 * eB (9 + 1) + 1) * hbβ F z X m' + 168 * eB (9 + 1) + 15)
  rw [show (168 * eB (9 + 1) + 1) * (80 * bE) + ((168 * eB (9 + 1) + 1) * hbβ F z X m' + 168 * eB (9 + 1) + 15) + 10 =
    hbm F z X m' from rfl] at hp
  have hN := hb_N F z X m' hX
  have hw := blen_le (3 * ((hbd F z X m' + 1) * (4 * eB (9 + 1))))
  unfold hbw
  generalize blen (3 * ((hbd F z X m' + 1) * (4 * eB (9 + 1)))) = w at hw ⊢
  generalize hbd F z X m' = N at hN hw ⊢
  generalize eB (9 + 1) = c at hw hp ⊢
  generalize hbβ F z X m' = β at hN hp ⊢
  generalize hbm F z X m' = m at hN hp ⊢
  have e1 : (168 * c + 1) * (80 * bE) * m + ((168 * c + 1) * β + 168 * c + 15) =
      168 * c * (β + 80 * bE * m) + (β + 80 * bE * m) + 168 * c + 15 := by as_aux_lemma => iring
  have e2 : 3 * ((N + 1) * (4 * c)) = 12 * (c * N) + 12 * c := by as_aux_lemma => iring
  have h3 : c * N ≤ c * (β + 80 * bE * m) := Nat.mul_le_mul_left _ hN
  have e3 : 168 * c * (β + 80 * bE * m) = 14 * (12 * (c * (β + 80 * bE * m))) := by as_aux_lemma => iring
  exact ⟨by omega, by omega⟩

theorem hb_hM (F z X m' : Nat) (hX : 1 ≤ X) : hbd F z X m' + 1 + 1 ≤ 2 ^ hbm F z X m' := (hb_lin F z X m' hX).1

theorem hb_hKw (F z X m' : Nat) : hbK F z X m' + 1 = 7 * hbw F z X m' := by
  unfold hbK hbw; have := blen_pos (3 * ((hbd F z X m' + 1) * (4 * eB (9 + 1)))); omega

theorem hb_hw (F z X m' : Nat) : 3 * ((hbd F z X m' + 1) * (4 * eB (9 + 1))) ≤ 2 ^ hbw F z X m' :=
  Nat.le_of_lt (lt_blen _)

theorem hb_hK (F z X m' : Nat) (hX : 1 ≤ X) : 2 * hbK F z X m' < 2 ^ hbm F z X m' := by
  have := (hb_lin F z X m' hX).2; have := hb_hKw F z X m'; omega

/-- **The model error budget**: `2c_R + (4m'+4)^{−N} ≤ 1/A`. -/
theorem hb_err (F z X m' : Nat) (hX : 1 ≤ X) :
    Q.Le (cR m' X (hbd F z X m' + 1) + cR m' X (hbd F z X m' + 1) +
      invSucc 0 * Q.qpw (invSucc (4 * m' + 3)) (hbd F z X m' + 1)) (invSucc (hbA F z X m' - 1)) :=
  z_budget m' X (hbA F z X m' - 1) hX

/-! ### Doubling the gap -/

theorem hbA0_dbl (F z X : Nat) : 2 * hbA0 F z X ≤ hbA0 (2 * F + 1) z X := by
  have hB := hbB_pos z X
  have e : hbA0 (2 * F + 1) z X = hbA0 F z X * (2 ^ hbB z X * 2 ^ hbB z X) := by
    unfold hbA0; rw [show 2 * F + 1 + 1 = 2 * (F + 1) by iring, Nat.mul_pow]; iring
  rw [e]
  have h2 : 2 ≤ 2 ^ hbB z X * 2 ^ hbB z X :=
    Nat.le_trans (Nat.le_mul_of_pos_left 2 (Nat.pow_pos (by decide))) (Nat.mul_le_mul_left _
      (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))))
  rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ h2

theorem hbm_mono {F F' : Nat} (z X m' : Nat) (h : hbA0 F z X ≤ hbA0 F' z X) : hbm F z X m' ≤ hbm F' z X m' := by
  have hb : hbβ F z X m' ≤ hbβ F' z X m' := blen_mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  unfold hbm; have := Nat.mul_le_mul_left (168 * eB (9 + 1) + 1) hb; omega

/-- **Doubling the gap doubles `A`.** -/
theorem hbA_dbl (F z X m' : Nat) : 2 * hbA F z X m' ≤ hbA (2 * F + 1) z X m' := by
  have h0 := hbA0_dbl F z X
  have hm := hbm_mono z X m' (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) h0)
  have hE : E1 ^ (40 * (hbL0 F z X m' + 2)) ≤ E1 ^ (40 * (hbL0 (2 * F + 1) z X m' + 2)) :=
    Nat.pow_le_pow_right E1_pos (by unfold hbL0; omega)
  unfold hbA
  calc 2 * (hbA0 F z X * (E1 ^ (40 * (hbL0 F z X m' + 2)) * E1 ^ (40 * (hbL0 F z X m' + 2))))
      = (2 * hbA0 F z X) * (E1 ^ (40 * (hbL0 F z X m' + 2)) * E1 ^ (40 * (hbL0 F z X m' + 2))) := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul h0 (Nat.mul_le_mul hE hE)

end Cx

end TDLean.Constructive

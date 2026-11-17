/-
  TDLean.PureReal.CHoloBudget308 -- **H362: the numeric budget of a holomorphic function at a centre, with no axioms
  at all** (the parts of `TDLean.Constructive.CxHoloBudget` that the Hurwitz chain uses): explicit functions
  `hbA`, `hbB`, `hbK`, `hbL0`, `hbL1`, `hbd`, `hbm` of the bound `X` and the centre rate `z`, and the Nat
  inequalities that discharge the hypotheses of `C.holo_pt` (`C.hb_N`, `C.hb_hE`, `C.hb_hK`, …), so that the
  Taylor model of degree `hbd` has error `≤ 1/A`, `A = hbA`.

  Guards: `TDLean/Audit/PureRealWave462.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPdil308
import TDLean.PureReal.CMisc308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## From `CxHoloBudget`, generic in `E` (for `E₁`) and `c` (for `e_B(10)`)

  The constants `E₁ = bound(e) + 1` and `e_B(10)` are never compared or unfolded by the elaborator or the kernel:
  every inequality is proved for variables `E`, `c` and only instantiated at the end. -/

noncomputable def hbB (z X : Nat) : Nat := 5 * blen (8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1))) - 1
noncomputable def hbL1 (z X : Nat) : Nat := blen (16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X)
noncomputable def hbA0 (F z X : Nat) : Nat :=
  4 * 3 ^ hbB z X * (8 * (2 * z + 2) * (2 * z + 2)) * ((F + 1) ^ hbB z X * (F + 1) ^ hbB z X) * 32
noncomputable def hbβg (E F z X m' : Nat) : Nat := blen (zAc m' X * 2 * hbA0 F z X * E ^ (80 * (hbL1 z X + 2)))
noncomputable def hbmg (E c F z X m' : Nat) : Nat :=
  (168 * c + 1) * (80 * blen E) + ((168 * c + 1) * hbβg E F z X m' + 168 * c + 15) + 10
noncomputable def hbL0g (E c F z X m' : Nat) : Nat := hbmg E c F z X m' + hbL1 z X
noncomputable def hbAg (E c F z X m' : Nat) : Nat :=
  hbA0 F z X * (E ^ (40 * (hbL0g E c F z X m' + 2)) * E ^ (40 * (hbL0g E c F z X m' + 2)))
noncomputable def hbdg (E c F z X m' : Nat) : Nat := NLog.blen (zAc m' X * (2 * (hbAg E c F z X m' - 1) + 1 + 1))
noncomputable def hbwg (E c F z X m' : Nat) : Nat := blen (3 * ((hbdg E c F z X m' + 1) * (4 * c)))
noncomputable def hbKg (E c F z X m' : Nat) : Nat := 7 * hbwg E c F z X m' - 1

/-- The instances at `E₁`, `e_B(10)`. -/
noncomputable def hbβ (F z X m' : Nat) : Nat := hbβg E1 F z X m'
noncomputable def hbm (F z X m' : Nat) : Nat := hbmg E1 (eB (9 + 1)) F z X m'
noncomputable def hbL0 (F z X m' : Nat) : Nat := hbL0g E1 (eB (9 + 1)) F z X m'
noncomputable def hbA (F z X m' : Nat) : Nat := hbAg E1 (eB (9 + 1)) F z X m'
noncomputable def hbd (F z X m' : Nat) : Nat := hbdg E1 (eB (9 + 1)) F z X m'
noncomputable def hbw (F z X m' : Nat) : Nat := hbwg E1 (eB (9 + 1)) F z X m'
noncomputable def hbK (F z X m' : Nat) : Nat := hbKg E1 (eB (9 + 1)) F z X m'

theorem hu_five (b : Nat) (hb : 1 ≤ b) : 1 ≤ 5 * b :=
  Nat.le_trans hb (Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm) (Nat.mul_le_mul_right b (by decide)))

theorem hbB_succ (z X : Nat) : hbB z X + 1 = 5 * blen (8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1))) := by
  unfold hbB; exact ru_sub1 _ (hu_five _ (blen_pos _))

theorem hbB_pos (z X : Nat) : 4 ≤ hbB z X :=
  Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_trans (by decide : 5 ≤ 5 * 1) (Nat.mul_le_mul_left 5 (blen_pos _)))
    (Nat.le_of_eq (hbB_succ z X).symm))

/-- Jensen's count: `8G²X₁²3^{B+1} + 1 ≤ 4^{B+1}`. -/
theorem hb_hB (z X : Nat) : 8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)) * 3 ^ (hbB z X + 1) + 1 ≤ 4 ^ (hbB z X + 1) := by
  have hZ := lt_blen (8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)))
  rw [hbB_succ]
  generalize 8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)) = Z at hZ ⊢
  generalize blen Z = b at hZ ⊢
  rw [bu_pow_mul 3 5 b, bu_pow_mul 4 5 b]
  have h1 : 1 ≤ (3 ^ 5) ^ b := bu_powb_pos (by decide) b
  have h2 : (Z + 1) * (3 ^ 5) ^ b ≤ 2 ^ b * (3 ^ 5) ^ b := Nat.mul_le_mul_right _ hZ
  have h3 : 2 ^ b * (3 ^ 5) ^ b ≤ (4 ^ 5) ^ b :=
    Nat.le_trans (Nat.le_of_eq (pd_mul_pow 2 (3 ^ 5) b).symm) (Nat.pow_le_pow_left (by decide) _)
  generalize (3 ^ 5) ^ b = T at h1 h2 h3 ⊢
  exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_trans (Nat.le_of_eq (by nring)) (Nat.le_trans h2 h3))

theorem hu_lam {Y L m B' : Nat} (hY : Y < 2 ^ L) (h49 : 1 ≤ B') : Y * 4 ^ m ≤ B' * 4 ^ (m + L) := by
  have h4 : 2 ^ L ≤ 4 ^ L := Nat.pow_le_pow_left (by decide) _
  rw [bu_pow_add 4 m L]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt hY) h4))
    (Nat.le_trans (Nat.le_of_eq (by generalize 4 ^ L = A; generalize 4 ^ m = C'; nring))
      (Nat.mul_le_mul_right _ h49))

/-- The `λ` inequality: `16G²X₁²·1200^B·4^m ≤ 49^B·4^{L₀}`. -/
theorem hb_hlam_g (E c F z X m' : Nat) : 16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X * 4 ^ hbmg E c F z X m' ≤
    49 ^ hbB z X * 4 ^ hbL0g E c F z X m' := by
  have hY := lt_blen (16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X)
  unfold hbL0g hbL1
  generalize 16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X = Y at hY ⊢
  generalize blen Y = L at hY ⊢
  exact hu_lam hY (bu_powb_pos (by decide) _)

theorem hbA0_pos (F z X : Nat) : 1 ≤ hbA0 F z X := by
  unfold hbA0
  have h1 : 1 ≤ 3 ^ hbB z X := bu_powb_pos (by decide) _
  have h2 : 1 ≤ (F + 1) ^ hbB z X := bu_pow_pos F _
  have h3 : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) := Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (Nat.le_add_left 1 _)) (Nat.le_add_left 1 _))
  exact Nat.le_trans (by decide : 1 ≤ 4 * 1 * 1 * (1 * 1) * 32) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_refl 4) h1) h3) (Nat.mul_le_mul h2 h2)) (Nat.le_refl 32))


theorem hb_hlam (F z X m' : Nat) : 16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ hbB z X * 4 ^ hbm F z X m' ≤
    49 ^ hbB z X * 4 ^ hbL0 F z X m' := hb_hlam_g E1 (eB (9 + 1)) F z X m'

theorem hbA0_ge (F z X : Nat) : 8 * (2 * z + 2) * (2 * z + 2) ≤ hbA0 F z X := by
  have h1 : 1 ≤ 3 ^ hbB z X := bu_powb_pos (by decide) _
  have h2 : 1 ≤ (F + 1) ^ hbB z X := bu_pow_pos F _
  unfold hbA0
  generalize 3 ^ hbB z X = T at h1 ⊢
  generalize (F + 1) ^ hbB z X = P at h2 ⊢
  generalize 8 * (2 * z + 2) * (2 * z + 2) = G
  have hr : 1 ≤ 4 * T * (P * P) * 32 :=
    Nat.le_trans (by decide : 1 ≤ 4 * 1 * (1 * 1) * 32) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 4) h1)
      (Nat.mul_le_mul h2 h2)) (Nat.le_refl 32))
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one G).symm) (Nat.le_trans (Nat.mul_le_mul_left G hr) (Nat.le_of_eq (by nring)))

theorem hbA0_dbl (F z X : Nat) : 2 * hbA0 F z X ≤ hbA0 (2 * F + 1) z X := by
  have hB := hbB_pos z X
  have e : hbA0 (2 * F + 1) z X = hbA0 F z X * (2 ^ hbB z X * 2 ^ hbB z X) := by
    unfold hbA0
    rw [show 2 * F + 1 + 1 = 2 * (F + 1) by nring, pd_mul_pow 2 (F + 1) (hbB z X)]
    generalize 2 ^ hbB z X = T; generalize (F + 1) ^ hbB z X = P; generalize 3 ^ hbB z X = U; nring
  rw [e]
  have h2 : 2 ≤ 2 ^ hbB z X * 2 ^ hbB z X :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2).symm) (Nat.mul_le_mul
      (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hB)))
      (ru_two_pow_pos _))
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm 2 _)) (Nat.mul_le_mul_left _ h2)

section G
variable {E : Nat} (hE1 : 1 ≤ E) (c : Nat)

include hE1 in
theorem hbA_pos_g (F z X m' : Nat) : 1 ≤ hbAg E c F z X m' := by
  unfold hbAg
  have h := bu_powb_pos hE1 (40 * (hbL0g E c F z X m' + 2))
  exact Nat.le_trans (by decide : 1 ≤ 1 * (1 * 1)) (Nat.mul_le_mul (hbA0_pos F z X) (Nat.mul_le_mul h h))

include hE1 in
theorem hbA_succ_g (F z X m' : Nat) : hbAg E c F z X m' - 1 + 1 = hbAg E c F z X m' := ru_sub1 _ (hbA_pos_g hE1 c F z X m')

include hE1 in
theorem hbA_ge0_g (F z X m' : Nat) : hbA0 F z X ≤ hbAg E c F z X m' := by
  have h := bu_powb_pos hE1 (40 * (hbL0g E c F z X m' + 2))
  unfold hbAg
  generalize E ^ (40 * (hbL0g E c F z X m' + 2)) = W at h ⊢
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h h)))

include hE1 in
theorem hbA_eq_g (F z X m' : Nat) : zAc m' X * (2 * (hbAg E c F z X m' - 1) + 1 + 1) =
    (zAc m' X * 2 * hbA0 F z X * E ^ (80 * (hbL1 z X + 2))) * E ^ (80 * hbmg E c F z X m') := by
  have h := hbA_succ_g hE1 c F z X m'
  have e : 2 * (hbAg E c F z X m' - 1) + 1 + 1 = 2 * hbAg E c F z X m' := by
    generalize hbAg E c F z X m' - 1 = a at h ⊢; rw [← h]; nring
  rw [e]; unfold hbAg hbL0g
  generalize hbmg E c F z X m' = m
  generalize hbL1 z X = L
  rw [← bu_pow_add E (40 * (m + L + 2)) (40 * (m + L + 2)),
    show 40 * (m + L + 2) + 40 * (m + L + 2) = 80 * (L + 2) + 80 * m by nring, bu_pow_add E (80 * (L + 2)) (80 * m)]
  generalize E ^ (80 * (L + 2)) = P; generalize E ^ (80 * m) = Q'; generalize zAc m' X = Zc; generalize hbA0 F z X = A0
  show Zc * (2 * (A0 * (P * Q'))) = Zc * 2 * A0 * P * Q'
  nring

include hE1 in
theorem hb_N_g (F z X m' : Nat) (hX : 1 ≤ X) : hbdg E c F z X m' ≤ hbβg E F z X m' + 80 * blen E * hbmg E c F z X m' := by
  have hC := mul_pow_le (zAc m' X * 2 * hbA0 F z X * E ^ (80 * (hbL1 z X + 2))) E (blen E) (80 * hbmg E c F z X m') (lt_blen E)
  rw [← hbA_eq_g hE1] at hC
  unfold hbdg hbβg
  generalize zAc m' X * (2 * (hbAg E c F z X m' - 1) + 1 + 1) = n at hC ⊢
  generalize blen (zAc m' X * 2 * hbA0 F z X * E ^ (80 * (hbL1 z X + 2))) = cc at hC ⊢
  generalize blen E = bE at hC ⊢
  generalize hbmg E c F z X m' = m at hC ⊢
  have hlt : n < 2 ^ (cc + bE * (80 * m) + 1) :=
    Nat.lt_of_le_of_lt hC (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans
      (Nat.add_le_add_left (ru_two_pow_pos _) _) (Nat.le_of_eq (Nat.mul_two _).symm)))
  have hb := blen_le_of_lt (Nat.le_add_left 1 _) hlt
  exact Nat.le_trans (Nat.le_of_succ_le_succ hb) (Nat.le_of_eq (by nring))

include hE1 in
/-- **The loop closes**: `N + 1 ≤ 2^m` and `14w ≤ 2^m`. -/
theorem hb_lin_g (F z X m' : Nat) (hX : 1 ≤ X) :
    hbdg E c F z X m' + 1 + 1 ≤ 2 ^ hbmg E c F z X m' ∧ 14 * hbwg E c F z X m' ≤ 2 ^ hbmg E c F z X m' := by
  have hp := lin_pow ((168 * c + 1) * (80 * blen E)) ((168 * c + 1) * hbβg E F z X m' + 168 * c + 15)
  have hm : (168 * c + 1) * (80 * blen E) + ((168 * c + 1) * hbβg E F z X m' + 168 * c + 15) + 10 =
    hbmg E c F z X m' := rfl
  rw [hm] at hp
  have hN := hb_N_g hE1 c F z X m' hX
  have hw := blen_le (3 * ((hbdg E c F z X m' + 1) * (4 * c)))
  unfold hbwg
  generalize blen (3 * ((hbdg E c F z X m' + 1) * (4 * c))) = w at hw ⊢
  generalize hbdg E c F z X m' = N at hN hw ⊢
  generalize hbβg E F z X m' = β at hN hp ⊢
  generalize blen E = bE at hN hp ⊢
  generalize hbmg E c F z X m' = m at hN hp ⊢
  have e1 : (168 * c + 1) * (80 * bE) * m + ((168 * c + 1) * β + 168 * c + 15) =
      168 * c * (β + 80 * bE * m + 1) + (80 * bE * m + β + 15) := by nring
  rw [e1] at hp
  constructor
  · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hN 1) 1) (Nat.le_trans ?_ hp)
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 13) (Nat.le_of_eq (by nring))) (Nat.le_add_left _ _)
  · refine Nat.le_trans (Nat.mul_le_mul_left 14 hw) (Nat.le_trans (Nat.le_of_eq (show 14 * (3 * ((N + 1) * (4 * c)) + 1) =
      168 * c * (N + 1) + 14 by nring)) (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (168 * c) (Nat.succ_le_succ hN))
        (Nat.le_trans (Nat.le_succ 14) (Nat.le_add_left 15 (80 * bE * m + β)))) hp))

theorem hb_hKw_g (F z X m' : Nat) : hbKg E c F z X m' + 1 = 7 * hbwg E c F z X m' := by
  unfold hbKg hbwg
  exact ru_sub1 _ (Nat.le_trans (blen_pos _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (by decide))))

include hE1 in
theorem hb_hK_g (F z X m' : Nat) (hX : 1 ≤ X) : 2 * hbKg E c F z X m' < 2 ^ hbmg E c F z X m' := by
  have h1 := (hb_lin_g hE1 c F z X m' hX).2
  have h2 := hb_hKw_g (E := E) c F z X m'
  generalize hbKg E c F z X m' = K at h2 ⊢
  generalize hbwg E c F z X m' = w at h1 h2
  generalize 2 ^ hbmg E c F z X m' = T at h1 ⊢
  have e : 14 * w = 2 * K + 2 := by rw [show 14 * w = 2 * (7 * w) by nring, ← h2]; nring
  rw [e] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ _)) h1

theorem hbm_mono_g {F F' : Nat} (z X m' : Nat) (h : hbA0 F z X ≤ hbA0 F' z X) : hbmg E c F z X m' ≤ hbmg E c F' z X m' := by
  have hb : hbβg E F z X m' ≤ hbβg E F' z X m' := blen_mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  unfold hbmg
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ hb) _) _) _) _

include hE1 in
/-- **Doubling the gap doubles `A`.** -/
theorem hbA_dbl_g (F z X m' : Nat) : 2 * hbAg E c F z X m' ≤ hbAg E c (2 * F + 1) z X m' := by
  have h0 := hbA0_dbl F z X
  have hm := hbm_mono_g (E := E) c z X m' (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right _ (by decide : 1 ≤ 2))) h0)
  have hE : E ^ (40 * (hbL0g E c F z X m' + 2)) ≤ E ^ (40 * (hbL0g E c (2 * F + 1) z X m' + 2)) :=
    Nat.pow_le_pow_right hE1 (Nat.mul_le_mul_left 40 (Nat.add_le_add_right (Nat.add_le_add_right hm _) 2))
  unfold hbAg
  generalize E ^ (40 * (hbL0g E c F z X m' + 2)) = W at hE ⊢
  generalize E ^ (40 * (hbL0g E c (2 * F + 1) z X m' + 2)) = W' at hE ⊢
  exact Nat.le_trans (Nat.le_of_eq (by generalize hbA0 F z X = A; nring)) (Nat.mul_le_mul h0 (Nat.mul_le_mul hE hE))

end G

/-! ### The instances -/

theorem hbA_pos (F z X m' : Nat) : 1 ≤ hbA F z X m' := hbA_pos_g one_le_E1 _ F z X m'
theorem hbA_succ (F z X m' : Nat) : hbA F z X m' - 1 + 1 = hbA F z X m' := hbA_succ_g one_le_E1 _ F z X m'
theorem hbA_ge0 (F z X m' : Nat) : hbA0 F z X ≤ hbA F z X m' := hbA_ge0_g one_le_E1 _ F z X m'

theorem hb_hdom (F z X m' : Nat) : hbA F z X m' ≤ (hbA F z X m' - 1 + 1) * (hbA F z X m' - 1 + 1) := by
  rw [hbA_succ]
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (hbA_pos F z X m'))

theorem hb_hE (F z X m' : Nat) : 2 * (2 * z + 2) ≤ hbA F z X m' - 1 + 1 := by
  rw [hbA_succ]
  have h1 : 2 * (2 * z + 2) ≤ 8 * (2 * z + 2) * (2 * z + 2) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _)))
  exact Nat.le_trans h1 (Nat.le_trans (hbA0_ge F z X) (hbA_ge0 F z X m'))

theorem hb_N (F z X m' : Nat) (hX : 1 ≤ X) : hbd F z X m' ≤ hbβ F z X m' + 80 * blen E1 * hbm F z X m' :=
  hb_N_g one_le_E1 _ F z X m' hX

theorem hb_lin (F z X m' : Nat) (hX : 1 ≤ X) :
    hbd F z X m' + 1 + 1 ≤ 2 ^ hbm F z X m' ∧ 14 * hbw F z X m' ≤ 2 ^ hbm F z X m' := hb_lin_g one_le_E1 _ F z X m' hX

theorem hb_hM (F z X m' : Nat) (hX : 1 ≤ X) : hbd F z X m' + 1 + 1 ≤ 2 ^ hbm F z X m' := (hb_lin F z X m' hX).1

theorem hb_hKw (F z X m' : Nat) : hbK F z X m' + 1 = 7 * hbw F z X m' := hb_hKw_g _ F z X m'

theorem hb_hw (F z X m' : Nat) : 3 * ((hbd F z X m' + 1) * (4 * eB (9 + 1))) ≤ 2 ^ hbw F z X m' :=
  Nat.le_of_lt (lt_blen _)

theorem hb_hK (F z X m' : Nat) (hX : 1 ≤ X) : 2 * hbK F z X m' < 2 ^ hbm F z X m' := hb_hK_g one_le_E1 _ F z X m' hX

/-- **The model error budget**: `2c_R + (4m'+4)^{−N} ≤ 1/A`. -/
theorem hb_err (F z X m' : Nat) (hX : 1 ≤ X) :
    Q.Le (cR m' X (hbd F z X m' + 1) + cR m' X (hbd F z X m' + 1) +
      invSucc 0 * Q.qpw (invSucc (4 * m' + 3)) (hbd F z X m' + 1)) (invSucc (hbA F z X m' - 1)) :=
  z_budget m' X (hbA F z X m' - 1) hX

theorem hbm_mono {F F' : Nat} (z X m' : Nat) (h : hbA0 F z X ≤ hbA0 F' z X) : hbm F z X m' ≤ hbm F' z X m' :=
  hbm_mono_g _ z X m' h

theorem hbA_dbl (F z X m' : Nat) : 2 * hbA F z X m' ≤ hbA (2 * F + 1) z X m' := hbA_dbl_g one_le_E1 _ F z X m'

end C

end TDLean.PureReal

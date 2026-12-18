/-
  TDLean.Constructive.CxZetaJensen -- **W661b: `∫ log |ζ|` along the side, bounded below by Jensen** (practical Turing
  constants, part 11: the Jensen route, step 4b).

  The `ζ` instance of `Cx.near_int_fac`, on the lines of `zC_line`:
  * `Cx.holo_pt_exact`: `Cx.holo_pt` without the separation, through `Cx.poly_pt_exact` -- a monic model `p` with
    `‖κp‖ ≤ X` on `‖v‖ ≤ 4` and `‖κp(0)‖ ≥ 1/(2z+2) − e` has at most `B` near roots and
    `|Π_{near}(x − a)|² m₀ ½(e^{−C}/4)² ≤ (ρ²)^B |p(x)|²`;
  * the two rates are kept apart: the centre rate `z₀ = z_K` (`|ζ(9/8 + iT)| ≥ 1/(2z₀+2)`) sets the Jensen budget `B`,
    `m₀` and `λ₀`, while the model precision `1/A(z_F)` is as fine as the lower bound of `ζ` on the line needs
    (`z_F = zLB T + z_K`); `B` does not see `z_F`, and `λ₀ = 10⌈(2m(z_F) + L₁(z₀))/27⌉` only through the logarithmic `m`.

  * W666: the sample bound is needed at the samples `2ω^j` only (`Re s ≥ −7/8`), where the sharp Euler–Maclaurin
    bound `Cx.zetaE_bitsG` gives `X = zSBG + 1` (`Cx.zmodel_up_s`; was `(S+1) z_EB(S) + 1 ≍ S⁸` on all of `‖v‖ ≤ 4`).

  * W667: the disc geometry `R₁ = 11/4`, `ρ = 7/4`, `τ = 3`, `c = 47/16`, `R_s = 21/20`, `θ = 5/6` (was `2`, `33/20`,
    `21/8`, `5/2`, `1`, `9/10`): Jensen's count `B = blen(8G²X²) − 1` (`Cx.hB_okJ`), the `λ` inequality with
    `(R₁ − ρ)² = 1` (`Cx.hlam_okJ`), the far factor `e^{−24(λ₀+2)}` (`Cx.hk_okJ`), samples `(11/4)ω^j` in the model's box
    (`Cx.norm_R1ω`) with `Re s ≥ −13/8` (`Cx.zetaE_bitsG3`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNearFac
import TDLean.Constructive.CxHoloPt
import TDLean.Constructive.CxZModel
import TDLean.Constructive.CxZetaLogBd
import TDLean.Constructive.CxEFRootBd
import TDLean.Constructive.CxEMBits
import TDLean.Constructive.CxMaxPrinc4
import TDLean.Constructive.CxFELeftT2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The disc geometry (W667)

`R₁ = 11/4`, `ρ = 7/4`, `τ = 3`, `c = 47/16`, `R_s = 21/20`, `θ = 5/6` (was `2`, `33/20`, `21/8`, `5/2`, `1`, `9/10`):
`R₁ − ρ = 1`, so the `λ` inequality pays `(ρ²)^B = (49/16)^B` instead of `(ρ/(R₁ − ρ))^{2B} ≈ 22^B`; `R₁²/ρ² = 121/49 > 2`,
so Jensen's count needs `B + 1 = blen(8G²X²)` instead of `3 blen`; and `θ + 1/6 = 1` with `θR_s = 7/8`, so the
Borel–Carathéodory factor is `4(λ₀ + 2)·6` instead of `4(λ₀ + 2)·10`. -/

/-- The near-root radius `ρ = 7/4`. -/
def ρJ : Q := mq 7 * invSucc 3
/-- The Jensen circle `R₁ = 11/4`. -/
def R1J : Q := mq 11 * invSucc 3
/-- The near test `|a|² ≤ τ = 3`. -/
def τJ : Q := mq 3
/-- The far threshold `|a|² ≥ c = 47/16`. -/
def cJn : Q := mq 47 * invSucc 15
/-- The far sample radius `R_s = 21/20`. -/
def RsJ : Q := mq 21 * invSucc 19
/-- `θ = 5/6`, `θ + 1/6 = 1`. -/
def θJ : Q := mq 5 * invSucc 5
/-- W670: the Borel–Carathéodory ratio `q = 26/27` (was `9/10`), so that `2R_s² ≤ q²c` allows `R_s = 7/6`. -/
def qJ2 : Q := mq 26 * invSucc 26
/-- W670: the far sample radius `R_s = 7/6`. -/
def RsJ2 : Q := mq 7 * invSucc 5
/-- W670: `θ = 3/4`, `θ + 1/4 = 1`, `θR_s = 7/8` (as before): the far factor is `4(λ₀ + 2)·4`. -/
def θJ2 : Q := mq 3 * invSucc 3

theorem pw_frac (a d k : Nat) :
    R.Eqv (R.pw (R.ofQ (mq a * invSucc d)) k) (R.ofQ (mq (a ^ k) * invSucc ((d + 1) ^ k - 1))) :=
  R.eqv_trans (R.pw_respects (R.eqv_symm (ofQ_mulE _ _)) k) (R.eqv_trans (R.pw_mul _ _ k)
    (R.eqv_trans (R.mul_respects (R.eqv_symm (mq_pow a k)) (inv_pow d k)) (ofQ_mulE _ _)))

theorem frac_gapJ {a b D M : Nat} (hD : 1 ≤ D) (hM : 1 ≤ M) (h : M * a + 1 ≤ b) :
    Q.Le (mq a * invSucc (D - 1) + invSucc (D * M - 1)) (mq b * invSucc (D * M - 1)) := by
  have hDM : 1 ≤ D * M := Nat.mul_pos hD hM
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  rw [Int.natCast_sub hD, Int.natCast_sub hDM]; push_cast
  have h' := Int.ofNat_le.mpr h; push_cast at h'
  have hD' : (0 : Int) ≤ D := by omega
  have hM' : (0 : Int) ≤ M := by omega
  have k : ((M : Int) * a + 1) * (D * (D * M)) ≤ b * (D * (D * M)) :=
    Int.mul_le_mul_of_nonneg_right h' (Int.mul_nonneg hD' (Int.mul_nonneg hD' hM'))
  calc _ = ((M : Int) * a + 1) * (D * (D * M)) := by iring
    _ ≤ b * (D * (D * M)) := k
    _ = _ := by iring

theorem frac_leJ {a b D M : Nat} (hD : 1 ≤ D) (hM : 1 ≤ M) (h : M * a ≤ D * b) :
    Q.Le (mq a * invSucc (D - 1)) (mq b * invSucc (M - 1)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.natCast_sub hD, Int.natCast_sub hM]; push_cast
  have h' := Int.ofNat_le.mpr h; push_cast at h'
  calc _ = (M : Int) * a := by iring
    _ ≤ D * b := h'
    _ = _ := by iring

theorem frac_mul2J {a b D E : Nat} (hD : 1 ≤ D) (hE : 1 ≤ E) :
    Q.Eqv (mq a * invSucc (D - 1) * (mq b * invSucc (E - 1))) (mq (a * b) * invSucc (D * E - 1)) := by
  have hDE : 1 ≤ D * E := Nat.mul_pos hD hE
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.natCast_sub hD, Int.natCast_sub hE, Int.natCast_sub hDE]; push_cast; iring

theorem frac_mulnJ {a b D : Nat} (hD : 1 ≤ D) :
    Q.Eqv (mq a * invSucc (D - 1) * mq b) (mq (a * b) * invSucc (D - 1)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.natCast_sub hD]; push_cast; iring

theorem eρJ : R.Eqv (R.ofQ ρJ * R.ofQ ρJ) (R.ofQ (mq 49 * invSucc 15)) :=
  R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold ρJ Q.Eqv mq ofInt invSucc; decide))

theorem eR1J : R.Eqv (R.ofQ R1J * R.ofQ R1J) (R.ofQ (mq 121 * invSucc 15)) :=
  R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold R1J Q.Eqv mq ofInt invSucc; decide))

theorem rhoJ_sq_le : R.Le (R.ofQ ρJ * R.ofQ ρJ) (R.ofQ (mq 4)) :=
  cle (a := ρJ * ρJ) (b := mq 4) (fun _ => rfl) (fun _ => rfl) (by unfold ρJ Q.Le mq ofInt invSucc; decide)

theorem G8_pos (z : Nat) : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) := by
  have : 1 ≤ (2 * z + 2) * (2 * z + 2) := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))
  rw [Nat.mul_assoc]; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (by decide))

theorem frac_mul3J {a b c D : Nat} (hD : 1 ≤ D) :
    Q.Eqv (mq a * invSucc (D - 1) * (mq b * invSucc (D - 1) * mq c)) (mq (a * b * c) * invSucc (D * D - 1)) := by
  have hDD : 1 ≤ D * D := Nat.mul_pos hD hD
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.natCast_sub hD, Int.natCast_sub hDD]; push_cast; iring

theorem eR4J : R.Eqv (R.ofQ R1J * R.ofQ R1J * (R.ofQ R1J * R.ofQ R1J)) (R.ofQ (mq 14641 * invSucc 255)) :=
  R.eqv_trans (R.mul_respects eR1J eR1J) (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt invSucc; decide)))

theorem hB_natJ {G8 X A Bq K1 : Nat} (hK : 1 ≤ K1) (hBn : G8 * (X * X) * A + 1 ≤ Bq) :
    G8 * (A * Bq * (K1 * X * (K1 * X))) + 1 ≤ Bq * Bq * (K1 * K1) := by
  have hB1 : 1 ≤ Bq := by omega
  have hW : 1 ≤ Bq * (K1 * K1) := Nat.mul_pos hB1 (Nat.mul_pos hK hK)
  have h := Nat.mul_le_mul_right (Bq * (K1 * K1)) hBn
  have e1 : (G8 * (X * X) * A + 1) * (Bq * (K1 * K1)) = G8 * (A * Bq * (K1 * X * (K1 * X))) + Bq * (K1 * K1) := by iring
  have e2 : Bq * (Bq * (K1 * K1)) = Bq * Bq * (K1 * K1) := by iring
  rw [e1, e2] at h; omega

/-- **Jensen's count for `R₁ = 11/4`, `ρ = 7/4`**: `8G²X²·49^{B+1} < 121^{B+1}` suffices. -/
def hB_okJ (z : Nat) {Kη B X : Nat}
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * (X * X) * 49 ^ (B + 1) + 1 ≤ 121 ^ (B + 1)) :
    R.Lt (R.pw (R.ofQ ρJ * R.ofQ ρJ) (B + 1) * (R.pw (R.ofQ R1J * R.ofQ R1J) (B + 1) *
      R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))))
      (R.pw (R.ofQ R1J * R.ofQ R1J * (R.ofQ R1J * R.ofQ R1J)) (B + 1) * R.ofQ (m0c z Kη)) := by
  have hG := G8_pos z
  unfold m0c
  generalize B + 1 = n at hBn ⊢
  generalize 8 * (2 * z + 2) * (2 * z + 2) = G8 at hBn hG ⊢
  have h16 : 1 ≤ (15 + 1) ^ n := Nat.one_le_pow _ _ (by decide)
  have e256 : (255 + 1) ^ n = (15 + 1) ^ n * (15 + 1) ^ n := by rw [← Nat.mul_pow]
  have e14 : 14641 ^ n = 121 ^ n * 121 ^ n := by rw [← Nat.mul_pow]
  have eL : R.Eqv (R.pw (R.ofQ ρJ * R.ofQ ρJ) n * (R.pw (R.ofQ R1J * R.ofQ R1J) n *
      R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))))
      (R.ofQ (mq (49 ^ n * 121 ^ n * ((Kη + 1) * X * ((Kη + 1) * X))) * invSucc ((15 + 1) ^ n * (15 + 1) ^ n - 1))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_trans (R.pw_respects eρJ n) (pw_frac 49 15 n))
      (R.mul_respects (R.eqv_trans (R.pw_respects eR1J n) (pw_frac 121 15 n)) (R.eqv_refl _))) ?_
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (R.eqv_trans (ofQ_mulE _ _)
      (R.ofQ_eqv (frac_mul3J h16)))
  have eR : R.Eqv (R.pw (R.ofQ R1J * R.ofQ R1J * (R.ofQ R1J * R.ofQ R1J)) n *
      R.ofQ (mq ((Kη + 1) * (Kη + 1)) * invSucc (G8 - 1)))
      (R.ofQ (mq (14641 ^ n * ((Kη + 1) * (Kη + 1))) * invSucc ((15 + 1) ^ n * (15 + 1) ^ n * G8 - 1))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_trans (R.pw_respects eR4J n) (pw_frac 14641 255 n)) (R.eqv_refl _))
      (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))
    rw [e256]; exact frac_mul2J (Nat.mul_pos h16 h16) hG
  refine R.lt_of_le_q (R.le_of_eqv eL) (frac_gapJ (Nat.mul_pos h16 h16) hG ?_) (R.le_of_eqv (R.eqv_symm eR))
  rw [e14]; exact hB_natJ (Nat.succ_pos _) hBn

theorem qpw_one_eqv {g : Q} (h : Q.Eqv g 1) : ∀ B, Q.Eqv (TDLean.Constructive.qpw g B) 1
  | 0 => Q.eqv_refl _
  | B + 1 => Q.eqv_trans (Q.mul_respects (qpw_one_eqv h B) h) (by decide)

theorem hlam_natJ {G X A P16 K1 P M2 : Nat}
    (hN : 16 * (G * G) * (X * X) * A * M2 ≤ P16 * P) :
    8 * G * G * (2 * A * M2 * (K1 * X * (K1 * X))) ≤ P16 * (K1 * K1 * P) := by
  have h := Nat.mul_le_mul_right (K1 * K1) hN
  have e1 : 16 * (G * G) * (X * X) * A * M2 * (K1 * K1) = 8 * G * G * (2 * A * M2 * (K1 * X * (K1 * X))) := by iring
  have e2 : P16 * P * (K1 * K1) = P16 * (K1 * K1 * P) := by iring
  rw [e1, e2] at h; exact h

/-- **The `λ` inequality for `R₁ − ρ = 1`**: `16G²X²·49^B·4^m ≤ 16^B·P` with `P ≤ e^{2λ₀}`. -/
theorem hlam_okJ (z : Nat) {Kη B m X P L0 : Nat}
    (hN : 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * 49 ^ B * (2 ^ m * 2 ^ m) ≤ 16 ^ B * P)
    (hexp : R.Le (R.ofQ (mq P)) (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) :
    R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρJ * R.ofQ ρJ) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) *
      R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (TDLean.Constructive.qpw ((R1J + -ρJ) * (R1J + -ρJ)) B * m0c z Kη) *
        (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) := by
  have hG := G8_pos z
  have h16 : 1 ≤ (15 + 1) ^ B := Nat.one_le_pow _ _ (by decide)
  have eL : R.Eqv (R.ofQ (mq 2) * (R.pw (R.ofQ ρJ * R.ofQ ρJ) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) *
      R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (mq (2 * 49 ^ B * (2 ^ m * 2 ^ m) * ((Kη + 1) * X * ((Kη + 1) * X))) * invSucc ((15 + 1) ^ B - 1))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_trans (R.pw_respects eρJ B)
      (pw_frac 49 15 B)) (R.eqv_refl _))) ?_
    refine RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq (49 ^ B) * invSucc ((15 + 1) ^ B - 1)))
      (.mul (.mul (.const (mq (2 ^ m))) (.const (mq (2 ^ m)))) (.const (mq ((Kη + 1) * X * ((Kη + 1) * X)))))))
      (e2 := .const (mq (2 * 49 ^ B * (2 ^ m * 2 ^ m) * ((Kη + 1) * X * ((Kη + 1) * X))) * invSucc ((15 + 1) ^ B - 1)))
      fun v => ?_
    simp only [RE.ev]
    generalize (15 + 1) ^ B = D at h16 ⊢
    generalize 49 ^ B = A; generalize 2 ^ m = M; generalize (Kη + 1) * X * ((Kη + 1) * X) = W
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    rw [Int.natCast_sub h16]; push_cast; iring
  have e1 : R.Eqv (R.ofQ (TDLean.Constructive.qpw ((R1J + -ρJ) * (R1J + -ρJ)) B * m0c z Kη)) (R.ofQ (m0c z Kη)) :=
    R.ofQ_eqv (Q.eqv_trans (Q.mul_respects (qpw_one_eqv (by unfold R1J ρJ Q.Eqv mq ofInt invSucc; decide) B)
      (Q.eqv_refl _)) (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (m0c z Kη)) := R.ofQ_le (qle_of_pos (m0c_pos _ _))
  refine R.le_trans (R.le_of_eqv eL) (R.le_trans ?_ (R.le_trans (R.mul_le_mul_left' hm0 hexp)
    (R.le_of_eqv (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _)))))
  refine R.le_trans (R.ofQ_le (frac_leJ (b := (Kη + 1) * (Kη + 1) * P) (M := 8 * (2 * z + 2) * (2 * z + 2)) h16 hG ?_))
    (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (frac_mulnJ hG))) (R.eqv_symm (ofQ_mulE _ _))))
  have e16 : (15 + 1) ^ B = 16 ^ B := rfl
  rw [e16]
  exact hlam_natJ (G := 2 * z + 2) (K1 := Kη + 1) hN

/-- `e^{−(48(L₀+2) + 2B + 22)} ≤ κ² m₀ ½(e^{−C}/4)² · ⅛ · 4^{−B}` at the centre rate `z_K` (`C = 24(L₀+2)`, `nθ = 5`). -/
theorem hk_okJ (Kη L0 B : Nat) :
    R.Le (R.exp (-R.ofQ (mq (48 * (L0 + 2) + 2 * B + 22))))
      (R.ofQ (invSucc Kη * invSucc Kη) * (R.ofQ (m0c (zK 7) Kη) * zκ (R.ofQ (mq L0)) 5) * R.ofQ (invSucc 7) *
        R.pw (R.ofQ (invSucc 3)) B) := by
  have hx : R.Eqv ((R.ofQ (mq 4) * (R.ofQ (mq L0) + R.ofQ 2)) * R.ofQ (mq (5 + 1))) (R.ofQ (mq (24 * (L0 + 2)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (mq 4)) (.add (.const (mq L0)) (.const 2))) (.const (mq (5 + 1))))
      (e2 := .const (mq (24 * (L0 + 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  have eX := R.exp_respects (R.neg_respects hx)
  have eL : R.Eqv (R.exp (-R.ofQ (mq (48 * (L0 + 2) + 2 * B + 22))))
      ((R.exp (-R.ofQ (mq (24 * (L0 + 2)))) * R.exp (-R.ofQ (mq (24 * (L0 + 2))))) *
        (R.exp (-R.ofQ (mq (2 * B))) * R.exp (-R.ofQ (mq 22)))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (48 * (L0 + 2) + 2 * B + 22))))
      (e2 := .add (.add (.neg (.const (mq (24 * (L0 + 2))))) (.neg (.const (mq (24 * (L0 + 2))))))
        (.add (.neg (.const (mq (2 * B)))) (.neg (.const (mq 22))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt]; push_cast; iring)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.exp_add _ _))
  have e4 : 2 ^ (2 * B) = (3 + 1) ^ B := by rw [Nat.pow_mul]
  have h2B : R.Le (R.exp (-R.ofQ (mq (2 * B)))) (R.pw (R.ofQ (invSucc 3)) B) := by
    refine R.le_trans (R.exp_neg_le_pow2 (2 * B)) (R.le_of_eqv ?_)
    rw [e4]; exact R.eqv_symm (inv_pow 3 B)
  have h22 : R.Le (R.exp (-R.ofQ (mq 22))) (R.ofQ (invSucc 3276799)) :=
    R.le_trans (R.exp_neg_le_pow2 22) (R.ofQ_le (invSucc_anti (by decide)))
  have hE0 := R.exp_nonneg (-R.ofQ (mq (24 * (L0 + 2))))
  refine R.le_of_eqv_of_le eL (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hE0 hE0)
    (rmul_le2 h2B h22 (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 3)) B) (R.exp_nonneg _))) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm eX))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm eX)))))) (R.eqv_refl _)) (R.eqv_refl _))
  refine RE.eqv [R.exp (-R.ofQ (mq (24 * (L0 + 2)))), R.pw (R.ofQ (invSucc 3)) B]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.const (invSucc 3276799))))
    (e2 := .mul (.mul (.mul (.const (invSucc Kη * invSucc Kη)) (.mul (.const (m0c (zK 7) Kη))
      (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 3)) (.var 0))))))
      (.const (invSucc 7))) (.var 1)) fun v => ?_
  simp only [RE.ev, m0c]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, zK, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]; iring


/-- **`Cx.heps_ok` for `q = 26/27`** (W670): `q^{19} ≤ 1/2`, so `K + 1 = 19w` with `3·len·4e_B(27) ≤ 2^w`. -/
theorem heps_okJ2 {K w len : Nat} (hK : K + 1 = 19 * w) (hw : 3 * (len * (4 * eB (26 + 1))) ≤ 2 ^ w) :
    R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ 26 qJ2 K)) len + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
  unfold lεQ
  generalize eB (26 + 1) = eb at hw ⊢
  have hq0 : Q.Le 0 qJ2 := by unfold qJ2 Q.Le mq ofInt invSucc; decide
  have h7 : R.Le (R.pw (R.ofQ qJ2) 19) (R.ofQ (invSucc 1)) := by
    have hq : Q.Le (mq (26 ^ 19) * invSucc ((26 + 1) ^ 19 - 1)) (mq 1 * invSucc (2 - 1)) :=
      frac_leJ (Nat.one_le_pow _ _ (by decide)) (by decide) (by decide)
    exact R.le_of_eqv_of_le (pw_frac 26 26 19) (R.ofQ_le (Q.le_trans hq (Q.le_of_eqv
      (by unfold Q.Eqv mq ofInt invSucc; decide))))
  have hqK : R.Le (R.ofQ (TDLean.Constructive.qpw qJ2 (K + 1))) (R.ofQ (invSucc (2 ^ w - 1))) := by
    rw [hK]
    have e1 : R.Eqv (R.ofQ (TDLean.Constructive.qpw qJ2 (19 * w))) (R.pw (R.pw (R.ofQ qJ2) 19) w) :=
      R.eqv_trans (R.eqv_symm (pw_ofQc qJ2 (19 * w))) (R.eqv_symm (R.pw_pw (R.ofQ qJ2) 19 w))
    have h2 : R.Le (R.pw (R.pw (R.ofQ qJ2) 19) w) (R.pw (R.ofQ (invSucc 1)) w) :=
      R.pw_mono (R.pw_nonneg (R.ofQ_le hq0) 19) h7 w
    have e3 : R.Eqv (R.pw (R.ofQ (invSucc 1)) w) (R.ofQ (invSucc ((1 + 1) ^ w - 1))) := inv_pow 1 w
    exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv h2 e3)
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * eb))) := R.ofQ_le (ofInt_nonneg _)
  have hε : R.Le (R.ofQ (mq (2 * eb) * TDLean.Constructive.qpw qJ2 (K + 1) + mq (2 * eb) * TDLean.Constructive.qpw qJ2 (K + 1))) (R.ofQ (mq (4 * eb) * invSucc (2 ^ w - 1))) := by
    have h1 := R.mul_le_mul_left' hb0 hqK
    refine R.le_of_eqv_of_le (R.eqv_trans (RE.eqv [] (e1 := .const (mq (2 * eb) * TDLean.Constructive.qpw qJ2 (K + 1) + mq (2 * eb) * TDLean.Constructive.qpw qJ2 (K + 1)))
      (e2 := .add (.mul (.const (mq (2 * eb))) (.const (TDLean.Constructive.qpw qJ2 (K + 1))))
        (.mul (.const (mq (2 * eb))) (.const (TDLean.Constructive.qpw qJ2 (K + 1)))))
        fun _ => Q.eqv_refl _) (R.eqv_refl _)) (R.le_trans (R.add_le_add h1 h1) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq (2 * eb))) (.const (invSucc (2 ^ w - 1))))
        (.mul (.const (mq (2 * eb))) (.const (invSucc (2 ^ w - 1)))))
      (e2 := .const (mq (4 * eb) * invSucc (2 ^ w - 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  have hε0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * eb) * TDLean.Constructive.qpw qJ2 (K + 1) + mq (2 * eb) * TDLean.Constructive.qpw qJ2 (K + 1))) :=
    R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)) (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)))
  refine bern_half hε0 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hε) (R.le_of_eqv_of_le (ofQ_mulE _ _) (R.ofQ_le ?_)))
  have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have h2 := Int.ofNat_le.mpr hw
  generalize 2 ^ w = P at hp h2 ⊢
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast at h2 ⊢
  rw [Int.natCast_sub hp]; push_cast
  exact Int.le_trans (Int.le_of_eq (by iring)) (Int.le_trans h2 (Int.le_of_eq (by iring)))

/-- `e^{−(32(L₀+2) + 2B + 22)} ≤ κ² m₀ ½(e^{−C}/4)² · ⅛ · 4^{−B}` (`C = 16(L₀+2)`, `nθ = 3`; W670). -/
theorem hk_okJ2 (Kη L0 B : Nat) :
    R.Le (R.exp (-R.ofQ (mq (32 * (L0 + 2) + 2 * B + 22))))
      (R.ofQ (invSucc Kη * invSucc Kη) * (R.ofQ (m0c (zK 7) Kη) * zκ (R.ofQ (mq L0)) 3) * R.ofQ (invSucc 7) *
        R.pw (R.ofQ (invSucc 3)) B) := by
  have hx : R.Eqv ((R.ofQ (mq 4) * (R.ofQ (mq L0) + R.ofQ 2)) * R.ofQ (mq (3 + 1))) (R.ofQ (mq (16 * (L0 + 2)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (mq 4)) (.add (.const (mq L0)) (.const 2))) (.const (mq (3 + 1))))
      (e2 := .const (mq (16 * (L0 + 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  have eX := R.exp_respects (R.neg_respects hx)
  have eL : R.Eqv (R.exp (-R.ofQ (mq (32 * (L0 + 2) + 2 * B + 22))))
      ((R.exp (-R.ofQ (mq (16 * (L0 + 2)))) * R.exp (-R.ofQ (mq (16 * (L0 + 2))))) *
        (R.exp (-R.ofQ (mq (2 * B))) * R.exp (-R.ofQ (mq 22)))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (32 * (L0 + 2) + 2 * B + 22))))
      (e2 := .add (.add (.neg (.const (mq (16 * (L0 + 2))))) (.neg (.const (mq (16 * (L0 + 2))))))
        (.add (.neg (.const (mq (2 * B)))) (.neg (.const (mq 22))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt]; push_cast; iring)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.exp_add _ _))
  have e4 : 2 ^ (2 * B) = (3 + 1) ^ B := by rw [Nat.pow_mul]
  have h2B : R.Le (R.exp (-R.ofQ (mq (2 * B)))) (R.pw (R.ofQ (invSucc 3)) B) := by
    refine R.le_trans (R.exp_neg_le_pow2 (2 * B)) (R.le_of_eqv ?_)
    rw [e4]; exact R.eqv_symm (inv_pow 3 B)
  have h22 : R.Le (R.exp (-R.ofQ (mq 22))) (R.ofQ (invSucc 3276799)) :=
    R.le_trans (R.exp_neg_le_pow2 22) (R.ofQ_le (invSucc_anti (by decide)))
  have hE0 := R.exp_nonneg (-R.ofQ (mq (16 * (L0 + 2))))
  refine R.le_of_eqv_of_le eL (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hE0 hE0)
    (rmul_le2 h2B h22 (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 3)) B) (R.exp_nonneg _))) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm eX))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm eX)))))) (R.eqv_refl _)) (R.eqv_refl _))
  refine RE.eqv [R.exp (-R.ofQ (mq (16 * (L0 + 2)))), R.pw (R.ofQ (invSucc 3)) B]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.const (invSucc 3276799))))
    (e2 := .mul (.mul (.mul (.const (invSucc Kη * invSucc Kη)) (.mul (.const (m0c (zK 7) Kη))
      (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 3)) (.var 0))))))
      (.const (invSucc 7))) (.var 1)) fun v => ?_
  simp only [RE.ev, m0c]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, zK, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]; iring

/-- **A monic model against its near roots, exactly**: `Cx.holo_pt` through `Cx.poly_pt_exact`, with the sample bound
  `‖κ p‖ ≤ X` at the samples `2ω^j` (W666; was on all of `‖v‖ ≤ 4`) and the centre `‖κ p(0)‖ ≥ 1/(2z+2) − e` as hypotheses. -/
theorem holo_pt_exact {p : List Cx} {n : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) {Kη z Xb Ee B m K w L0 : Nat}
    (hup : ∀ jj, jj < 2 ^ m →
      R.Le (norm (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ R1J) * pow (ωm m) jj))) (R.ofQ (mq Xb)))
    (hc0 : R.Le (R.ofQ (invSucc (2 * z + 1)) + -R.ofQ (invSucc Ee))
      (norm (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ 0)))))
    (hE : 2 * (2 * z + 2) ≤ Ee + 1)
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * (Xb * Xb) * 49 ^ (B + 1) + 1 ≤ 121 ^ (B + 1))
    (hM : n + 1 ≤ 2 ^ m) (hKw : K + 1 = 7 * w) (hw : 3 * (n * (4 * eB (9 + 1))) ≤ 2 ^ w) (hK : 2 * K < 2 ^ m)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρJ * R.ofQ ρJ) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) *
      R.ofQ (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb))))))
      (R.ofQ (TDLean.Constructive.qpw ((R1J + -ρJ) * (R1J + -ρJ)) B * m0c z Kη) *
        (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0))))) :
    ((pfactor n p hlen hlead).1.filter (nearB 15 τJ)).length ≤ B ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θJ * R.ofQ RsJ) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cJn) →
      R.Le (normSq (prodLin ((pfactor n p hlen hlead).1.filter (nearB 15 τJ)) x) *
          (R.ofQ (m0c z Kη) * zκ (R.ofQ (mq L0)) 5))
        (R.pw (R.ofQ ρJ * R.ofQ ρJ) B * normSq (peval p x)) := by
  -- the samples
  have hMb : ∀ jj, jj < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1J) * pow (ωm m) jj)))
      (R.ofQ (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb)))) := fun jj hjj => by
    exact R.le_trans (eta_up (hup jj hjj)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (Kη + 1))) (.const (mq Xb)))
      (.mul (.const (mq (Kη + 1))) (.const (mq Xb)))) (e2 := .const (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb))))
      fun v => by simp only [RE.ev]; qeq))
  -- the centre
  have hge := hge_ok z hE
  have hm0 : R.Le (R.ofQ (m0c z Kη)) (normSq (peval p (ofR (R.ofQ 0)))) :=
    R.le_trans (hm0r_ok z (Kη := Kη) hE) (eta_low (R.sub_nonneg hge) hc0)
  exact poly_pt_exact (m := m) (K := K) (nθ := 5) (mq_ := 9) (k := 0) (N := 15) (B := B) (τ := τJ) (R1 := R1J)
    (ρn := ρJ) (Rs := RsJ) (q := q910) (θ := θJ) (c := cJn) (m0 := m0c z Kη) (lam0 := R.ofQ (mq L0))
    hlen hlead hM (by unfold R1J mq ofInt invSucc; decide) (by unfold ρJ mq ofInt invSucc; decide)
    (R.ofQ_le (by unfold ρJ R1J Q.Le mq ofInt invSucc; decide))
    (by unfold R1J ρJ mq ofInt invSucc; decide)
    (R.ofQ_le (by unfold R1J ρJ Q.Le mq ofInt invSucc; decide))
    (cle (a := 1) (b := ρJ * ρJ) (fun _ => rfl) (fun _ => rfl) (by unfold ρJ Q.Le mq ofInt invSucc; decide))
    (cle (a := τJ + invSucc 15) (b := ρJ * ρJ) (fun _ => rfl) (fun _ => rfl) (by unfold τJ ρJ Q.Le mq ofInt invSucc; decide))
    (cle (a := cJn) (b := τJ + -invSucc 15) (fun _ => rfl) (fun _ => rfl) (by unfold τJ cJn Q.Le mq ofInt invSucc; decide))
    (by unfold RsJ Q.Le mq ofInt invSucc; decide)
    (cle (a := RsJ * RsJ) (b := R1J * R1J) (fun _ => rfl) (fun _ => rfl) (by unfold RsJ R1J Q.Le mq ofInt invSucc; decide))
    (by unfold cJn mq ofInt invSucc; decide) (by unfold q910; decide)
    (R.ofQ_le (by unfold cJn Q.Le mq ofInt invSucc; decide))
    (m0c_pos _ _)
    (R.ofQ_le (ofInt_nonneg _)) hMb hm0
    (hB_okJ z hBn)
    (by unfold q910 Q.Le; decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le; decide))
    (heps_ok hKw hw)
    hK
    (by unfold θJ Q.Le mq ofInt invSucc; decide)
    (cle (a := θJ + invSucc 5) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold θJ Q.Le mq ofInt invSucc; decide))
    (cle (a := mq 2 * (RsJ * RsJ)) (b := q910 * q910 * cJn) (fun _ => rfl) (fun _ => rfl)
      (by unfold RsJ q910 cJn Q.Le mq ofInt invSucc; decide))
    (R.ofQ_le (ofInt_nonneg _))
    hlam


/-- **`Cx.holo_pt_exact` through `Cx.poly_pt_exact4`** (W669): the `λ` inequality with `4 = 2^1·2^1` for `M² = 4^m`;
  W670: Borel–Carathéodory at `q = 26/27`, `R_s = 7/6`, `θ = 3/4` (far factor `4(λ₀+2)·4`), same conditions on `x`. -/
theorem holo_pt_exact4 {p : List Cx} {n : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) {Kη z Xb Ee B m K w L0 : Nat}
    (hup : ∀ jj, jj < 2 ^ m →
      R.Le (norm (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ R1J) * pow (ωm m) jj))) (R.ofQ (mq Xb)))
    (hc0 : R.Le (R.ofQ (invSucc (2 * z + 1)) + -R.ofQ (invSucc Ee))
      (norm (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ 0)))))
    (hE : 2 * (2 * z + 2) ≤ Ee + 1)
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * (Xb * Xb) * 49 ^ (B + 1) + 1 ≤ 121 ^ (B + 1))
    (hM : n + 1 ≤ 2 ^ m) (hKw : K + 1 = 19 * w) (hw : 3 * (n * (4 * eB (26 + 1))) ≤ 2 ^ w) (hK : 2 * K < 2 ^ m)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρJ * R.ofQ ρJ) B * (R.ofQ (mq 2) * R.ofQ (mq 2) *
      R.ofQ (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb))))))
      (R.ofQ (TDLean.Constructive.qpw ((R1J + -ρJ) * (R1J + -ρJ)) B * m0c z Kη) *
        (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0))))) :
    ((pfactor n p hlen hlead).1.filter (nearB 15 τJ)).length ≤ B ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θJ * R.ofQ RsJ) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cJn) →
      R.Le (normSq (prodLin ((pfactor n p hlen hlead).1.filter (nearB 15 τJ)) x) *
          (R.ofQ (m0c z Kη) * zκ (R.ofQ (mq L0)) 3))
        (R.pw (R.ofQ ρJ * R.ofQ ρJ) B * normSq (peval p x)) := by
  -- the samples
  have hMb : ∀ jj, jj < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1J) * pow (ωm m) jj)))
      (R.ofQ (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb)))) := fun jj hjj => by
    exact R.le_trans (eta_up (hup jj hjj)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (Kη + 1))) (.const (mq Xb)))
      (.mul (.const (mq (Kη + 1))) (.const (mq Xb)))) (e2 := .const (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb))))
      fun v => by simp only [RE.ev]; qeq))
  -- the centre
  have hge := hge_ok z hE
  have hm0 : R.Le (R.ofQ (m0c z Kη)) (normSq (peval p (ofR (R.ofQ 0)))) :=
    R.le_trans (hm0r_ok z (Kη := Kη) hE) (eta_low (R.sub_nonneg hge) hc0)
  have P := poly_pt_exact4 (m := m) (K := K) (nθ := 3) (mq_ := 26) (k := 0) (N := 15) (B := B) (τ := τJ) (R1 := R1J)
    (ρn := ρJ) (Rs := RsJ2) (q := qJ2) (θ := θJ2) (c := cJn) (m0 := m0c z Kη) (lam0 := R.ofQ (mq L0))
    hlen hlead hM (by unfold R1J mq ofInt invSucc; decide) (by unfold ρJ mq ofInt invSucc; decide)
    (R.ofQ_le (by unfold ρJ R1J Q.Le mq ofInt invSucc; decide))
    (by unfold R1J ρJ mq ofInt invSucc; decide)
    (R.ofQ_le (by unfold R1J ρJ Q.Le mq ofInt invSucc; decide))
    (cle (a := 1) (b := ρJ * ρJ) (fun _ => rfl) (fun _ => rfl) (by unfold ρJ Q.Le mq ofInt invSucc; decide))
    (cle (a := τJ + invSucc 15) (b := ρJ * ρJ) (fun _ => rfl) (fun _ => rfl) (by unfold τJ ρJ Q.Le mq ofInt invSucc; decide))
    (cle (a := cJn) (b := τJ + -invSucc 15) (fun _ => rfl) (fun _ => rfl) (by unfold τJ cJn Q.Le mq ofInt invSucc; decide))
    (by unfold RsJ2 Q.Le mq ofInt invSucc; decide)
    (cle (a := mq 2 * mq 2 * (RsJ2 * RsJ2)) (b := R1J * R1J) (fun _ => rfl) (fun _ => rfl)
      (by unfold RsJ2 R1J Q.Le mq ofInt invSucc; decide))
    (by unfold cJn mq ofInt invSucc; decide) (by unfold qJ2 mq ofInt invSucc; decide)
    (R.ofQ_le (by unfold cJn Q.Le mq ofInt invSucc; decide))
    (m0c_pos _ _)
    (R.ofQ_le (ofInt_nonneg _)) hMb hm0
    (hB_okJ z hBn)
    (by unfold qJ2 Q.Le mq ofInt invSucc; decide)
    (cle (a := qJ2 + invSucc 26) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold qJ2 Q.Le mq ofInt invSucc; decide))
    (heps_okJ2 hKw hw)
    hK
    (by unfold θJ2 Q.Le mq ofInt invSucc; decide)
    (cle (a := θJ2 + invSucc 3) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold θJ2 Q.Le mq ofInt invSucc; decide))
    (cle (a := mq 2 * (RsJ2 * RsJ2)) (b := qJ2 * qJ2 * cJn) (fun _ => rfl) (fun _ => rfl)
      (by unfold RsJ2 qJ2 cJn Q.Le mq ofInt invSucc; decide))
    (R.ofQ_le (ofInt_nonneg _))
    hlam
  refine ⟨P.1, fun x hx hxs => P.2 x (R.le_trans hx (cle (a := θJ * RsJ) (b := θJ2 * RsJ2) (fun _ => rfl)
    (fun _ => rfl) (by unfold θJ RsJ θJ2 RsJ2 Q.Le mq ofInt invSucc; decide)))
    (R.le_trans hxs (cle (a := q910 * q910 * cJn) (b := qJ2 * qJ2 * cJn) (fun _ => rfl) (fun _ => rfl)
      (by unfold q910 qJ2 cJn Q.Le mq ofInt invSucc; decide)))⟩

/-! ## The parameters at height `T` -/

/-- The fine precision parameter: `1/A(z_F) ≤ 1/(4 zLB T + 4)`. -/
abbrev zF (T : Nat) : Nat := zLB T + zK 7
/-! ### The sample bound (W666): the sharp Euler–Maclaurin bound at the samples, `Re s ≥ −7/8` -/

/-- `7/8`. -/
def q78 : Q := ⟨7, 8, by decide⟩
/-- `13/8`: the samples `9/8 + iT + (11/4)ω^j` have `Re s ≥ −13/8`. -/
def q138 : Q := mq 13 * invSucc 7
/-- `lg emK(S)`, `S = T + 6`. -/
abbrev zEm (T : Nat) : Nat := lg2N (emK (T + 6) 0)
/-- `N₀ + 1 = 2^a`, `a = ⌊(8 lg emK + 28)/29⌋`: the head `≍ 2^{21a/8}` against the tail `≍ emK·2^{−a}` (W667, `p = 13/8`). -/
abbrev za (T : Nat) : Nat := (8 * zEm T + 28) / 29
abbrev zch (T : Nat) : Nat := (13 * za T + 7) / 8
abbrev zc1 (T : Nat) : Nat := (21 * za T + 28) / 8
abbrev zc2 (T : Nat) : Nat := (13 * za T + 20) / 8
abbrev zc3 (T : Nat) : Nat := (5 * za T + 12) / 8
/-- The tail constant: `emK ≤ K·2^a`. -/
abbrev zKs (T : Nat) : Nat := emK (T + 6) 0 / 2 ^ za T + 1
/-- **The Euler–Maclaurin sample bound** `X₀ = ‖(s−1)ζ_E‖ + 1` at `Re s ≥ −13/8` (`Cx.zetaE_bitsG3`; W667); since
  W678b only for `T < 8`. -/
abbrev zXs0 (T : Nat) : Nat := zSBG3 (za T) (zch T) (zc1 T) (zc2 T) (zc3 T) (T + 6) (zKs T) 2 + 1
/-- The middle samples, `Re s ≥ −1/8` (W678b): `N₀ + 1 = 2^a`, `a = ⌊(8 lg emK + 30)/31⌋` (`p = 1/8`, `r = 11/4`,
  `1 + p + r = 31/8`). -/
abbrev zma (T : Nat) : Nat := (8 * zEm T + 30) / 31
abbrev zmch (T : Nat) : Nat := (zma T + 7) / 8
abbrev zmc1 (T : Nat) : Nat := (9 * (zma T + 1) + 7) / 8
abbrev zmc2 (T : Nat) : Nat := (zma T + 1 + 7) / 8
abbrev zmd (T : Nat) : Nat := 11 * zma T / 4
abbrev zmK (T : Nat) : Nat := emK (T + 6) 0 / 2 ^ zmd T + 1
/-- The bound at the middle samples (`Cx.zetaE_bitsG3`, `j = 15`). -/
abbrev zXm (T : Nat) : Nat := zSBG3 (zma T) (zmch T) (zmc1 T) (zmc2 T) 0 (T + 6) (zmK T) 15
/-- **The sample bound** (W678b): the functional equation `X_L(T)` (`Cx.E_left_T`) at `Re s ≤ −1/16`, Euler–Maclaurin
  `X_m(T)` at `Re s ≥ −1/8`; `X₀` for `T < 8`; from `T ≥ 24` the Stirling-ratio bound `X_L′(T)` (`Cx.E_left_T2`, W683). -/
abbrev zXs (T : Nat) : Nat := if T < 8 then zXs0 T else if T < 24 then XL T + zXm T + 1 else XL2 T + zXm T + 1

/-- **The Jensen budget**, at the centre rate `z_K`: `B + 1 = 10⌊b/13⌋ + (b mod 13)`, `b = blen(8G²X²)` (W687:
  `(121/49)^{10} ≥ 2^{13}`, so 13 bits per 10 roots; W667 had `B = b − 1` from `121/49 > 2`). -/
abbrev zB0 (T : Nat) : Nat := 10 * (blen (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T)) / 13) +
  blen (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T)) % 13 - 1
/-- The bit length of the `λ` inequality at the centre rate: `16G²X²·4^B` (W667: `(ρ²)^B ≤ 49^B/16^B`, `49 ≤ 4·16`). -/
abbrev zL1 (T : Nat) : Nat := blen (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T) * 2 ^ ((13 * zB0 T + 7) / 8))
/-- **The sample count** `2^m`, `m = blen(n + 1)` for the model's degree `n = D + 3`: the least `m` that
  `Cx.poly_pt_exact` allows (W668; until W667 the budget's `m = 2 blen(a + b) + 10`, about three times as large). -/
abbrev zmS (T : Nat) : Nat := blen (bpD (zF T) (T + 6) + 4)
/-- `λ₀ = 10⌈(2 + L₁)/27⌉`, all in natural units (`4·2^{L₁} = 2^{2+L₁}`, `e^{20} ≥ 2^{27}`; W669: the factor `4`
  of `Cx.max_princ4` for `4^m`, written `2^1·2^1` so that `Cx.hlam_okJ` applies with `m = 1`). -/
abbrev zL0 (T : Nat) : Nat := 7 * ((2 * 1 + zL1 T + 19) / 20)

theorem zmS_hM (T : Nat) : bpD (zF T) (T + 6) + 3 + 1 ≤ 2 ^ zmS T := by
  have h := lt_blen (bpD (zF T) (T + 6) + 4)
  show _ ≤ 2 ^ blen (bpD (zF T) (T + 6) + 4)
  generalize bpD (zF T) (T + 6) = D at h ⊢
  generalize 2 ^ blen (D + 4) = P at h ⊢
  omega

theorem lt_two_pow_J : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by rw [Nat.pow_succ]; have := lt_two_pow_J n; omega

/-- `blen n ≤ k + 1` from `n < 2^{k+1}`. -/
theorem blen_le_lt2 {n k : Nat} (h : n < 2 ^ (k + 1)) : blen n ≤ k + 1 := by
  have := log2_le_of_lt h; show Nat.log2 n + 1 ≤ k + 1; omega

/-- The Bernoulli width: `w ≤ blen(D + 4) + 19` (`12 e_B(10) < 2^{19}`). -/
theorem bpw_le (z S : Nat) : bpw z S ≤ blen (bpD z S + 4) + 19 := by
  unfold bpw
  rw [show eB (9 + 1) = 22029 from rfl]
  generalize bpD z S = D
  have h := lt_blen (D + 4)
  have h2 : 3 * ((D + 3) * (4 * 22029)) < 2 ^ (blen (D + 4) + 18 + 1) := by
    rw [show blen (D + 4) + 18 + 1 = blen (D + 4) + 19 by omega, Nat.pow_add,
      show (2 : Nat) ^ 19 = 524288 by decide]
    generalize 2 ^ blen (D + 4) = P at h ⊢
    omega
  exact blen_le_lt2 h2

/-- The model's degree is at least `882`. -/
theorem bpD_ge (z S : Nat) : 882 ≤ bpD z S := by
  have hE : E1 = 6 := by decide
  have h1 : 1 ≤ blen (bpC z S) + 80 * bE * bpm z S := by have := blen_pos (bpC z S); omega
  unfold bpD bpr bpr1; rw [hE]
  generalize blen (bpC z S) + 80 * bE * bpm z S = X at h1 ⊢
  omega

/-- `14m + 266 ≤ 2^m` for `m ≥ 10`. -/
theorem pow_big14 {m : Nat} (h : 10 ≤ m) : 14 * m + 266 ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 10 + k := ⟨m - 10, by omega⟩
  rw [Nat.pow_add, show (2 : Nat) ^ 10 = 1024 by decide]
  have := lt_two_pow_J k
  generalize 2 ^ k = P at this ⊢
  omega

theorem zmS_hK (T : Nat) : 2 * bpK (zF T) (T + 6) < 2 ^ zmS T := by
  have hKw := bp_hKw (zF T) (T + 6)
  have hw := bpw_le (zF T) (T + 6)
  have hD := bpD_ge (zF T) (T + 6)
  have h10 : 10 ≤ zmS T := by
    show 10 ≤ blen (bpD (zF T) (T + 6) + 4)
    generalize bpD (zF T) (T + 6) = D at hD ⊢
    rcases Nat.lt_or_ge (blen (D + 4)) 10 with h | h
    · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ h)
      have h2 := lt_blen (D + 4)
      rw [show (2 : Nat) ^ 9 = 512 by decide] at h1
      omega
    · exact h
  have hp := pow_big14 h10
  show 2 * bpK (zF T) (T + 6) < 2 ^ blen (bpD (zF T) (T + 6) + 4)
  change 14 * blen (bpD (zF T) (T + 6) + 4) + 266 ≤ 2 ^ blen (bpD (zF T) (T + 6) + 4) at hp
  generalize 2 ^ blen (bpD (zF T) (T + 6) + 4) = P at hp ⊢
  generalize blen (bpD (zF T) (T + 6) + 4) = m at hw hp
  generalize bpw (zF T) (T + 6) = w at hKw hw
  generalize bpK (zF T) (T + 6) = K at hKw
  omega

theorem zmS_ge (T : Nat) : 10 ≤ zmS T := by
  have hD := bpD_ge (zF T) (T + 6)
  show 10 ≤ blen (bpD (zF T) (T + 6) + 4)
  generalize bpD (zF T) (T + 6) = D at hD ⊢
  rcases Nat.lt_or_ge (blen (D + 4)) 10 with h | h
  · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ h)
    have h2 := lt_blen (D + 4)
    rw [show (2 : Nat) ^ 9 = 512 by decide] at h1
    omega
  · exact h

/-- The Bernoulli width for `q = 26/27` (W670). -/
abbrev zwJ2 (T : Nat) : Nat := blen (3 * ((bpD (zF T) (T + 6) + 3) * (4 * eB (26 + 1))))
abbrev zKbJ2 (T : Nat) : Nat := 19 * zwJ2 T - 1
/-- The sample count (W670): `m = blen(D + 4) + w + 1`; it no longer enters the constant (W669). -/
abbrev zmS2 (T : Nat) : Nat := zmS T + zwJ2 T + 1

theorem zmS2_hM (T : Nat) : bpD (zF T) (T + 6) + 3 + 1 ≤ 2 ^ zmS2 T :=
  Nat.le_trans (zmS_hM T) (Nat.pow_le_pow_right (by decide) (by show zmS T ≤ zmS T + zwJ2 T + 1; omega))

theorem zKbJ2_hKw (T : Nat) : zKbJ2 T + 1 = 19 * zwJ2 T := by
  have h := blen_pos (3 * ((bpD (zF T) (T + 6) + 3) * (4 * eB (26 + 1))))
  show 19 * blen (3 * ((bpD (zF T) (T + 6) + 3) * (4 * eB (26 + 1)))) - 1 + 1 =
    19 * blen (3 * ((bpD (zF T) (T + 6) + 3) * (4 * eB (26 + 1))))
  omega

theorem zwJ2_hw (T : Nat) : 3 * ((bpD (zF T) (T + 6) + 3) * (4 * eB (26 + 1))) ≤ 2 ^ zwJ2 T :=
  Nat.le_of_lt (lt_blen _)

theorem zKbJ2_hK (T : Nat) : 2 * zKbJ2 T < 2 ^ zmS2 T := by
  have h10 := zmS_ge T
  have h1 : 2 ^ 10 ≤ 2 ^ zmS T := Nat.pow_le_pow_right (by decide) h10
  have hw := lt_two_pow_J (zwJ2 T)
  have e : 2 ^ zmS2 T = 2 ^ zmS T * 2 ^ zwJ2 T * 2 := by
    show 2 ^ (zmS T + zwJ2 T + 1) = _; rw [Nat.pow_succ, Nat.pow_add]
  rw [e]
  have h2 : 2 ^ 10 * 2 ^ zwJ2 T ≤ 2 ^ zmS T * 2 ^ zwJ2 T := Nat.mul_le_mul_right _ h1
  rw [show (2 : Nat) ^ 10 = 1024 by decide] at h2
  show 2 * (19 * zwJ2 T - 1) < _
  generalize 2 ^ zmS T * 2 ^ zwJ2 T = Q at h2 ⊢
  generalize 2 ^ zwJ2 T = W at hw h2
  generalize zwJ2 T = w at hw
  omega

/-- `(Z + 1)·49^{10j+r} ≤ 121^{10j+r}` from `Z < 2^{13j+r}` (`2^{13}·49^{10} ≤ 121^{10}`, `2·49 ≤ 121`). -/
theorem jensen_blk (Z j r : Nat) (hZ : Z < 2 ^ (13 * j + r)) : Z * 49 ^ (10 * j + r) + 1 ≤ 121 ^ (10 * j + r) := by
  have h1 : 1 ≤ 49 ^ (10 * j + r) := Nat.one_le_pow _ _ (by decide)
  have h2 : (Z + 1) * 49 ^ (10 * j + r) ≤ 2 ^ (13 * j + r) * 49 ^ (10 * j + r) := Nat.mul_le_mul_right _ hZ
  have e1 : 2 ^ (13 * j + r) * 49 ^ (10 * j + r) = (2 ^ 13 * 49 ^ 10) ^ j * (2 * 49) ^ r := by
    rw [Nat.pow_add 2 (13 * j) r, Nat.pow_add 49 (10 * j) r, Nat.pow_mul 2 13 j, Nat.pow_mul 49 10 j,
      Nat.mul_pow (2 ^ 13) (49 ^ 10) j, Nat.mul_pow 2 49 r]
    ac_rfl
  have e2 : 121 ^ (10 * j + r) = (121 ^ 10) ^ j * 121 ^ r := by
    rw [Nat.pow_add 121 (10 * j) r, Nat.pow_mul 121 10 j]
  have h3 : (2 ^ 13 * 49 ^ 10) ^ j ≤ (121 ^ 10) ^ j := Nat.pow_le_pow_left (by decide) j
  have h4 : (2 * 49) ^ r ≤ 121 ^ r := Nat.pow_le_pow_left (by decide) r
  have h5 := Nat.mul_le_mul h3 h4
  have e : (Z + 1) * 49 ^ (10 * j + r) = Z * 49 ^ (10 * j + r) + 49 ^ (10 * j + r) := by iring
  omega

/-- Jensen's count: `8G²X² 49^{B+1} + 1 ≤ 121^{B+1}` for `B + 1 = 10⌊b/13⌋ + (b mod 13)` (W687). -/
theorem zB0_hB (T : Nat) : 8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T) * 49 ^ (zB0 T + 1) + 1 ≤
    121 ^ (zB0 T + 1) := by
  have hZ := lt_blen (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T))
  have hb := blen_pos (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T))
  show _ * 49 ^ (10 * (blen _ / 13) + blen _ % 13 - 1 + 1) + 1 ≤ 121 ^ (10 * (blen _ / 13) + blen _ % 13 - 1 + 1)
  generalize 8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T) = Z at hZ hb ⊢
  generalize blen Z = b at hZ hb ⊢
  have eb : b = 13 * (b / 13) + b % 13 := (Nat.div_add_mod b 13).symm
  rw [show 10 * (b / 13) + b % 13 - 1 + 1 = 10 * (b / 13) + b % 13 by omega]
  rw [eb] at hZ
  exact jensen_blk Z (b / 13) (b % 13) hZ

theorem pow49_base : ∀ r, r < 8 → 49 ^ r ≤ 16 ^ r * 2 ^ ((13 * r + 7) / 8)
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | 7, _ => by decide
  | r + 8, h => absurd h (by omega)

theorem pow49_blk (r : Nat) (hr : r < 8) : ∀ k, 49 ^ (8 * k + r) ≤ 16 ^ (8 * k + r) * 2 ^ (13 * k + (13 * r + 7) / 8)
  | 0 => by
    rw [show 8 * 0 + r = r by omega, show 13 * 0 + (13 * r + 7) / 8 = (13 * r + 7) / 8 by omega]
    exact pow49_base r hr
  | k + 1 => by
    have ih := pow49_blk r hr k
    have h8 : 49 ^ 8 ≤ 16 ^ 8 * 2 ^ 13 := by decide
    have e1 : 8 * (k + 1) + r = (8 * k + r) + 8 := by omega
    have e2 : 13 * (k + 1) + (13 * r + 7) / 8 = (13 * k + (13 * r + 7) / 8) + 13 := by omega
    rw [e1, e2, Nat.pow_add 49 (8 * k + r) 8, Nat.pow_add 16 (8 * k + r) 8, Nat.pow_add 2 (13 * k + (13 * r + 7) / 8) 13]
    have h := Nat.mul_le_mul ih h8
    generalize 49 ^ (8 * k + r) = A at h ⊢
    generalize 16 ^ (8 * k + r) = C at h ⊢
    generalize 2 ^ (13 * k + (13 * r + 7) / 8) = D at h ⊢
    generalize 49 ^ 8 = A8 at h ⊢
    generalize 16 ^ 8 = C8 at h ⊢
    generalize 2 ^ 13 = D8 at h ⊢
    calc A * A8 ≤ C * D * (C8 * D8) := h
      _ = C * C8 * (D * D8) := by as_aux_lemma => iring

/-- **`(49/16)^B ≤ 2^{⌈13B/8⌉}`** (`49⁸ ≤ 16⁸·2^{13}`; W671). -/
theorem pow49_le (B : Nat) : 49 ^ B ≤ 16 ^ B * 2 ^ ((13 * B + 7) / 8) := by
  have h := pow49_blk (B % 8) (Nat.mod_lt _ (by decide)) (B / 8)
  rw [show 8 * (B / 8) + B % 8 = B by omega, show 13 * (B / 8) + (13 * (B % 8) + 7) / 8 = (13 * B + 7) / 8 by omega] at h
  exact h

/-- The `λ` inequality in the form `16G²X²·49^B·4^m ≤ 16^B (4^m 2^{L₁})`. -/
theorem zL_hN (T m : Nat) : 16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T) * 49 ^ zB0 T * (2 ^ m * 2 ^ m) ≤
    16 ^ zB0 T * (4 ^ m * 2 ^ zL1 T) := by
  have hY := lt_blen (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T) * 2 ^ ((13 * zB0 T + 7) / 8))
  have h49 : 49 ^ zB0 T ≤ 16 ^ zB0 T * 2 ^ ((13 * zB0 T + 7) / 8) := pow49_le _
  have e4 : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← Nat.mul_pow]
  show _ ≤ 16 ^ zB0 T * (4 ^ m * 2 ^ blen _)
  rw [e4]
  generalize 16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T) = G at hY ⊢
  generalize 49 ^ zB0 T = A at h49 ⊢
  generalize 16 ^ zB0 T = C at h49 ⊢
  generalize 2 ^ ((13 * zB0 T + 7) / 8) = D at h49 hY ⊢
  have hY' := Nat.le_of_lt hY
  generalize 2 ^ blen (G * D) = P at hY' ⊢
  generalize 4 ^ m = F
  calc G * A * F ≤ G * (C * D) * F := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h49)
    _ = C * ((G * D) * F) := by iring
    _ ≤ C * (P * F) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hY')
    _ = C * (F * P) := by iring

/-- **The `λ` inequality with a general exponential factor** `P ≤ e^{2λ₀}` (`Cx.hlam_okG` has `P = 4^{L₀}`). -/
theorem hlam_okP (z : Nat) {Kη B m X P L0 : Nat}
    (hN : 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * 1200 ^ B * 4 ^ m ≤ 49 ^ B * P)
    (hexp : R.Le (R.ofQ (mq P)) (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) :
    R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρc * R.ofQ ρc) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (TDLean.Constructive.qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη) * (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) := by
  have a1 := R.le_of_le_of_eqv (R.pw_mono (R.mul_self_nonneg _) rho_sq_le B) (R.eqv_symm (mq_pow 3 B))
  have a2 : R.Le (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))
      (R.ofQ (mq (2 ^ m * 2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))) :=
    R.le_of_eqv (R.mul_respects (lq_mul_eqv _ _) (R.eqv_refl _))
  have hz0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _))
  have hL : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρc * R.ofQ ρc) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (mq (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))))) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 a1 a2 (R.ofQ_le (ofInt_nonneg _)) hz0))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq (3 ^ B))) (.mul (.const (mq (2 ^ m * 2 ^ m)))
        (.const (mq ((Kη + 1) * X * ((Kη + 1) * X)))))))
        (e2 := .const (mq (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring))
  have hqm : R.Eqv (R.ofQ (TDLean.Constructive.qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη))
      (R.ofQ (mq (49 ^ B)) * R.ofQ (invSucc ((399 + 1) ^ B - 1)) * R.ofQ (m0c z Kη)) :=
    R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (qpw_gap B) (R.eqv_refl _))
  have hnn : R.Le (R.ofQ 0) (R.ofQ (TDLean.Constructive.qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη)) :=
    R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))) (R.eqv_symm hqm)
  have h4 : 1 ≤ 400 ^ B := Nat.one_le_pow _ _ (by decide)
  have hG : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) :=
    Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (by omega)) (by omega))
  have hM : 1 ≤ 400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h4 hG)
  have hNat : 400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))) ≤
      49 ^ B * ((Kη + 1) * (Kη + 1)) * P := by
    have h2 := Nat.mul_le_mul_right ((Kη + 1) * (Kη + 1)) hN
    rw [show (1200 : Nat) ^ B = 3 ^ B * 400 ^ B by rw [← Nat.mul_pow], show (4 : Nat) ^ m = 2 ^ m * 2 ^ m by rw [← Nat.mul_pow]] at h2
    calc _ = 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * (3 ^ B * 400 ^ B) * (2 ^ m * 2 ^ m) * ((Kη + 1) * (Kη + 1)) := by iring
      _ ≤ _ := h2
      _ = _ := by iring
  refine R.le_trans hL (R.le_trans (frac_le2 hM hNat) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hnn hexp)))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm hqm) (R.eqv_refl _))
  refine RE.eqv [] (e1 := .const (mq (49 ^ B * ((Kη + 1) * (Kη + 1)) * P) * invSucc (400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) - 1)))
    (e2 := .mul (.mul (.mul (.const (mq (49 ^ B))) (.const (invSucc ((399 + 1) ^ B - 1)))) (.const (m0c z Kη))) (.const (mq P))) fun v => ?_
  simp only [RE.ev, m0c]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  rw [Int.natCast_sub hM, Int.natCast_sub h4, Int.natCast_sub hG]; iring

/-- `e^{10} ≥ (9/8)^{80}`, from `e^{1/8} ≥ 9/8`. -/
theorem exp10_ge : R.Le (R.ofQ (TDLean.Constructive.qpw (1 + invSucc 7) 80)) (R.exp (R.ofQ (mq 10))) := by
  have e1 : R.Le (R.ofQ (1 + invSucc 7)) (R.exp (R.ofQ (invSucc 7))) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (1 + invSucc 7)) (e2 := .add (.const 1) (.const (invSucc 7)))
      fun _ => Q.eqv_refl _) (R.one_add_le_exp (R.ofQ_le (invSucc_nonneg 7)))
  have hp := R.pw_mono (R.ofQ_le (by unfold Q.Le invSucc; decide)) e1 80
  refine R.le_of_eqv_of_le (R.eqv_symm (pw_ofQc _ 80)) (R.le_trans hp (R.le_of_eqv (R.eqv_trans (R.pw_exp _ 80)
    (R.exp_respects (RE.eqv [] (e1 := .mul (.const (mq 80)) (.const (invSucc 7))) (e2 := .const (mq 10)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; decide)))))

theorem mq10k (k : Nat) : Q.Eqv (mq k * mq 10) (mq (10 * k)) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **`2^{27k} ≤ e^{20k}`**. -/
theorem pow2_27_le (k : Nat) :
    R.Le (R.ofQ (mq (2 ^ (27 * k)))) (R.exp (R.ofQ (mq (10 * k))) * R.exp (R.ofQ (mq (10 * k)))) := by
  have hq : Q.Le (mq (2 ^ 27)) (TDLean.Constructive.qpw (1 + invSucc 7) 80 * TDLean.Constructive.qpw (1 + invSucc 7) 80) := by
    unfold Q.Le mq ofInt invSucc; simp only [TDLean.Constructive.qpw, mul_num, mul_den, add_num, add_den]; decide
  have hb : R.Le (R.ofQ (mq (2 ^ 27))) (R.exp (R.ofQ (mq 10)) * R.exp (R.ofQ (mq 10))) :=
    R.le_trans (R.ofQ_le hq) (R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulE _ _)) (rmul_le2 exp10_ge exp10_ge
      (R.exp_nonneg _) (R.ofQ_le (qpw_nonneg' (by unfold Q.Le invSucc; decide) _))))
  have hk := R.pw_mono (R.ofQ_le (ofInt_nonneg _)) hb k
  refine R.le_of_eqv_of_le ?_ (R.le_trans hk (R.le_of_eqv ?_))
  · rw [Nat.pow_mul]; exact mq_pow _ k
  · refine R.eqv_trans (R.pw_mul _ _ k) (R.mul_respects ?_ ?_) <;>
      exact R.eqv_trans (R.pw_exp _ k) (R.exp_respects (RE.eqv [] (e1 := .mul (.const (mq k)) (.const (mq 10)))
        (e2 := .const (mq (10 * k))) fun _ => mq10k k))

/-- **The exponential factor in natural units**: `4^m 2^{L₁} = 2^{2m+L₁} ≤ e^{2·10⌈(2m+L₁)/27⌉}` (W665: `m` in natural
  units as well). -/
theorem hP_ok (m L1 : Nat) : R.Le (R.ofQ (mq (4 ^ m * 2 ^ L1)))
    (R.exp (R.ofQ (mq (10 * ((2 * m + L1 + 26) / 27)))) * R.exp (R.ofQ (mq (10 * ((2 * m + L1 + 26) / 27))))) := by
  have e : 4 ^ m * 2 ^ L1 = 2 ^ (2 * m + L1) := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [e]
  exact R.le_trans (mq_cast_le (Nat.pow_le_pow_right (by decide) (by omega))) (pow2_27_le ((2 * m + L1 + 26) / 27))

/-- `e ≥ 2718/1000`, from `Σ_{k ≤ 7} 1/k! ≤ e` (W671). -/
theorem exp1_ge : R.Le (R.ofQ (mq 2718 * invSucc 999)) (R.exp (R.ofQ 1)) := by
  have h := R.esum_le_exp (x := R.ofQ 1) (R.ofQ_le (by decide)) 7
  refine R.le_trans (cle (a := mq 2718 * invSucc 999) (b := (R.esum (R.ofQ 1) 7).seq 0) (fun _ => rfl) (fun _ => rfl)
    (by unfold Q.Le mq ofInt invSucc; decide)) h

/-- `e^7 ≥ (2718/1000)^7`. -/
theorem exp7_ge : R.Le (R.ofQ (mq (2718 ^ 7) * invSucc ((999 + 1) ^ 7 - 1))) (R.exp (R.ofQ (mq 7))) := by
  have hp := R.pw_mono (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) exp1_ge 7
  refine R.le_of_eqv_of_le (R.eqv_symm (pw_frac 2718 999 7)) (R.le_trans hp (R.le_of_eqv (R.eqv_trans (R.pw_exp _ 7)
    (R.exp_respects (RE.eqv [] (e1 := .mul (.const (mq 7)) (.const 1)) (e2 := .const (mq 7)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))))

theorem mq7k (k : Nat) : Q.Eqv (mq k * mq 7) (mq (7 * k)) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **`2^{20k} ≤ e^{14k}`** (W671; `Cx.pow2_27_le` has `2^{27k} ≤ e^{20k}`). -/
theorem pow2_20_le (k : Nat) :
    R.Le (R.ofQ (mq (2 ^ (20 * k)))) (R.exp (R.ofQ (mq (7 * k))) * R.exp (R.ofQ (mq (7 * k)))) := by
  have h1 : 1 ≤ (999 + 1) ^ 7 := Nat.one_le_pow _ _ (by decide)
  have hq : Q.Le (mq (2 ^ 20)) (mq (2718 ^ 7) * invSucc ((999 + 1) ^ 7 - 1) * (mq (2718 ^ 7) * invSucc ((999 + 1) ^ 7 - 1))) :=
    Q.le_of_le_of_eqv (Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv mq ofInt invSucc; decide))
      (frac_leJ (a := 2 ^ 20) (b := 2718 ^ 7 * 2718 ^ 7) (D := 1) (M := (999 + 1) ^ 7 * (999 + 1) ^ 7) (by decide)
        (Nat.mul_pos h1 h1) (by decide))) (Q.eqv_symm (frac_mul2J h1 h1))
  have hb : R.Le (R.ofQ (mq (2 ^ 20))) (R.exp (R.ofQ (mq 7)) * R.exp (R.ofQ (mq 7))) :=
    R.le_trans (R.ofQ_le hq) (R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulE _ _)) (rmul_le2 exp7_ge exp7_ge
      (R.exp_nonneg _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))))
  have hk := R.pw_mono (R.ofQ_le (ofInt_nonneg _)) hb k
  refine R.le_of_eqv_of_le ?_ (R.le_trans hk (R.le_of_eqv ?_))
  · rw [Nat.pow_mul]; exact mq_pow _ k
  · refine R.eqv_trans (R.pw_mul _ _ k) (R.mul_respects ?_ ?_) <;>
      exact R.eqv_trans (R.pw_exp _ k) (R.exp_respects (RE.eqv [] (e1 := .mul (.const (mq k)) (.const (mq 7)))
        (e2 := .const (mq (7 * k))) fun _ => mq7k k))

/-- **The exponential factor in natural units, W671**: `4^m 2^{L₁} = 2^{2m+L₁} ≤ e^{2·7⌈(2m+L₁)/20⌉}`. -/
theorem hP_ok20 (m L1 : Nat) : R.Le (R.ofQ (mq (4 ^ m * 2 ^ L1)))
    (R.exp (R.ofQ (mq (7 * ((2 * m + L1 + 19) / 20)))) * R.exp (R.ofQ (mq (7 * ((2 * m + L1 + 19) / 20))))) := by
  have e : 4 ^ m * 2 ^ L1 = 2 ^ (2 * m + L1) := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [e]
  exact R.le_trans (mq_cast_le (Nat.pow_le_pow_right (by decide) (by omega))) (pow2_20_le ((2 * m + L1 + 19) / 20))

/-- `5/8`. -/
def qs58 : Q := ⟨5, 8, by decide⟩

/-! ## The segment in the model's coordinates -/

/-- The box of the side: `|Re x| ≤ 5/8`, `|Im x| ≤ 1/4` gives every condition of `Cx.zmodel` and `Cx.holo_pt_exact`. -/
theorem zbox {T : Nat} (hT : 5 ≤ T) {x : Cx} (habsr : R.Le (R.abs x.re) (R.ofQ qs58))
    (habsi : R.Le (R.abs x.im) (R.ofQ (invSucc 3))) :
    R.Le (norm x) (R.ofQ θJ * R.ofQ RsJ) ∧ R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cJn) ∧
    R.Le (norm x) (R.ofQ (mq 4)) ∧ R.Le (norm (zcT T + x)) (R.ofQ (mq (T + 6))) ∧
    R.Le (R.ofQ (invSucc 0)) (norm (zcT T + x + -ofR (R.ofQ 1))) ∧
    R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + x).re + R.ofQ (mq 4)) ∧
    ZStrip 1 (zcT T + x) := by
  have hn : R.Le (norm x) (R.ofQ (qs58 + invSucc 3)) :=
    R.le_trans (R.add_le_add habsr habsi) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))
  have hn0 : R.Le (R.ofQ 0) (R.ofQ (qs58 + invSucc 3)) := R.ofQ_le (by unfold qs58 Q.Le invSucc; decide)
  have hnorm : R.Le (norm x) (R.ofQ θJ * R.ofQ RsJ) :=
    R.le_trans hn (cle (a := qs58 + invSucc 3) (b := θJ * RsJ) (fun _ => rfl) (fun _ => rfl)
      (by unfold qs58 θJ RsJ Q.Le invSucc mq ofInt; decide))
  have hnsq : R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cJn) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (normSq_le_norm_sq x)
      (rmul_le2 hn hn hn0 (R.add_nn (R.abs_nonneg _) (R.abs_nonneg _)))))
      (cle (a := mq 2 * ((qs58 + invSucc 3) * (qs58 + invSucc 3))) (b := q910 * q910 * cJn)
        (fun _ => rfl) (fun _ => rfl) (by unfold qs58 q910 cJn Q.Le invSucc mq ofInt; decide))
  have hn4 : R.Le (norm x) (R.ofQ (mq 4)) :=
    R.le_trans hn (R.ofQ_le (by unfold qs58 Q.Le invSucc mq ofInt; decide))
  have hS' : R.Le (norm (ctr σc (mq T) + x)) (R.ofQ (mq (T + 6))) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.add_le_add (R.abs_ofQ_le (c := σc)
      (by unfold σc Q.abs Q.Le; decide)) (abs_ofQ_mq T)) hn) ?_)
    refine cle (a := σc + mq T + (qs58 + invSucc 3)) (b := mq (T + 6)) (fun _ => rfl) (fun _ => rfl) ?_
    unfold qs58 σc Q.Le; simp only [add_num, add_den, mq, ofInt, invSucc]; omega
  have him_lo : R.Le (-R.ofQ (invSucc 3)) x.im := R.le_trans (R.neg_le_neg habsi) (R.neg_abs_le_self' _)
  have hk' : R.Le (R.ofQ (invSucc 0)) (norm (ctr σc (mq T) + x + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_im_le _))
    show R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq T) + x.im + -R.ofQ 0)
    refine R.le_trans (cle (a := invSucc 0) (b := mq T + -invSucc 3 + -0) (fun _ => rfl) (fun _ => rfl) ?_)
      (R.add_le_add (R.add_le_add (R.le_refl _) him_lo) (R.le_refl _))
    unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hxr1 : R.Le (-R.ofQ qs58) x.re := R.le_trans (R.neg_le_neg habsr) (R.neg_abs_le_self' _)
  have hre_lo : R.Le (R.ofQ (σc + -qs58)) (ctr σc (mq T) + x).re :=
    R.le_trans (R.le_of_eqv (ofQ_sub' _ _)) (R.add_le_add (R.le_refl _) hxr1)
  have hσx : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((ctr σc (mq T) + x).re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15 + invSucc 15) (b := σc + -qs58 + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold qs58 σc Q.Le invSucc mq ofInt; decide)) (R.add_le_add hre_lo (R.le_refl _))
  have hs1 : ZStrip 1 (ctr σc (mq T) + x) :=
    R.le_trans (R.ofQ_le (by unfold qs58 σc Q.Le invSucc; decide)) hre_lo
  exact ⟨hnorm, hnsq, hn4, hS', hk', hσx, hs1⟩

/-- The offset of the line from `T`. -/
abbrev zy (T iy : Nat) : Q := yC y0c (2 * zKc T - 1) iy

/-- The segment point `σ + i(T + y)` in the model's coordinates is in the box. -/
theorem mpt_box {T iy : Nat} (hiy : iy ≤ zKc T) {σ : Q} (hσ1 : Q.Le (invSucc 1) σ) (hσ2 : Q.Le σ s17) :
    R.Le (R.abs (mpt σc (zy T iy) σ).re) (R.ofQ qs58) ∧
    R.Le (R.abs (mpt σc (zy T iy) σ).im) (R.ofQ (invSucc 3)) := by
  refine ⟨abs_btw (a := invSucc 1 + -σc) (b := s17 + -σc) ?_ ?_ (by unfold qs58 σc Q.Le invSucc; decide)
    (by unfold qs58 σc s17 Q.Le; decide), abs_btw (R.le_refl _) (R.le_refl _) yC_ge (yC_le (zKc_pos T) hiy)⟩
  · exact R.le_trans (R.le_of_eqv (ofQ_sub' _ _)) (R.add_le_add (R.ofQ_le hσ1) (R.le_refl _))
  · exact R.le_trans (R.add_le_add (R.ofQ_le hσ2) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofQ_sub' _ _)))

/-- The segment point in the model's coordinates is the point of `Cx.zsp`. -/
theorem zsp_eqv {T iy : Nat} {σ : Q} (hσ1 : Q.Le (invSucc 1) σ) (hσ2 : Q.Le σ s17) :
    Eqv (zcT T + mpt σc (zy T iy) σ) (zsp (zHt T iy) (R.ofQ σ)) :=
  ⟨R.eqv_trans (RE.eqv [] (e1 := .add (.const σc) (.add (.const σ) (.neg (.const σc)))) (e2 := .const σ) fun v => by qringc)
    (R.eqv_symm (R.clampQ_eqv (R.ofQ_le hσ1) (R.ofQ_le hσ2))), R.ofQ_add⟩

/-- `(s − 1) ζ(s)` along the segment. -/
abbrev zGs {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T) (x : R) : Cx :=
  (zsp (zHt T iy) x + -ofR (R.ofQ 1)) * zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x

/-- **The model along the segment**: `‖(s − 1)ζ(s) − κ p(s − c)‖ ≤ 1/A(z_F)` at the rational points of the side. -/
theorem zG_model {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T) {σ : Q} (hσ1 : Q.Le (invSucc 1) σ) (hσ2 : Q.Le σ s17) :
    R.Le (norm (zGs hT hiy (R.ofQ σ) + -(ofR (R.ofQ (invSucc (bpKη (zF T) (T + 6)))) *
      peval (zpT (zF T) T) (mpt σc (zy T iy) σ)))) (R.ofQ (invSucc (bpA (zF T) (T + 6) - 1))) := by
  obtain ⟨hr, hi⟩ := mpt_box hiy hσ1 hσ2
  obtain ⟨-, -, hn4, hS, hk, hσ, hs1⟩ := zbox hT hr hi
  have m := zmodel (zF T) T hn4 hS hk hσ
  have eZ := zsp_eqv (T := T) (iy := iy) hσ1 hσ2
  exact R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (add_respects (eqv_symm eZ) (eqv_refl _))
    (eqv_trans (zetaC_eqv2 (eqv_symm eZ) (zsp_strip _ _) (zsp_norm (zHt_abs hT hiy) _) (zsp_apart (zHt_ge hT) _) hs1 hS
      ⟨0, hk⟩) (zetaE_eqv_zetaC hs1 hS ⟨0, hk⟩ _))) (eqv_refl _))) m

/-- The box `‖v‖ ≤ 4` around the centre `9/8 + iT` (`T ≥ 5`): the conditions of `Cx.zmodel` and of `Cx.zetaE_bd`. -/
theorem zbox4 {T : Nat} (hT : 5 ≤ T) {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq 4))) :
    R.Le (norm (zcT T + v)) (R.ofQ (mq (T + 6))) ∧ R.Le (R.ofQ (invSucc 0)) (norm (zcT T + v + -ofR (R.ofQ 1))) ∧
    R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + v).re + R.ofQ (mq 4)) ∧
    R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((zcT T + v).re + R.ofQ (mq 4)) := by
  have hS : R.Le (norm (ctr σc (mq T) + v)) (R.ofQ (mq (T + 6))) := by
    refine R.le_trans (box_norm hv) (R.le_trans (R.add_le_add (R.add_le_add (R.abs_ofQ_le (c := σc)
      (by unfold σc Q.abs Q.Le; decide)) (abs_ofQ_mq T)) (R.le_refl _)) ?_)
    refine cle (a := σc + mq T + mq 4) (b := mq (T + 6)) (fun _ => rfl) (fun _ => rfl) ?_
    unfold σc Q.Le; simp only [add_num, add_den, mq, ofInt]; push_cast; omega
  have hk : R.Le (R.ofQ (invSucc 0)) (norm (ctr σc (mq T) + v + -ofR (R.ofQ 1))) :=
    box_im hv (cle (a := 1 + mq 4) (b := mq T) (fun _ => rfl) (fun _ => rfl) (by
      unfold Q.Le; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega))
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((ctr σc (mq T) + v).re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15 + invSucc 15) (b := σc + -mq 4 + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold σc Q.Le invSucc mq ofInt; decide)) (R.add_le_add (box_re hv) (R.le_refl _))
  have hσ' : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((ctr σc (mq T) + v).re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15) (b := σc + -mq 4 + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold σc Q.Le invSucc mq ofInt; decide)) (R.add_le_add (box_re hv) (R.le_refl _))
  exact ⟨hS, hk, hσ, hσ'⟩

/-- **The samples**: `‖κ p(v)‖ ≤ X = (S+1) z_EB(S) + 1` on `‖v‖ ≤ 4`, at any precision `z`. -/
theorem zmodel_up (z : Nat) {T : Nat} (hT : 5 ≤ T) {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq 4))) :
    R.Le (norm (ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpT z T) v)) (R.ofQ (mq (bpX (T + 6)))) := by
  obtain ⟨hS, hk, hσ, hσ'⟩ := zbox4 hT hv
  have m := zmodel z T hv hS hk hσ
  have e := zetaE_indep (N0 := T + 6) (N0' := bpN0 z (T + 6)) (bp_hN0 z (T + 6)) ⟨0, hk⟩
    (emtail_dbound hS hk (Nat.le_refl _) hσ') (emtail_dbound hS hk (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) hσ')
  have hz := R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (zetaE_bd (N0 := T + 6) hS hk hσ' (Nat.le_refl _))
  have hG := R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (norm_sm1_le hS) hz (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (lq_mul_eqv _ _))
  refine R.le_trans (le_add_sub m) (R.le_trans (R.add_le_add hG (R.ofQ_le (invSucc_le_one _))) (R.le_of_eqv ?_))
  unfold bpX
  exact RE.eqv [] (e1 := .add (.const (mq ((T + 6 + 1) * zEB (T + 6) 0 15 (T + 6)))) (.const 1))
    (e2 := .const (mq ((T + 6 + 1) * zEB (T + 6) 0 15 (T + 6) + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem q1_le_mqT {T : Nat} (hT : 5 ≤ T) : Q.Le 1 (mq T) := by
  unfold Q.Le; simp only [mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- **The centre**: `‖κ p(0)‖ ≥ 1/(2z_K + 2) − 1/A(z)`, at any precision `z`. -/
theorem zmodel_c0 (z : Nat) {T : Nat} (hT : 5 ≤ T) :
    R.Le (R.ofQ (invSucc (2 * zK 7 + 1)) + -R.ofQ (invSucc (bpA z (T + 6) - 1)))
      (norm (ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpT z T) (ofR (R.ofQ 0)))) := by
  have hu0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 4)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg _))
  obtain ⟨hS, hk, hσ, hσ'⟩ := zbox4 hT hu0
  have m := zmodel z T hu0 hS hk hσ
  have hc := zetaE_centre_low (σ := σc) (T0 := mq T) (N0 := bpN0 z (T + 6))
    (cle (a := 1 + invSucc 7) (b := σc) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (R.ofQ_le (q1_le_mqT hT)) hS hk (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) hσ'
  exact R.le_trans (R.add_le_add hc (R.le_refl _)) (sub_le_norm (R.le_of_eqv_of_le (nsub_comm _ _) m))

/-! ### The samples, sharply (W666) -/

/-- The samples `(11/4)ω^j` have `Re ≥ −11/4`, so `Re s ≥ 9/8 − 11/4 = −13/8` there. -/
theorem re_R1ω (m jj : Nat) : R.Le (-(R.ofQ R1J)) (ofR (R.ofQ R1J) * pow (ωm m) jj).re := by
  have h1 : R.Le (-(R.ofQ 1)) (pow (ωm m) jj).re := R.le_trans (R.neg_le_neg (ωpow_re_le m jj)) (negabs_le _)
  have h2 := R.mul_le_mul_left' (R.ofQ_le (by unfold R1J Q.Le mq ofInt invSucc; decide) : R.Le (R.ofQ 0) (R.ofQ R1J)) h1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .neg (.const R1J)) (e2 := .mul (.const R1J) (.neg (.const 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv R1J mq ofInt invSucc; decide
  · exact RE.eqv [(pow (ωm m) jj).re, (pow (ωm m) jj).im] (e1 := .mul (.const R1J) (.var 0))
      (e2 := .add (.mul (.const R1J) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun v => by qringc

/-- The samples lie in the model's box: `‖(11/4)ω^j‖ ≤ 4` (`ℓ¹`: `‖v‖² ≤ 2|v|² = 121/8`). -/
theorem norm_R1ω (m jj : Nat) : R.Le (norm (ofR (R.ofQ R1J) * pow (ωm m) jj)) (R.ofQ (mq 4)) := by
  have h1 := norm_sq_le_two (ofR (R.ofQ R1J) * pow (ωm m) jj)
  have e : R.Eqv (normSq (ofR (R.ofQ R1J) * pow (ωm m) jj)) (R.ofQ R1J * R.ofQ R1J * R.ofQ 1) :=
    R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_ofR _) (normSq_ωpow jj))
  refine R.le_of_sq_le_q (by unfold mq ofInt; decide) (norm_nonneg _) (R.le_trans h1
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_of_eqv e)) ?_))
  exact cle (a := mq 2 * (R1J * R1J * 1)) (b := mq 4 * mq 4) (fun _ => rfl) (fun _ => rfl)
    (by unfold R1J Q.Le mq ofInt invSucc; decide)

theorem emK_ge (S : Nat) : (S + 2) ^ 5 ≤ emK S 0 := by
  unfold emK
  have h5 : 1 ≤ eB 1 := by decide
  have hC : 1 ≤ emCB S := by unfold emCB; omega
  have h : 1 ≤ 2 * (0 + 1) * 2 * (5 * (emCB S * eB 1)) :=
    Nat.le_trans (by decide : 1 ≤ 2 * (0 + 1) * 2 * (5 * (1 * 1)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hC h5)))
  exact Nat.le_mul_of_pos_left _ h

/-- `S + 2 ≤ 2^a`: the head starts beyond `S + 1`, as `Cx.emterm_le` needs. -/
theorem za_hN (T : Nat) : T + 6 + 2 ≤ 2 ^ za T + 1 := by
  have hK := emK_ge (T + 6)
  have hs : T + 6 + 2 ≠ 0 := by omega
  have h1 := Nat.log2_self_le hs
  have h2 : (2 ^ Nat.log2 (T + 6 + 2)) ^ 5 ≤ emK (T + 6) 0 := Nat.le_trans (Nat.pow_le_pow_left h1 5) hK
  rw [← Nat.pow_mul] at h2
  have hE0 : emK (T + 6) 0 ≠ 0 := by have := Nat.one_le_two_pow (n := Nat.log2 (T + 6 + 2) * 5); omega
  have h3 := (Nat.le_log2 hE0).2 h2
  have h4 : Nat.log2 (T + 6 + 2) + 1 ≤ za T := by
    show _ ≤ (8 * (Nat.log2 (emK (T + 6) 0) + 1) + 28) / 29; omega
  have h5 := Nat.lt_log2_self (n := T + 6 + 2)
  have h6 := Nat.pow_le_pow_right (by decide : 0 < 2) h4
  omega

/-- `n ≤ (n/D + 1)·D`. -/
theorem div_succ_mul_ge (n D : Nat) (hD : 0 < D) : n ≤ (n / D + 1) * D := by
  have h1 := Nat.div_add_mod n D
  have h2 := Nat.mod_lt n hD
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  generalize D * (n / D) = P at h1 ⊢
  omega

theorem zKs_ok (T : Nat) : emK (T + 6) 0 ≤ zKs T * 2 ^ za T :=
  div_succ_mul_ge _ _ Nat.one_le_two_pow

theorem q78_ch (a c : Nat) (h : 7 * a ≤ 8 * c) : Q.Le (q78 * mq a) (mq c) := by
  unfold Q.Le q78 mq ofInt; simp only [mul_num, mul_den]; push_cast; omega

theorem q78_c1 (a c : Nat) (h : 15 * (a + 1) ≤ 8 * c) : Q.Le ((q78 + 1) * mq (a + 1)) (mq c) := by
  unfold Q.Le q78 mq ofInt; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem q138_le (a c : Nat) (h : 13 * a ≤ 8 * c) : Q.Le (q138 * mq a) (mq c) := by
  unfold Q.Le q138 mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem q138_c1 (a c : Nat) (h : 21 * (a + 1) ≤ 8 * c) : Q.Le ((q138 + 1) * mq (a + 1)) (mq c) := by
  unfold Q.Le q138 mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem q58_le (a c : Nat) (h : 5 * a ≤ 8 * c) : Q.Le (qs58 * mq a) (mq c) := by
  unfold Q.Le qs58 mq ofInt; simp only [mul_num, mul_den]; push_cast; omega

theorem q_d1 (a : Nat) : Q.Le (mq a) (1 * mq a) := by
  unfold Q.Le mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

theorem q_d2 (a : Nat) : Q.Le (mq (2 * a)) (2 * mq a) := by
  unfold Q.Le mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
  push_cast; omega

/-- `Re s ≥ −13/8` at the samples, `s = 9/8 + iT + (11/4)ω^j`. -/
theorem zs_re (T m jj : Nat) : R.Le (-(R.ofQ q138)) (zcT T + ofR (R.ofQ R1J) * pow (ωm m) jj).re :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const q138)) (e2 := .add (.const σc) (.neg (.const R1J)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv q138 R1J σc mq ofInt invSucc; decide))
    (R.add_le_add (R.le_refl _) (re_R1ω m jj))

theorem zs_σ {x : R} (h : R.Le (-(R.ofQ q138)) x) :
    R.Le (R.ofQ 1 + R.ofQ (invSucc 2) + R.ofQ 1) (x + R.ofQ (mq 4)) :=
  R.le_trans (cle (a := 1 + invSucc 2 + 1) (b := -q138 + mq 4) (fun _ => rfl) (fun _ => rfl)
    (by unfold q138 Q.Le invSucc mq ofInt; decide)) (R.add_le_add h (R.le_refl _))

theorem zs_sp {x : Cx} (h : R.Le (-(R.ofQ q138)) x.re) : R.Le (-(R.ofQ qs58)) (x + ofR (R.ofQ 1)).re :=
  R.le_trans (cle (a := -qs58) (b := -q138 + 1) (fun _ => rfl) (fun _ => rfl)
    (by unfold qs58 q138 Q.Le invSucc mq ofInt; decide)) (R.add_le_add h (R.le_refl _))

/-- **The samples, sharply**: `‖κ p((11/4)ω^j)‖ ≤ X = zSBG3 + 1` (`Re s ≥ −13/8`, `Cx.zetaE_bitsG3` with
  `N₀ + 1 = 2^a`), at any precision `z`. -/
theorem zmodel_up_s0 (z : Nat) {T : Nat} (hT : 5 ≤ T) (m jj : Nat) :
    R.Le (norm (ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpT z T) (ofR (R.ofQ R1J) * pow (ωm m) jj)))
      (R.ofQ (mq (zXs0 T))) := by
  have hv := norm_R1ω m jj
  obtain ⟨hS, hk, hσ, hσ'⟩ := zbox4 hT hv
  have md := zmodel z T hv hS hk hσ
  have hu := zs_re T m jj
  have hG := zetaE_bitsG3 (S := T + 6) (k := 0) (j := 2) (a := za T) (d := za T) (K := zKs T) (ch := zch T)
    (c1 := zc1 T) (c2 := zc2 T) (c3 := zc3 T) (p := q138) (r := 1) (p3 := qs58) hS hk (za_hN T)
    (by unfold q138 Q.Le mq ofInt invSucc; decide) hu (by decide) (zs_σ hu) (q_d1 _) (zKs_ok T)
    (q138_le _ _ (by unfold zch; omega)) (q138_c1 _ _ (by unfold zc1; omega)) (q138_le _ _ (by unfold zc2; omega))
    (by unfold qs58 Q.Le; decide) (zs_sp hu) (q58_le _ _ (by unfold zc3; omega))
  have h2a := Nat.one_le_two_pow (n := za T)
  have e1 := zetaE_indep (N0 := bpN0 z (T + 6)) (N0' := bpN0 z (T + 6) + (2 ^ za T - 1)) (Nat.le_add_right _ _) ⟨0, hk⟩
    (emtail_dbound hS hk (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) (R.le_trans (R.le_of_eqv_of_le
      (RE.eqv [R.ofQ 1 + R.ofQ (invSucc 15)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)
      (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 15)))) hσ))
    (emtail_dbound hS hk (N0 := bpN0 z (T + 6) + (2 ^ za T - 1)) (by have := bp_hN0 z (T + 6); omega) hσ')
  have e2 := zetaE_indep (N0 := 2 ^ za T - 1) (N0' := bpN0 z (T + 6) + (2 ^ za T - 1)) (Nat.le_add_left _ _) ⟨0, hk⟩
    (emtail_bits hS hk (za_hN T) (by decide) (zs_σ hu) (q_d1 _) (zKs_ok T))
    (emtail_dbound hS hk (N0 := bpN0 z (T + 6) + (2 ^ za T - 1)) (by have := bp_hN0 z (T + 6); omega) hσ')
  have hG' := R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) (eqv_trans e1 (eqv_symm e2)))) hG
  refine R.le_trans (le_add_sub md) (R.le_trans (R.add_le_add hG' (R.ofQ_le (invSucc_le_one _))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq (zSBG3 (za T) (zch T) (zc1 T) (zc2 T) (zc3 T) (T + 6) (zKs T) 2))) (.const 1))
    (e2 := .const (mq (zXs0 T))) fun v => by
      simp only [RE.ev]; unfold zXs0; generalize zSBG3 (za T) (zch T) (zc1 T) (zc2 T) (zc3 T) (T + 6) (zKs T) 2 = W
      unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem mq_le_addR (a b : Nat) : Q.Le (mq a) (mq (a + b)) := by unfold Q.Le mq ofInt; push_cast; omega
theorem mq_le_addL (a b : Nat) : Q.Le (mq b) (mq (a + b)) := by unfold Q.Le mq ofInt; push_cast; omega
theorem zma_hN (T : Nat) : T + 6 + 2 ≤ 2 ^ zma T + 1 := by
  have hK := emK_ge (T + 6)
  have hs : T + 6 + 2 ≠ 0 := by omega
  have h1 := Nat.log2_self_le hs
  have h2 : (2 ^ Nat.log2 (T + 6 + 2)) ^ 5 ≤ emK (T + 6) 0 := Nat.le_trans (Nat.pow_le_pow_left h1 5) hK
  rw [← Nat.pow_mul] at h2
  have hE0 : emK (T + 6) 0 ≠ 0 := by have := Nat.one_le_two_pow (n := Nat.log2 (T + 6 + 2) * 5); omega
  have h3 := (Nat.le_log2 hE0).2 h2
  have h4 : Nat.log2 (T + 6 + 2) + 1 ≤ zma T := by
    show _ ≤ (8 * (Nat.log2 (emK (T + 6) 0) + 1) + 30) / 31; omega
  have h5 := Nat.lt_log2_self (n := T + 6 + 2)
  have h6 := Nat.pow_le_pow_right (by decide : 0 < 2) h4
  omega

theorem zmK_ok (T : Nat) : emK (T + 6) 0 ≤ zmK T * 2 ^ zmd T :=
  div_succ_mul_ge _ _ Nat.one_le_two_pow

/-- A sample is left (`Re s ≤ −1/16`) or middle (`Re s ≥ −1/8`), read off a rational `1/32`-approximation. -/
theorem q_split3 (q : Q) : Q.Le (q + invSucc 31) (-invSucc 15) ∨ Q.Le (-invSucc 7) (q + -invSucc 31) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega

/-- **`‖(s − 1)ζ_E(s)‖ ≤ X_L + X_m`** at every sample `s = 9/8 + iT + u`, `‖u‖ ≤ 4`, `Re s ≥ −13/8`, `T ≥ 8`:
  `Cx.E_left_T` if `Re s ≤ −1/16`, `Cx.zetaE_bitsG3` with `p = 1/8`, `r = 11/4` if `Re s ≥ −1/8`. -/
theorem zsamp_bd {T : Nat} (h8 : 8 ≤ T) {u : Cx} (hv : R.Le (norm u) (R.ofQ (mq 4)))
    (hu : R.Le (-(R.ofQ q138)) (zcT T + u).re) (hS : R.Le (norm (zcT T + u)) (R.ofQ (mq (T + 6))))
    (hk : R.Le (R.ofQ (invSucc 0)) (norm (zcT T + u + -ofR (R.ofQ 1)))) {N0 K j : Nat}
    (a : Apart0 (zcT T + u + -ofR (R.ofQ 1))) (hD : DBound (fun m => emterm (zcT T + u) (N0 + 1 + m)) K j) :
    R.Le (norm ((zcT T + u + -ofR (R.ofQ 1)) * zetaE N0 (zcT T + u) a hD)) (R.ofQ (mq (XL T + zXm T))) := by
  have ca := coord_in (abs_seq_le' (zcT T + u).re 31)
  generalize (zcT T + u).re.seq 31 = q at ca
  rcases q_split3 q with hq | hq
  · -- left of the strip: the functional equation
    have hre1 : R.Le (R.ofQ (-q13e)) (zcT T + u).re := R.le_trans (cle (a := -q13e) (b := -q138) (fun _ => rfl)
      (fun _ => rfl) (by unfold q13e q138 Q.Le invSucc mq ofInt; decide)) hu
    have hre2 : R.Le (zcT T + u).re (R.ofQ (-invSucc 15)) := R.le_trans ca.2 (R.ofQ_le hq)
    have hi : R.Le (-R.ofQ (mq 4)) u.im :=
      R.le_trans (R.neg_le_neg (R.le_trans (norm_ge_im u) hv)) (R.neg_abs_le_self' _)
    have hi' : R.Le u.im (R.ofQ (mq 4)) := R.le_trans (R.le_abs_self' _) (R.le_trans (norm_ge_im u) hv)
    have him1 : R.Le (R.ofQ (mq T + -mq 4)) (zcT T + u).im :=
      R.le_trans (R.le_of_eqv (ofq_sub _ _)) (R.add_le_add (R.le_refl _) hi)
    have him2 : R.Le (zcT T + u).im (R.ofQ (mq T + mq 4)) :=
      R.le_trans (R.add_le_add (R.le_refl _) hi') (R.le_of_eqv (R.eqv_symm (ofq_add _ _)))
    exact R.le_trans (E_left_T h8 hre1 hre2 him1 him2 a hD) (R.ofQ_le (mq_le_addR _ _))
  · -- the middle: Euler–Maclaurin with `p = 1/8`, `r = 11/4`
    have hu' : R.Le (-(R.ofQ (invSucc 7))) (zcT T + u).re := R.le_trans (cle (a := -invSucc 7) (b := -invSucc 7)
      (fun _ => rfl) (fun _ => rfl) (Q.le_refl _)) (R.le_trans (R.ofQ_le hq) ca.1)
    have hσm : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (mq 11 * invSucc 3)) ((zcT T + u).re + R.ofQ (mq 4)) :=
      R.le_trans (cle (a := 1 + invSucc 15 + mq 11 * invSucc 3) (b := -invSucc 7 + mq 4) (fun _ => rfl) (fun _ => rfl)
        (by unfold Q.Le invSucc mq ofInt; decide)) (R.add_le_add hu' (R.le_refl _))
    have hsp : R.Le (-(R.ofQ 0)) (zcT T + u + ofR (R.ofQ 1)).re :=
      R.le_trans (cle (a := -0) (b := -invSucc 7 + 1) (fun _ => rfl) (fun _ => rfl)
        (by unfold Q.Le invSucc; decide)) (R.add_le_add hu' (R.le_refl _))
    have hG := zetaE_bitsG3 (S := T + 6) (k := 0) (j := 15) (a := zma T) (d := zmd T) (K := zmK T) (ch := zmch T)
      (c1 := zmc1 T) (c2 := zmc2 T) (c3 := 0) (p := invSucc 7) (r := mq 11 * invSucc 3) (p3 := 0) hS hk (zma_hN T)
      (by unfold Q.Le invSucc; decide) hu' (by unfold Q.Le invSucc mq ofInt; decide) hσm
      (by unfold Q.Le invSucc mq ofInt zmd; simp only [mul_num, mul_den]; push_cast; omega) (zmK_ok T)
      (by unfold Q.Le invSucc mq ofInt zmch; simp only [mul_num, mul_den]; push_cast; omega)
      (by unfold Q.Le invSucc mq ofInt zmc1; simp only [mul_num, mul_den, add_num, add_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
      (by unfold Q.Le invSucc mq ofInt zmc2; simp only [mul_num, mul_den]; push_cast; omega)
      (Q.le_refl _) hsp (q0_mul_le _)
    have ez : Eqv (zetaE N0 (zcT T + u) a hD) (zetaE (2 ^ zma T - 1) (zcT T + u) ⟨0, hk⟩
        (emtail_bits hS hk (zma_hN T) (by unfold Q.Le invSucc mq ofInt; decide) hσm
          (by unfold Q.Le invSucc mq ofInt zmd; simp only [mul_num, mul_den]; push_cast; omega) (zmK_ok T))) := by
      refine eqv_trans (zetaE_acongr a ⟨0, hk⟩ hD) ?_
      rcases Nat.le_total N0 (2 ^ zma T - 1) with h | h
      · exact zetaE_indep h _ _ _
      · exact eqv_symm (zetaE_indep h _ _ _)
    exact R.le_trans (R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) ez)) hG) (R.ofQ_le (mq_le_addL _ _))

/-- **`‖(s − 1)ζ_E(s)‖ ≤ X_L′ + X_m`** for `T ≥ 24` (W683, `Cx.E_left_T2`); otherwise as `Cx.zsamp_bd`.
  Earlier: **`‖(s − 1)ζ_E(s)‖ ≤ X_L + X_m`** at every sample `s = 9/8 + iT + u`, `‖u‖ ≤ 4`, `Re s ≥ −13/8`, `T ≥ 8`:
  `Cx.E_left_T` if `Re s ≤ −1/16`, `Cx.zetaE_bitsG3` with `p = 1/8`, `r = 11/4` if `Re s ≥ −1/8`. -/
theorem zsamp_bd2 {T : Nat} (h8 : 24 ≤ T) {u : Cx} (hv : R.Le (norm u) (R.ofQ (mq 4)))
    (hu : R.Le (-(R.ofQ q138)) (zcT T + u).re) (hS : R.Le (norm (zcT T + u)) (R.ofQ (mq (T + 6))))
    (hk : R.Le (R.ofQ (invSucc 0)) (norm (zcT T + u + -ofR (R.ofQ 1)))) {N0 K j : Nat}
    (a : Apart0 (zcT T + u + -ofR (R.ofQ 1))) (hD : DBound (fun m => emterm (zcT T + u) (N0 + 1 + m)) K j) :
    R.Le (norm ((zcT T + u + -ofR (R.ofQ 1)) * zetaE N0 (zcT T + u) a hD)) (R.ofQ (mq (XL2 T + zXm T))) := by
  have ca := coord_in (abs_seq_le' (zcT T + u).re 31)
  generalize (zcT T + u).re.seq 31 = q at ca
  rcases q_split3 q with hq | hq
  · -- left of the strip: the functional equation
    have hre1 : R.Le (R.ofQ (-q13e)) (zcT T + u).re := R.le_trans (cle (a := -q13e) (b := -q138) (fun _ => rfl)
      (fun _ => rfl) (by unfold q13e q138 Q.Le invSucc mq ofInt; decide)) hu
    have hre2 : R.Le (zcT T + u).re (R.ofQ (-invSucc 15)) := R.le_trans ca.2 (R.ofQ_le hq)
    have hi : R.Le (-R.ofQ (mq 4)) u.im :=
      R.le_trans (R.neg_le_neg (R.le_trans (norm_ge_im u) hv)) (R.neg_abs_le_self' _)
    have hi' : R.Le u.im (R.ofQ (mq 4)) := R.le_trans (R.le_abs_self' _) (R.le_trans (norm_ge_im u) hv)
    have him1 : R.Le (R.ofQ (mq T + -mq 4)) (zcT T + u).im :=
      R.le_trans (R.le_of_eqv (ofq_sub _ _)) (R.add_le_add (R.le_refl _) hi)
    have him2 : R.Le (zcT T + u).im (R.ofQ (mq T + mq 4)) :=
      R.le_trans (R.add_le_add (R.le_refl _) hi') (R.le_of_eqv (R.eqv_symm (ofq_add _ _)))
    exact R.le_trans (E_left_T2 h8 hre1 hre2 him1 him2 a hD) (R.ofQ_le (mq_le_addR _ _))
  · -- the middle: Euler–Maclaurin with `p = 1/8`, `r = 11/4`
    have hu' : R.Le (-(R.ofQ (invSucc 7))) (zcT T + u).re := R.le_trans (cle (a := -invSucc 7) (b := -invSucc 7)
      (fun _ => rfl) (fun _ => rfl) (Q.le_refl _)) (R.le_trans (R.ofQ_le hq) ca.1)
    have hσm : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (mq 11 * invSucc 3)) ((zcT T + u).re + R.ofQ (mq 4)) :=
      R.le_trans (cle (a := 1 + invSucc 15 + mq 11 * invSucc 3) (b := -invSucc 7 + mq 4) (fun _ => rfl) (fun _ => rfl)
        (by unfold Q.Le invSucc mq ofInt; decide)) (R.add_le_add hu' (R.le_refl _))
    have hsp : R.Le (-(R.ofQ 0)) (zcT T + u + ofR (R.ofQ 1)).re :=
      R.le_trans (cle (a := -0) (b := -invSucc 7 + 1) (fun _ => rfl) (fun _ => rfl)
        (by unfold Q.Le invSucc; decide)) (R.add_le_add hu' (R.le_refl _))
    have hG := zetaE_bitsG3 (S := T + 6) (k := 0) (j := 15) (a := zma T) (d := zmd T) (K := zmK T) (ch := zmch T)
      (c1 := zmc1 T) (c2 := zmc2 T) (c3 := 0) (p := invSucc 7) (r := mq 11 * invSucc 3) (p3 := 0) hS hk (zma_hN T)
      (by unfold Q.Le invSucc; decide) hu' (by unfold Q.Le invSucc mq ofInt; decide) hσm
      (by unfold Q.Le invSucc mq ofInt zmd; simp only [mul_num, mul_den]; push_cast; omega) (zmK_ok T)
      (by unfold Q.Le invSucc mq ofInt zmch; simp only [mul_num, mul_den]; push_cast; omega)
      (by unfold Q.Le invSucc mq ofInt zmc1; simp only [mul_num, mul_den, add_num, add_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
      (by unfold Q.Le invSucc mq ofInt zmc2; simp only [mul_num, mul_den]; push_cast; omega)
      (Q.le_refl _) hsp (q0_mul_le _)
    have ez : Eqv (zetaE N0 (zcT T + u) a hD) (zetaE (2 ^ zma T - 1) (zcT T + u) ⟨0, hk⟩
        (emtail_bits hS hk (zma_hN T) (by unfold Q.Le invSucc mq ofInt; decide) hσm
          (by unfold Q.Le invSucc mq ofInt zmd; simp only [mul_num, mul_den]; push_cast; omega) (zmK_ok T))) := by
      refine eqv_trans (zetaE_acongr a ⟨0, hk⟩ hD) ?_
      rcases Nat.le_total N0 (2 ^ zma T - 1) with h | h
      · exact zetaE_indep h _ _ _
      · exact eqv_symm (zetaE_indep h _ _ _)
    exact R.le_trans (R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) ez)) hG) (R.ofQ_le (mq_le_addL _ _))

/-- **The samples** (W678b): `‖κ p((11/4)ω^j)‖ ≤ X`, `X = X₀` for `T < 8` (`Cx.zmodel_up_s0`), else `X_L + X_m + 1`
  (`Cx.zsamp_bd`). -/
theorem zmodel_up_s (z : Nat) {T : Nat} (hT : 5 ≤ T) (m jj : Nat) :
    R.Le (norm (ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpT z T) (ofR (R.ofQ R1J) * pow (ωm m) jj)))
      (R.ofQ (mq (zXs T))) := by
  rcases Nat.lt_or_ge T 8 with h8 | h8
  · have e : zXs T = zXs0 T := if_pos h8
    rw [e]; exact zmodel_up_s0 z hT m jj
  · rcases Nat.lt_or_ge T 24 with h24 | h24
    · have e : zXs T = XL T + zXm T + 1 := by
        show (if T < 8 then zXs0 T else if T < 24 then XL T + zXm T + 1 else XL2 T + zXm T + 1) = _
        rw [if_neg (by omega), if_pos h24]
      rw [e]
      have hv := norm_R1ω m jj
      obtain ⟨hS, hk, hσ, -⟩ := zbox4 hT hv
      have md := zmodel z T hv hS hk hσ
      have hG := zsamp_bd h8 hv (zs_re T m jj) hS hk ⟨0, hk⟩ (emtail_dbound hS hk
        (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) (R.le_trans (R.le_of_eqv_of_le
          (RE.eqv [R.ofQ 1 + R.ofQ (invSucc 15)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)
          (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 15)))) hσ))
      exact R.le_trans (le_add_sub md) (R.le_trans (R.add_le_add hG (R.ofQ_le (invSucc_le_one _)))
        (R.le_of_eqv (R.eqv_symm (mq_succ_eqv _))))
    have e : zXs T = XL2 T + zXm T + 1 := by
      show (if T < 8 then zXs0 T else if T < 24 then XL T + zXm T + 1 else XL2 T + zXm T + 1) = _
      rw [if_neg (by omega), if_neg (by omega)]
    rw [e]
    have hv := norm_R1ω m jj
    obtain ⟨hS, hk, hσ, -⟩ := zbox4 hT hv
    have md := zmodel z T hv hS hk hσ
    have hG := zsamp_bd2 h24 hv (zs_re T m jj) hS hk ⟨0, hk⟩ (emtail_dbound hS hk
      (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) (R.le_trans (R.le_of_eqv_of_le
        (RE.eqv [R.ofQ 1 + R.ofQ (invSucc 15)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)
        (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 15)))) hσ))
    exact R.le_trans (le_add_sub md) (R.le_trans (R.add_le_add hG (R.ofQ_le (invSucc_le_one _)))
      (R.le_of_eqv (R.eqv_symm (mq_succ_eqv _))))

/-- `‖x‖ ≥ 1`, `‖y‖ ≥ 1/(c+1)` give `‖xy‖ ≥ 1/(2c+2)` (`ℓ¹` norms). -/
theorem norm_mul_ge1 {x y : Cx} {c : Nat} (hx : R.Le (R.ofQ (invSucc 0)) (norm x))
    (hy : R.Le (R.ofQ (invSucc c)) (norm y)) : R.Le (R.ofQ (invSucc (2 * c + 1))) (norm (x * y)) := by
  have h1 := rmul_le2 (normSq_low hx) (normSq_low hy) (normSq_nn _) (R.ofQ_le (invSucc_nonneg _))
  have h2 : R.Le (R.ofQ (invSucc (2 * c + 1)) * R.ofQ (invSucc (2 * c + 1))) (norm (x * y) * norm (x * y)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h1 (R.le_trans (R.le_of_eqv (R.eqv_symm (normSq_mul _ _)))
      (normSq_le_norm_sq _)))
    refine RE.eqv [] (e1 := .mul (.const (invSucc (2 * c + 1))) (.const (invSucc (2 * c + 1))))
      (e2 := .mul (.const (invSucc (c2i 0))) (.const (invSucc (c2i c)))) fun v => ?_
    simp only [RE.ev]; unfold Q.Eqv c2i invSucc; simp only [mul_num, mul_den]; push_cast; iring
  exact R.ge_of_sq_ge_q (by show (0 : Int) < 1; decide) (norm_nonneg _) h2

section Side
variable {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T)

include hT hiy in
/-- **`(s − 1)ζ` is bounded below on the line** by half the bound of `ζ`. -/
theorem zGs_low (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x)))
    (x : R) : R.Le (R.ofQ (invSucc (2 * zLB T + 1))) (norm (zGs hT hiy x)) :=
  norm_mul_ge1 (zsp_far (zHt_ge hT) x) (hl x)

include hT hiy in
/-- **`|(s − 1)ζ|² ≤ (T + 4)² |ζ|²`** on the segment. -/
theorem zGs_fac (x : R) : R.Le (normSq (zGs hT hiy x))
    (R.ofQ (mq ((T + 1 + 2 + 1) * (T + 1 + 2 + 1))) * normSq (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x)) := by
  have hn := norm_sm1_le (zsp_norm (zHt_abs hT hiy) x)
  have h1 : R.Le (normSq (zsp (zHt T iy) x + -ofR (R.ofQ 1))) (R.ofQ (mq ((T + 1 + 2 + 1) * (T + 1 + 2 + 1)))) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_of_le_of_eqv (rmul_le2 hn hn (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (lq_mul_eqv _ _))
  exact R.le_of_eqv_of_le (normSq_mul _ _) (R.mul_le_mul_nonneg h1 (normSq_nn _))

end Side

/-! ## The near/far bound at height `T`, and the explicit constants -/

theorem zp_len (z T : Nat) : (zpT z T).length = bpD z (T + 6) + 3 + 1 := by
  show (mon _ _).length = _; rw [mon_length, gpoly_length]

theorem zp_lead (z T : Nat) : Eqv (pcoef (zpT z T) (bpD z (T + 6) + 3)) (ofR (R.ofQ 1)) := by
  have h := mon_lead (bpKη z (T + 6)) (gpoly (zcT T) (bpN0 z (T + 6)) (bpD z (T + 6)))
  rw [gpoly_length] at h; exact h

/-- **The model of `(s − 1)ζ` at height `T` against its near roots**: at most `B = B(z_K)` near roots, and
  `|Π_{near}(x − a)|² m₀ ½(e^{−C}/4)² ≤ (ρ²)^B |p(x)|²` on the side's box, with the precision `1/A(z_F)`. -/
theorem zjensen_pt {T : Nat} (hT : 5 ≤ T) :
    ((pfactor _ (zpT (zF T) T) (zp_len _ T) (zp_lead _ T)).1.filter (nearB 15 τJ)).length ≤ zB0 T ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θJ * R.ofQ RsJ) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cJn) →
      R.Le (normSq (prodLin ((pfactor _ (zpT (zF T) T) (zp_len _ T) (zp_lead _ T)).1.filter (nearB 15 τJ)) x) *
          (R.ofQ (m0c (zK 7) (bpKη (zF T) (T + 6))) * zκ (R.ofQ (mq (zL0 T))) 3))
        (R.pw (R.ofQ ρJ * R.ofQ ρJ) (zB0 T) * normSq (peval (zpT (zF T) T) x)) := by
  have hE : 2 * (2 * zK 7 + 2) ≤ bpA (zF T) (T + 6) - 1 + 1 := by
    have h1 := bpA_ge (zF T) (T + 6); have h2 := bpA_succ (zF T) (T + 6)
    have h3 : zF T = zLB T + zK 7 := rfl
    omega
  exact holo_pt_exact4 (zp_len _ T) (zp_lead _ T) (Kη := bpKη (zF T) (T + 6)) (z := zK 7) (Xb := zXs T)
    (Ee := bpA (zF T) (T + 6) - 1) (B := zB0 T) (m := zmS2 T) (K := zKbJ2 T)
    (w := zwJ2 T) (L0 := zL0 T)
    (fun jj _ => zmodel_up_s (zF T) hT _ jj) (zmodel_c0 (zF T) hT) hE (zB0_hB T) (zmS2_hM T) (zKbJ2_hKw T)
    (zwJ2_hw T) (zKbJ2_hK T) (hlam_okJ (zK 7) (m := 1) (zL_hN T 1) (hP_ok20 1 _))

/-- Every root of `pfactor` is within `4(pBd p + 1) + 1` of a point of norm `≤ 1`. -/
theorem roots_W {n : Nat} {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) {x : Cx}
    (hx : R.Le (norm x) (R.ofQ 1)) : ∀ b, b ∈ (pfactor n p hlen hlead).1 →
      R.Le (normSq (x + -b)) (R.ofQ (mq ((4 * (pBd p + 1) + 1) * (4 * (pBd p + 1) + 1)))) := fun b hb => by
  have h1 := pfactor_le hlen hlead b hb
  have h2 : R.Le (norm (x + -b)) (R.ofQ (mq (4 * (pBd p + 1) + 1))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_of_eqv_of_le (norm_neg _) h1)) (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const 1) (.const (mq (4 * (pBd p + 1))))) (e2 := .const (mq (4 * (pBd p + 1) + 1)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))
  exact R.le_trans (normSq_le_norm_sq _) (R.le_of_le_of_eqv (rmul_le2 h2 h2 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
    (lq_mul_eqv _ _))

/-- The separation radius: `ρ = 1/(8(c+1)²P + 1)` has `ρ² P ≤ ½ (1/(2c+2))²`. -/
theorem qrho (c P : Nat) (hP : 1 ≤ P) :
    Q.Le (invSucc (8 * (c + 1) * (c + 1) * P) * invSucc (8 * (c + 1) * (c + 1) * P) * mq P)
      (invSucc 1 * (invSucc (2 * c + 1) * invSucc (2 * c + 1))) := by
  have h : P * (2 * ((2 * c + 1 + 1) * (2 * c + 1 + 1))) ≤
      (8 * (c + 1) * (c + 1) * P + 1) * (8 * (c + 1) * (c + 1) * P + 1) := by
    have e : P * (2 * ((2 * c + 1 + 1) * (2 * c + 1 + 1))) = 8 * (c + 1) * (c + 1) * P := by iring
    rw [e]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h' := Int.ofNat_le.mpr h
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast at h' ⊢
  iring_nf at h' ⊢; exact h'

/-- **The separation inequality of `Cx.near_int_fac`** for `ρ = 1/(8(c+1)²W^n + 1)`, `ε ≤ 1/(2c+2)`. -/
theorem hrho_ok {cg E len W : Nat} (hW : 1 ≤ W) (hE : 2 * cg + 1 ≤ E) :
    R.Le (R.ofQ (invSucc (8 * (cg + 1) * (cg + 1) * W ^ len)) * R.ofQ (invSucc (8 * (cg + 1) * (cg + 1) * W ^ len)) *
        R.pw (R.ofQ (mq W)) len)
      (R.ofQ (invSucc 1) * ((R.ofQ (invSucc cg) + -R.ofQ (invSucc E)) * (R.ofQ (invSucc cg) + -R.ofQ (invSucc E)))) := by
  have hd : R.Le (R.ofQ (invSucc (2 * cg + 1))) (R.ofQ (invSucc cg) + -R.ofQ (invSucc E)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_anti hE))))
    refine RE.eqv [] (e1 := .const (invSucc (2 * cg + 1))) (e2 := .add (.const (invSucc cg)) (.neg (.const (invSucc (2 * cg + 1)))))
      fun v => ?_
    simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have hd0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * cg + 1))) := R.ofQ_le (invSucc_nonneg _)
  have hq := qrho cg (W ^ len) (Nat.one_le_pow _ _ hW)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.ofQ_le hq) (R.le_trans (R.le_of_eqv ?_)
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 hd hd (R.le_trans hd0 hd) hd0))))
  · refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (mq_pow W len))) ?_
    exact RE.eqv [] (e1 := .mul (.mul (.const (invSucc (8 * (cg + 1) * (cg + 1) * W ^ len)))
      (.const (invSucc (8 * (cg + 1) * (cg + 1) * W ^ len)))) (.const (mq (W ^ len))))
      (e2 := .const (invSucc (8 * (cg + 1) * (cg + 1) * W ^ len) * invSucc (8 * (cg + 1) * (cg + 1) * W ^ len) *
        mq (W ^ len))) fun _ => Q.eqv_refl _
  · exact RE.eqv [] (e1 := .const (invSucc 1 * (invSucc (2 * cg + 1) * invSucc (2 * cg + 1))))
      (e2 := .mul (.const (invSucc 1)) (.mul (.const (invSucc (2 * cg + 1))) (.const (invSucc (2 * cg + 1)))))
      fun _ => Q.eqv_refl _

theorem neg_le_absR (u : R) : R.Le (-u) (R.abs u) :=
  R.le_trans (R.neg_le_neg (R.neg_abs_le_self' u)) (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .neg (.neg (.var 0)))
    (e2 := .var 0) fun v => by qringc))

/-- **The readings of the near roots** are within `5` of `0`: `|9/8 + Re a|ₙ ≤ 5` for `|a|² ≤ ρ²`. -/
theorem qr_le5 {a : Cx} (N : Nat) (ha : R.Le (normSq a) (R.ofQ ρJ * R.ofQ ρJ)) : Q.Le (Q.abs (qrd σc N a)) (mq 5) := by
  have h4 : R.Le (R.abs a.re * R.abs a.re) (R.ofQ (mq 2) * R.ofQ (mq 2)) :=
    R.le_of_eqv_of_le (abs_sq_eqv _) (R.le_trans (re_sq_le_ns a) (R.le_trans ha (R.le_trans rhoJ_sq_le
      (R.le_of_eqv (R.eqv_symm mq22)))))
  have h2 : R.Le (R.abs a.re) (R.ofQ (mq 2)) := R.le_of_sq_le_q (by show (0 : Int) < 2; decide) (R.abs_nonneg _) h4
  have hs1 : R.Le (R.abs (a.re + -R.ofQ (a.re.seq N))) (R.ofQ 1) :=
    R.le_trans (abs_seq_le' a.re N) (R.ofQ_le (invSucc_le_one N))
  have up : R.Le (R.ofQ (qrd σc N a)) (R.ofQ (mq 5)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [a.re] (e1 := .const (σc + a.re.seq N))
      (e2 := .add (.const σc) (.add (.var 0) (.neg (.add (.var 0) (.neg (.const (a.re.seq N))))))) fun v => by qringc))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.le_trans (R.le_abs_self' _) h2)
        (R.le_trans (neg_le_absR _) hs1))) ?_)
    exact cle (a := σc + (mq 2 + 1)) (b := mq 5) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le mq ofInt; decide)
  have lo : R.Le (-R.ofQ (qrd σc N a)) (R.ofQ (mq 5)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [a.re] (e1 := .neg (.const (σc + a.re.seq N)))
      (e2 := .add (.neg (.const σc)) (.add (.neg (.var 0)) (.add (.var 0) (.neg (.const (a.re.seq N)))))) fun v => by qringc))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.le_trans (neg_le_absR _) h2)
        (R.le_trans (R.le_abs_self' _) hs1))) ?_)
    exact cle (a := -σc + (mq 2 + 1)) (b := mq 5) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le mq ofInt; decide)
  exact R.ofQ_le_reflect (R.le_of_eqv_of_le (R.eqv_symm (R.abs_ofQ_eqv _)) (R.abs_le_of_both up lo))

/-- `e^{−(80(L₀+2) + 2B + 22)} ≤ κ² m₀ ½(e^{−C}/4)² · ⅛ · 4^{−B}` at the centre rate `z_K` (`C = 40(L₀+2)`). -/
theorem hk_ok (Kη L0 B : Nat) :
    R.Le (R.exp (-R.ofQ (mq (80 * (L0 + 2) + 2 * B + 22))))
      (R.ofQ (invSucc Kη * invSucc Kη) * (R.ofQ (m0c (zK 7) Kη) * zκ (R.ofQ (mq L0)) 9) * R.ofQ (invSucc 7) *
        R.pw (R.ofQ (invSucc 3)) B) := by
  have hx : R.Eqv ((R.ofQ (mq 4) * (R.ofQ (mq L0) + R.ofQ 2)) * R.ofQ (mq (9 + 1))) (R.ofQ (mq (40 * (L0 + 2)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (mq 4)) (.add (.const (mq L0)) (.const 2))) (.const (mq (9 + 1))))
      (e2 := .const (mq (40 * (L0 + 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  have eX := R.exp_respects (R.neg_respects hx)
  have eL : R.Eqv (R.exp (-R.ofQ (mq (80 * (L0 + 2) + 2 * B + 22))))
      ((R.exp (-R.ofQ (mq (40 * (L0 + 2)))) * R.exp (-R.ofQ (mq (40 * (L0 + 2))))) *
        (R.exp (-R.ofQ (mq (2 * B))) * R.exp (-R.ofQ (mq 22)))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (80 * (L0 + 2) + 2 * B + 22))))
      (e2 := .add (.add (.neg (.const (mq (40 * (L0 + 2))))) (.neg (.const (mq (40 * (L0 + 2))))))
        (.add (.neg (.const (mq (2 * B)))) (.neg (.const (mq 22))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt]; push_cast; iring)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.exp_add _ _))
  have e4 : 2 ^ (2 * B) = (3 + 1) ^ B := by rw [Nat.pow_mul]
  have h2B : R.Le (R.exp (-R.ofQ (mq (2 * B)))) (R.pw (R.ofQ (invSucc 3)) B) := by
    refine R.le_trans (R.exp_neg_le_pow2 (2 * B)) (R.le_of_eqv ?_)
    rw [e4]; exact R.eqv_symm (inv_pow 3 B)
  have h22 : R.Le (R.exp (-R.ofQ (mq 22))) (R.ofQ (invSucc 3276799)) :=
    R.le_trans (R.exp_neg_le_pow2 22) (R.ofQ_le (invSucc_anti (by decide)))
  have hE0 := R.exp_nonneg (-R.ofQ (mq (40 * (L0 + 2))))
  refine R.le_of_eqv_of_le eL (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hE0 hE0)
    (rmul_le2 h2B h22 (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 3)) B) (R.exp_nonneg _))) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm eX))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm eX)))))) (R.eqv_refl _)) (R.eqv_refl _))
  refine RE.eqv [R.exp (-R.ofQ (mq (40 * (L0 + 2)))), R.pw (R.ofQ (invSucc 3)) B]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.const (invSucc 3276799))))
    (e2 := .mul (.mul (.mul (.const (invSucc Kη * invSucc Kη)) (.mul (.const (m0c (zK 7) Kη))
      (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 3)) (.var 0))))))
      (.const (invSucc 7))) (.var 1)) fun v => ?_
  simp only [RE.ev, m0c]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, zK, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]; iring

/-- `(ρ²)^B ≤ e^{2B}`. -/
theorem hk'_ok (B : Nat) : R.Le (R.pw (R.ofQ ρJ * R.ofQ ρJ) B) (R.exp (R.ofQ (mq (2 * B)))) := by
  have h4 : R.Le (R.ofQ ρJ * R.ofQ ρJ) (R.ofQ (mq 4)) := rhoJ_sq_le
  refine R.le_trans (R.pw_mono (R.mul_self_nonneg _) h4 B) (R.le_trans (R.le_of_eqv (R.eqv_symm (mq_pow 4 B))) ?_)
  have e : 4 ^ B = 2 ^ (2 * B) := by rw [Nat.pow_mul]
  rw [e]; exact R.pow2_le_exp (2 * B)

/-- `F = n² ≤ e^{2 lg n}`. -/
theorem hF_ok (n : Nat) : R.Le (R.ofQ (mq (n * n))) (R.exp (R.ofQ (mq (2 * lg2N n)))) := by
  have hn : n < 2 ^ lg2N n := Nat.lt_log2_self
  have h : n * n ≤ 2 ^ (2 * lg2N n) := by
    rw [show 2 * lg2N n = lg2N n + lg2N n by omega, Nat.pow_add]; exact Nat.mul_le_mul (Nat.le_of_lt hn) (Nat.le_of_lt hn)
  exact R.le_trans (mq_cast_le h) (R.pow2_le_exp _)

/-! ## The integral along the side -/

theorem one_le_mqR {n : Nat} (h : 1 ≤ n) : R.Le (R.ofQ 1) (R.ofQ (mq n)) := by
  refine R.ofQ_le ?_
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- The constant of the lower bound: `24(λ₀ + 2) + 2B + 11 + lg(T + 4)` (W667; `40(λ₀ + 2)` with `θ = 9/10`). -/
abbrev zKlo (T : Nat) : Nat := 16 * (zL0 T + 2) + 2 * zB0 T + 11 + lg2N (T + 1 + 2 + 1)

/-- **`∫_{½}^{17/10} log |ζ(σ + ih)| dσ ≥ −2B − K_lo · 6/5`** on every line of `zC_line` (any `ζ` lower bound `1/(c+1)`
  there, here `c = zLB T`, only fixes the clamp): the near roots of the model cost `2` each, the far roots and the factor
  `s − 1` cost `K_lo = 40(λ₀ + 2) + 2B + 11 + lg(T + 4)` per unit length, with `B = B(z_K)` and
  `λ₀ = m(z_F) + 10⌈L₁(z_K)/27⌉` (natural units, W664) -- logarithmic in `T`, with no `e` or `lg c` of `zC_line` in it. -/
theorem zeta_int_lo {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T)
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x)))
    {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
    (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω) :
    R.Le (-R.ofQ (mq (2 * zB0 T)) + -(R.ofQ (mq (zKlo T)) * R.ofQ (s17 + -invSucc 1))) (R.integral hU hM1 hM2) := by
  have hu := fun x => zseg_upper (zHt_ge hT) (zHt_abs hT hiy) x
  have hU5 := logAbsU_ucOn hl hu (zseg_uc (zHt_ge hT) (zHt_abs hT hiy)) 5
  have ha5 : Q.Le (Q.abs (invSucc 1)) (mq 5) := by unfold Q.abs invSucc Q.Le mq ofInt; decide
  have hb5 : Q.Le (Q.abs s17) (mq 5) := by unfold Q.abs s17 Q.Le mq ofInt; decide
  obtain ⟨hcount, hpt⟩ := zjensen_pt hT
  have hA1 := bpA_ge (zF T) (T + 6)
  have hA2 := bpA_succ (zF T) (T + 6)
  have hzF : zF T = zLB T + zK 7 := rfl
  have hE2 : 2 * (2 * zLB T + 1) + 1 ≤ bpA (zF T) (T + 6) - 1 := by omega
  have hE1 : 2 * zLB T + 1 ≤ bpA (zF T) (T + 6) - 1 := by omega
  generalize hroots : (pfactor _ (zpT (zF T) T) (zp_len _ T) (zp_lead _ T)).1 = roots at hcount hpt
  have hp : ∀ x, Eqv (peval (zpT (zF T) T) x) (prodLin roots x) := fun x => by
    rw [← hroots]; exact (pfactor _ (zpT (zF T) T) (zp_len _ T) (zp_lead _ T)).2.2 x
  have hW : ∀ b, b ∈ roots → ∀ {x : Cx}, R.Le (norm x) (R.ofQ 1) →
      R.Le (normSq (x + -b)) (R.ofQ (mq ((4 * (pBd (zpT (zF T) T) + 1) + 1) * (4 * (pBd (zpT (zF T) T) + 1) + 1)))) :=
    fun b hb x hx => by rw [← hroots] at hb; exact roots_W (zp_len _ T) (zp_lead _ T) hx b hb
  generalize hWn : (4 * (pBd (zpT (zF T) T) + 1) + 1) * (4 * (pBd (zpT (zF T) T) + 1) + 1) = Wn at hW
  have hWn1 : 1 ≤ Wn := by rw [← hWn]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  generalize hMρ : 8 * (2 * zLB T + 1 + 1) * (2 * zLB T + 1 + 1) * Wn ^ roots.length = Mρ
  have hρ := hrho_ok (cg := 2 * zLB T + 1) (len := roots.length) hWn1 hE2
  rw [hMρ] at hρ
  have hρρ : Q.Le (invSucc (2 * Mρ + 1) + invSucc (2 * Mρ + 1)) (invSucc Mρ) :=
    Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring)
  have hτ : R.Le (R.ofQ τJ + R.ofQ (invSucc 15)) (R.ofQ ρJ * R.ofQ ρJ) := cle (a := τJ + invSucc 15) (b := ρJ * ρJ) (fun _ => rfl) (fun _ => rfl) (by unfold τJ ρJ Q.Le mq ofInt invSucc; decide)
  have hKc0 : R.Le (R.ofQ 0) (R.ofQ (m0c (zK 7) (bpKη (zF T) (T + 6))) * zκ (R.ofQ (mq (zL0 T))) 3) :=
    R.mul_nonneg (R.ofQ_le (qle_of_pos (m0c_pos _ _))) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))
        (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))))
  have hn1 : ∀ σ : Q, Q.Le (invSucc 1) σ → Q.Le σ s17 → R.Le (norm (mpt σc (zy T iy) σ)) (R.ofQ 1) := fun σ s1 s2 =>
    R.le_trans (zbox hT (mpt_box hiy s1 s2).1 (mpt_box hiy s1 s2).2).1
      (cle (a := θJ * RsJ) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold θJ RsJ Q.Le mq ofInt invSucc; decide))
  have key := near_int_fac (g := zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (G := zGs hT hiy)
    (cg := 2 * zLB T + 1) hU5 q_half_le_s17 ha5 hb5 (p := zpT (zF T) T) (roots := roots)
    (near := roots.filter (nearB 15 τJ)) (κ := invSucc (bpKη (zF T) (T + 6))) (ε := invSucc (bpA (zF T) (T + 6) - 1))
    (x0 := σc) (y := zy T iy) (ρ := invSucc Mρ) (ρ' := invSucc (2 * Mρ + 1)) (c := 2 * Mρ + 1) (N := 2 * Mρ + 1)
    (B := zB0 T) (W := R.ofQ (mq Wn)) (Kc := R.ofQ (m0c (zK 7) (bpKη (zF T) (T + 6))) * zκ (R.ofQ (mq (zL0 T))) 3)
    (ρB := R.pw (R.ofQ ρJ * R.ofQ ρJ) (zB0 T)) (k := -R.ofQ (mq (32 * (zL0 T + 2) + 2 * zB0 T + 22)))
    (k' := R.ofQ (mq (2 * zB0 T))) (F := R.ofQ (mq ((T + 1 + 2 + 1) * (T + 1 + 2 + 1))))
    (kF := R.ofQ (mq (2 * lg2N (T + 1 + 2 + 1))))
    hp (fun a ha => (mem_of_mem_filter ha).1) hcount (invSucc_nonneg _) (invSucc_le_one _)
    (fun σ s1 s2 => zG_model hT hiy s1 s2) (fun σ _ _ => zGs_low hT hiy hl _) (R.ofQ_le (invSucc_anti hE1))
    (fun σ s1 s2 => hpt _ (zbox hT (mpt_box hiy s1 s2).1 (mpt_box hiy s1 s2).2).1
      (zbox hT (mpt_box hiy s1 s2).1 (mpt_box hiy s1 s2).2).2.1)
    hKc0 (R.pw_nonneg (R.mul_self_nonneg _) _)
    (one_le_mqR hWn1)
    (fun σ s1 s2 b' hb' => hW b' hb' (hn1 σ s1 s2)) hρ (invSucc_nonneg _) (invSucc_nonneg _) (invSucc_le_one _)
    (Q.le_refl _) hρρ (Q.le_refl _)
    (fun a' ha' => qr_le5 _ (near_bd hτ (mem_of_mem_filter ha').2))
    (hk_okJ2 _ _ _) (hk'_ok _) (fun σ _ _ => hl _) (fun σ _ _ => zGs_fac hT hiy _) (hF_ok _)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans key (R.le_of_eqv (R.integral_reM hU5 hU ha5 hb5 hM1 hM2)))
  refine RE.eqv [] (e1 := .add (.neg (.const (mq (2 * zB0 T)))) (.neg (.mul (.const (mq (zKlo T))) (.const (s17 + -invSucc 1)))))
    (e2 := .add (.neg (.const (mq (2 * zB0 T)))) (.mul (.mul (.const qhalf) (.add (.add
      (.neg (.const (mq (32 * (zL0 T + 2) + 2 * zB0 T + 22)))) (.neg (.const (mq (2 * zB0 T)))))
      (.neg (.const (mq (2 * lg2N (T + 1 + 2 + 1))))))) (.const (s17 + -invSucc 1)))) fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv qhalf zKlo
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

end Cx

end TDLean.Constructive

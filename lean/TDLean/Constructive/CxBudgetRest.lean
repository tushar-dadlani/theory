/-
  TDLean.Constructive.CxBudgetRest -- **the remaining budget hypotheses from Nat conditions**.

  Fixed constants `ρ = 33/20`, `R₁ = 2`; `G = 2z_K + 2`; `m₀ = (K_η+1)²/(8G²)`; `e = 1/(E+1)`.
  * `Cx.hm0r_ok`: `m₀ ≤ ½((K_η+1)(1/G − e))²` when `2G ≤ E + 1`.
  * `Cx.hB_ok`: the Jensen count inequality as an `R.Lt`, from `8G²X²3^{B+1} + 1 ≤ 4^{B+1}`.
  * `Cx.hlam_ok`: the `λ` inequality (`λ₀ = L₀`) from `16G²X²·1200^B·4^m ≤ 49^B·4^{L₀}`.
  * `Cx.hdom_ok`: the domination inequality from `4·3^B·8G²(32E₁)^{2B}·32·E₁^{80(L₀+2)} ≤ (E+1)²`
    (via `e^{−n} ≥ E₁^{−n}`, `Cx.exp_neg_ge`).
  * `Cx.heps_ok`: `(1+ε)^len − 1 ≤ ½` for `q = 9/10` from `K + 1 = 7w`, `3·len·4e_B ≤ 2^w`.
  * `Cx.hge_ok`: `e ≤ 1/(2z+2)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudgetErr

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `ρ = 33/20`. -/
def ρc : Q := ⟨33, 20, by decide⟩

/-- `m₀ = (K_η+1)²/(8G²)`, `G = 2z + 2` (`z` stands for `z_K`; it is never evaluated). -/
abbrev m0c (z Kη : Nat) : Q := mq ((Kη + 1) * (Kη + 1)) * invSucc (8 * (2 * z + 2) * (2 * z + 2) - 1)

/-- `a + 1/M ≤ b/M` from `Ma + 1 ≤ b`. -/
theorem frac_add_le {a b M : Nat} (hM : 1 ≤ M) (h : M * a + 1 ≤ b) :
    Q.Le (mq a + invSucc (M - 1)) (mq b * invSucc (M - 1)) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  rw [show ((M - 1 : Nat) : Int) + 1 = M by omega]
  have := Int.ofNat_le.mpr h; push_cast at this
  have hM' : (0 : Int) < M := by omega
  calc ((a : Int) * M + 1 * 1) * (1 * M) = (M * a + 1) * M := by iring
    _ ≤ b * M := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hM')
    _ = b * 1 * (1 * M) := by iring

theorem hm0r_ok (z : Nat) {Kη Ee : Nat} (hE : 2 * (2 * z + 2) ≤ Ee + 1) :
    R.Le (R.ofQ (m0c z Kη)) (R.ofQ (invSucc 1) * ((R.ofQ (mq (Kη + 1)) * (R.ofQ (invSucc (2 * z + 1)) + -R.ofQ (invSucc Ee))) *
      (R.ofQ (mq (Kη + 1)) * (R.ofQ (invSucc (2 * z + 1)) + -R.ofQ (invSucc Ee))))) := by
  have hG : 1 ≤ 2 * z + 2 := by omega
  rw [show 2 * z + 1 = (2 * z + 2) - 1 by omega]
  show R.Le (R.ofQ (mq ((Kη + 1) * (Kη + 1)) * invSucc (8 * (2 * z + 2) * (2 * z + 2) - 1))) _
  generalize 2 * z + 2 = G at *
  have h1 : R.Le (R.ofQ (invSucc (2 * G - 1))) (R.ofQ (invSucc (G - 1)) + -R.ofQ (invSucc Ee)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_anti (show 2 * G - 1 ≤ Ee by omega)))))
    refine R.eqv_symm (R.eqv_trans (RE.eqv [] (e1 := .add (.const (invSucc (G - 1))) (.neg (.const (invSucc (2 * G - 1)))))
      (e2 := .const (invSucc (G - 1) + -invSucc (2 * G - 1))) fun _ => Q.eqv_refl _) (R.ofQ_eqv ?_))
    unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast
    rw [show ((2 * G - 1 : Nat) : Int) + 1 = 2 * (G : Int) by omega, show ((G - 1 : Nat) : Int) + 1 = (G : Int) by omega]; iring
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * G - 1))) := R.ofQ_le (invSucc_nonneg _)
  have hK := R.ofQ_le (ofInt_nonneg (Kη + 1))
  have h2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 (R.mul_le_mul_left' hK h1) (R.mul_le_mul_left' hK h1)
    (R.mul_nonneg hK (R.le_trans h0 h1)) (R.mul_nonneg hK h0))
  refine R.le_trans (R.le_of_eqv ?_) h2
  refine RE.eqv [] (e1 := .const (mq ((Kη + 1) * (Kη + 1)) * invSucc (8 * G * G - 1))) (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (mq (Kη + 1))) (.const (invSucc (2 * G - 1))))
    (.mul (.const (mq (Kη + 1))) (.const (invSucc (2 * G - 1)))))) fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  have h8 : 1 ≤ 8 * G * G := Nat.le_trans hG (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_right _ hG))
  rw [show ((8 * G * G - 1 : Nat) : Int) + 1 = 8 * (G : Int) * G by
      have := Int.ofNat_le.mpr h8; push_cast at this; rw [Int.natCast_sub h8]; push_cast; iring,
    show ((2 * G - 1 : Nat) : Int) + 1 = 2 * (G : Int) by omega]
  iring

theorem mq22 : R.Eqv (R.ofQ (mq 2) * R.ofQ (mq 2)) (R.ofQ (mq 4)) := lq_mul_eqv 2 2

theorem rho_sq_le : R.Le (R.ofQ ρc * R.ofQ ρc) (R.ofQ (mq 3)) :=
  R.le_of_eqv_of_le (ofQ_mulE _ _) (R.ofQ_le (by unfold ρc Q.Le mq ofInt; decide))

theorem zMb_le {Kη S j X Ee : Nat} (hX : (S + 1) * zEB S 0 j S + 1 ≤ X) :
    R.Le (zMb Kη S j (invSucc Ee)) (R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))) := by
  have h1 : R.Le (R.ofQ (mq ((S + 1) * zEB S 0 j S)) + R.ofQ (invSucc Ee)) (R.ofQ (mq X)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_le_one Ee))) (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const (mq ((S + 1) * zEB S 0 j S))) (.const 1)) (e2 := .const (mq ((S + 1) * zEB S 0 j S + 1)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (mq_cast_le hX))
  have hK := R.ofQ_le (ofInt_nonneg (Kη + 1))
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq ((S + 1) * zEB S 0 j S)) + R.ofQ (invSucc Ee)) :=
    R.add_nn (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))
  have h2 := R.mul_le_mul_left' hK h1
  refine R.le_trans (rmul_le2 h2 h2 (R.mul_nonneg hK (R.ofQ_le (ofInt_nonneg _))) (R.mul_nonneg hK h0)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq (Kη + 1))) (.const (mq X))) (.mul (.const (mq (Kη + 1))) (.const (mq X))))
    (e2 := .const (mq ((Kη + 1) * X * ((Kη + 1) * X)))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **The Jensen count inequality** as an `R.Lt`, from `8G²X²3^{B+1} + 1 ≤ 4^{B+1}`. -/
def hB_ok (z : Nat) {Kη S j B X Ee : Nat} (hX : (S + 1) * zEB S 0 j S + 1 ≤ X)
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * (X * X) * 3 ^ (B + 1) + 1 ≤ 4 ^ (B + 1)) :
    R.Lt (R.pw (R.ofQ ρc * R.ofQ ρc) (B + 1) * (R.pw (R.ofQ (mq 2) * R.ofQ (mq 2)) (B + 1) * zMb Kη S j (invSucc Ee)))
      (R.pw (R.ofQ (mq 2) * R.ofQ (mq 2) * (R.ofQ (mq 2) * R.ofQ (mq 2))) (B + 1) * R.ofQ (m0c z Kη)) := by
  have hM : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) := by
    have : 1 ≤ (2 * z + 2) * (2 * z + 2) := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))
    rw [Nat.mul_assoc]; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (by decide))
  have hp : R.Le (R.pw (R.ofQ ρc * R.ofQ ρc) (B + 1) * (R.pw (R.ofQ (mq 2) * R.ofQ (mq 2)) (B + 1) * zMb Kη S j (invSucc Ee)))
      (R.ofQ (mq (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))))) := by
    have a1 := R.le_of_le_of_eqv (R.pw_mono (R.mul_self_nonneg _) rho_sq_le (B + 1)) (R.eqv_symm (mq_pow 3 (B + 1)))
    have a2 : R.Eqv (R.pw (R.ofQ (mq 2) * R.ofQ (mq 2)) (B + 1)) (R.ofQ (mq (4 ^ (B + 1)))) :=
      R.eqv_trans (R.pw_respects mq22 _) (R.eqv_symm (mq_pow 4 (B + 1)))
    have a3 := zMb_le (Kη := Kη) (Ee := Ee) hX
    have hz0 : R.Le (R.ofQ 0) (zMb Kη S j (invSucc Ee)) := R.mul_self_nonneg _
    refine R.le_trans (rmul_le2 a1 (R.le_trans (R.le_of_eqv (R.mul_respects a2 (R.eqv_refl _)))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) a3)) (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.pw_nonneg (R.mul_self_nonneg _) _) hz0)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (3 ^ (B + 1)))) (.mul (.const (mq (4 ^ (B + 1)))) (.const (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (e2 := .const (mq (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  have hN : 8 * (2 * z + 2) * (2 * z + 2) * (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))) + 1 ≤
      16 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) := by
    have h1 : 1 ≤ 4 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) :=
      Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))))
    have h2 := Nat.mul_le_mul_right (4 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) hBn
    have e1 : (8 * (2 * z + 2) * (2 * z + 2) * (X * X) * 3 ^ (B + 1) + 1) * (4 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) =
        8 * (2 * z + 2) * (2 * z + 2) * (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))) + 4 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) := by iring
    have e2 : 4 ^ (B + 1) * (4 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) = 16 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) := by
      rw [show (16 : Nat) = 4 * 4 by rfl, Nat.mul_pow]; iring
    rw [e1, e2] at h2; omega
  refine R.lt_of_le_q hp (frac_add_le hM hN) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.eqv_symm (R.mul_respects (R.eqv_trans (R.pw_respects (R.mul_respects mq22 mq22) _)
    (R.eqv_trans (R.pw_respects (lq_mul_eqv 4 4) _) (R.eqv_symm (mq_pow 16 (B + 1))))) (R.eqv_refl _)))
  exact RE.eqv [] (e1 := .const (mq (16 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) * invSucc (8 * (2 * z + 2) * (2 * z + 2) - 1)))
    (e2 := .mul (.const (mq (16 ^ (B + 1)))) (.const (m0c z Kη))) fun v => by simp only [RE.ev, m0c]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- `a ≤ b/M` from `Ma ≤ b`. -/
theorem frac_le2 {a b M : Nat} (hM : 1 ≤ M) (h : M * a ≤ b) : R.Le (R.ofQ (mq a)) (R.ofQ (mq b * invSucc (M - 1))) := by
  refine R.ofQ_le ?_
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [show ((M - 1 : Nat) : Int) + 1 = M by omega]
  have := Int.ofNat_le.mpr h; push_cast at this
  calc (a : Int) * (1 * M) = M * a := by iring
    _ ≤ b := this
    _ = b * 1 * 1 := by iring

/-- `e^{−n} ≥ 1/E₁ⁿ`. -/
theorem exp_neg_ge (n : Nat) : R.Le (R.ofQ (invSucc (E1 ^ n - 1))) (R.exp (-(R.ofQ (mq n)))) := by
  have hE : 1 ≤ E1 ^ n := Nat.one_le_pow _ _ (Nat.le_add_left 1 eN1)
  have h1 : R.Le (R.ofQ (invSucc (E1 ^ n - 1)) * R.exp (R.ofQ (mq n))) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_of_le_of_eqv (exp_le_E1 n) (R.eqv_symm (mq_pow _ n))))
      (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
        rw [show ((E1 ^ n - 1 : Nat) : Int) + 1 = ((E1 ^ n : Nat) : Int) by omega]; push_cast
        rw [show num (1 : Q) = 1 from rfl, show den (1 : Q) = 1 from rfl]; push_cast; iring)))))
  have hx := R.exp_nonneg (-(R.ofQ (mq n)))
  have hm : R.Eqv (R.exp (-(R.ofQ (mq n))) * R.exp (R.ofQ (mq n))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (mq n)]
      (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by qringc)) R.exp_zero)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hx h1) (R.le_of_eqv (RE.eqv [R.exp (-(R.ofQ (mq n)))]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc)))
  exact R.eqv_trans (RE.eqv [R.ofQ (invSucc (E1 ^ n - 1))] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hm)) (RE.eqv [R.ofQ (invSucc (E1 ^ n - 1)), R.exp (-(R.ofQ (mq n))),
      R.exp (R.ofQ (mq n))] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
        fun v => by qringc))

/-- `((2 − ρ)²)^B ≈ 49^B/400^B`. -/
theorem qpw_gap (B : Nat) : R.Eqv (R.ofQ (qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B))
    (R.ofQ (mq (49 ^ B)) * R.ofQ (invSucc ((399 + 1) ^ B - 1))) := by
  have hq : R.Eqv (R.ofQ ((mq 2 + -ρc) * (mq 2 + -ρc))) (R.ofQ (mq 49) * R.ofQ (invSucc 399)) :=
    R.eqv_trans (R.ofQ_eqv (show Q.Eqv _ (mq 49 * invSucc 399) by unfold ρc Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt, invSucc]; decide)) (R.eqv_symm (ofQ_mulE _ _))
  exact R.eqv_trans (R.eqv_symm (pw_ofQc _ B)) (R.eqv_trans (R.pw_respects hq B) (R.eqv_trans (R.pw_mul _ _ B)
    (R.mul_respects (R.eqv_symm (mq_pow 49 B)) (inv_pow 399 B))))

/-- **The `λ` inequality** from `16G²X²·1200^B·4^m ≤ 49^B·4^{L₀}` (with `λ₀ = L₀`). -/
theorem hlam_ok (z : Nat) {Kη S j B m X Ee L0 : Nat} (hX : (S + 1) * zEB S 0 j S + 1 ≤ X)
    (hN : 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * 1200 ^ B * 4 ^ m ≤ 49 ^ B * 4 ^ L0) :
    R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρc * R.ofQ ρc) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * zMb Kη S j (invSucc Ee))))
      (R.ofQ (qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη) * (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) := by
  -- the left side as one integer
  have a1 := R.le_of_le_of_eqv (R.pw_mono (R.mul_self_nonneg _) rho_sq_le B) (R.eqv_symm (mq_pow 3 B))
  have a2 : R.Le (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * zMb Kη S j (invSucc Ee))
      (R.ofQ (mq (2 ^ m * 2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (lq_mul_eqv _ _) (R.eqv_refl _)))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (zMb_le hX))
  have hz0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * zMb Kη S j (invSucc Ee)) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.mul_self_nonneg _)
  have hL : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρc * R.ofQ ρc) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * zMb Kη S j (invSucc Ee))))
      (R.ofQ (mq (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))))) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 a1 a2 (R.ofQ_le (ofInt_nonneg _)) hz0))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq (3 ^ B))) (.mul (.const (mq (2 ^ m * 2 ^ m)))
        (.const (mq ((Kη + 1) * X * ((Kη + 1) * X)))))))
        (e2 := .const (mq (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring))
  -- the exponential factor
  have hexp : R.Le (R.ofQ (mq (2 ^ L0 * 2 ^ L0))) (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0))) :=
    R.le_of_eqv_of_le (R.eqv_symm (lq_mul_eqv _ _)) (rmul_le2 (exp_ge_two_pow L0) (exp_ge_two_pow L0)
      (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
  -- the right side's rational factor
  have hqm : R.Eqv (R.ofQ (qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη))
      (R.ofQ (mq (49 ^ B)) * R.ofQ (invSucc ((399 + 1) ^ B - 1)) * R.ofQ (m0c z Kη)) :=
    R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (qpw_gap B) (R.eqv_refl _))
  have hnn : R.Le (R.ofQ 0) (R.ofQ (qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη)) :=
    R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))) (R.eqv_symm hqm)
  have h4 : 1 ≤ 400 ^ B := Nat.one_le_pow _ _ (by decide)
  have hG : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) :=
    Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (by omega)) (by omega))
  have hM : 1 ≤ 400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h4 hG)
  have hNat : 400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))) ≤
      49 ^ B * ((Kη + 1) * (Kη + 1)) * (2 ^ L0 * 2 ^ L0) := by
    have h2 := Nat.mul_le_mul_right ((Kη + 1) * (Kη + 1)) hN
    rw [show (1200 : Nat) ^ B = 3 ^ B * 400 ^ B by rw [← Nat.mul_pow], show (4 : Nat) ^ m = 2 ^ m * 2 ^ m by rw [← Nat.mul_pow],
      show (4 : Nat) ^ L0 = 2 ^ L0 * 2 ^ L0 by rw [← Nat.mul_pow]] at h2
    calc _ = 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * (3 ^ B * 400 ^ B) * (2 ^ m * 2 ^ m) * ((Kη + 1) * (Kη + 1)) := by iring
      _ ≤ _ := h2
      _ = _ := by iring
  refine R.le_trans hL (R.le_trans (frac_le2 hM hNat) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hnn hexp)))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm hqm) (R.eqv_refl _))
  refine RE.eqv [] (e1 := .const (mq (49 ^ B * ((Kη + 1) * (Kη + 1)) * (2 ^ L0 * 2 ^ L0)) * invSucc (400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) - 1)))
    (e2 := .mul (.mul (.mul (.const (mq (49 ^ B))) (.const (invSucc ((399 + 1) ^ B - 1)))) (.const (m0c z Kη))) (.const (mq (2 ^ L0 * 2 ^ L0)))) fun v => ?_
  simp only [RE.ev, m0c]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  rw [Int.natCast_sub hM, Int.natCast_sub h4, Int.natCast_sub hG]; iring

/-- **The domination inequality** from `4·3^B·8G²·(32E₁)^{2B}·32·E₁^{2n} ≤ (E+1)²`, `n = 40(L₀+2)` (with `λ₀ = L₀`, `n_θ = 9`). -/
theorem hdom_ok (z : Nat) {Kη B Ee L0 : Nat}
    (hN : 4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * ((32 * (eN1 + 1)) ^ B * (32 * (eN1 + 1)) ^ B) * 32 *
      (E1 ^ (40 * (L0 + 2)) * E1 ^ (40 * (L0 + 2))) ≤ (Ee + 1) * (Ee + 1)) :
    R.Le (R.ofQ (mq 2 * invSucc Ee) * R.ofQ (mq 2 * invSucc Ee) * R.ofQ (qpw (ρc * ρc) B))
      (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη) * ((R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) B *
        R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) B) * (R.ofQ (m0c z Kη) * zκ (R.ofQ (mq L0)) 9))) := by
  -- the exponential factor
  have hx : R.Eqv ((R.ofQ (mq 4) * (R.ofQ (mq L0) + R.ofQ 2)) * R.ofQ (mq (9 + 1))) (R.ofQ (mq (40 * (L0 + 2)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (mq 4)) (.add (.const (mq L0)) (.const 2))) (.const (mq (9 + 1))))
      (e2 := .const (mq (40 * (L0 + 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  have hexp := R.le_of_le_of_eqv (exp_neg_ge (40 * (L0 + 2))) (R.exp_respects (R.neg_respects (R.eqv_symm hx)))
  have i3 := R.ofQ_le (invSucc_nonneg 3)
  have hA := R.mul_le_mul_left' i3 hexp
  have hAA := rmul_le2 hA hA (R.mul_nonneg i3 (R.exp_nonneg _)) (R.mul_nonneg i3 (R.ofQ_le (invSucc_nonneg _)))
  have hz := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hAA
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (m0c z Kη)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hm := R.mul_le_mul_left' hm0 hz
  have h32 : 1 ≤ 32 * (eN1 + 1) := by omega
  have hc := inv_pow (32 * (eN1 + 1) - 1) B
  rw [Nat.sub_add_cancel h32] at hc
  have hP := R.mul_le_mul_left' (R.mul_self_nonneg (R.ofQ (invSucc ((32 * (eN1 + 1)) ^ B - 1)))) hm
  have hK := R.mul_le_mul_left' (R.mul_self_nonneg (R.ofQ (invSucc Kη))) hP
  refine R.le_trans ?_ (R.le_trans hK (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.mul_respects (R.eqv_symm hc) (R.eqv_symm hc)) (R.eqv_refl _)))))
  -- the left side
  have hr : R.Le (R.ofQ (qpw (ρc * ρc) B)) (R.ofQ (mq (3 ^ B))) := by
    refine R.le_of_eqv_of_le (R.eqv_symm (pw_ofQc _ B)) (R.le_of_le_of_eqv (R.pw_mono (R.ofQ_le ?_) (R.ofQ_le ?_) B) (R.eqv_symm (mq_pow 3 B)))
    · show Q.Le 0 (ρc * ρc); unfold ρc Q.Le; simp only [mul_num, mul_den]; decide
    · show Q.Le (ρc * ρc) (mq 3); unfold ρc Q.Le mq ofInt; simp only [mul_num, mul_den]; decide
  refine R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) hr) (R.le_trans (R.le_of_eqv
    (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le ?_)
      (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc Kη * invSucc Kη * (invSucc ((32 * (eN1 + 1)) ^ B - 1) * invSucc ((32 * (eN1 + 1)) ^ B - 1) *
          (m0c z Kη * (invSucc 1 * (invSucc 3 * invSucc (E1 ^ (40 * (L0 + 2)) - 1) * (invSucc 3 * invSucc (E1 ^ (40 * (L0 + 2)) - 1))))))))
        (e2 := .mul (.mul (.const (invSucc Kη)) (.const (invSucc Kη))) (.mul (.mul (.const (invSucc ((32 * (eN1 + 1)) ^ B - 1)))
          (.const (invSucc ((32 * (eN1 + 1)) ^ B - 1)))) (.mul (.const (m0c z Kη)) (.mul (.const (invSucc 1))
            (.mul (.mul (.const (invSucc 3)) (.const (invSucc (E1 ^ (40 * (L0 + 2)) - 1))))
              (.mul (.const (invSucc 3)) (.const (invSucc (E1 ^ (40 * (L0 + 2)) - 1)))))))))
        fun _ => Q.eqv_refl _)))))
  have hp1 : 1 ≤ (32 * (eN1 + 1)) ^ B := Nat.one_le_pow _ _ (by omega)
  have hp2 : 1 ≤ E1 ^ (40 * (L0 + 2)) := Nat.one_le_pow _ _ (Nat.le_add_left 1 eN1)
  have hG : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) :=
    Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (by omega)) (by omega))
  have h2 := Int.ofNat_le.mpr (Nat.mul_le_mul_left ((Kη + 1) * (Kη + 1)) hN)
  generalize (32 * (eN1 + 1)) ^ B = P at hp1 h2 ⊢
  generalize E1 ^ (40 * (L0 + 2)) = W at hp2 h2 ⊢
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast at h2 ⊢
  rw [Int.natCast_sub hp1, Int.natCast_sub hp2, Int.natCast_sub hG]; push_cast
  exact Int.le_trans (Int.le_of_eq (by iring)) (Int.le_trans h2 (Int.le_of_eq (by iring)))

/-- `q = θ = 9/10`. -/
def q910 : Q := ⟨9, 10, by decide⟩

/-- **The polynomial-factor inequality** `(1+ε)^len − 1 ≤ ½`, from `K + 1 = 7w` and `3·len·4e_B ≤ 2^w`. -/
theorem heps_ok {K w len : Nat} (hK : K + 1 = 7 * w) (hw : 3 * (len * (4 * eB (9 + 1))) ≤ 2 ^ w) :
    R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ 9 q910 K)) len + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
  have hq0 : Q.Le 0 q910 := by unfold q910 Q.Le; decide
  -- `q^{K+1} ≤ 2^{−w}`
  have h7 : R.Le (R.pw (R.ofQ q910) 7) (R.ofQ (invSucc 1)) :=
    R.le_of_eqv_of_le (pw_ofQc _ 7) (R.ofQ_le (by unfold q910 Q.Le; simp only [qpw, mul_num, mul_den, invSucc]; decide))
  have hqK : R.Le (R.ofQ (qpw q910 (K + 1))) (R.ofQ (invSucc (2 ^ w - 1))) := by
    rw [hK]
    refine R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (pw_ofQc _ _)) (R.eqv_symm (R.pw_pw _ 7 w)))
      (R.le_of_le_of_eqv (R.pw_mono (R.pw_nonneg (R.ofQ_le hq0) 7) h7 w) (inv_pow 1 w))
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * eB (9 + 1)))) := R.ofQ_le (ofInt_nonneg _)
  have hε : R.Le (R.ofQ (lεQ 9 q910 K)) (R.ofQ (mq (4 * eB (9 + 1)) * invSucc (2 ^ w - 1))) := by
    have h1 := R.mul_le_mul_left' hb0 hqK
    refine R.le_of_eqv_of_le (R.eqv_trans (RE.eqv [] (e1 := .const (lεQ 9 q910 K))
      (e2 := .add (.mul (.const (mq (2 * eB (9 + 1)))) (.const (qpw q910 (K + 1)))) (.mul (.const (mq (2 * eB (9 + 1)))) (.const (qpw q910 (K + 1)))))
        fun _ => Q.eqv_refl _) (R.eqv_refl _)) (R.le_trans (R.add_le_add h1 h1) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq (2 * eB (9 + 1)))) (.const (invSucc (2 ^ w - 1)))) (.mul (.const (mq (2 * eB (9 + 1)))) (.const (invSucc (2 ^ w - 1)))))
      (e2 := .const (mq (4 * eB (9 + 1)) * invSucc (2 ^ w - 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  have hε0 : R.Le (R.ofQ 0) (R.ofQ (lεQ 9 q910 K)) :=
    R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)) (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)))
  refine bern_half hε0 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hε) (R.le_of_eqv_of_le (ofQ_mulE _ _) (R.ofQ_le ?_)))
  have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have h2 := Int.ofNat_le.mpr hw
  generalize 2 ^ w = P at hp h2 ⊢
  generalize eB (9 + 1) = b at h2 ⊢
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast at h2 ⊢
  rw [Int.natCast_sub hp]; push_cast
  exact Int.le_trans (Int.le_of_eq (by iring)) (Int.le_trans h2 (Int.le_of_eq (by iring)))

theorem hge_ok (z : Nat) {Ee : Nat} (hE : 2 * (2 * z + 2) ≤ Ee + 1) :
    R.Le (R.ofQ (invSucc Ee)) (R.ofQ (invSucc (2 * z + 1))) := R.ofQ_le (invSucc_anti (by omega))

end Cx

end TDLean.Constructive

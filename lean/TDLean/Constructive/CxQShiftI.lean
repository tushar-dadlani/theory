/-
  TDLean.Constructive.CxQShiftI -- **W1117: the local identity `s·E(s) − C + s·(Φ(s) + (π/2)·H(w₊)) = 0` at rational `w₊`**
  (move 16, option B, step 2, end of T6 of route T).

  For a rational point `p = (x, y)` with `|x − 1/2|, |y| ≤ 1/64` and `s = 2p − 1/2` (`Cx.qks`, `w₊ = p`):
  * `Cx.qq_bern`: `θⁿ(1 + 3n/44) ≤ 1` (`θ = 41/44`), hence `θ^{15(k+1)} ≤ 1/(k+1)` and **`Cx.qq_small`**:
    `‖X‖ ≤ K·θ^{n+1}` for every `n` ⇒ `X = 0`;
  * `Cx.qq_rn`: `‖(3 − s)^{n+1}/3^{n+1}‖ ≤ 2θ^{n+1}`;
  * **`Cx.qq_ident`**: `s·E(s) − C + s·(Φ(s) − i·2πi·¼·H(p)) = 0`, from the moment side (`Cx.qg_main`, W1114),
    the line part (`Cx.qv_line`, W1115) and the box part (`Cx.qk_box`, W1116), all `O(θ^{n+1})`.
    (`−i·2πi·¼ = π/2`; `H = ĝ·ξ′·kern(ξ)`, `= ĝ·ξ′/ξ` on the box.)

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftH
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `θⁿ → 0` -/

/-- `δ = 3/44 = 1 − θ`. -/
abbrev qqδ : Q := mq 3 * invSucc 43

theorem qq_step (n : Nat) : Q.Le (qvθ * (1 + mq (n + 1) * qqδ)) (1 + mq n * qqδ) := by
  unfold Q.Le qqδ qvθ mq ofInt invSucc
  simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

theorem qq_b_nonneg (n : Nat) : Q.Le 0 (1 + mq n * qqδ) :=
  Q.add_nonneg (by decide) (Q.mul_nonneg (ofInt_nonneg _) (by decide))

/-- **Bernoulli**: `θⁿ(1 + nδ) ≤ 1`. -/
theorem qq_bern : ∀ n, Q.Le (qkq n * (1 + mq n * qqδ)) 1
  | 0 => by decide
  | n + 1 => by
    show Q.Le (qkq n * qvθ * (1 + mq (n + 1) * qqδ)) 1
    refine Q.le_trans (Q.le_of_eqv (Q.mul_assoc _ _ _)) (Q.le_trans (Q.mul_le_mul (qkq_nonneg n) (Q.le_refl _)
      (Q.mul_nonneg qvθ_nonneg (qq_b_nonneg _)) (qq_step n)) (qq_bern n))

theorem qq_mono (n : Nat) : Q.Le (qkq (n + 1)) (qkq n) :=
  Q.le_trans (Q.mul_le_mul (qkq_nonneg n) (Q.le_refl _) qvθ_nonneg qvθ_le1) (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
    iring))

theorem qq_kb (k : Nat) : Q.Le (mq (k + 1)) (1 + mq (15 * (k + 1)) * qqδ) := by
  unfold Q.Le qqδ mq ofInt invSucc
  simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- `θ^{15(k+1)} ≤ 1/(k+1)`. -/
theorem qq_le_inv (k : Nat) : Q.Le (qkq (15 * (k + 1))) (invSucc k) := by
  have h1 : Q.Le (qkq (15 * (k + 1)) * mq (k + 1)) 1 :=
    Q.le_trans (Q.mul_le_mul (qkq_nonneg _) (Q.le_refl _) (ofInt_nonneg _) (qq_kb k)) (qq_bern _)
  have e : Q.Eqv (qkq (15 * (k + 1))) (qkq (15 * (k + 1)) * mq (k + 1) * invSucc k) := by
    generalize qkq (15 * (k + 1)) = a
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  refine Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (qkq_nonneg _) (ofInt_nonneg _)) h1
    (invSucc_nonneg k) (Q.le_refl _)) (Q.le_of_eqv ?_))
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

/-- **`‖X‖ ≤ K·θ^{n+1}` for all `n` ⇒ `X = 0`.** -/
theorem qq_small {X : Cx} {Kc : Nat} (h : ∀ n, R.Le (norm X) (R.ofQ (mq Kc) * R.ofQ (qkq (n + 1)))) :
    Eqv X (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := Kc) fun k => ?_)
  have e : Eqv (X + -ofR (R.ofQ 0)) X :=
    CE.eqv [X] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (h (15 * (k + 1))) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (Q.le_trans (qq_mono _) (qq_le_inv k))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq Kc)) (.const (invSucc k)))
      (e2 := .add (.const 0) (.const (ofInt (Kc : Int) * invSucc k))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq; simp only [add_num, add_den, mul_num, mul_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))))

/-! ## `(3 − s)^{n+1}/3^{n+1}` -/

theorem qq_z3pw : ∀ k, Eqv (ofR (R.ofQ (qz3 k))) (qmpw (ofR (R.ofQ (invSucc 2))) k)
  | 0 => eqv_refl _
  | k + 1 => eqv_trans (qg_z3 k) (mul_respects (qq_z3pw k) (eqv_refl _))

theorem qq_nsq3 : R.Le (normSq (ofR (R.ofQ (invSucc 2)))) (R.ofQ (invSucc 8)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (invSucc 2)) (.const (invSucc 2))) (.mul (.const 0) (.const 0)))
    (e2 := .const (invSucc 8)) fun v => by simp only [RE.ev]; decide)

/-- `‖(3 − s)^{n+1}/3^{n+1}‖ ≤ 2θ^{n+1}`. -/
theorem qq_rn {x y : Q} (hp : QkP x y) (n : Nat) :
    R.Le (norm (pow (qxr (qks x y)) (n + 1) * ofR (R.ofQ (qz3 (n + 1))))) (R.ofQ (mq 2) * R.ofQ (qkq (n + 1))) := by
  have e : Eqv (pow (qxr (qks x y)) (n + 1) * ofR (R.ofQ (qz3 (n + 1))))
      (qmpw (qxr (qks x y) * ofR (R.ofQ (invSucc 2))) (n + 1)) :=
    eqv_trans (mul_respects (qv_pow_eq _ _) (qq_z3pw _)) (qz_pw_mul _ _ _)
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (qv_norm_pow qvθ_nonneg (qv_ratio (qk_r hp) qq_nsq3) (n + 1))
    (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (qk_pwq _))))

/-! ## The identity -/

theorem qq_alg (s E C Rn S Ph M V : Cx) :
    Eqv (s * E + ofR (R.ofQ (-1)) * C + s * (Ph + -(cI * V)))
      ((s * E + ofR (R.ofQ (-1)) * C + C * Rn + s * S) + -(C * Rn) + -(s * (S + ofR (R.ofQ (-1)) * Ph + -M)) +
        -(s * (-cI * (cI * M + -V)))) :=
  CE.eqv [s, E, C, Rn, S, Ph, M, V]
    (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.var 2))) (.mul (.var 0) (.add (.var 5) (.neg (.mul .ci (.var 7))))))
    (e2 := .add (.add (.add (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.var 2))) (.mul (.var 2) (.var 3)))
        (.mul (.var 0) (.var 4))) (.neg (.mul (.var 2) (.var 3))))
        (.neg (.mul (.var 0) (.add (.add (.var 4) (.mul (.const (-1)) (.var 5))) (.neg (.var 6))))))
      (.neg (.mul (.var 0) (.mul (.neg .ci) (.add (.mul .ci (.var 6)) (.neg (.var 7)))))))
    (fun v => by cering) (fun v => by cering)

theorem qq_ns {s X : Cx} {b : R} (hs : R.Le (norm s) (R.ofQ (mq 1))) (hX : R.Le (norm X) b) :
    R.Le (norm (s * X)) b :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hs (norm_nonneg _)) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (by decide)) hX) (R.le_of_eqv (RE.eqv [b] (e1 := .mul (.const (mq 1)) (.var 0))
      (e2 := .var 0) fun v => by qrc))))

theorem qq_nci (X : Cx) : R.Le (norm (-cI * X)) (norm X) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (norm_neg _) norm_cI_le)
    (norm_nonneg _)) (R.le_of_eqv (RE.eqv [norm X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)))

/-- **The local identity at a rational `w₊ = p`**:
  `s·E(s) − C + s·(Φ(s) − i·(2πi·¼·H(p))) = 0`, `s = 2p − 1/2`. -/
theorem qq_ident (H : QsH) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {x y : Q}
    (hp : QkP x y) {j : Nat} (hs : qeDom j (qks x y)) :
    Eqv (qks x y * qE H j (qks x y) hs + ofR (R.ofQ (-1)) * ofR H.C +
      qks x y * (qvPhi H.hG (qk_s0 hp) (qk_s1 hp) (qk_S hp) +
        -(cI * (c2pi * (ofR (R.ofQ (invSucc 3)) * qkH (2 * (2 * c + 1) + 1 + 1) (ctr x y))))))
      (ofR (R.ofQ 0)) := by
  refine qq_small (Kc := 8 * (cxM (ofR H.C) + H.M) + 2 * cxM (ofR H.C) + 128 * H.K + 130 * (qwH0 hl).2.B) fun n => ?_
  have hS := qk_S hp
  have b1 := qg_main H hs qvθ_nonneg qvθ_le1 (jb := 3) (qk_r' hp) n
  have b3 := qv_line H.hG (qk_s0 hp) (qk_s1 hp) hS (qk_r hp) n
  have b4 := qk_box H.hG hl hp n
  have bR := qq_rn hp n
  have bC : R.Le (norm (ofR H.C)) (R.ofQ (mq (cxM (ofR H.C)))) := norm_le_cxM _
  have hCC : R.Le H.C (R.ofQ (mq (cxM (ofR H.C)))) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) bC)
  have pw := qk_pwq (n + 1)
  refine R.le_trans (R.le_of_eqv (norm_respects (qq_alg _ _ _ _ _ _ _ _))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
      (R.add_le_add b1 (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 bC bR
        (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))))))
      (R.le_of_eqv_of_le (norm_neg _) (qq_ns hS b3))))
      (R.le_of_eqv_of_le (norm_neg _) (qq_ns hS (R.le_trans (qq_nci _) b4)))) ?_))
  -- the constants
  have hM0 : R.Le (R.ofQ 0) (H.C + R.ofQ (mq H.M)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide))
      (R.add_le_add H.hC0 (R.ofQ_le (ofInt_nonneg _)))
  have hq0 := qkq_nonneg (n + 1)
  have t1 : R.Le (norm (qks x y) * ((R.ofQ (mq 2) * R.pw (R.ofQ qvθ) (n + 1)) * ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (3 + 1)))))
      (R.ofQ (mq 1) * ((R.ofQ (mq 2) * R.ofQ (qkq (n + 1))) * ((R.ofQ (mq (cxM (ofR H.C))) + R.ofQ (mq H.M)) *
        R.ofQ (mq (3 + 1))))) :=
    rmul_le2 hS (R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.eqv_refl _) pw) (R.eqv_refl _))
      (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le hq0))
        (R.mul_le_mul_nonneg (R.add_le_add hCC (R.le_refl _)) (R.ofQ_le (ofInt_nonneg _)))))
      (R.ofQ_le (by decide)) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by decide)) (R.pw_nonneg (R.ofQ_le qvθ_nonneg) _))
        (R.mul_nonneg hM0 (R.ofQ_le (ofInt_nonneg _))))
  have t3 : R.Le ((R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.pw (R.ofQ qvθ) (n + 1))) * R.ofQ (mq (0 + 2)) +
      (R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.pw (R.ofQ qvθ) (n + 1))) * R.ofQ (mq (0 + 2)))
      ((R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.ofQ (qkq (n + 1)))) * R.ofQ (mq (0 + 2)) +
      (R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.ofQ (qkq (n + 1)))) * R.ofQ (mq (0 + 2))) :=
    R.le_of_eqv (R.add_respects (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) pw))
      (R.eqv_refl _)) (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) pw)) (R.eqv_refl _)))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add t1 (R.le_refl _)) t3) (R.le_refl _)) (R.le_of_eqv ?_)
  generalize cxM (ofR H.C) = a
  generalize H.M = b
  generalize H.K = k
  generalize (qwH0 hl).2.B = B
  generalize qkq (n + 1) = q
  exact RE.eqv [] (e1 := .add (.add (.add (.mul (.const (mq 1)) (.mul (.mul (.const (mq 2)) (.const q))
      (.mul (.add (.const (mq a)) (.const (mq b))) (.const (mq (3 + 1)))))) (.mul (.const (mq a)) (.mul (.const (mq 2)) (.const q))))
      (.add (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * k))) (.const q))) (.const (mq (0 + 2))))
        (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * k))) (.const q))) (.const (mq (0 + 2))))))
      (.const (mq 10 * (mq (13 * B) * q))))
    (e2 := .mul (.const (mq (8 * (a + b) + 2 * a + 128 * k + 130 * B))) (.const q)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        Int.natCast_add]; push_cast; iring

end Cx

end TDLean.Constructive

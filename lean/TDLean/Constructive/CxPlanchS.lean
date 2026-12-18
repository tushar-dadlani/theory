/-
  TDLean.Constructive.CxPlanchS -- **F4 (Selberg): Plancherel with an absolute constant**.

  In `Cx.planch_final` take `W = A`, `E + 1 = W²`, `N + 1 = (q+1)W` with `(q+1)² ≥ 512E₁S`: the Gaussian error is
  `gw8 ≤ 128E₁e^{−(q+1)²} ≤ 1/(4S)` (`Cx.gw8_le4`), and with `N_n + 1 = SWP` the row-sum constant satisfies
  **`R₀·2Δ ≤ 408e^{1/4} + 1`** (`Cx.R0_step_le`). Hence
  **`∫_{−A}^{A}|∫_{−S}^{S}k(u)e^{iut/2}du|² ≤ 2e(408e^{1/4}+1)(∫_{−S}^{S}|k|² + ε) + 2ε²·2A`** (`Cx.planch_simple`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWire1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `qeqA` without `push_cast` (core `push_cast` loops here). -/
local macro "qeqAN" : tactic => `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring))

namespace Cx

/-- `(1 + x)e^{−x} ≤ 1` for `x ≥ 0`. -/
theorem one_add_exp_neg {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le ((R.ofQ 1 + x) * R.exp (-x)) (R.ofQ 1) := by
  have h := R.mul_le_mul_nonneg (R.one_add_le_exp hx) (R.exp_nonneg (-x))
  refine R.le_trans h (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects
    (RE.eqv [x] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA)) R.exp_zero)))

/-- **The Gaussian error**: `4S·gw8 ≤ 1` once `(q+1)² ≥ 512E₁S`. -/
theorem gw8_le4 {E W q N S : Nat} (hE : E + 1 = W * W) (hW : 1 ≤ W) (hN : N + 1 = q * W + W)
    (hq : 512 * E1 * S ≤ (q + 1) * (q + 1)) : R.Le (R.ofQ (mq (4 * S)) * gw8 E N) (R.ofQ 1) := by
  have ex : Q.Eqv (invSucc E * (mq (N + 1) * mq (N + 1))) (mq ((q + 1) * (q + 1))) := by
    have h1 : ((E : Int) + 1) = (W : Int) * W := by
      have := congrArg (fun n : Nat => (n : Int)) hE; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this; exact this
    have h2 : ((N : Int) + 1) = (q : Int) * W + W := by
      have := congrArg (fun n : Nat => (n : Int)) hN; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this; exact this
    unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast
    rw [h1, h2]; iring
  have hx0 : R.Le (R.ofQ 0) (R.ofQ (mq ((q + 1) * (q + 1)))) := R.ofQ_le (ofInt_nonneg _)
  have hexp := one_add_exp_neg hx0
  have e1 : R.Eqv (gw8 E N) (R.ofQ (mq (128 * E1)) * R.exp (-R.ofQ (mq ((q + 1) * (q + 1))))) := by
    show R.Eqv ((R.ofQ (mq 2) * (R.ofQ (mq (16 * E1)) * R.exp (-R.ofQ (invSucc E * (mq (N + 1) * mq (N + 1)))))) * R.ofQ (mq (0 + 2)) +
      (R.ofQ (mq 2) * (R.ofQ (mq (16 * E1)) * R.exp (-R.ofQ (invSucc E * (mq (N + 1) * mq (N + 1)))))) * R.ofQ (mq (0 + 2))) _
    have e2 := R.exp_respects (R.neg_respects (R.ofQ_eqv ex))
    generalize R.exp (-R.ofQ (invSucc E * (mq (N + 1) * mq (N + 1)))) = X at e2 ⊢
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) e2)
    generalize E1 = e
    exact RE.eqv [X] (e1 := .add (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * e))) (.var 0))) (.const (mq (0 + 2))))
      (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * e))) (.var 0))) (.const (mq (0 + 2)))))
      (e2 := .mul (.const (mq (128 * e))) (.var 0)) fun _ => by simp only [RE.ev]; qeqA
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv e1)) (R.le_trans ?_ hexp)
  have hn : 4 * S * (128 * E1) ≤ 1 + (q + 1) * (q + 1) := by
    generalize E1 = e at hq ⊢
    have : 4 * S * (128 * e) = 512 * e * S := by iring
    omega
  have hle : R.Le (R.ofQ (mq (4 * S)) * R.ofQ (mq (128 * E1))) (R.ofQ 1 + R.ofQ (mq ((q + 1) * (q + 1)))) := by
    refine R.le_trans (R.le_of_eqv (mqm_eqv _ _)) (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hn))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .const (mq (1 + (q + 1) * (q + 1)))) (e2 := .add (.const 1) (.const (mq ((q + 1) * (q + 1)))))
      fun _ => by simp only [RE.ev]; qeqA
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (4 * S)), R.ofQ (mq (128 * E1)), R.exp (-R.ofQ (mq ((q + 1) * (q + 1))))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA))
    (R.mul_le_mul_nonneg hle (R.exp_nonneg _))

/-- **`R₀·2Δ ≤ 408e^{1/4} + 1`** for `N_n + 1 = SWP` and `4S·gw8 ≤ 1`. -/
theorem R0_step_le {W E N P Nn S : Nat} (hW : 1 ≤ W) (hP : 1 ≤ P) (hS : 1 ≤ S) (hNn : Nn + 1 = S * W * P)
    (hg : R.Le (R.ofQ (mq (4 * S)) * gw8 E N) (R.ofQ 1)) :
    R.Le (R0sp W E N P Nn * (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn)))
      (R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) := by
  have hNi : ((Nn : Int) + 1) = (S : Int) * W * P := by
    have := congrArg (fun n : Nat => (n : Int)) hNn; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this; exact this
  have hg0 := gw8_nonneg E N
  -- `2Δ·WP = 4` and `2Δ(N_n+1) = 4S`
  have eD1 : R.Eqv (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn) * R.ofQ (mq (W * P))) (R.ofQ (mq 4)) := by
    refine R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))
    unfold R.step Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def]; push_cast
    rw [hNi]; iring
  have eD2 : R.Eqv (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn) * R.ofQ (mq (Nn + 1))) (R.ofQ (mq (4 * S))) := by
    refine R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))
    unfold R.step Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def]; push_cast
    iring
  have hD0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (Q.mul_nonneg (by unfold Q.Le mq ofInt; simp only [sub_def, add_num,
      add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (invSucc_nonneg _)))
  have hg1 : R.Le (gw8 E N) (R.ofQ 1) := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [gw8 E N] (e1 := .var 0)
    (e2 := .mul (.const 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA)) (R.mul_le_mul_nonneg (R.ofQ_le (by
      unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)) hg0)) hg
  have hq1W : Q.Le 1 (mq W) := by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hW17 : R.Le (R.ofQ (mq (16 * W)) + gw8 E N) (R.ofQ (mq (17 * W))) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans hg1 (R.ofQ_le hq1W)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (16 * W))) (.const (mq W))) (e2 := .const (mq (17 * W))) fun _ => by
        simp only [RE.ev]; qeqA))
  have hP3 : R.Le (R.ofQ (mq (2 * P - 1 + 2))) (R.ofQ (mq (3 * P))) := R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (by omega)))
  have he0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (invSucc 3))) := R.exp_nonneg _
  -- the first two terms
  have t1 : R.Le (R.exp (R.ofQ (invSucc 3)) * (R.ofQ (mq (16 * W)) + gw8 E N) * R.ofQ (mq (2 * P - 1 + 2)) *
      (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn))) (R.ofQ (mq 204) * R.exp (R.ofQ (invSucc 3))) := by
    refine R.le_trans (R.mul_le_mul_nonneg (rmul_le2 (R.mul_le_mul_left' he0 hW17) hP3 (R.mul_nonneg he0 (R.ofQ_le (ofInt_nonneg _)))
      (R.ofQ_le (ofInt_nonneg _))) hD0) (R.le_of_eqv ?_)
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))
    have e3 : R.Eqv (R.ofQ (mq (17 * W)) * R.ofQ (mq (3 * P))) (R.ofQ (mq 51) * R.ofQ (mq (W * P))) :=
      R.eqv_trans (mqm_eqv _ _) (R.eqv_trans (R.ofQ_eqv (by rw [show 17 * W * (3 * P) = 51 * (W * P) by iring]; exact Q.eqv_refl _))
        (R.eqv_symm (mqm_eqv _ _)))
    generalize R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn) = D at eD1 ⊢
    generalize R.exp (R.ofQ (invSucc 3)) = e
    refine R.eqv_trans (RE.eqv [e, R.ofQ (mq (17 * W)), R.ofQ (mq (3 * P)), D]
      (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
      fun _ => by simp only [RE.ev]; qeqA) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects e3 (R.eqv_refl _))) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (RE.eqv [R.ofQ (mq (W * P)), D]
      (e1 := .mul (.mul (.const (mq 51)) (.var 0)) (.var 1)) (e2 := .mul (.const (mq 51)) (.mul (.var 1) (.var 0)))
      fun _ => by simp only [RE.ev]; qeqA)) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) eD1)) ?_
    exact RE.eqv [e] (e1 := .mul (.var 0) (.mul (.const (mq 51)) (.const (mq 4)))) (e2 := .mul (.const (mq 204)) (.var 0))
      fun _ => by simp only [RE.ev]; qeqA
  have t3 : R.Le (R.ofQ (mq (Nn + 1)) * gw8 E N * (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn))) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv ?_) hg
    refine R.eqv_trans ?_ (R.mul_respects eD2 (R.eqv_refl _))
    exact RE.eqv [R.ofQ (mq (Nn + 1)), gw8 E N, R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 2) (.var 0)) (.var 1)) fun _ => by simp only [RE.ev]; qeqA
  show R.Le ((R.exp (R.ofQ (invSucc 3)) * (R.ofQ (mq (16 * W)) + gw8 E N) * R.ofQ (mq (2 * P - 1 + 2)) +
      R.exp (R.ofQ (invSucc 3)) * (R.ofQ (mq (16 * W)) + gw8 E N) * R.ofQ (mq (2 * P - 1 + 2)) +
      R.ofQ (mq (Nn + 1)) * gw8 E N) * (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn))) _
  generalize R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn) = D at t1 t3 ⊢
  generalize R.exp (R.ofQ (invSucc 3)) * (R.ofQ (mq (16 * W)) + gw8 E N) * R.ofQ (mq (2 * P - 1 + 2)) = X at t1 ⊢
  generalize R.ofQ (mq (Nn + 1)) * gw8 E N = Y at t3 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, Y, D] (e1 := .mul (.add (.add (.var 0) (.var 0)) (.var 1)) (.var 2))
    (e2 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.var 2))) fun _ => by simp only [RE.ev]; qeqA))
    (R.le_trans (R.add_le_add (R.add_le_add t1 t1) t3) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (R.ofQ (invSucc 3))] (e1 := .add (.add (.mul (.const (mq 204)) (.var 0)) (.mul (.const (mq 204)) (.var 0))) (.const 1))
    (e2 := .add (.mul (.const (mq 408)) (.var 0)) (.const 1)) fun _ => by simp only [RE.ev]; qeqAN

theorem epsRS_nonneg (S Kq : Nat) : R.Le (R.ofQ 0) (epsRS S Kq) :=
  R.add_nonneg' (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (abs_nonneg _))) (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (abs_nonneg _)))

/-- **Plancherel with an absolute constant**:
  `∫_{−A}^{A}|∫_{−S}^{S}k e^{iut/2}|² ≤ 2e(408e^{1/4}+1)(∫_{−S}^{S}|k|² + ε) + 2ε²·2A`. -/
theorem planch_simple (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat}
    (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk))) {A S q P Nn : Nat} (hA : 1 ≤ A) (hS : 1 ≤ S) (hP : 1 ≤ P) (hSM : S ≤ M)
    (hq1 : 1 ≤ q) (hAq : A ≤ q + 1) (hq : 512 * E1 * S ≤ (q + 1) * (q + 1)) (hNn : Nn + 1 = S * A * P) (hNM : q * A + A ≤ M)
    (Kq : Nat) (hmesh : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc (ωFkP M Bk ωk (2 * Kq + 1))))
    (hmesh2 : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc ((fun m => ωk (Bk * (2 * m + 1 + 1)) + ωk (Bk * (2 * m + 1 + 1))) (2 * Kq + 1)))) :
    R.Le (intI _ (I2_uci k hk hBk S hSM A (by omega)) (negmq_abs_le A) (mq_abs_le A)).re
      ((R.ofQ (mq 2) * R.exp (R.ofQ 1)) * ((R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) *
        ((intI (fun u => k u * conj (k u)) (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM)).re + epsRS S Kq)) +
        (R.ofQ (mq 2) * (epsRS S Kq * epsRS S Kq)) * R.ofQ (mq A + -(-mq A))) := by
  have hE : A * A - 1 + 1 = A * A := by have : 1 ≤ A * A := Nat.mul_le_mul hA hA; omega
  have hN : q * A + A - 1 + 1 = q * A + A := by have : 1 ≤ q * A := Nat.mul_le_mul hq1 hA; omega
  have hEN : A * A - 1 ≤ q * A + A - 1 := by have := Nat.mul_le_mul_right A hAq; rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hAN : A < q * A + A - 1 + 1 := by rw [hN]; have : 1 ≤ q * A := Nat.mul_le_mul hq1 hA; omega
  have pf := planch_final k hk hBk hE hA hN hEN hNn hS hP hSM (by rw [hN]; exact hNM) hA (Nat.le_refl A) hAN Kq hmesh hmesh2
  have hR := R0_step_le (W := A) (E := A * A - 1) (N := q * A + A - 1) hA hP hS hNn (gw8_le4 hE hA hN hq)
  have hX0 : R.Le (R.ofQ 0) ((intI (fun u => k u * conj (k u)) (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM)).re +
      epsRS S Kq) :=
    R.add_nonneg' (intI_re_nonneg _ (by omega) _ _ (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)
      (fun y _ _ => mulconj_nonneg _)) (epsRS_nonneg S Kq)
  refine R.le_trans pf (R.add_le_add (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)) ?_) (R.le_refl _))
  generalize (intI (fun u => k u * conj (k u)) (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM)).re + epsRS S Kq = X at hX0 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [R0sp A (A * A - 1) (q * A + A - 1) P Nn, R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn), X]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA))
    (R.mul_le_mul_nonneg hR hX0)

end Cx

end TDLean.Constructive

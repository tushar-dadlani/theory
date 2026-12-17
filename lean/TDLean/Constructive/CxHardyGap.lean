/-
  TDLean.Constructive.CxHardyGap -- **G7o (Hardy): the gap**.

  The budget: with `P = B₀·c·w/(q+1)` the window term is `≥ P`, and each of the five error terms (the small weight on
  `[−T, T]`, the grid tolerance, the near-`i` term, the Gaussian far term, the contour error) is `≤ P/8` once
  `n, K, J, L, k_η` are chosen in that order; then `T_side + 2ⁿ⁺¹·err + 1/(k+1) ≤ P(η)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyPar

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The budget**: `P ≤ A₄`, `A₂, A₁+A₃+A₅ ≥ −P/8`, `X₁, X₂, X₃, g ≤ P/8` ⇒ `X₁ + X₂ + X₃ + g ≤ A₁ + A₂ + A₃ + A₄ + A₅`. -/
theorem budget {P A1 A2 A3 A4 A5 X1 X2 X3 g : R} (hP0 : R.Le (R.ofQ 0) P) (hA4 : R.Le P A4)
    (hA2 : R.Le (-(R.ofQ (invSucc 7) * P)) A2)
    (hA135 : R.Le (-(R.ofQ (invSucc 7) * P)) (A1 + (A3 + A5))) (hX1 : R.Le X1 (R.ofQ (invSucc 7) * P))
    (hX2 : R.Le X2 (R.ofQ (invSucc 7) * P)) (hX3 : R.Le X3 (R.ofQ (invSucc 7) * P)) (hg : R.Le g (R.ofQ (invSucc 7) * P)) :
    R.Le ((X1 + X2) + X3 + g) (A1 + (A2 + (A3 + (A4 + A5)))) := by
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add hX1 hX2) hX3) hg) ?_
  refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [A1, A2, A3, A4, A5]
    (e1 := .add (.add (.var 1) (.add (.var 0) (.add (.var 2) (.var 4)))) (.var 3))
    (e2 := .add (.var 0) (.add (.var 1) (.add (.var 2) (.add (.var 3) (.var 4))))) fun v => by qring))
  refine R.le_trans ?_ (R.add_le_add (R.add_le_add hA2 hA135) hA4)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (invSucc 1) (mq 3 * invSucc 3) by decide))
    hP0) (R.le_of_eqv ?_))
  · exact RE.eqv [P] (e1 := .add (.add (.add (.mul (.const (invSucc 7)) (.var 0)) (.mul (.const (invSucc 7)) (.var 0)))
      (.mul (.const (invSucc 7)) (.var 0))) (.mul (.const (invSucc 7)) (.var 0)))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by simp only [RE.ev]; qeq
  · exact RE.eqv [P] (e1 := .mul (.const (mq 3 * invSucc 3)) (.var 0))
      (e2 := .add (.add (.neg (.mul (.const (invSucc 7)) (.var 0))) (.neg (.mul (.const (invSucc 7)) (.var 0)))) (.var 0))
      fun v => by simp only [RE.ev]; qeq

/-- **Smallness against `P`**: `Q₀P ≥ 1` and `16Q₀·X ≤ 1` ⇒ `X ≤ P/16`. -/
theorem small_of {X P : R} {Q0 : Nat} (hQ : 1 ≤ Q0) (hP : R.Le (R.ofQ 1) (R.ofQ (mq Q0) * P))
    (h : R.Le (R.ofQ (mq (16 * Q0)) * X) (R.ofQ 1)) : R.Le X (R.ofQ (invSucc 15) * P) := by
  have h1 : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq Q0)) := R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only []; push_cast; omega)
  have k : R.Le (R.ofQ (mq Q0) * (R.ofQ (mq 16) * X)) (R.ofQ (mq Q0) * P) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [X] (e1 := .mul (.const (mq Q0)) (.mul (.const (mq 16)) (.var 0)))
      (e2 := .mul (.const (mq Q0 * mq 16)) (.var 0)) fun v => by simp only [RE.ev]; qeq) (R.mul_respects (R.ofQ_eqv (by
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)) (R.eqv_refl _)))) (R.le_trans h hP)
  have c := R.le_cancel h1 k
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 15)) (.mul (.const (mq 16)) (.var 0)))
    fun v => by simp only [RE.ev]; qeq)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) c)

theorem expK_le (K : Nat) : R.Le (R.exp (-R.ofQ (mq (K + 1)))) (eK80 K) :=
  R.exp_mono (R.neg_le_neg (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)))

/-- **The Gaussian far term, θ part**. -/
theorem X1a_le (A n K : Nat) :
    R.Le (R.ofQ (mq 36) * ((R.exp (-R.ofQ (cXi (hEp K - 1) (invSucc (hXi K)))) * cE (hEp K - 1)) *
        (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A (8 * K + 7))))))
      (((R.ofQ (mq 36) * R.ofQ (mq (cEc * (K + 1) ^ 10))) * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (353 * (K + 1) ^ 2)))) *
        eK80 K) := by
  have e1 : R.Le (R.exp (-R.ofQ (cXi (hEp K - 1) (invSucc (hXi K))))) (eK80 K) :=
    R.le_trans (R.le_of_eqv (R.exp_respects (R.neg_respects (R.ofQ_eqv (cXi_par K))))) (expK_le K)
  have c1 := cE_K K
  have b1 : R.Le (R.ofQ (mq (bHD A (8 * K + 7)))) (R.ofQ (mq (353 * (K + 1) ^ 2))) :=
    R.ofQ_le (by unfold Q.Le mq ofInt; simp only []; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (bHD_le A K)) (by decide))
  have m1 := rmul_le2 e1 c1 (eK80_nonneg K) (cE_nonneg _)
  have m2 : R.Le (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A (8 * K + 7))))
      (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (353 * (K + 1) ^ 2))) := R.mul_le_mul_left' (mq_nn _) b1
  have m := rmul_le2 m1 m2 (R.mul_nonneg (eK80_nonneg K) (mq_nn _)) (R.mul_nonneg (mq_nn _) (mq_nn _))
  refine R.le_trans (R.mul_le_mul_left' (mq_nn 36) m) (R.le_of_eqv ?_)
  exact RE.eqv [eK80 K, R.ofQ (mq (cEc * (K + 1) ^ 10)), R.ofQ (mq (2 ^ (n + 1))), R.ofQ (mq (353 * (K + 1) ^ 2)), R.ofQ (mq 36)]
    (e1 := .mul (.var 4) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.var 4) (.var 1)) (.mul (.var 2) (.var 3))) (.var 0)) fun v => by qring

/-- **The Gaussian far term, window-error part**. -/
theorem X1b_le (A n K E J N : Nat) (hN : N + 1 = (E + 1) * J) :
    R.Le (R.ofQ (mq 36) * (gw8 E N * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A (8 * K + 7))))))
      (((R.ofQ (mq 36) * R.ofQ (mq (128 * E1))) * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (353 * (K + 1) ^ 2)))) *
        R.ofQ (invSucc J)) := by
  have g1 := gw8_le E J N hN
  have b1 : R.Le (R.ofQ (mq (bHD A (8 * K + 7)))) (R.ofQ (mq (353 * (K + 1) ^ 2))) :=
    R.ofQ_le (by unfold Q.Le mq ofInt; simp only []; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (bHD_le A K)) (by decide))
  have m2 : R.Le (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A (8 * K + 7))))
      (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (353 * (K + 1) ^ 2))) := R.mul_le_mul_left' (mq_nn _) b1
  have m := rmul_le2 g1 m2 (R.mul_nonneg (mq_nn _) (R.ofQ_le (invSucc_nonneg _))) (R.mul_nonneg (mq_nn _) (mq_nn _))
  refine R.le_trans (R.mul_le_mul_left' (mq_nn 36) m) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (invSucc J), R.ofQ (mq (128 * E1)), R.ofQ (mq (2 ^ (n + 1))), R.ofQ (mq (353 * (K + 1) ^ 2)), R.ofQ (mq 36)]
    (e1 := .mul (.var 4) (.mul (.mul (.var 1) (.var 0)) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.var 4) (.var 1)) (.mul (.var 2) (.var 3))) (.var 0)) fun v => by qring

/-- **The near-`i` term**. -/
theorem X2_le (n K E J N : Nat) (hN : N + 1 = (E + 1) * J) (hE : E = hEp K - 1) :
    R.Le ((R.ofQ (mq 4) * R.ofQ (invSucc (hXi K))) * ((cE E + gw8 E N) * (R.ofQ (mq (2 ^ (n + 1))) * nearBd K)))
      (((R.ofQ (mq 4) * (R.ofQ (mq (cEc * (K + 1) ^ 10)) + R.ofQ (mq (128 * E1)))) *
        (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (1024 * E1 * (K + 1) ^ 2)))) * eK80 K) := by
  subst hE
  have g1 := R.le_trans (gw8_le _ J N hN) (R.le_trans (R.mul_le_mul_left' (mq_nn _) (R.ofQ_le (invSucc_le_one J)))
    (R.le_of_eqv (RE.eqv [R.ofQ (mq (128 * E1))] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; qeq)))
  have c := R.add_le_add (cE_K K) g1
  have nb := R.mul_le_mul_left' (mq_nn (2 ^ (n + 1))) (nearBd_le K)
  have xi1 : R.Le (R.ofQ (invSucc (hXi K))) (R.ofQ 1) := R.ofQ_le (invSucc_le_one _)
  have c0 : R.Le (R.ofQ 0) (cE (hEp K - 1) + gw8 (hEp K - 1) N) := R.add_nonneg' (cE_nonneg _) (gw8_nonneg _ _)
  have n0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 ^ (n + 1))) * nearBd K) := R.mul_nonneg (mq_nn _) (nearBd_nonneg K)
  have m := rmul_le2 (R.mul_le_mul_left' (mq_nn 4) xi1) (rmul_le2 c nb (R.add_nonneg' (mq_nn _) (mq_nn _)) n0)
    (R.mul_nonneg (mq_nn 4) (R.ofQ_le (show Q.Le 0 1 by decide))) (R.mul_nonneg c0 n0)
  refine R.le_trans m (R.le_of_eqv ?_)
  exact RE.eqv [eK80 K, R.ofQ (mq (cEc * (K + 1) ^ 10)), R.ofQ (mq (128 * E1)), R.ofQ (mq (2 ^ (n + 1))),
      R.ofQ (mq (1024 * E1 * (K + 1) ^ 2)), R.ofQ (mq 4)]
    (e1 := .mul (.mul (.var 5) (.const 1)) (.mul (.add (.var 1) (.var 2)) (.mul (.var 3) (.mul (.var 4) (.var 0)))))
    (e2 := .mul (.mul (.mul (.var 5) (.add (.var 1) (.var 2))) (.mul (.var 3) (.var 4))) (.var 0)) fun v => by
      simp only [RE.ev]; qeq

/-- **The contour error term**. -/
theorem X3_le (A n K N U L : Nat) (hU : U + 1 = 1 + 4 * (L + 1)) {y1 : Q} (hy0 : Q.Le 0 y1) (hy2 : Q.Le y1 2) :
    R.Le (R.ofQ (mq (2 ^ (n + 1))) * errL A (8 * K + 7) 1 (N + 1) U y1)
      ((R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (256 * eB (1 * (N + 1)) * eB (N + 1) * bHD A (8 * K + 7) * (N + 1)))) *
        R.ofQ (invSucc (L + 1))) := by
  have e := errL_le A (8 * K + 7) 1 (N + 1) U hy0 hy2
  have x := R.mul_le_mul_left' (mq_nn (256 * eB (1 * (N + 1)) * eB (N + 1) * bHD A (8 * K + 7) * (N + 1))) (expU_le U L hU)
  refine R.le_trans (R.mul_le_mul_left' (mq_nn _) (R.le_trans e x)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (mq (2 ^ (n + 1))), R.ofQ (mq (256 * eB (1 * (N + 1)) * eB (N + 1) * bHD A (8 * K + 7) * (N + 1))),
      R.ofQ (invSucc (L + 1))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring

/-- The window size `Z_w = (2L+2)(ℓ+1)(q+1)`, so that `c·w/(q+1) = 1/Z_w`. -/
abbrev hZw (Lw lw qX : Nat) : Nat := (2 * Lw + 2) * (lw + 1) * (qX + 1)

/-- The scale `Q_P` with `P ≥ 1/Q_P`. -/
abbrev hQP (n K Lw lw qX : Nat) : Nat :=
  8 ^ (n + 1) * (8 * (n + 1) * (K + 1) + 1) ^ (n + 1) * (8 * (n + 1) * (K + 1) + 1) ^ (n + 1) * hZw Lw lw qX

/-- The window term `P = B₀·c·w/(q+1)`. -/
abbrev hP (n K Lw lw qX : Nat) (a1 : Q) : R :=
  R.pw (R.ofQ (invSucc 7) * ((R.ofQ (hH n K) * R.ofQ a1) * (R.ofQ (hH n K) * R.ofQ a1))) (n + 1) *
    R.ofQ (invSucc (2 * Lw + 1) * (invSucc lw * invSucc qX))

theorem hP_nonneg (n K Lw lw qX : Nat) (a1 : Q) : R.Le (R.ofQ 0) (hP n K Lw lw qX a1) :=
  R.mul_nonneg (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg _)) _)
    (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))

theorem hQP_pos (n K Lw lw qX : Nat) : 1 ≤ hQP n K Lw lw qX := by
  unfold hQP hZw
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))

/-- **`Q_P·P ≥ 1`**. -/
theorem P_low (n K Lw lw qX : Nat) {a1 : Q} (ha1 : Q.Le 1 a1) :
    R.Le (R.ofQ 1) (R.ofQ (mq (hQP n K Lw lw qX)) * hP n K Lw lw qX a1) := by
  have b := B0_low (8 * (n + 1) * (K + 1)) ha1 n
  have c3 := qpw_cancel3 (8 * (n + 1) * (K + 1)) n
  have cz : Q.Eqv (mq (hZw Lw lw qX) * (invSucc (2 * Lw + 1) * (invSucc lw * invSucc qX))) 1 := by
    unfold hZw Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring
  let X := 8 ^ (n + 1) * (8 * (n + 1) * (K + 1) + 1) ^ (n + 1) * (8 * (n + 1) * (K + 1) + 1) ^ (n + 1)
  have split : R.Eqv (R.ofQ (mq (hQP n K Lw lw qX))) (R.ofQ (mq X) * R.ofQ (mq (hZw Lw lw qX))) := R.eqv_symm (mqmul _ _)
  have lo : R.Le (R.ofQ (mq X * Constructive.qpw (invSucc 7 * (invSucc (8 * (n + 1) * (K + 1)) * invSucc (8 * (n + 1) * (K + 1)))) (n + 1)))
      (R.ofQ (mq X) * R.pw (R.ofQ (invSucc 7) * ((R.ofQ (hH n K) * R.ofQ a1) * (R.ofQ (hH n K) * R.ofQ a1))) (n + 1)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.mul_le_mul_left' (mq_nn X) b)
  refine R.le_trans (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm c3))) (R.le_trans lo (R.le_of_eqv ?_))
  have czR : R.Eqv (R.ofQ (mq (hZw Lw lw qX)) * R.ofQ (invSucc (2 * Lw + 1) * (invSucc lw * invSucc qX))) (R.ofQ 1) :=
    R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv cz)
  refine R.eqv_symm (R.eqv_trans (R.mul_respects split (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.ofQ (mq X),
      R.ofQ (mq (hZw Lw lw qX)), R.pw (R.ofQ (invSucc 7) * ((R.ofQ (hH n K) * R.ofQ a1) * (R.ofQ (hH n K) * R.ofQ a1))) (n + 1),
      R.ofQ (invSucc (2 * Lw + 1) * (invSucc lw * invSucc qX))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by qring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) czR) (RE.eqv [R.ofQ (mq X) * R.pw (R.ofQ (invSucc 7) *
      ((R.ofQ (hH n K) * R.ofQ a1) * (R.ofQ (hH n K) * R.ofQ a1))) (n + 1)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      fun v => by simp only [RE.ev]; qeq))))

theorem ofQ_mulE' (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) := R.eqv_symm (ofQ_mulE a b)

/-- **The window term is `≥ P`**. -/
theorem A4_ge (n K Lw lw qX E U : Nat) {α t0 : Q} (hβ : Q.Le 0 (bJ α (hH n K) 0)) (ha0 : Q.Le 0 (t0 + -invSucc lw))
    (hEb : Q.Le (invSucc E * ((t0 + invSucc lw) * (t0 + invSucc lw))) (invSucc 1))
    (he8 : R.Le (e8 U) (R.ofQ (invSucc (2 * Lw + 1)) * R.ofQ (invSucc qX))) :
    R.Le (hP n K Lw lw qX (t0 + -invSucc lw))
      ((((R.exp (-(R.ofQ (invSucc E) * (R.ofQ (t0 + invSucc lw) * R.ofQ (t0 + invSucc lw)))) *
          R.pw (R.ofQ (invSucc 7) * ((R.ofQ (hH n K) * R.ofQ (t0 + -invSucc lw)) * (R.ofQ (hH n K) * R.ofQ (t0 + -invSucc lw)))) (n + 1)) *
          R.exp (R.ofQ (bJ α (hH n K) 0) * R.ofQ (t0 + -invSucc lw))) *
          (R.ofQ (mq 2) * (R.ofQ (invSucc (2 * Lw + 1)) * R.ofQ (invSucc qX)) + -e8 U)) *
        R.ofQ (Q.abs ((t0 + invSucc lw) - (t0 + -invSucc lw)))) := by
  let B := R.pw (R.ofQ (invSucc 7) * ((R.ofQ (hH n K) * R.ofQ (t0 + -invSucc lw)) * (R.ofQ (hH n K) * R.ofQ (t0 + -invSucc lw)))) (n + 1)
  have B0 : R.Le (R.ofQ 0) B := R.pw_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg _)) _
  have ex1 := gauss_half hEb
  have ex2 : R.Le (R.ofQ 1) (R.exp (R.ofQ (bJ α (hH n K) 0) * R.ofQ (t0 + -invSucc lw))) :=
    R.one_le_exp (R.mul_nonneg (R.ofQ_le hβ) (R.ofQ_le ha0))
  have w1 := rmul_le2 (rmul_le2 ex1 (R.le_refl B) (R.exp_nonneg _) B0) ex2 (R.mul_nonneg (R.exp_nonneg _) B0)
    (R.ofQ_le (show Q.Le 0 1 by decide))
  let C := R.ofQ (invSucc (2 * Lw + 1)) * R.ofQ (invSucc qX)
  have C0 : R.Le (R.ofQ 0) C := R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (invSucc_nonneg _))
  have l1 : R.Le C (R.ofQ (mq 2) * C + -e8 U) := R.le_trans (R.le_of_eqv (RE.eqv [C] (e1 := .var 0)
    (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.var 0))) fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _)
      (R.neg_le_neg he8))
  have len : R.Eqv (R.ofQ (Q.abs ((t0 + invSucc lw) - (t0 + -invSucc lw)))) (R.ofQ (invSucc lw + invSucc lw)) := by
    have e : Q.Eqv ((t0 + invSucc lw) - (t0 + -invSucc lw)) (invSucc lw + invSucc lw) := by
      unfold Q.Eqv invSucc; show (_ + -_ : Q).num * _ = _ * ((_ + -_ : Q).den : Int)
      simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
    exact R.ofQ_eqv (Q.eqv_trans (Q.abs_respects e) (Q.abs_of_nonneg (two_inv_nonneg lw)))
  have m := rmul_le2 (rmul_le2 w1 l1 (R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _) B0) (R.exp_nonneg _)) C0)
    (R.le_of_eqv (R.eqv_symm len)) (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _) B0) (R.exp_nonneg _))
      (R.le_trans C0 l1)) (R.ofQ_le (two_inv_nonneg lw))
  refine R.le_trans (R.le_of_eqv ?_) m
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (ofQ_mulE' _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mulE' _ _)))) ?_
  exact R.eqv_trans (RE.eqv [B, R.ofQ (invSucc (2 * Lw + 1)), R.ofQ (invSucc lw), R.ofQ (invSucc qX)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 1)) (.mul (.var 1) (.var 3))) (.add (.var 2) (.var 2)))
    fun v => by simp only [RE.ev]; qeq) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (qofQ_add _ _)))

/-- `B_H ≤ 18 + 4·9·256E₁`. -/
abbrev bH0 : Nat := 18 + 4 * (9 * (256 * E1))

theorem bHI_le : R.Le bHI (R.ofQ (mq bH0)) := by
  have c : R.Le (cH 0) (R.ofQ (mq (9 * (256 * E1)))) :=
    R.le_trans (R.mul_le_mul_left' (mq_nn _) (R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg (R.mul_nonneg
      (R.ofQ_le (invSucc_nonneg 3)) (mq_nn _))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; decide)))) (R.le_of_eqv R.exp_zero))) (R.le_of_eqv (RE.eqv [R.ofQ (mq (9 * (256 * E1)))]
          (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg (R.mul_le_mul_left' (mq_nn 2) c) (mq_nn _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const (mq 18)) (.mul (.mul (.const (mq 2)) (.const (mq (9 * (256 * E1))))) (.const (mq (0 + 2)))))
    (e2 := .const (mq bH0)) fun v => by
      simp only [RE.ev]; unfold bH0; generalize E1 = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]
      iring

theorem qpw_half (m : Nat) : Q.Eqv (Constructive.qpw (invSucc 1) m) (invSucc (2 ^ m - 1)) := by
  have c := qpw_inv_cancel 1 m
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hm : 2 ^ m - 1 + 1 = 2 ^ m := by omega
  have k : Q.Eqv (mq (2 ^ m - 1 + 1) * Constructive.qpw (invSucc 1) m) 1 := by rw [hm]; exact c
  -- `x ≈ (mq(m'+1)·x)·invSucc m'`
  have e : Q.Eqv (Constructive.qpw (invSucc 1) m) ((mq (2 ^ m - 1 + 1) * Constructive.qpw (invSucc 1) m) * invSucc (2 ^ m - 1)) := by
    generalize Constructive.qpw (invSucc 1) m = x; generalize 2 ^ m - 1 = y
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  refine Q.eqv_trans e (Q.eqv_trans (Q.mul_respects k (Q.eqv_refl _)) ?_)
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem qXT_le (n Lw lw qX XT : Nat) (hn : 8 * hZw Lw lw qX * XT ≤ 2 ^ (n + 1)) :
    Q.Le (Constructive.qpw (invSucc 1) (n + 1) * mq XT) (invSucc 7 * (invSucc (2 * Lw + 1) * (invSucc lw * invSucc qX))) := by
  refine Q.le_trans (Q.le_of_eqv (Q.mul_respects (qpw_half (n + 1)) (Q.eqv_refl _))) ?_
  have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have hm : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := by omega
  unfold hZw at hn
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; rw [hm]; push_cast
  have k := Int.ofNat_le.mpr hn; push_cast at k
  have e1 : (1 : Int) * (XT : Int) * (8 * ((2 * (Lw : Int) + 1 + 1) * (((lw : Int) + 1) * ((qX : Int) + 1)))) =
      8 * ((2 * (Lw : Int) + 2) * ((lw : Int) + 1) * ((qX : Int) + 1)) * (XT : Int) := by iring
  have e2 : (1 : Int) * ((2 : Int) ^ (n + 1) * 1) = (2 : Int) ^ (n + 1) := by iring
  rw [e1, e2]; exact k

/-- **The small weight on `[−T, T]`**: the second term is `≥ −P/8`. -/
theorem A2_ge (n K Lw lw qX U T : Nat) {α a1 : Q} (ha : Q.Le (mq (4 * (Cbd 3 + 1) * (T + 1))) a1)
    (hb : Q.Le (Q.abs (bJ α (hH n K) 0)) 1) (he81 : R.Le (e8 U) (R.ofQ 1))
    (hn : 8 * hZw Lw lw qX * (eB T * (2 * bH0 + 1) * (2 * T)) ≤ 2 ^ (n + 1)) :
    R.Le (-(R.ofQ (invSucc 7) * hP n K Lw lw qX a1))
      ((-((R.pw (R.ofQ (hH n K * hH n K) * (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7))) (n + 1) *
          R.exp (R.ofQ (Q.abs (bJ α (hH n K) 0)) * R.ofQ (mq T))) * ((bHI + bHI) + e8 U))) * R.ofQ (Q.abs (mq T - -(mq T)))) := by
  have h0 : Q.Le 0 (hH n K) := invSucc_nonneg _
  let B := R.pw (R.ofQ (invSucc 7) * ((R.ofQ (hH n K) * R.ofQ a1) * (R.ofQ (hH n K) * R.ofQ a1))) (n + 1)
  have B0 : R.Le (R.ofQ 0) B := R.pw_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg _)) _
  have w := WTT_le h0 hb ha n
  have W0 : R.Le (R.ofQ 0) (R.pw (R.ofQ (hH n K * hH n K) * (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7))) (n + 1) *
      R.exp (R.ofQ (Q.abs (bJ α (hH n K) 0)) * R.ofQ (mq T))) :=
    R.mul_nonneg (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg h0 h0)) (R.add_nonneg' (R.mul_nonneg cQ_nonneg
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)))) (R.ofQ_le (invSucc_nonneg _)))) _) (R.exp_nonneg _)
  have bab : R.Le ((bHI + bHI) + e8 U) (R.ofQ (mq (2 * bH0 + 1))) :=
    R.le_trans (R.add_le_add (R.add_le_add bHI_le bHI_le) he81) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const (mq bH0)) (.const (mq bH0))) (.const 1)) (e2 := .const (mq (2 * bH0 + 1))) fun v => by
        simp only [RE.ev]; unfold bH0; generalize E1 = e; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring))
  have bab0 : R.Le (R.ofQ 0) ((bHI + bHI) + e8 U) := R.add_nonneg' (R.add_nonneg' bHI_nonneg bHI_nonneg) (e8_nonneg U)
  have eT : Q.Eqv (mq T - -(mq T)) (mq (2 * T)) := by
    unfold Q.Eqv mq ofInt; show (_ + -_ : Q).num * _ = _ * ((_ + -_ : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have len : R.Eqv (R.ofQ (Q.abs (mq T - -(mq T)))) (R.ofQ (mq (2 * T))) :=
    R.ofQ_eqv (Q.eqv_trans (Q.abs_respects eT) (Q.abs_of_nonneg (ofInt_nonneg _)))
  have m := rmul_le2 (rmul_le2 w bab (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (qpw_nonnegR (invSucc_nonneg 1) _)) B0) (mq_nn _))
    bab0) (R.le_of_eqv len) (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (qpw_nonnegR (invSucc_nonneg 1) _)) B0)
      (mq_nn _)) (mq_nn _)) (R.ofQ_le (abs_nonneg _))
  have q := qXT_le n Lw lw qX (eB T * (2 * bH0 + 1) * (2 * T)) hn
  have qR : R.Le (R.ofQ (Constructive.qpw (invSucc 1) (n + 1)) * (R.ofQ (mq (eB T)) * (R.ofQ (mq (2 * bH0 + 1)) * R.ofQ (mq (2 * T)))))
      (R.ofQ (invSucc 7) * R.ofQ (invSucc (2 * Lw + 1) * (invSucc lw * invSucc qX))) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.ofQ_le q) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (mqmul _ _)) (mqmul _ _)))
      (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) (by rw [Nat.mul_assoc]; exact Q.eqv_refl _))))
  have fin : R.Le (((R.ofQ (Constructive.qpw (invSucc 1) (n + 1)) * B) * R.ofQ (mq (eB T))) * R.ofQ (mq (2 * bH0 + 1)) *
      R.ofQ (mq (2 * T))) (R.ofQ (invSucc 7) * hP n K Lw lw qX a1) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' B0 qR) (R.le_of_eqv ?_))
    · exact RE.eqv [R.ofQ (Constructive.qpw (invSucc 1) (n + 1)), B, R.ofQ (mq (eB T)), R.ofQ (mq (2 * bH0 + 1)), R.ofQ (mq (2 * T))]
        (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))
        (e2 := .mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.mul (.var 3) (.var 4))))) fun v => by qring
    · exact RE.eqv [B, R.ofQ (invSucc (2 * Lw + 1) * (invSucc lw * invSucc qX))]
        (e1 := .mul (.var 0) (.mul (.const (invSucc 7)) (.var 1))) (e2 := .mul (.const (invSucc 7)) (.mul (.var 0) (.var 1)))
        fun v => by simp only [RE.ev]; qeq
  refine R.le_trans (R.neg_le_neg (R.le_trans m fin)) (R.le_of_eqv ?_)
  exact RE.eqv [R.pw (R.ofQ (hH n K * hH n K) * (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7))) (n + 1) *
      R.exp (R.ofQ (Q.abs (bJ α (hH n K) 0)) * R.ofQ (mq T)), (bHI + bHI) + e8 U, R.ofQ (Q.abs (mq T - -(mq T)))]
    (e1 := .neg (.mul (.mul (.var 0) (.var 1)) (.var 2))) (e2 := .mul (.neg (.mul (.var 0) (.var 1))) (.var 2)) fun v => by qring

/-- **The grid region**: the three `W_max` terms sum to `≥ −P/8`. -/
theorem A135_ge {h β : Q} (h0 : Q.Le 0 h) (h1 : Q.Le h 1) (hb : Q.Le (Q.abs β) 1) (n N U : Nat) {η P l1 l3 l5 : R}
    (hη : R.Le (R.ofQ 0) η) (hl1 : R.Le (R.ofQ 0) l1) (hl1' : R.Le l1 (R.ofQ (mq (N + 1))))
    (hl3 : R.Le (R.ofQ 0) l3) (hl3' : R.Le l3 (R.ofQ (mq (N + 1)))) (hl5 : R.Le (R.ofQ 0) l5) (hl5' : R.Le l5 (R.ofQ (mq (N + 1))))
    (hsmall : R.Le (R.ofQ (mq (3 * (N + 1) * ((eB (N + 1) + 1) ^ (n + 1) * eB (N + 1)))) * (R.ofQ (mq 8) * η + e8 U))
      (R.ofQ (invSucc 7) * P)) :
    R.Le (-(R.ofQ (invSucc 7) * P))
      (((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) * R.exp (R.ofQ (Q.abs β) * R.ofQ (mq (N + 1)))) *
          (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * l1 +
        (((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) * R.exp (R.ofQ (Q.abs β) * R.ofQ (mq (N + 1)))) *
          (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * l3 +
        ((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) * R.exp (R.ofQ (Q.abs β) * R.ofQ (mq (N + 1)))) *
          (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * l5)) := by
  let WM := R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) * R.exp (R.ofQ (Q.abs β) * R.ofQ (mq (N + 1)))
  let Ln := R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U
  let Wb := R.ofQ (mq ((eB (N + 1) + 1) ^ (n + 1) * eB (N + 1)))
  have WM0 : R.Le (R.ofQ 0) WM :=
    R.mul_nonneg (R.pw_nonneg (R.add_nonneg' (R.exp_nonneg _) (R.ofQ_le (by decide))) _) (R.exp_nonneg _)
  have WMb := WM_le h0 h1 hb n N
  have eLn : R.Eqv Ln (-(R.ofQ (mq 8) * η + e8 U)) :=
    RE.eqv [η, e8 U] (e1 := .add (.mul (.const (mq 2)) (.neg (.mul (.const (mq 4)) (.var 0)))) (.neg (.var 1)))
      (e2 := .neg (.add (.mul (.const (mq 8)) (.var 0)) (.var 1))) fun v => by simp only [RE.ev]; qeq
  have Ln0 : R.Le Ln (R.ofQ 0) := R.le_of_eqv_of_le eLn (R.le_trans (R.neg_le_neg (R.add_nonneg' (R.mul_nonneg (mq_nn 8) hη)
    (e8_nonneg U))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))
  have L1 : R.Le (Wb * Ln) (WM * Ln) := prod_lo_nonpos WM0 WMb (R.le_refl _) Ln0
  have WbLn0 : R.Le (Wb * Ln) (R.ofQ 0) := R.le_trans (R.le_of_eqv (RE.eqv [Wb, Ln] (e1 := .mul (.var 0) (.var 1))
    (e2 := .neg (.mul (.var 0) (.neg (.var 1)))) fun v => by qring)) (R.le_trans (R.neg_le_neg (R.mul_nonneg (mq_nn _)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide))
        (R.neg_le_neg Ln0)))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))
  have t1 := prod_lo_nonpos hl1 hl1' L1 WbLn0
  have t3 := prod_lo_nonpos hl3 hl3' L1 WbLn0
  have t5 := prod_lo_nonpos hl5 hl5' L1 WbLn0
  refine R.le_trans ?_ (R.le_trans (R.add_le_add t1 (R.add_le_add t3 t5)) (R.le_of_eqv ?_))
  · refine R.le_trans (R.neg_le_neg hsmall) (R.le_of_eqv ?_)
    have sp : R.Eqv (R.ofQ (mq (3 * (N + 1) * ((eB (N + 1) + 1) ^ (n + 1) * eB (N + 1))))) ((R.ofQ (mq 3) * R.ofQ (mq (N + 1))) * Wb) :=
      R.eqv_symm (R.eqv_trans (R.mul_respects (mqmul 3 (N + 1)) (R.eqv_refl _)) (mqmul (3 * (N + 1)) _))
    have sL : R.Eqv (R.ofQ (mq (N + 1)) * (Wb * Ln)) (R.ofQ (mq (N + 1)) * (Wb * -(R.ofQ (mq 8) * η + e8 U))) :=
      R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) eLn)
    refine R.eqv_trans (R.neg_respects (R.mul_respects sp (R.eqv_refl _))) (R.eqv_trans ?_ (R.eqv_symm (R.add_respects sL
      (R.add_respects sL sL))))
    exact RE.eqv [R.ofQ (mq (N + 1)), Wb, R.ofQ (mq 8) * η + e8 U]
      (e1 := .neg (.mul (.mul (.mul (.const (mq 3)) (.var 0)) (.var 1)) (.var 2)))
      (e2 := .add (.mul (.var 0) (.mul (.var 1) (.neg (.var 2)))) (.add (.mul (.var 0) (.mul (.var 1) (.neg (.var 2))))
        (.mul (.var 0) (.mul (.var 1) (.neg (.var 2)))))) fun v => by simp only [RE.ev]; qeq
  · exact RE.eqv [l1, l3, l5, WM * Ln] (e1 := .add (.mul (.var 0) (.var 3)) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 3) (.var 0)) (.add (.mul (.var 3) (.var 1)) (.mul (.var 3) (.var 2)))) fun v => by qring

theorem mq_le_mq {a b : Nat} (h : a ≤ b) : R.Le (R.ofQ (mq a)) (R.ofQ (mq b)) :=
  R.ofQ_le (by unfold Q.Le mq ofInt; simp only []; have := Int.ofNat_le.mpr h; push_cast at this ⊢; omega)

theorem mqadd (a b : Nat) : R.Eqv (R.ofQ (mq a) + R.ofQ (mq b)) (R.ofQ (mq (a + b))) :=
  R.eqv_trans (R.eqv_symm (qofQ_add _ _)) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))

/-- **Choosing `K`**: `C(K+1)^D e^{−(K+1)/80} ≤ 1` for `K+1 = 81(j+1)(D+1)`, `j+1 ≥ C(81(D+1))^D`. -/
theorem kblock_small (C D j K : Nat) (hK : K + 1 = 81 * (j + 1) * (D + 1)) (hj : C * (81 * (D + 1)) ^ D ≤ j + 1) :
    R.Le (R.ofQ (mq (C * (K + 1) ^ D)) * eK80 K) (R.ofQ 1) := by
  have b := blockK D j K hK
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (mqmul C _)) (R.eqv_refl _)) (RE.eqv
    [R.ofQ (mq C), R.ofQ (mq ((K + 1) ^ D)), eK80 K] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qring))) (R.le_trans (R.mul_le_mul_left' (mq_nn C) b)
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le ?_)))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  have k := Int.ofNat_le.mpr hj; push_cast at k ⊢
  have e : (C : Int) * (((81 : Int) * ((D : Int) + 1)) ^ D * 1) * 1 = (C : Int) * ((81 : Int) * ((D : Int) + 1)) ^ D := by iring
  rw [e, Int.one_mul, Int.one_mul, Int.one_mul]; exact k

theorem hQP_le (n K Lw lw qX : Nat) :
    hQP n K Lw lw qX ≤ 8 ^ (n + 1) * (9 * (n + 1)) ^ (n + 1) * (9 * (n + 1)) ^ (n + 1) * hZw Lw lw qX * (K + 1) ^ (2 * (n + 1)) := by
  have h1 : 8 * (n + 1) * (K + 1) + 1 ≤ 9 * (n + 1) * (K + 1) := by
    have : 1 ≤ (n + 1) * (K + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos K)
    rw [show 9 * (n + 1) * (K + 1) = 8 * (n + 1) * (K + 1) + (n + 1) * (K + 1) by iring]; omega
  have p := Nat.pow_le_pow_left h1 (n + 1)
  unfold hQP
  calc 8 ^ (n + 1) * (8 * (n + 1) * (K + 1) + 1) ^ (n + 1) * (8 * (n + 1) * (K + 1) + 1) ^ (n + 1) * hZw Lw lw qX
      ≤ 8 ^ (n + 1) * (9 * (n + 1) * (K + 1)) ^ (n + 1) * (9 * (n + 1) * (K + 1)) ^ (n + 1) * hZw Lw lw qX :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ p) p)
    _ = _ := by rw [Nat.mul_pow, show 2 * (n + 1) = (n + 1) + (n + 1) by iring, Nat.pow_add (K + 1) (n + 1) (n + 1)]; iring

/-- The block constant. -/
abbrev hCq (n Lw lw qX : Nat) : Nat := 16 * (8 ^ (n + 1) * (9 * (n + 1)) ^ (n + 1) * (9 * (n + 1)) ^ (n + 1) * hZw Lw lw qX)

abbrev hCx (n : Nat) : Nat := 36 * cEc * (2 ^ (n + 1) * 353) + 4 * (cEc + 128 * E1) * (2 ^ (n + 1) * (1024 * E1))

/-- **The `K`-terms are `≤ 1/(16Q_P)`**. -/
theorem K_small (n K Lw lw qX j : Nat) (hK : K + 1 = 81 * (j + 1) * (2 * (n + 1) + 12 + 1))
    (hj : (hCq n Lw lw qX * hCx n) * (81 * (2 * (n + 1) + 12 + 1)) ^ (2 * (n + 1) + 12) ≤ j + 1)
    {X : R} {Cx : Nat} (hCx' : Cx ≤ hCx n) (hX : R.Le X (R.ofQ (mq (Cx * (K + 1) ^ 12)) * eK80 K)) :
    R.Le (R.ofQ (mq (16 * hQP n K Lw lw qX)) * X) (R.ofQ 1) := by
  have nat : 16 * hQP n K Lw lw qX * (Cx * (K + 1) ^ 12) ≤ (hCq n Lw lw qX * hCx n) * (K + 1) ^ (2 * (n + 1) + 12) := by
    have q := hQP_le n K Lw lw qX
    calc 16 * hQP n K Lw lw qX * (Cx * (K + 1) ^ 12)
        ≤ 16 * (8 ^ (n + 1) * (9 * (n + 1)) ^ (n + 1) * (9 * (n + 1)) ^ (n + 1) * hZw Lw lw qX * (K + 1) ^ (2 * (n + 1))) *
            (hCx n * (K + 1) ^ 12) := Nat.mul_le_mul (Nat.mul_le_mul_left _ q) (Nat.mul_le_mul_right _ hCx')
      _ = _ := by unfold hCq; generalize hCx n = X; generalize hZw Lw lw qX = Z; rw [Nat.pow_add]; iring
  refine R.le_trans (R.mul_le_mul_left' (mq_nn _) hX) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_nonneg (mq_le_mq nat)
    (eK80_nonneg K)) (kblock_small _ _ j K hK hj)))
  exact R.eqv_trans (RE.eqv [R.ofQ (mq (16 * hQP n K Lw lw qX)), R.ofQ (mq (Cx * (K + 1) ^ 12)), eK80 K]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring)
    (R.mul_respects (mqmul _ _) (R.eqv_refl _))

private theorem X1a_alg (c K n : Nat) :
    36 * (c * (K + 1) ^ 10) * (2 ^ (n + 1) * (353 * (K + 1) ^ 2)) = (36 * c * (2 ^ (n + 1) * 353)) * (K + 1) ^ 12 := by
  iring

theorem X1a_form (n K : Nat) :
    R.Le (((R.ofQ (mq 36) * R.ofQ (mq (cEc * (K + 1) ^ 10))) * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (353 * (K + 1) ^ 2)))) *
      eK80 K) (R.ofQ (mq ((36 * cEc * (2 ^ (n + 1) * 353)) * (K + 1) ^ 12)) * eK80 K) := by
  refine R.le_of_eqv (R.mul_respects (R.eqv_trans (R.mul_respects (mqmul _ _) (mqmul _ _)) (R.eqv_trans (mqmul _ _)
    (R.ofQ_eqv ?_))) (R.eqv_refl _))
  have e : 36 * (cEc * (K + 1) ^ 10) * (2 ^ (n + 1) * (353 * (K + 1) ^ 2)) = (36 * cEc * (2 ^ (n + 1) * 353)) * (K + 1) ^ 12 := by
    exact X1a_alg cEc K n
  rw [e]; exact Q.eqv_refl _

theorem X2_form (n K : Nat) :
    R.Le (((R.ofQ (mq 4) * (R.ofQ (mq (cEc * (K + 1) ^ 10)) + R.ofQ (mq (128 * E1)))) *
        (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (1024 * E1 * (K + 1) ^ 2)))) * eK80 K)
      (R.ofQ (mq ((4 * (cEc + 128 * E1) * (2 ^ (n + 1) * (1024 * E1))) * (K + 1) ^ 12)) * eK80 K) := by
  refine R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (mqadd _ _))
    (mqmul _ _)) (R.eqv_trans (R.mul_respects (mqmul _ _) (R.eqv_refl _)) (mqmul _ _)))) (mq_le_mq ?_)) (eK80_nonneg K)
  have p10 : 1 ≤ (K + 1) ^ 10 := Nat.one_le_pow _ _ (Nat.succ_pos K)
  generalize cEc = c; generalize E1 = e
  have a : c * (K + 1) ^ 10 + 128 * e ≤ (c + 128 * e) * (K + 1) ^ 10 := by
    rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ p10) _
  calc 4 * (c * (K + 1) ^ 10 + 128 * e) * (2 ^ (n + 1) * (1024 * e * (K + 1) ^ 2))
      ≤ 4 * ((c + 128 * e) * (K + 1) ^ 10) * (2 ^ (n + 1) * (1024 * e * (K + 1) ^ 2)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = (4 * (c + 128 * e) * (2 ^ (n + 1) * (1024 * e))) * (K + 1) ^ 12 := by as_aux_lemma => iring

theorem inv_le_one {a m : Nat} (h : a ≤ m + 1) : R.Le (R.ofQ (mq a) * R.ofQ (invSucc m)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    have k := Int.ofNat_le.mpr h; push_cast at k ⊢; omega))

theorem inv_le_half {a m : Nat} (h : 2 * a ≤ m + 1) : R.Le (R.ofQ (mq a) * R.ofQ (invSucc m)) (R.ofQ (invSucc 1)) :=
  R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
    have k := Int.ofNat_le.mpr h; push_cast at k ⊢; omega))

theorem rabs_sub_le {x y B : R} (h0x : R.Le (R.ofQ 0) x) (h0y : R.Le (R.ofQ 0) y) (hx : R.Le x B) (hy : R.Le y B) :
    R.Le (R.abs (x + -y)) B := by
  refine R.abs_le_of_both (R.le_trans (R.add_le_add hx (R.neg_le_neg h0y)) (R.le_of_eqv (RE.eqv [B]
    (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0)))
    fun v => by qring)) (R.le_trans (R.add_le_add hy (R.neg_le_neg h0x)) (R.le_of_eqv (RE.eqv [B]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)))

/-- `|x − y| ≤ B` for rationals in `[0, B]`, as the reals `R.ofQ |x − y|`. -/
theorem qlen_le {x y : Q} {B : Nat} (h0x : Q.Le 0 x) (h0y : Q.Le 0 y) (hx : Q.Le x (mq B)) (hy : Q.Le y (mq B)) :
    R.Le (R.ofQ (Q.abs (x - y))) (R.ofQ (mq B)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_ofQ_eqv _) (R.eqv_refl _)))) (R.le_trans (R.le_of_eqv
    (R.abs_respects (qofQ_sub x y))) (rabs_sub_le (R.ofQ_le h0x) (R.ofQ_le h0y) (R.ofQ_le hx) (R.ofQ_le hy)))

/-- `8·9·256E₁`, the constant of `8c_H`. -/
abbrev hE8 : Nat := 8 * (9 * (256 * E1))

/-- `W_max`'s constant. -/
abbrev hWb (n N : Nat) : Nat := (eB (N + 1) + 1) ^ (n + 1) * eB (N + 1)

theorem half_nn {q : Q} (h : Q.Lt 0 (q + q)) : Q.Le 0 q := by
  unfold Q.Lt at h; unfold Q.Le; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl] at h ⊢
  have hd := q.den_pos_int
  have e : q.num * (q.den : Int) + q.num * q.den = 2 * (q.num * q.den) := by iring
  push_cast at h; rw [e] at h
  have : 0 < q.num * (q.den : Int) := by omega
  rcases Int.lt_trichotomy q.num 0 with h1 | h1 | h1
  · have := Int.mul_neg_of_neg_of_pos h1 hd; omega
  · omega
  · omega

/-- **The gap**: with the parameters chosen in order, `T_side + 2ⁿ⁺¹·err + 1/(k_g+1) ≤ P(η)`. -/
theorem hardy_gap (A : Nat) {T Lw lw qX n K j J N U L kη kg : Nat} {t0 p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc (8 * K + 7)))) (hK79 : 79 ≤ K)
    (ha : Q.Le (mq (4 * (Cbd 3 + 1) * (T + 1))) (t0 + -invSucc lw)) (ha1 : Q.Le 1 (t0 + -invSucc lw))
    (hTa : Q.Le (mq T) (t0 + -invSucc lw)) (hbN : Q.Le (t0 + invSucc lw) (mq (N + 1))) (hTN : T ≤ N + 1)
    (hEb : Q.Le (invSucc (hEp K - 1) * ((t0 + invSucc lw) * (t0 + invSucc lw))) (invSucc 1))
    (hn : 8 * hZw Lw lw qX * (eB T * (2 * bH0 + 1) * (2 * T)) ≤ 2 ^ (n + 1))
    (hKj : K + 1 = 81 * (j + 1) * (2 * (n + 1) + 12 + 1))
    (hj : (hCq n Lw lw qX * hCx n) * (81 * (2 * (n + 1) + 12 + 1)) ^ (2 * (n + 1) + 12) ≤ j + 1)
    (hN : N + 1 = (hEp K - 1 + 1) * J)
    (hJ : 16 * hQP n K Lw lw qX * (36 * (128 * E1) * (2 ^ (n + 1) * (353 * (K + 1) ^ 2))) ≤ J + 1)
    (hU : U + 1 = 1 + 4 * (L + 1))
    (hL3 : 16 * hQP n K Lw lw qX * (2 ^ (n + 1) * (256 * eB (1 * (N + 1)) * eB (N + 1) * bHD A (8 * K + 7) * (N + 1))) ≤ L + 1 + 1)
    (hLe8 : hE8 * ((2 * Lw + 2) * (qX + 1)) ≤ L + 1 + 1)
    (hLA : 2 * (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N) * hE8) ≤ L + 1 + 1)
    (hη : 2 * (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N) * 32) ≤ kη + 1)
    (hkg : 16 * hQP n K Lw lw qX ≤ kg + 1) :
    R.Le (Tbd A (8 * K + 7) (hEp K - 1) N U K 1 (invSucc (hXi K)) (p + -invSucc K) n + R.ofQ (invSucc kg))
      (Pbd (hEp K - 1) N U T qX (hH n K) (hα p K) (t0 + -invSucc lw) (t0 + invSucc lw) (invSucc (2 * Lw + 1)) n
        (R.ofQ (mq 4 * invSucc kη))) := by
  have hQ := hQP_pos n K Lw lw qX
  have hPl := P_low n K Lw lw qX ha1
  have hP0 := hP_nonneg n K Lw lw qX (t0 + -invSucc lw)
  have P16 : ∀ X : R, R.Le (R.ofQ (mq (16 * hQP n K Lw lw qX)) * X) (R.ofQ 1) →
      R.Le X (R.ofQ (invSucc 15) * hP n K Lw lw qX (t0 + -invSucc lw)) := fun X h => small_of hQ hPl h
  have w8 : R.Le (R.ofQ (invSucc 15) * hP n K Lw lw qX (t0 + -invSucc lw)) (R.ofQ (invSucc 7) * hP n K Lw lw qX (t0 + -invSucc lw)) :=
    R.mul_le_mul_nonneg (R.ofQ_le (by decide)) hP0
  obtain ⟨hp1, hp2⟩ := p_bounds hp
  obtain ⟨_, _, _, _, hy1⟩ := strip_par hp
  have f0 := hfam_par hp1 hp2 (n := n) hK79 (0 : Int) (by rw [Int.sub_zero]; exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
    (by rw [Int.sub_zero]; exact Int.natCast_nonneg _)
  have hβ1 : Q.Le (Q.abs (bJ (hα p K) (hH n K) 0)) 1 := Q.le_trans f0.1 (by decide)
  have hβ0 : Q.Le 0 (bJ (hα p K) (hH n K) 0) := half_nn f0.2.1
  have hy2 : Q.Le (p + -invSucc K) 2 := Q.le_trans (q_sub_le (invSucc_nonneg K)) hp2
  have a0 : Q.Le 0 (t0 + -invSucc lw) := Q.le_trans (by decide) ha1
  -- the truncation error `8c_H`
  have e8b := e8_le U L hU
  have he8c : R.Le (e8 U) (R.ofQ (invSucc (2 * Lw + 1)) * R.ofQ (invSucc qX)) := by
    refine R.le_trans e8b (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))))
    unfold hE8 at hLe8; generalize E1 = e at hLe8 ⊢
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
    simp only [Int.mul_one, Int.one_mul]
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr (by rw [Nat.one_mul]; exact hLe8)
  have he81 : R.Le (e8 U) (R.ofQ 1) := R.le_trans he8c (R.le_trans (rmul_le2 (R.ofQ_le (invSucc_le_one _))
    (R.ofQ_le (invSucc_le_one _)) (R.ofQ_le (by decide)) (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide)))
  -- the five positivity terms
  have A4 := A4_ge n K Lw lw qX (hEp K - 1) U hβ0 a0 hEb he8c
  have A2 := A2_ge n K Lw lw qX U T ha hβ1 he81 hn
  have qT0 : Q.Le 0 (mq T) := ofInt_nonneg _
  have qN0 : Q.Le 0 (mq (N + 1)) := ofInt_nonneg _
  have qTN : Q.Le (mq T) (mq (N + 1)) := by unfold Q.Le mq ofInt; simp only []; have := Int.ofNat_le.mpr hTN; push_cast at this ⊢
                                            rw [Int.mul_one, Int.mul_one]; exact this
  have b0 : Q.Le 0 (t0 + invSucc lw) := Q.le_trans a0 (Q.le_trans (q_sub_le (invSucc_nonneg lw))
    (Q.le_add_of_nonneg_right (invSucc_nonneg lw)))
  have aN : Q.Le (t0 + -invSucc lw) (mq (N + 1)) := Q.le_trans (Q.le_trans (q_sub_le (invSucc_nonneg lw))
    (Q.le_add_of_nonneg_right (invSucc_nonneg lw))) hbN
  have l1e : Q.Eqv (-(mq T) - -(mq (N + 1))) (mq (N + 1) - mq T) := by
    unfold Q.Eqv mq ofInt; simp only [sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring
  have l1 : R.Le (R.ofQ (Q.abs (-(mq T) - -(mq (N + 1))))) (R.ofQ (mq (N + 1))) :=
    R.le_trans (R.le_of_eqv (R.ofQ_eqv (Q.abs_respects l1e))) (qlen_le qN0 qT0 (Q.le_refl _) qTN)
  have l3 : R.Le (R.ofQ (Q.abs ((t0 + -invSucc lw) - mq T))) (R.ofQ (mq (N + 1))) := qlen_le a0 qT0 aN qTN
  have l5 : R.Le (R.ofQ (Q.abs (mq (N + 1) - (t0 + invSucc lw)))) (R.ofQ (mq (N + 1))) := qlen_le qN0 b0 (Q.le_refl _) hbN
  -- the grid tolerance and the truncation error against `P`
  have hsm : R.Le (R.ofQ (mq (3 * (N + 1) * hWb n N)) * (R.ofQ (mq 8) * R.ofQ (mq 4 * invSucc kη) + e8 U))
      (R.ofQ (invSucc 7) * hP n K Lw lw qX (t0 + -invSucc lw)) := by
    refine R.le_trans (P16 _ ?_) w8
    have t1 : R.Le (R.ofQ (mq (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N))) * (R.ofQ (mq 8) * R.ofQ (mq 4 * invSucc kη)))
        (R.ofQ (invSucc 1)) := by
      refine R.le_trans (R.le_of_eqv ?_) (inv_le_half hη)
      refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mulE _ _)))) ?_
      refine R.eqv_trans (RE.eqv [R.ofQ (mq (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N))), R.ofQ (invSucc kη)]
        (e1 := .mul (.var 0) (.mul (.const (mq 8)) (.mul (.const (mq 4)) (.var 1))))
        (e2 := .mul (.mul (.var 0) (.const (mq 32))) (.var 1)) fun v => by simp only [RE.ev]; qeq) ?_
      exact R.mul_respects (mqmul _ 32) (R.eqv_refl _)
    have t2 : R.Le (R.ofQ (mq (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N))) * e8 U) (R.ofQ (invSucc 1)) := by
      refine R.le_trans (R.mul_le_mul_left' (mq_nn _) e8b) (R.le_trans (R.le_of_eqv ?_) (inv_le_half hLA))
      exact R.eqv_trans (RE.eqv [R.ofQ (mq (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N))), R.ofQ (mq hE8), R.ofQ (invSucc (L + 1))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring)
        (R.mul_respects (mqmul _ _) (R.eqv_refl _))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add t1 t2) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 1)) (.const (invSucc 1))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide)))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) ?_
    exact R.eqv_trans (RE.eqv [R.ofQ (mq (16 * hQP n K Lw lw qX)), R.ofQ (mq (3 * (N + 1) * hWb n N)),
        R.ofQ (mq 8) * R.ofQ (mq 4 * invSucc kη), e8 U]
      (e1 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 3))) fun v => by qring)
      (R.add_respects (R.mul_respects (mqmul _ _) (R.eqv_refl _)) (R.mul_respects (mqmul _ _) (R.eqv_refl _)))
  have hη0 : R.Le (R.ofQ 0) (R.ofQ (mq 4 * invSucc kη)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have A135 := A135_ge (h := hH n K) (invSucc_nonneg _) (invSucc_le_one _) hβ1 n N U hη0 (R.ofQ_le (abs_nonneg _)) l1
    (R.ofQ_le (abs_nonneg _)) l3 (R.ofQ_le (abs_nonneg _)) l5 hsm
  -- the transform terms against `P`
  have inv16 : ∀ {Y m : Nat}, 16 * hQP n K Lw lw qX * Y ≤ m + 1 →
      R.Le (R.ofQ (mq Y) * R.ofQ (invSucc m)) (R.ofQ (invSucc 15) * hP n K Lw lw qX (t0 + -invSucc lw)) := fun {Y m} h =>
    P16 _ (R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.ofQ (mq (16 * hQP n K Lw lw qX)), R.ofQ (mq Y), R.ofQ (invSucc m)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring)
      (R.mul_respects (mqmul _ _) (R.eqv_refl _)))) (inv_le_one h))
  have X1a := P16 _ (K_small n K Lw lw qX j hKj hj (Cx := 36 * cEc * (2 ^ (n + 1) * 353)) (Nat.le_add_right _ _)
    (R.le_trans (X1a_le A n K) (X1a_form n K)))
  have X1b : R.Le (R.ofQ (mq 36) * (gw8 (hEp K - 1) N * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A (8 * K + 7))))))
      (R.ofQ (invSucc 15) * hP n K Lw lw qX (t0 + -invSucc lw)) := by
    refine R.le_trans (X1b_le A n K (hEp K - 1) J N hN) (R.le_trans (R.le_of_eqv ?_) (inv16 hJ))
    exact R.mul_respects (R.eqv_trans (R.mul_respects (mqmul _ _) (mqmul _ _)) (mqmul _ _)) (R.eqv_refl _)
  have X1 : R.Le (R.ofQ (mq 36) * ((R.exp (-R.ofQ (cXi (hEp K - 1) (invSucc (hXi K)))) * cE (hEp K - 1) + gw8 (hEp K - 1) N) *
      (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A (8 * K + 7))))))
      (R.ofQ (invSucc 7) * hP n K Lw lw qX (t0 + -invSucc lw)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add X1a X1b) (R.le_of_eqv ?_))
    · exact RE.eqv [R.exp (-R.ofQ (cXi (hEp K - 1) (invSucc (hXi K)))) * cE (hEp K - 1), gw8 (hEp K - 1) N,
        R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A (8 * K + 7)))]
        (e1 := .mul (.const (mq 36)) (.mul (.add (.var 0) (.var 1)) (.var 2)))
        (e2 := .add (.mul (.const (mq 36)) (.mul (.var 0) (.var 2))) (.mul (.const (mq 36)) (.mul (.var 1) (.var 2))))
        fun v => by simp only [RE.ev]; qeq
    · exact RE.eqv [hP n K Lw lw qX (t0 + -invSucc lw)] (e1 := .add (.mul (.const (invSucc 15)) (.var 0)) (.mul (.const (invSucc 15)) (.var 0)))
        (e2 := .mul (.const (invSucc 7)) (.var 0)) fun v => by simp only [RE.ev]; qeq
  have X2 := R.le_trans (P16 _ (K_small n K Lw lw qX j hKj hj (Cx := 4 * (cEc + 128 * E1) * (2 ^ (n + 1) * (1024 * E1)))
    (Nat.le_add_left _ _) (R.le_trans (X2_le n K (hEp K - 1) J N hN rfl) (X2_form n K)))) w8
  have X3 := R.le_trans (R.le_trans (X3_le A n K N U L hU hy1 hy2) (R.le_trans (R.le_of_eqv (R.mul_respects (mqmul _ _) (R.eqv_refl _)))
    (inv16 hL3))) w8
  have G := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc kg)] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0))
    fun v => by simp only [RE.ev]; qeq)) (inv16 (Y := 1) (by rw [Nat.mul_one]; exact hkg))) w8
  exact budget hP0 A4 A2 A135 X1 X2 X3 G

end Cx

end TDLean.Constructive

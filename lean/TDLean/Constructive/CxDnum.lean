/-
  TDLean.Constructive.CxDnum -- **D33 (Selberg): summing the dyadic series**.

  * `Σ_{j≤J} 1/x_j + 1/x_J = 2/x_0` for `x_j = (N₀+1)2^j` (`Cx.dyad_geo`).
  * **`Σ_{j≤J}(c/x_j²)T_j ≤ c(2/x_0)(U + V)`** whenever `T_j ≤ x_jU + V` (`Cx.dyad_sum`).
  * Each ε-weighted bound splits as **`thR_e ≤ (e+1)·U + V`** for `ℓc ≤ 0` and `|S(ε)| ≤ S_b` (`Cx.thR_split`):
    `U = 2(e^{−ℓc/2}|S(0)| + Σ|w|e^{ℓ/2} + 320e^{−ℓc/2}S_b + 4(4S+8)Σ|w|)`, `V` the `ε`-free errors.
  * Hence **`Re∫_{−S}^{S}|k|² ≤ 2(H²·blkR + 64e·(2/x₀)(U + V))`** (`Cx.D_num`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDmol
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem sumR_add4 (F G : Nat → Nat → Nat → Nat → R) (N : Nat) :
    R.Eqv (R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d => F a b c d + G a b c d) N) N) N) N)
      (R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d => F a b c d) N) N) N) N +
        R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d => G a b c d) N) N) N) N) :=
  R.eqv_trans (R.sumR_congr fun a _ => R.eqv_trans (R.sumR_congr fun b _ => R.eqv_trans (R.sumR_congr fun c _ =>
    R.sumR_add _ _ N) (R.sumR_add _ _ N)) (R.sumR_add _ _ N)) (R.sumR_add _ _ N)

theorem sumR_le4 {F G : Nat → Nat → Nat → Nat → R} (N : Nat)
    (h : ∀ a b c d, a ≤ N → b ≤ N → c ≤ N → d ≤ N → R.Le (F a b c d) (G a b c d)) :
    R.Le (R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d => F a b c d) N) N) N) N)
      (R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d => G a b c d) N) N) N) N) :=
  R.sumR_le fun a ha => R.sumR_le fun b hb => R.sumR_le fun c hc => R.sumR_le fun d hd => h a b c d ha hb hc hd

theorem inv_half_eqv {a b : Nat} (h : a + 1 = 2 * (b + 1)) : Q.Eqv (invSucc a + invSucc a) (invSucc b) := by
  obtain rfl : a = 2 * b + 1 := by omega
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

theorem inv_sq_mul (P : Nat) : Q.Eqv (invSucc (P * P + 2 * P) * mq (P + 1)) (invSucc P) := by
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem invsq_le (P : Nat) : Q.Le (invSucc (P * P + 2 * P)) (invSucc P) := by
  unfold Q.Le invSucc; push_cast
  have := Int.mul_nonneg (Int.natCast_nonneg P) (Int.natCast_nonneg P)
  omega

/-- **`Σ_{j≤J} 1/x_j + 1/x_J = 2/x_0`.** -/
theorem dyad_geo (N0 : Nat) : ∀ J, R.Eqv (R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j))) J + R.ofQ (invSucc (Pmd N0 J)))
    (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0)))
  | 0 => RE.eqv [R.ofQ (invSucc (Pmd N0 0))] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun _ => by
      simp only [RE.ev]; qeqA
  | J + 1 => by
    have ih := dyad_geo N0 J
    have e := R.eqv_trans R.ofQ_add (R.ofQ_eqv (inv_half_eqv (Pmd_succ N0 J)))
    refine R.eqv_trans ?_ ih
    show R.Eqv (R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j))) J + R.ofQ (invSucc (Pmd N0 (J + 1))) +
      R.ofQ (invSucc (Pmd N0 (J + 1)))) _
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) e)
    exact RE.eqv [R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j))) J, R.ofQ (invSucc (Pmd N0 (J + 1)))]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 1)) (e2 := .add (.var 0) (.add (.var 1) (.var 1))) fun _ => by
        simp only [RE.ev]; qeqA

/-- **`Σ_{j≤J}(c/x_j²)T_j ≤ c(2/x_0)(U + V)`** for `T_j ≤ x_jU + V`. -/
theorem dyad_sum (N0 J : Nat) {c U V : R} (hc : R.Le (R.ofQ 0) c) (hU : R.Le (R.ofQ 0) U) (hV : R.Le (R.ofQ 0) V)
    (T : Nat → R) (hT : ∀ j, j ≤ J → R.Le (T j) (R.ofQ (mq (Pmd N0 j + 1)) * U + V)) :
    R.Le (R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (c * T j)) J)
      (c * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0))) * (U + V)) := by
  have step : ∀ j, j ≤ J → R.Le (R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (c * T j))
      (c * (U + V) * R.ofQ (invSucc (Pmd N0 j))) := fun j hj => by
    generalize hP : Pmd N0 j = P
    have hTj := hT j hj
    rw [hP] at hTj
    have i0 := R.ofQ_le (invSucc_nonneg (P * P + 2 * P))
    have e1 := R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (inv_sq_mul P))
    have l1 := R.ofQ_le (invsq_le P)
    refine R.le_trans (R.mul_le_mul_left' i0 (R.mul_le_mul_left' hc hTj)) ?_
    have h2 : R.Le (R.ofQ (invSucc (P * P + 2 * P)) * V) (R.ofQ (invSucc P) * V) := R.mul_le_mul_nonneg l1 hV
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hc (R.add_le_add (R.le_of_eqv
      (R.mul_respects e1 (R.eqv_refl U))) h2)) (R.le_of_eqv ?_))
    · exact RE.eqv [R.ofQ (invSucc (P * P + 2 * P)), c, R.ofQ (mq (P + 1)), U, V]
        (e1 := .mul (.var 0) (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.var 4))))
        (e2 := .mul (.var 1) (.add (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.mul (.var 0) (.var 4)))) fun _ => by
          simp only [RE.ev]; qeqA
    · exact RE.eqv [c, R.ofQ (invSucc P), U, V] (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3))))
        (e2 := .mul (.mul (.var 0) (.add (.var 2) (.var 3))) (.var 1)) fun _ => by simp only [RE.ev]; qeqA
  have hcUV := R.mul_nonneg hc (R.add_nonneg' hU hV)
  refine R.le_trans (R.sumR_le step) (R.le_trans (R.le_of_eqv (R.sumR_smul _ _ J)) ?_)
  have g := dyad_geo N0 J
  have hiJ := R.ofQ_le (invSucc_nonneg (Pmd N0 J))
  refine R.le_trans (R.mul_le_mul_left' hcUV (R.le_trans (R.le_of_eqv (RE.eqv [R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j))) J]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add (R.le_refl _)
      hiJ) (R.le_of_eqv g)))) (R.le_of_eqv ?_)
  exact RE.eqv [c, U, V, R.ofQ (invSucc (Pmd N0 0))]
    (e1 := .mul (.mul (.var 0) (.add (.var 1) (.var 2))) (.mul (.const (mq 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.mul (.const (mq 2)) (.var 3))) (.add (.var 1) (.var 2))) fun _ => by simp only [RE.ev]; qeqA

theorem mq_amul (a b c : Nat) : R.Eqv (R.ofQ (mq (a + b * c))) (R.ofQ (mq a) + R.ofQ (mq b) * R.ofQ (mq c)) :=
  RE.eqv [] (e1 := .const (mq (a + b * c))) (e2 := .add (.const (mq a)) (.mul (.const (mq b)) (.const (mq c)))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem EPP_nonneg (e S0 S Rb N1 a b a' b' : Nat) : R.Le (R.ofQ 0) (EPP e S0 S Rb N1 a b a' b') := by
  have hi := R.ofQ_le (invSucc_nonneg (RpP a b a' b' N1 - 1))
  have ha := R.ofQ_le (Q.abs_nonneg (mq S0 - mq 0))
  have t1 := R.mul_nonneg (R.mul_nonneg (R.exp_nonneg (R.ofQ (mq (2 * Rb)))) hi) ha
  have t2 := R.mul_nonneg (R.mul_nonneg (mq_nn ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1))))
    (R.add_nonneg' (mq_nn 8) (R.mul_nonneg (mq_nn 8) ha)))
    (R.mul_nonneg (mq_nn 12) (R.mul_self_nonneg (R.ofQ 1 + R.lnat N1)))
  exact R.add_nonneg' (R.add_nonneg' (R.add_nonneg' t1 t1) t2) (mq_nn _)

theorem add_mq_step (X : R) {A B m c : Nat} (h : A ≤ B + m * c) :
    R.Le (X + R.ofQ (mq A)) (X + R.ofQ (mq B) + R.ofQ (mq m) * R.ofQ (mq c)) := by
  refine R.le_trans (R.add_le_add (R.le_refl X) (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h)))
    (R.le_of_eqv (mq_amul _ _ _)))) (R.le_of_eqv ?_)
  exact RE.eqv [X, R.ofQ (mq B), R.ofQ (mq m), R.ofQ (mq c)] (e1 := .add (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) fun _ => by simp only [RE.ev]; qeqA

/-- The part of `thR` proportional to `e + 1`. -/
abbrev thU (Bk ℓc : R) (η : Q) (N S : Nat) (Sb : R) : R :=
  R.ofQ (mq 2) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N) +
    R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      R.abs (wQ η N a b a' b') * R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N +
    R.exp (-(R.ofQ (invSucc 1) * ℓc)) * Sb * R.ofQ (mq 320) +
    R.ofQ (mq (4 * (4 * S + 8))) * R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      R.abs (wQ η N a b a' b')) N) N) N) N)

/-- The part of `thR` independent of `e`. -/
abbrev thV (Bk : R) (η : Q) (N N1 S0 S Rb : Nat) : R :=
  R.ofQ (mq 2) * (Bk * Bk * R.ofQ (Q.abs (mq S0 - mq 0))) +
    R.ofQ (mq 2) * R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      R.abs (wQ η N a b a' b') * EPP 0 S0 S Rb N1 a b a' b') N) N) N) N

/-- **`thR_e ≤ (e+1)U + V`** for `ℓc ≤ 0` and `|S(ε)| ≤ S_b`. -/
theorem thR_split (e : Nat) (Bk ℓc : R) (η : Q) (N N1 S0 S Rb : Nat) (hℓ : R.Le ℓc (R.ofQ 0)) {Sb : R}
    (hSb : R.Le (R.abs (Seps (invSucc e) η N)) Sb) :
    R.Le (thR e Bk ℓc η N N1 S0 S Rb) (R.ofQ (mq (e + 1)) * thU Bk ℓc η N S Sb + thV Bk η N N1 S0 S Rb) := by
  -- the S(ε) term
  have hE : R.Le (R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc)) (R.exp (-(R.ofQ (invSucc 1) * ℓc))) := by
    refine R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [ℓc] (e1 := .mul (.const (hqe e + -invSucc 1)) (.var 0))
      (e2 := .add (.mul (.const (hqe e)) (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun _ => by
        simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (hqe_nn e)) hℓ)
          (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (hqe e)) (.const 0)) (e2 := .const 0) fun _ => by
            simp only [RE.ev]; qeqA))) (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 1) * ℓc]
              (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun _ => by simp only [RE.ev]; qeqA))))
  have hK : R.Le (R.ofQ (mq (32 * Kpf e))) (R.ofQ (mq (e + 1)) * R.ofQ (mq 320)) :=
    R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (show 32 * Kpf e ≤ (e + 1) * 320 by unfold Kpf; omega))))
      (R.le_of_eqv (R.eqv_symm (mq_mulR _ _)))
  have hSb0 : R.Le (R.ofQ 0) Sb := R.le_trans (R.abs_nonneg _) hSb
  have t1 : R.Le (R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc) * R.abs (Seps (invSucc e) η N) * R.ofQ (mq (32 * Kpf e)))
      (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * Sb * R.ofQ (mq 320))) := by
    refine R.le_trans (rmul_le2 (rmul_le2 hE hSb (R.exp_nonneg _) (R.abs_nonneg _)) hK
      (R.mul_nonneg (R.exp_nonneg _) hSb0) (mq_nn _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.exp (-(R.ofQ (invSucc 1) * ℓc)), Sb, R.ofQ (mq (e + 1)), R.ofQ (mq 320)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.var 2) (.mul (.mul (.var 0) (.var 1)) (.var 3))) fun _ => by simp only [RE.ev]; qeqA
  -- the pair errors
  have t2 : R.Le (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
        R.abs (wQ η N a b a' b') * EPP e S0 S Rb N1 a b a' b') N) N) N) N)
      (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
        R.abs (wQ η N a b a' b') * EPP 0 S0 S Rb N1 a b a' b') N) N) N) N +
       R.ofQ (mq (e + 1)) * (R.ofQ (mq (4 * (4 * S + 8))) * R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' =>
         R.sumR (fun b' => R.abs (wQ η N a b a' b')) N) N) N) N)) := by
    have hpt : ∀ a b a' b', R.Le (EPP e S0 S Rb N1 a b a' b')
        (EPP 0 S0 S Rb N1 a b a' b' + R.ofQ (mq (e + 1)) * R.ofQ (mq (4 * (4 * S + 8)))) := fun a b a' b' => by
      have hn : (4 * S + 8) * Kpf e ≤ (4 * S + 8) * Kpf 0 + (e + 1) * (4 * (4 * S + 8)) := by
        have h1 : (4 * S + 8) * Kpf e = (4 * S + 8) * 10 + e * (4 * (4 * S + 8)) := by unfold Kpf; iring
        have h2 : (4 * S + 8) * Kpf 0 = (4 * S + 8) * 10 := by unfold Kpf; iring
        have h3 : (e + 1) * (4 * (4 * S + 8)) = e * (4 * (4 * S + 8)) + 4 * (4 * S + 8) := by iring
        omega
      exact add_mq_step _ hn
    refine R.le_trans (sumR_le4 N fun a b a' b' _ _ _ _ => R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (hpt a b a' b'))
      (R.le_of_eqv (RE.eqv [R.abs (wQ η N a b a' b'), EPP 0 S0 S Rb N1 a b a' b', R.ofQ (mq (e + 1)),
        R.ofQ (mq (4 * (4 * S + 8)))] (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
        (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.var 0))) fun _ => by simp only [RE.ev]; qeqA)))
      (R.le_of_eqv (R.eqv_trans (sumR_add4 _ _ N) (R.add_respects (R.eqv_refl _) ?_)))
    have hs := sumR_smul4 (R.ofQ (mq (e + 1)) * R.ofQ (mq (4 * (4 * S + 8)))) (fun a b a' b' => R.abs (wQ η N a b a' b')) N
    refine R.eqv_trans hs ?_
    exact RE.eqv [R.ofQ (mq (e + 1)), R.ofQ (mq (4 * (4 * S + 8))), R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' =>
      R.sumR (fun b' => R.abs (wQ η N a b a' b')) N) N) N) N] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by simp only [RE.ev]; qeqA
  -- assemble
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (mq_nn 2) (R.add_le_add (R.add_le_add (R.le_refl _) t1) t2)))
    (R.le_of_eqv ?_)
  unfold thU thV
  generalize R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N) = E0
  generalize R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      R.abs (wQ η N a b a' b') * R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N = W1
  generalize R.exp (-(R.ofQ (invSucc 1) * ℓc)) * Sb * R.ofQ (mq 320) = Z
  generalize R.ofQ (mq (4 * (4 * S + 8))) * R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      R.abs (wQ η N a b a' b')) N) N) N) N = W0
  generalize R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      R.abs (wQ η N a b a' b') * EPP 0 S0 S Rb N1 a b a' b') N) N) N) N = P0
  generalize Bk * Bk * R.ofQ (Q.abs (mq S0 - mq 0)) = B2
  exact RE.eqv [R.ofQ (mq (e + 1)), E0, W1, Z, W0, P0, B2]
    (e1 := .add (.mul (.const (mq 2)) (.var 6)) (.mul (.const (mq 2)) (.add (.add (.mul (.var 0) (.add (.var 1) (.var 2)))
      (.mul (.var 0) (.var 3))) (.add (.var 5) (.mul (.var 0) (.var 4))))))
    (e2 := .add (.mul (.var 0) (.mul (.const (mq 2)) (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4))))
      (.add (.mul (.const (mq 2)) (.var 6)) (.mul (.const (mq 2)) (.var 5)))) fun _ => by simp only [RE.ev]; qeqA

theorem thU_nonneg (Bk ℓc : R) (η : Q) (N S : Nat) {Sb : R} (hSb : R.Le (R.ofQ 0) Sb) :
    R.Le (R.ofQ 0) (thU Bk ℓc η N S Sb) := by
  have w0 : R.Le (R.ofQ 0) (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      R.abs (wQ η N a b a' b')) N) N) N) N) :=
    sumR_nonneg' (fun a => sumR_nonneg' (fun b => sumR_nonneg' (fun a' => sumR_nonneg' (fun b' => R.abs_nonneg _) N) N) N) N
  have w1 : R.Le (R.ofQ 0) (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      R.abs (wQ η N a b a' b') * R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N) :=
    sumR_nonneg' (fun a => sumR_nonneg' (fun b => sumR_nonneg' (fun a' => sumR_nonneg' (fun b' =>
      R.mul_nonneg (R.abs_nonneg _) (R.exp_nonneg _)) N) N) N) N
  exact R.mul_nonneg (mq_nn 2) (R.add_nonneg' (R.add_nonneg' (R.add_nonneg' (R.mul_nonneg (R.exp_nonneg _) (R.abs_nonneg _)) w1)
    (R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _) hSb) (mq_nn _))) (R.mul_nonneg (mq_nn _) w0))

theorem thV_nonneg (Bk : R) (η : Q) (N N1 S0 S Rb : Nat) : R.Le (R.ofQ 0) (thV Bk η N N1 S0 S Rb) :=
  R.add_nonneg' (R.mul_nonneg (mq_nn 2) (R.mul_nonneg (R.mul_self_nonneg Bk) (R.ofQ_le (Q.abs_nonneg _))))
    (R.mul_nonneg (mq_nn 2) (sumR_nonneg' (fun a => sumR_nonneg' (fun b => sumR_nonneg' (fun a' => sumR_nonneg' (fun b' =>
      R.mul_nonneg (R.abs_nonneg _) (EPP_nonneg _ _ _ _ _ _ _ _ _)) N) N) N) N))

section Dn
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hH hm hA hy1 in
/-- **`∫_{−S}^{S}|k|²` with the dyadic series summed**: `≤ 2(H²·blkR + 64e·(2/x₀)(U + V))`. -/
theorem D_num (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq' : Q.Le (Q.abs (-yq)) y1) (η : Q) (N N1 : Nat) {Rb Cb : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb)))
    (hcB : ∀ a b, R.Le (R.abs (cMol (betaM η N) a b)) (R.ofQ (mq Cb)))
    (N0 J S0 L : Nat) (hN0 : 1 ≤ N0) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0K : S0 < 4 * (L + 1))
    (hSKA : 4 * (L + 1) + Rb ≤ A') (hS02 : 2 * Rb ≤ S0) (hS7 : 7 * Rb + 5 ≤ 4 * (L + 1)) {MA : Nat}
    (hSMA : 4 * (L + 1) + (Rb + 1) ≤ MA) (hMA : MA ≤ A)
    {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq))) (hℓc0 : R.Le ℓc (R.ofQ 0))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq))))
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1)
    (hbl : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N →
      R.Le (R.ofQ (mq (Pmd N0 0 + 1)) + ellPP ℓc a b a' b') (R.ofQ 0)) {Bk Sb : R}
    (hBkp : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hBkn : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f (-yq) (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos (-yq) (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hSb : ∀ j, j ≤ J → R.Le (R.abs (Seps (invSucc (Pmd N0 j)) η N)) Sb)
    (hq : Q) (hbS : Q.Le (Q.abs hq) (mq (Pmd N0 (J + 1) + 1))) {M : Nat} (hSM : Pmd N0 (J + 1) + 1 ≤ M) {ωk : Nat → Nat}
    (hkk : UCI (fun u => kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u *
      conj (kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u)) M ωk) :
    R.Le (intI _ hkk (negmq_abs_le' hSM) (mq_abs_le' hSM)).re
      (R.ofQ (mq 2) * (R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * blkR Bk ℓc η N N1 Rb 0 (mq (Pmd N0 0 + 1)) +
        R.ofQ (mq 64 * mq eN1) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0))) *
          (thU Bk ℓc η N (4 * (L + 1)) Sb + thV Bk η N N1 S0 (4 * (L + 1)) Rb))) := by
  have D := D_mol A hy0 hcos hy hH hm hA hy1 yq hyq hyq' η N N1 hθ hcB N0 J S0 L hN0 hS0 hS0K hSKA hS02 hS7 hSMA hMA
    hℓc hcy hsy hℓb hℓ0 hRp hbl hBkp hBkn hq hbS hSM hkk
  have hSb0 : R.Le (R.ofQ 0) Sb := R.le_trans (R.abs_nonneg _) (hSb 0 (Nat.zero_le _))
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 64 * mq eN1)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
  have S := dyad_sum N0 J hc (thU_nonneg Bk ℓc η N (4 * (L + 1)) hSb0) (thV_nonneg Bk η N N1 S0 (4 * (L + 1)) Rb)
    (fun j => thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)
    (fun j hj => thR_split (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb hℓc0 (hSb j hj))
  have c3 := R.add_le_add (R.add_le_add (R.le_refl (R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * blkR Bk ℓc η N N1 Rb 0 (mq (Pmd N0 0 + 1)))) S)
    (R.add_le_add (R.le_refl (R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * blkR Bk ℓc η N N1 Rb 0 (mq (Pmd N0 0 + 1)))) S)
  refine R.le_trans D (R.le_trans c3 (R.le_of_eqv ?_))
  generalize R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
    blkR Bk ℓc η N N1 Rb 0 (mq (Pmd N0 0 + 1)) = X
  generalize R.ofQ (mq 64 * mq eN1) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0))) *
    (thU Bk ℓc η N (4 * (L + 1)) Sb + thV Bk η N N1 S0 (4 * (L + 1)) Rb) = Y
  exact RE.eqv [X, Y] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
    (e2 := .mul (.const (mq 2)) (.add (.var 0) (.var 1))) fun _ => by simp only [RE.ev]; qeqA

end Dn

end Cx

end TDLean.Constructive

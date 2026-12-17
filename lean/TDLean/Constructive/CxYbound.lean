/-
  TDLean.Constructive.CxYbound -- **A6b (Selberg): `|Y_ρ| ≪ B_ρ η · W_ρ`**.

  From the decomposition (W484) and Lemma 13 (W483) applied to both inner sums:
  **`|Ŷ_ρ| ≤ 64B_ρη·(e^{2η log(N+1)}C₁₃)²·W_ρ`** (`Yhat_le`), `W_ρ = Σ_{d,d₁ S-smooth, ρ∣dd₁} |α(d)||α(d₁)|d^{−w₀}d₁^{−1}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRhoDec
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `W_ρ = Σ_{d,d₁ ≤ N+1 S-smooth, ρ ∣ dd₁} |α(d)||α(d₁)| d^{−w₀} d₁^{−1}`. -/
def Wρ (ρ : Nat) (w0 : Q) (N : Nat) : R :=
  R.sumR (fun d => R.sumR (fun c => if smB (Sρ ρ) (d + 1) ∧ smB (Sρ ρ) (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
    then (R.abs (alR (d + 1)) * R.rpowNeg (R.ofQ w0) d) * (R.abs (alR (c + 1)) * R.rpowNeg (R.ofQ 1) c) else R.ofQ 0) N) N

theorem alTarget_congr (S : Nat → Bool) {w w' : Q} (h : Q.Eqv w w') (η : Q) (N E : Nat) :
    R.Eqv (alTarget S w η N E) (alTarget S w' η N E) := by
  unfold alTarget; rw [rs_eq_sumR, rs_eq_sumR]
  exact R.sumR_congr fun d _ => R.mul_respects (R.mul_respects (R.eqv_refl _)
    (R.exp_respects (R.neg_respects (R.mul_respects (R.ofQ_eqv h) (R.eqv_refl _))))) (R.eqv_refl _)

theorem ℓY_le (η : Q) (hη : Q.Le 0 η) (N E : Nat) : R.Le (R.ofQ 2 * ℓY η N E) (R.ofQ 2 * (R.ofQ η * R.lnat N)) := by
  refine R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.mul_le_mul_left' (R.ofQ_le hη) ?_)
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_neg (R.lnat_nonneg E)) (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)))) (R.le_of_eqv (RE.eqv [R.lnat N]
      (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA))

theorem abs_sumR_le (f : Nat → R) : ∀ n, R.Le (R.abs (R.sumR f n)) (R.sumR (fun i => R.abs (f i)) n)
  | 0 => R.le_refl _
  | n + 1 => R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_sumR_le f n) (R.le_refl _))

/-- The Lemma 13 constant. -/
abbrev C13q : Q := mq (4608 * etaB 0 2 + 384)

/-- **`|T_{w₀}(d)| ≤ λ e^{2η log(N+1)} C₁₃`.** -/
theorem T_le (ρ : Nat) (hρ : 0 < ρ) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε) (hε : Q.Le (ε + ε) (invSucc m)) (N d : Nat) (hd : d ≤ N) :
    R.Le (R.abs (alTarget (Sρ ρ) (w0e ε) (invSucc m) N d))
      (lam (Sρ ρ) ρ m * R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q) :=
  R.le_trans (lemma13 (Sρ ρ) (Sρ_bound hρ) hε0 hε hd) (R.mul_le_mul_nonneg (R.mul_le_mul_left' (lamS_nonneg _ _ _)
    (R.exp_mono (ℓY_le _ (invSucc_nonneg m) N d))) (R.ofQ_le (ofInt_nonneg _)))

theorem rpow_nonneg' (σ : R) (n : Nat) : R.Le (R.ofQ 0) (R.rpowNeg σ n) := R.exp_nonneg _

/-- **`|Ŷ_ρ| ≤ 64B_ρη·(e^{2η log(N+1)}C₁₃)²·W_ρ`.** -/
theorem Yhat_le (ρ : Nat) (hρ : 0 < ρ) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε) (hε : Q.Le (ε + ε) (invSucc m)) (N : Nat) :
    R.Le (R.abs (Yhat ρ (w0e ε) (invSucc m) N))
      ((R.ofQ (mq 64 * BS (Sρ ρ) ρ * invSucc m) * ((R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q) *
        (R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q))) * Wρ ρ (w0e ε) N) := by
  iset E := R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q
  iset lamv := lam (Sρ ρ) ρ m
  have hE0 : R.Le (R.ofQ 0) E := R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))
  have hT := T_le ρ hρ hε0 hε N
  have hT1 : ∀ c, c ≤ N → R.Le (R.abs (alTarget (Sρ ρ) 1 (invSucc m) N c)) (lamv * R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q) :=
    fun c hc => R.le_of_eqv_of_le (R.abs_respects (alTarget_congr _ (show Q.Eqv 1 (w0e 0) by decide) _ _ _))
      (T_le ρ hρ (Q.le_refl 0) (by unfold Q.Le invSucc; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; omega) N c hc)
  iset K := (lamv * E) * (lamv * E)
  refine R.le_of_eqv_of_le (R.abs_respects (Yhat_dec ρ hρ (w0e ε) (invSucc m) N)) (R.le_trans (abs_sumR_le _ N) ?_)
  have hK : R.Eqv K (R.ofQ (mq 64 * BS (Sρ ρ) ρ * invSucc m) * (E * E)) := by
    refine R.eqv_trans (RE.eqv [lamv, E] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun _ => by simp only [RE.ev]; qeqA) ?_
    exact R.mul_respects (lam_sq _ _ _) (R.eqv_refl _)
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects hK (R.eqv_refl _)))
  have hKnn : R.Le (R.ofQ 0) K := R.mul_self_nonneg _
  have hterm : ∀ d c, d ≤ N → c ≤ N → R.Le (R.abs (if smB (Sρ ρ) (d + 1) ∧ smB (Sρ ρ) (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
      then (alR (d + 1) * R.rpowNeg (R.ofQ (w0e ε)) d) * (alR (c + 1) * R.rpowNeg (R.ofQ 1) c) *
        alTarget (Sρ ρ) (w0e ε) (invSucc m) N d * alTarget (Sρ ρ) 1 (invSucc m) N c else R.ofQ 0))
        (K * (if smB (Sρ ρ) (d + 1) ∧ smB (Sρ ρ) (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
          then (R.abs (alR (d + 1)) * R.rpowNeg (R.ofQ (w0e ε)) d) * (R.abs (alR (c + 1)) * R.rpowNeg (R.ofQ 1) c) else R.ofQ 0)) := by
    intro d c hd hc
    by_cases hC : smB (Sρ ρ) (d + 1) ∧ smB (Sρ ρ) (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
    · simp only [if_pos hC]
      have hP : R.Eqv (R.abs (alR (d + 1) * R.rpowNeg (R.ofQ (w0e ε)) d)) (R.abs (alR (d + 1)) * R.rpowNeg (R.ofQ (w0e ε)) d) :=
        R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (rpow_nonneg' _ _)))
      have hP' : R.Eqv (R.abs (alR (c + 1) * R.rpowNeg (R.ofQ 1) c)) (R.abs (alR (c + 1)) * R.rpowNeg (R.ofQ 1) c) :=
        R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (rpow_nonneg' _ _)))
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_mul_eqv _ _)
        (R.mul_respects (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects hP hP')) (R.eqv_refl _))) (R.eqv_refl _)))) ?_
      have hA : R.Le (R.ofQ 0) ((R.abs (alR (d + 1)) * R.rpowNeg (R.ofQ (w0e ε)) d) * (R.abs (alR (c + 1)) * R.rpowNeg (R.ofQ 1) c)) :=
        R.mul_nonneg (R.mul_nonneg (R.abs_nonneg _) (rpow_nonneg' _ _)) (R.mul_nonneg (R.abs_nonneg _) (rpow_nonneg' _ _))
      have hlE : R.Le (R.ofQ 0) (lamv * E) := R.mul_nonneg (lamS_nonneg _ _ _) hE0
      have h1 := R.le_trans (hT d hd) (R.le_of_eqv (R.mul_assoc _ _ _))
      have h2 := R.le_trans (hT1 c hc) (R.le_of_eqv (R.mul_assoc _ _ _))
      refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hA (R.abs_nonneg _)) h2) (R.le_trans (R.mul_le_mul_nonneg
        (R.mul_le_mul_left' hA h1) hlE) (R.le_of_eqv ?_))
      exact RE.eqv [(R.abs (alR (d + 1)) * R.rpowNeg (R.ofQ (w0e ε)) d) * (R.abs (alR (c + 1)) * R.rpowNeg (R.ofQ 1) c), lamv * E]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 1)) (e2 := .mul (.mul (.var 1) (.var 1)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA
    · simp only [if_neg hC]
      exact R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.le_refl _)) (RE.eqv [K] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0))
        fun _ => by simp only [RE.ev]; qeqA))
  refine R.le_trans (R.sumR_le fun d hd => R.le_trans (abs_sumR_le _ N) (R.sumR_le fun c hc => hterm d c hd hc)) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.sumR_congr fun d _ => R.sumR_smul K _ N) (R.sumR_smul K _ N)

end Cx

end TDLean.Constructive

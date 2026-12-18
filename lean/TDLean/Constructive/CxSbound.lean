/-
  TDLean.Constructive.CxSbound -- **A6 complete (Selberg): `S(ε) ≪ η`**.

  `S(ε) = Σ_ρ J_ε(ρ)Ŷ_ρ²` (W487), `|J_ε(ρ)|Ŷ_ρ² ≤ K²h(ρ)` (W488) and `Σ_{ρ≤Q} h(ρ) ≤ e^{71}(1 + log(Q+1))` (W490) give
  `|S(ε)| ≤ K²e^{71}(1 + log((N+1)²+1))` (`Seps_le0`). With `η = 1/(m+1)`, `0 ≤ ε ≤ η/2` and
  `log((N+1)²+1) ≤ 3(m+1)` (i.e. `η ≍ 1/log X`), `K ≤ 64η(e⁶C₁₃)²e³`, so **`|S(ε)| ≤ 4(64(e⁶C₁₃)²e³)²e^{71}·η`** (`Seps_le`):
  Titchmarsh's `S(ε) = O(1/log X)` (his Lemma 16), uniformly in `ε`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHsum
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-- `K = 64η(e^{2η log(N+1)}C₁₃)²e^{ε log(N+1)}`. -/
abbrev Kc (ε η : Q) (N : Nat) : R :=
  R.ofQ (mq 64 * η) * ((R.exp (R.ofQ 2 * (R.ofQ η * R.lnat N)) * R.ofQ C13q) *
    (R.exp (R.ofQ 2 * (R.ofQ η * R.lnat N)) * R.ofQ C13q)) * R.exp (R.ofQ ε * R.lnat N)

/-- **`|S(ε)| ≤ K²e^{71}(1 + log((N+1)²+1))`.** -/
theorem Seps_le0 {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε) (hε : Q.Le (ε + ε) (invSucc m)) (N : Nat) :
    R.Le (R.abs (Seps ε (invSucc m) N))
      ((Kc ε (invSucc m) N * Kc ε (invSucc m) N) * (R.exp (R.ofQ (mq 71)) * (R.ofQ 1 + R.lnat ((N + 1) * (N + 1) - 1 + 1)))) := by
  have hKK : R.Le (R.ofQ 0) (Kc ε (invSucc m) N * Kc ε (invSucc m) N) := R.mul_self_nonneg _
  refine R.le_of_eqv_of_le (R.abs_respects (Seps_dec ε (invSucc m) N)) (R.le_trans (abs_sumR_le _ _) ?_)
  have hterm : ∀ r, r ≤ (N + 1) * (N + 1) - 1 →
      R.Le (R.abs (Jf (fpow (w0e ε)) (r + 1) * Yhat (r + 1) (w0e ε) (invSucc m) N * Yhat (r + 1) (w0e ε) (invSucc m) N))
        ((Kc ε (invSucc m) N * Kc ε (invSucc m) N) * R.ofQ (hQ (r + 1))) := fun r _ =>
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.abs_mul_eqv _ _) (R.eqv_refl _))
      (R.mul_assoc _ _ _)))) (JY_le (r + 1) (Nat.succ_pos r) hε0 hε N)
  refine R.le_trans (R.sumR_le hterm) (R.le_trans (R.le_of_eqv (R.sumR_smul _ _ _)) ?_)
  exact R.mul_le_mul_left' hKK (sum_h_le _)

/-- `e⁶C₁₃`. -/
abbrev ES0 : R := R.exp (R.ofQ (mq 6)) * R.ofQ C13q

/-- `64(e⁶C₁₃)²e³`. -/
abbrev KS0 : R := R.ofQ (mq 64) * (ES0 * ES0) * R.exp (R.ofQ (mq 3))

/-- **Titchmarsh's Lemma 16: `|S(ε)| ≤ 4K₀²e^{71}·η`** for `η = 1/(m+1)`, `0 ≤ ε ≤ η/2`, `log((N+1)²+1) ≤ 3(m+1)`. -/
theorem Seps_le {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε) (hε : Q.Le (ε + ε) (invSucc m)) (N : Nat)
    (hL : R.Le (R.lnat ((N + 1) * (N + 1))) (R.ofQ (mq (3 * (m + 1))))) :
    R.Le (R.abs (Seps ε (invSucc m) N)) (R.ofQ (mq 4) * (KS0 * KS0) * R.exp (R.ofQ (mq 71)) * R.ofQ (invSucc m)) := by
  have hη0 : Q.Le 0 (invSucc m) := invSucc_nonneg m
  have hℓ0 : R.Le (R.ofQ 0) (R.lnat N) := R.lnat_nonneg N
  -- `ηℓ ≤ 3`
  have hηL : R.Le (R.ofQ (invSucc m) * R.lnat ((N + 1) * (N + 1))) (R.ofQ (mq 3)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hη0) hL) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mulA _ _)) (R.ofQ_eqv ?_)))
    unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  have hℓQ : R.Le (R.lnat N) (R.lnat ((N + 1) * (N + 1))) := R.lnat_le (by
    have : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos N); omega)
  have hηℓ : R.Le (R.ofQ (invSucc m) * R.lnat N) (R.ofQ (mq 3)) := R.le_trans (R.mul_le_mul_left' (R.ofQ_le hη0) hℓQ) hηL
  have hεη : R.Le (R.ofQ ε) (R.ofQ (invSucc m)) := by
    refine R.le_trans ?_ (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hε))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ ε] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by
      simp only [RE.ev]; qeqA)) (R.add_le_add (R.le_refl _) (R.ofQ_le hε0))
  have hεℓ : R.Le (R.ofQ ε * R.lnat N) (R.ofQ (mq 3)) := R.le_trans (R.mul_le_mul_nonneg hεη hℓ0) hηℓ
  have hC0 : R.Le (R.ofQ 0) (R.ofQ C13q) := R.ofQ_le (ofInt_nonneg _)
  have hE : R.Le (R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q) ES0 := by
    refine R.mul_le_mul_nonneg (R.exp_mono (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hηℓ) (R.le_of_eqv ?_))) hC0
    exact R.eqv_trans (R.eqv_symm (ofQ_mulA _ _)) (R.ofQ_eqv (by decide))
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q) := R.mul_nonneg (R.exp_nonneg _) hC0
  have hES0 : R.Le (R.ofQ 0) ES0 := R.mul_nonneg (R.exp_nonneg _) hC0
  have hK : R.Le (Kc ε (invSucc m) N) (R.ofQ (invSucc m) * KS0) := by
    have h64 : R.Le (R.ofQ 0) (R.ofQ (mq 64 * invSucc m)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 64) hη0)
    refine R.le_trans (rmul_le2 (R.mul_le_mul_left' h64 (rmul_le2 hE hE hES0 hE0)) (R.exp_mono hεℓ)
      (R.mul_nonneg h64 (R.mul_nonneg hES0 hES0)) (R.exp_nonneg _)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.mul_respects (ofQ_mulA _ _) (R.eqv_refl _)) (R.eqv_refl _)) ?_
    exact RE.eqv [R.ofQ (mq 64), R.ofQ (invSucc m), ES0, R.exp (R.ofQ (mq 3))]
      (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))) (.var 3))
      (e2 := .mul (.var 1) (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.var 3))) fun _ => by simp only [RE.ev]; qeqA
  have hKc0 : R.Le (R.ofQ 0) (Kc ε (invSucc m) N) := R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 64) hη0))
    (R.mul_nonneg hE0 hE0)) (R.exp_nonneg _)
  have hKS0 : R.Le (R.ofQ 0) KS0 := R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 64)) (R.mul_nonneg hES0 hES0)) (R.exp_nonneg _)
  have hηK0 : R.Le (R.ofQ 0) (R.ofQ (invSucc m) * KS0) := R.mul_nonneg (R.ofQ_le hη0) hKS0
  have hlog : R.Le (R.ofQ 1 + R.lnat ((N + 1) * (N + 1) - 1 + 1)) (R.ofQ (mq (3 * m + 4))) := by
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N))]
    refine R.le_trans (R.add_le_add (R.le_refl _) hL) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring
  have hexp0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq 71))) := R.exp_nonneg _
  refine R.le_trans (Seps_le0 hε0 hε N) (R.le_trans (rmul_le2 (rmul_le2 hK hK hηK0 hKc0)
    (R.mul_le_mul_left' hexp0 hlog) (R.mul_nonneg hηK0 hηK0) (R.mul_nonneg hexp0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const 0)) fun _ => by simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by decide))
      (R.lnat_nonneg _))))) ?_)
  -- `η²(3m+4) ≤ 4η`
  have hQ4 : Q.Le (invSucc m * invSucc m * mq (3 * m + 4)) (mq 4 * invSucc m) := by
    unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast
    have : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg _
    have h := Int.mul_le_mul_of_nonneg_right (show 3 * (m : Int) + 4 ≤ 4 * ((m : Int) + 1) by omega)
      (show (0 : Int) ≤ (m : Int) + 1 by omega)
    have e1 : 1 * (3 * (m : Int) + 1 + 1 + 1 + 1) * (1 * ((m : Int) + 1)) = (3 * (m : Int) + 4) * ((m : Int) + 1) := by iring
    have e2 : 4 * (((m : Int) + 1) * ((m : Int) + 1) * 1) = 4 * ((m : Int) + 1) * ((m : Int) + 1) := by iring
    rw [e1, e2]; exact h
  have hP0 : R.Le (R.ofQ 0) (KS0 * KS0 * R.exp (R.ofQ (mq 71))) := R.mul_nonneg (R.mul_nonneg hKS0 hKS0) hexp0
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hQ4) hP0) (R.le_of_eqv ?_))
  · refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm (R.eqv_trans (ofQ_mulA _ _) (R.mul_respects (ofQ_mulA _ _) (R.eqv_refl _))))
      (R.eqv_refl _))
    exact RE.eqv [R.ofQ (invSucc m), KS0, R.exp (R.ofQ (mq 71)), R.ofQ (mq (3 * m + 4))]
      (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 3)) (.mul (.mul (.var 1) (.var 1)) (.var 2))) fun _ => by simp only [RE.ev]; qeqA
  · refine R.eqv_trans (R.mul_respects (ofQ_mulA _ _) (R.eqv_refl _)) ?_
    exact RE.eqv [R.ofQ (mq 4), R.ofQ (invSucc m), KS0, R.exp (R.ofQ (mq 71))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 3)))
      (e2 := .mul (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.var 3)) (.var 1)) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive

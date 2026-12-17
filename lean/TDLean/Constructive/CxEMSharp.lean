/-
  TDLean.Constructive.CxEMSharp -- **L3a (Selberg): the Euler–Maclaurin tail with the factor `1/|s − 1|`**.

  `Cx.emterm_le` bounds `1/(s−1)` by a constant; high on the critical line that loses a factor `t`, which the first
  moment cannot afford. Here `‖1/z‖ ≤ 2/(T+1)` once `‖z‖ ≥ T + 1` (`Cx.inv_le_T`), so
  **`‖eₙ(s)‖ ≤ (2/(T+1))·2C_S·(n+1)^{−Re s}·(n+1)^{−4}`** (`Cx.emterm_sharp`), and with the telescoping
  `Σ_{m≤M} (N₀+2+m)^{−2} ≤ 1/(N₀+1)` (`Cx.qsq_tail`) the whole tail after `N₀` is
  **`‖Σ_m e_{N₀+1+m}(s)‖ ≤ (2/(T+1))·2C_S·(N₀+2)^{−Re s}·(N₀+2)^{−2}(N₀+1)^{−1}`** (`Cx.emtail_sharp`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMBd
import TDLean.Constructive.CxDirMVT
import TDLean.Constructive.CxStirR
import TDLean.Constructive.CxLine
import TDLean.Constructive.CxGammaHolo
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qemS" : tactic => `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
  mul_num, mul_den, invSucc, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
  show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]) <;> push_cast <;> iring)

namespace Cx

/-- **`‖1/z‖ ≤ 2/(T+1)`** once `‖z‖ ≥ T + 1`. -/
theorem inv_le_T (z : Cx) (a : Apart0 z) {T : Nat} (hT : R.Le (R.ofQ (mq (T + 1))) (norm z)) :
    R.Le (norm (inv z a)) (R.ofQ (mq 2 * invSucc T)) := by
  have h := R.le_trans (R.mul_le_mul_nonneg hT (norm_nonneg _)) (norm_mul_norm_inv z a)
  have h2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg T)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [norm (inv z a)] (e1 := .var 0) (e2 := .mul (.const (invSucc T)) (.mul (.const (mq (T + 1))) (.var 0)))
      fun _ => by qemS
  · exact RE.eqv [] (e1 := .mul (.const (invSucc T)) (.const (mq 2))) (e2 := .const (mq 2 * invSucc T)) fun _ => by qemS

/-- The constant `C_S = 5·C_B(S)·E₁·(S+2)⁵`. -/
abbrev emC (S : Nat) : Nat := 5 * (emCB S * eB 1) * (S + 2) ^ 5

/-- **`‖eₙ(s)‖ ≤ (2/(T+1))·2C_S·(n+1)^{−Re s}·(n+1)^{−4}`** for `‖s‖ ≤ S`, `‖s − 1‖ ≥ T + 1`, `n + 1 ≥ S + 2`. -/
theorem emterm_sharp {S T : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hT : R.Le (R.ofQ (mq (T + 1))) (norm (s + -ofR (R.ofQ 1)))) {n : Nat} (hn : S + 2 ≤ n + 1) :
    R.Le (norm (emterm s n))
      (R.ofQ (mq 2 * invSucc T) * (R.ofQ (mq (2 * emC S)) * (R.rpowNeg s.re n * R.pw (R.ofQ (invSucc n)) 4))) := by
  have hL0 := lgap_nonneg n
  have hLh : R.Le (lgap n) (R.ofQ (invSucc n)) := R.lnat_gap_up n
  have hSh : R.Le (R.ofQ (mq (S + 2)) * R.ofQ (invSucc n)) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (S + 2))) (.const (invSucc n)))
      (e2 := .const (mq (S + 2) * invSucc n)) fun _ => Q.eqv_refl _)) (R.ofQ_le (mq_inv_le1 hn))
  have hSL : R.Le (R.ofQ (mq (S + 2)) * lgap n) (R.ofQ (mq 1)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hLh) hSh
  have hF := emF_bd hS hL0 hSL
  have hp : R.Le (R.pw (R.ofQ (mq (S + 2)) * lgap n) 5) (R.ofQ (mq ((S + 2) ^ 5)) * R.pw (R.ofQ (invSucc n)) 5) :=
    R.le_trans (R.pw_mono (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hL0) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hLh) 5)
      (R.le_of_eqv (R.eqv_trans (R.pw_mul _ _ 5) (R.mul_respects (pw_mq _ 5) (R.eqv_refl _))))
  have hinv := inv_le_T _ a hT
  have hnp := norm_npow_le s n
  have hN := norm_ofQ_le (n + 1)
  have hr0 : R.Le (R.ofQ 0) (R.rpowNeg s.re n) := R.exp_nonneg _
  have hh0 : R.Le (R.ofQ 0) (R.pw (R.ofQ (invSucc n)) 5) := R.pw_nonneg (R.ofQ_le (invSucc_nonneg n)) 5
  have e := inv_cancel_alg (s + -ofR (R.ofQ 1)) (inv _ a) (emterm s n) (mul_inv _ _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e (mul_respects (eqv_refl _) (emterm_id s n))))
    (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hinv (R.le_trans (norm_mul_le _ _) (rmul_le2 hnp
      (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans hF (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hp)) hN
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hh0)) (norm_nonneg _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hr0) (norm_nonneg _)))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg T))) (norm_nonneg _)) (R.mul_le_mul_left'
        (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg T))) ?_)))
  -- the constants
  have h4 : R.Eqv (R.pw (R.ofQ (invSucc n)) 5 * R.ofQ (mq (n + 1))) (R.pw (R.ofQ (invSucc n)) 4) :=
    RE.eqv [R.pw (R.ofQ (invSucc n)) 4] (e1 := .mul (.mul (.var 0) (.const (invSucc n))) (.const (mq (n + 1)))) (e2 := .var 0)
      fun v => by qrh2
  refine R.le_of_eqv (R.eqv_trans (RE.eqv [R.rpowNeg s.re n, R.pw (R.ofQ (invSucc n)) 5]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0))
      (.mul (.mul (.const (mq (5 * (emCB S * eB 1)))) (.mul (.const (mq ((S + 2) ^ 5))) (.var 1))) (.const (mq (n + 1)))))
    (e2 := .mul (.const (mq (2 * emC S))) (.mul (.var 0) (.mul (.var 1) (.const (mq (n + 1)))))) fun v => by
      unfold emC; generalize 5 * (emCB S * eB 1) = C; generalize (S + 2) ^ 5 = P; generalize n + 1 = N1; qringc) ?_)
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h4)

/-- The telescoping step `1/(k+2)² + 1/(k+2) ≤ 1/(k+1)`. -/
theorem qsq_step (k : Nat) : Q.Le (invSucc (k + 1) * invSucc (k + 1) + invSucc (k + 1)) (invSucc k) := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast
  iring_nf; omega

/-- **`Σ_{m ≤ M} (N₀+2+m)^{−2} + 1/(N₀+2+M) ≤ 1/(N₀+1)`.** -/
theorem qsq_tail (N0 : Nat) : ∀ M, R.Le (R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M +
    R.ofQ (invSucc (N0 + 1 + M))) (R.ofQ (invSucc N0))
  | 0 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (N0 + 1 + 0) * invSucc (N0 + 1 + 0)))
      (.const (invSucc (N0 + 1 + 0)))) (e2 := .const (invSucc (N0 + 1) * invSucc (N0 + 1) + invSucc (N0 + 1))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (qsq_step N0))
  | M + 1 => by
    have ih := qsq_tail N0 M
    have st := R.ofQ_le (qsq_step (N0 + 1 + M))
    refine R.le_trans ?_ ih
    show R.Le (R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M +
      R.ofQ (invSucc (N0 + 1 + (M + 1)) * invSucc (N0 + 1 + (M + 1))) + R.ofQ (invSucc (N0 + 1 + (M + 1)))) _
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) st)
    exact RE.eqv [R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M]
      (e1 := .add (.add (.var 0) (.const (invSucc (N0 + 1 + (M + 1)) * invSucc (N0 + 1 + (M + 1)))))
        (.const (invSucc (N0 + 1 + (M + 1)))))
      (e2 := .add (.var 0) (.const (invSucc (N0 + 1 + (M + 1)) * invSucc (N0 + 1 + (M + 1)) + invSucc (N0 + 1 + (M + 1)))))
      fun _ => by qringc

/-- **A limit of partial sums bounded by `G` is bounded by `G`.** -/
theorem dLim_le_part {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {G : R} (h : ∀ M, R.Le (norm (dsum f M)) G) :
    R.Le (norm (dLim f hf)) G := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (dlsub_alg (dsum f (dμ K j k)) _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (h _) (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv (R.add_respects (R.eqv_refl _) (two_k_eqv k)))))

/-- **The sharp tail**: `‖Σ_m e_{N₀+1+m}(s)‖ ≤ (2/(T+1))·2C_S·(N₀+2)^{−Re s}·(N₀+2)^{−2}(N₀+1)^{−1}`. -/
theorem emtail_sharp {S T N0 K j : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hT : R.Le (R.ofQ (mq (T + 1))) (norm (s + -ofR (R.ofQ 1)))) (hσ : R.Le (R.ofQ 0) s.re) (hN0 : S + 2 ≤ N0 + 2)
    (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j) :
    R.Le (norm (dLim _ hD))
      (R.ofQ (mq 2 * invSucc T) * (R.ofQ (mq (2 * emC S)) * (R.rpowNeg s.re (N0 + 1) *
        R.ofQ (invSucc (N0 + 1) * invSucc (N0 + 1) * invSucc N0)))) := by
  iset A := R.ofQ (mq 2 * invSucc T) * (R.ofQ (mq (2 * emC S)) * R.rpowNeg s.re (N0 + 1)) with hA
  have hA0 : R.Le (R.ofQ 0) A := R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg T)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
  -- termwise
  have ht : ∀ m, R.Le (norm (emterm s (N0 + 1 + m)))
      (A * R.ofQ (invSucc (N0 + 1) * invSucc (N0 + 1) * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m)))) := fun m => by
    have h1 := emterm_sharp hS a hT (n := N0 + 1 + m) (by omega)
    have hr := R.rpow_mono_n hσ (Nat.le_add_right (N0 + 1) m)
    have hq : R.Le (R.pw (R.ofQ (invSucc (N0 + 1 + m))) 4)
        (R.ofQ (invSucc (N0 + 1) * invSucc (N0 + 1) * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m)))) := by
      have hi : Q.Le (invSucc (N0 + 1 + m)) (invSucc (N0 + 1)) := invSucc_anti (by omega)
      have hi0 := invSucc_nonneg (N0 + 1 + m)
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.mul (.mul (.const 1) (.const (invSucc (N0 + 1 + m))))
        (.const (invSucc (N0 + 1 + m)))) (.const (invSucc (N0 + 1 + m)))) (.const (invSucc (N0 + 1 + m))))
        (e2 := .const (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m) * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))))
        fun _ => by qringc)) (R.ofQ_le ?_)
      exact Q.mul_le_mul (Q.mul_nonneg hi0 hi0) (Q.mul_le_mul hi0 hi hi0 hi) (Q.mul_nonneg hi0 hi0) (Q.le_refl _)
    refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg T)))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 hr hq (R.exp_nonneg _)
        (R.pw_nonneg (R.ofQ_le (invSucc_nonneg _)) 4)))) (R.le_of_eqv ?_))
    exact RE.eqv [R.rpowNeg s.re (N0 + 1)] (e1 := .mul (.const (mq 2 * invSucc T)) (.mul (.const (mq (2 * emC S)))
        (.mul (.var 0) (.const (invSucc (N0 + 1) * invSucc (N0 + 1) * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m)))))))
      (e2 := .mul (.mul (.const (mq 2 * invSucc T)) (.mul (.const (mq (2 * emC S))) (.var 0)))
        (.const (invSucc (N0 + 1) * invSucc (N0 + 1) * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))))) fun _ => by qringc
  refine dLim_le_part hD fun M => R.le_trans (norm_dsum_le _ M) ?_
  have hsum : ∀ M, R.Le (R.sumR (fun m => norm (emterm s (N0 + 1 + m))) M)
      (A * (R.ofQ (invSucc (N0 + 1) * invSucc (N0 + 1)) * R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M)) := by
    intro M
    induction M with
    | zero => exact R.le_trans (ht 0) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mulE _ _))))
    | succ M ih =>
      refine R.le_trans (R.add_le_add ih (ht (M + 1))) (R.le_of_eqv ?_)
      refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mulE _ _)))) ?_
      exact RE.eqv [A, R.ofQ (invSucc (N0 + 1) * invSucc (N0 + 1)),
          R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M, R.ofQ (invSucc (N0 + 1 + (M + 1)) * invSucc (N0 + 1 + (M + 1)))]
        (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 3))))
        (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3)))) fun _ => by qringc
  refine R.le_trans (hsum M) ?_
  have ht2 := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by qringc)) (R.add_le_add (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg (N0 + 1 + M))))) (qsq_tail N0 M)
  refine R.le_trans (R.mul_le_mul_left' hA0 (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) ht2))
    (R.le_of_eqv ?_)
  rw [hA]
  exact RE.eqv [R.rpowNeg s.re (N0 + 1)]
    (e1 := .mul (.mul (.const (mq 2 * invSucc T)) (.mul (.const (mq (2 * emC S))) (.var 0)))
      (.mul (.const (invSucc (N0 + 1) * invSucc (N0 + 1))) (.const (invSucc N0))))
    (e2 := .mul (.const (mq 2 * invSucc T)) (.mul (.const (mq (2 * emC S))) (.mul (.var 0)
      (.const (invSucc (N0 + 1) * invSucc (N0 + 1) * invSucc N0))))) fun _ => by qringc

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxOddT2 -- **W1356: the theta transformation for an odd character, at rational points**
  (Dirichlet L-function layer, odd characters, rung L3f).

  UNCONDITIONAL. For an integer table `v` mod `N = P + 1` that is bounded, vanishes at `0`, is odd
  (`v(P − r) = −v(r+1)`, `v(Pm mod N) = −v(m)`) and has separable Gauss sums (all decidable), and rational `x > 0`:
  * `Cx.thetaOD`: `Θ₁*(x) = Σ_{m≥1} v(m) m e^{−πm²/x}`;
  * `Cx.twd1_char`: `Σ_r v(r+1) · 2πi m (e(m a_r) − e(−m a_r)) e^{−πm²/x} = 2τ · 2πi v(m) m e^{−πm²/x}`, since
    `G(−m) = −v(m)τ` for an odd table;
  * **`Cx.theta_oddC`**: `−2πx Θ₁(x) = N τ · 2πi · A(x) · Θ₁*(x)`, i.e.
    `Σ_{n≥1} v(n) n e^{−πxn²/N²} = −(i N τ A(x)/x) Σ_{m≥1} v(m) m e^{−πm²/x}` (`A(x) = x^{−1/2}`);
  * instances: the odd characters mod 3 and mod 4 (`Cx.theta_odd_chi3`, `Cx.theta_odd_chi4`).
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddT1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable (p' q P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)

theorem mgC_bd (i : Nat) : R.Le (norm (ofR (mIo i) * gC p' q (i + 1))) (R.ofQ (mq (kCo p' q)) * r2 i) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (mI_nonneg i))
    (gC_norm p' q i)))) (R.le_trans (R.mul_le_mul_nonneg (mI_le_exp i) (R.exp_nonneg _)) (coreG p' q i))

theorem mgC_dbound : DBound (fun i => ofR (mIo i) * gC p' q (i + 1)) (kCo p' q) 0 := fun i => mgC_bd p' q i

/-- **`Θ₁*(x) = Σ_{m≥1} v(m mod N) m e^{−πm²/x}`.** -/
def thetaOD : Cx :=
  dLim (fun i => ofZ (vN P v (i + 1)) * (ofR (mIo i) * gC p' q (i + 1)))
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd P v hb _) (mgC_dbound p' q))

theorem twd1_term_alg (z MC E1 E2 G : Cx) :
    Eqv (z * (MC * ((E1 + -E2) * G))) ((z * E1 + -(z * E2)) * (MC * G)) :=
  CE.eqv [z, MC, E1, E2, G] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.add (.var 2) (.neg (.var 3))) (.var 4))))
    (e2 := .mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 3)))) (.mul (.var 1) (.var 4)))
    (fun v => by cering) (fun v => by cering)

theorem twd1_fin_alg (z T M C G : Cx) :
    Eqv ((z * T + -(-z * T)) * ((M * C) * G)) ((T + T) * (C * (z * (M * G)))) :=
  CE.eqv [z, T, M, C, G]
    (e1 := .mul (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.neg (.var 0)) (.var 1))))
      (.mul (.mul (.var 2) (.var 3)) (.var 4)))
    (e2 := .mul (.add (.var 1) (.var 1)) (.mul (.var 3) (.mul (.var 0) (.mul (.var 2) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

/-- **The Gauss sums of an odd table**: `Σ_r v(r+1) d'_i(a_r) = 2τ · 2πi v(m) m e^{−πm²/x}`. -/
theorem twd1_char (h0 : v 0 = 0)
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m) (i : Nat) :
    Eqv (esum (fun r => ofZ (vN P v (r + 1)) * twd1 p' q (R.ofQ (aR P r)) i) P)
      ((tauGc P v + tauGc P v) * (c2pi * (ofZ (vN P v (i + 1)) * (ofR (mIo i) * gC p' q (i + 1))))) := by
  have pt : ∀ r, Eqv (ofZ (vN P v (r + 1)) * twd1 p' q (R.ofQ (aR P r)) i)
      ((ofZ (vN P v (r + 1)) * eQ P ((i + 1) * (r + 1)) +
        -(ofZ (vN P v (r + 1)) * eQ P ((P * (i + 1)) * (r + 1)))) * ((ofR (mIo i) * c2pi) * gC p' q (i + 1))) :=
    fun r => by
    unfold twd1
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (add_respects
      (eQ_phase P (i + 1) (r + 1)) (neg_respects (eqv_trans (ee_respects (R.neg_respects (RE.eqv []
        (e1 := .mul (.const (mq (i + 1))) (.const (mq (r + 1) * invSucc P)))
        (e2 := .const (mq ((i + 1) * (r + 1)) * invSucc P)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]
          push_cast; iring))) (eQ_neg P _)))) (eqv_refl _)))) ?_
    rw [Nat.mul_assoc]; exact twd1_term_alg _ _ _ _ _
  refine eqv_trans (esum_respects' fun r _ => pt r) (eqv_trans (esum_mul_right _ _ _) (eqv_trans
    (mul_respects (eqv_trans (esum_sub' _ _ _) (add_respects (gauss_tail P v h0 _)
      (neg_respects (gauss_tail P v h0 _)))) (eqv_refl _)) ?_))
  have g1 := gauss_table P v hfib (i + 1)
  have g2 := gauss_table P v hfib (P * (i + 1))
  have hm : v ((P * (i + 1)) % (P + 1)) = -vN P v (i + 1) := by
    change v ((P * (i + 1)) % (P + 1)) = -v ((i + 1) % (P + 1))
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : P < P + 1)]
    exact hnegO _ (Nat.mod_lt _ (by omega))
  rw [hm] at g2
  refine eqv_trans (mul_respects (add_respects g1 (neg_respects (eqv_trans g2 (mul_respects (ofZ_negE _)
    (eqv_refl _))))) (eqv_refl _)) ?_
  refine eqv_trans (mul_respects (add_respects (eqv_refl _) (neg_respects (neg_mul_lE _ _))) (eqv_refl _)) ?_
  refine eqv_trans ?_ (twd1_fin_alg _ _ _ _ _)
  exact mul_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (neg_mul_lE _ _)))) (eqv_refl _)

theorem twD1_sum (h0 : v 0 = 0)
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m) :
    Eqv (esum (fun r => ofZ (vN P v (r + 1)) * twD1 p' q (R.ofQ (aR P r))) P)
      ((tauGc P v + tauGc P v) * (c2pi * thetaOD p' q P v hb)) := by
  have hf : ∀ r, DBound (fun i => ofZ (vN P v (r + 1)) * twd1 p' q (R.ofQ (aR P r)) i) (32 * kCo p' q) 0 :=
    fun r => dbound_ofZ_mul (z := fun _ => vN P v (r + 1)) (fun _ => vN_bd P v hb _) (twd1_dbound _ _ _)
  have hD : ∀ r, Eqv (ofZ (vN P v (r + 1)) * twD1 p' q (R.ofQ (aR P r)))
      (dLim (fun i => ofZ (vN P v (r + 1)) * twd1 p' q (R.ofQ (aR P r)) i) (hf r)) := fun r =>
    eqv_symm (dLim_cmul _ (twd1_dbound _ _ _) (hf r))
  have hT := dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd P v hb _) (mgC_dbound p' q)
  have hT1 := DBound_cmul c2pi hT
  have hT2 := DBound_cmul (tauGc P v + tauGc P v) hT1
  refine eqv_trans (esum_respects' fun r _ => hD r) (eqv_trans (esum_dLim hf P) ?_)
  refine eqv_trans (dLim_congr _ hT2 fun i => twd1_char p' q P v h0 hfib hnegO i) ?_
  exact eqv_trans (dLim_cmul _ hT1 hT2) (mul_respects (eqv_refl _) (dLim_cmul _ hT hT1))

/-! ## The odd theta transformation -/

theorem odd_cls_alg (c z N SA SB : Cx) :
    Eqv (c * (z * (N * SA) + -(z * -(N * SB)))) (z * (N * (c * (SA + SB)))) :=
  CE.eqv [c, z, N, SA, SB]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.mul (.var 2) (.var 3)))
      (.neg (.mul (.var 1) (.neg (.mul (.var 2) (.var 4)))))))
    (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.add (.var 3) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

theorem odd_pull_alg (z N A X : Cx) : Eqv (z * (N * (A * X))) ((N * A) * (z * X)) :=
  CE.eqv [z, N, A, X] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (fun v => by cering) (fun v => by cering)

theorem odd_fin_alg (c Th N A T C D : Cx) (h : Eqv (c * (Th + Th)) ((N * A) * ((T + T) * (C * D)))) :
    Eqv (c * Th + c * Th) (N * (T * (C * (A * D))) + N * (T * (C * (A * D)))) :=
  eqv_trans (eqv_symm (dist_alg _ _ _)) (eqv_trans h (CE.eqv [c, Th, N, A, T, C, D]
    (e1 := .mul (.mul (.var 2) (.var 3)) (.mul (.add (.var 4) (.var 4)) (.mul (.var 5) (.var 6))))
    (e2 := .add (.mul (.var 2) (.mul (.var 4) (.mul (.var 5) (.mul (.var 3) (.var 6)))))
      (.mul (.var 2) (.mul (.var 4) (.mul (.var 5) (.mul (.var 3) (.var 6))))))
    (fun v => by cering) (fun v => by cering)))

/-- **The theta transformation for an odd character, at rational `x`**:
  `−2πx Θ₁(x) = N τ · 2πi · A(x) Θ₁*(x)`. -/
theorem theta_oddC (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m) :
    Eqv (ofR (-(ga p' q + ga p' q)) * thetaO p' q P v hb)
      (ofR (R.ofQ (mq (P + 1))) * (tauGc P v * (c2pi * (gA p' q * thetaOD p' q P v hb)))) := by
  refine half_eqvC (odd_fin_alg _ _ _ _ _ _ _ ?_)
  have h2 : Eqv (thetaO p' q P v hb + thetaO p' q P v hb)
      (esum (fun r => ofZ (vN P v (r + 1)) * ORr p' q P r + -(ofZ (vN P v (r + 1)) * OLr p' q P r)) P) :=
    eqv_trans (add_respects (thetaO_regroup p' q P v hb h0) (thetaO_regroupL p' q P v hb h0 hodd))
      (eqv_symm (esum_sub' _ _ _))
  refine eqv_trans (mul_respects (eqv_refl _) h2) (eqv_trans (mul_esum' _ _ _) (eqv_trans
    (esum_respects' fun r hr => ?_) (eqv_trans (eqv_symm (mul_esum' _ _ _)) (mul_respects (eqv_refl _)
      (twD1_sum p' q P v hb h0 hfib hnegO)))))
  have hp := poissonOdd p' q (aR P r) (aR_pos P r) (aR_lt P r hr)
  have cA := dLim_cmul (ofR (-(ga p' q + ga p' q))) (oA_dbound p' q (aR_nonneg P r))
    (oDA_dbound p' q (Q.le_of_lt (aR_pos P r)))
  have cB := dLim_cmul (ofR (-(ga p' q + ga p' q))) (oB_dbound p' q (aR_le1 P r hr))
    (oDB_dbound p' q (Q.le_of_lt (aR_lt P r hr)))
  have hS : Eqv (ofR (-(ga p' q + ga p' q)) * (dLim _ (oA_dbound p' q (aR_nonneg P r)) +
      dLim _ (oB_dbound p' q (aR_le1 P r hr)))) (gA p' q * twD1 p' q (R.ofQ (aR P r))) :=
    eqv_trans (dist_alg _ _ _) (eqv_trans (add_respects (eqv_symm cA) (eqv_symm cB)) hp)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (ORr_eq p' q P r))
    (neg_respects (mul_respects (eqv_refl _) (OLr_eq p' q P r hr))))) (eqv_trans (odd_cls_alg _ _ _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hS)) (odd_pull_alg _ _ _ _)))

end

/-! ## Instances: the odd characters mod 3 and mod 4 -/

theorem chi3_bd : ∀ r, r < 2 + 1 → -1 ≤ chi3v r ∧ chi3v r ≤ 1 := by decide
theorem chi3_gauss : ∀ m, m < 2 + 1 → ∀ t, t < 2 + 1 →
    fibZ chi3v (fun r => (m * r) % (2 + 1)) (2 + 1) t = chi3v m * chi3v t := by decide
theorem chi4_bd : ∀ r, r < 3 + 1 → -1 ≤ chi4v r ∧ chi4v r ≤ 1 := by decide
theorem chi4_gauss : ∀ m, m < 3 + 1 → ∀ t, t < 3 + 1 →
    fibZ chi4v (fun r => (m * r) % (3 + 1)) (3 + 1) t = chi4v m * chi4v t := by decide

/-- **The odd theta transformation for `χ₃`**: `−2πx Θ₁ = 3τ · 2πi · A Θ₁*`. -/
theorem theta_odd_chi3 (p' q : Nat) :
    Eqv (ofR (-(ga p' q + ga p' q)) * thetaO p' q 2 chi3v chi3_bd)
      (ofR (R.ofQ (mq (2 + 1))) * (tauGc 2 chi3v * (c2pi * (gA p' q * thetaOD p' q 2 chi3v chi3_bd)))) :=
  theta_oddC p' q 2 chi3v chi3_bd (by decide) (by decide) chi3_gauss (by decide)

/-- **The odd theta transformation for `χ₄`**: `−2πx Θ₁ = 4τ · 2πi · A Θ₁*`. -/
theorem theta_odd_chi4 (p' q : Nat) :
    Eqv (ofR (-(ga p' q + ga p' q)) * thetaO p' q 3 chi4v chi4_bd)
      (ofR (R.ofQ (mq (3 + 1))) * (tauGc 3 chi4v * (c2pi * (gA p' q * thetaOD p' q 3 chi4v chi4_bd)))) :=
  theta_oddC p' q 3 chi4v chi4_bd (by decide) (by decide) chi4_gauss (by decide)


end Cx

end TDLean.Constructive

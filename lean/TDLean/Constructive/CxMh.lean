/-
  TDLean.Constructive.CxMh -- **D26 (Selberg): the multiplier `m_h`**.

  `m_h(x) = ∫_0^h e^{ivx/2} dv` (`mhS`, `x` clamped to `[−S, S]`).
  * **`‖m_h(x)‖ ≤ 4h`** (`Cx.mh_le_h`).
  * By the fundamental theorem of calculus, `(ix/2)·m_h(x) = e^{ihx/2} − 1` (`Cx.mh_ftc`), so
    **`|x|·‖m_h(x)‖ ≤ 8`** (`Cx.mh_le_x`).
  * **`Re(Km·conj(Km)) = Re(KK̄)·Re(mm̄)`** (`Cx.mulconj_mul`) and **`Re(mm̄) ≤ ‖m‖²`** (`Cx.mulconj_le_sq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxKubd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖m_h(x)‖ ≤ 4h`.** -/
theorem mh_le_h (S : Nat) {hq : Q} (hb : Q.Le (Q.abs hq) (mq S)) (x : R) :
    R.Le (norm (mhS S hq hb x)) (R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0))) :=
  intI_bound _ _ _ (ofInt_nonneg 2) fun v _ => phH_norm v _

theorem phH_phs (v c : R) : Eqv (phH v c) (phs (R.ofQ (invSucc 1) * c) v) :=
  exp_respects ⟨RE.eqv [v, c] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
      (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0)))) fun _ => by
        simp only [RE.ev]; qeqA,
    RE.eqv [v, c] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
      (e2 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.var 0))) fun _ => by
        simp only [RE.ev]; qeqA⟩

theorem half_abs_le {c : R} {S : Nat} (hc : R.Le (R.abs c) (R.ofQ (mq S))) :
    R.Le (R.abs (R.ofQ (invSucc 1) * c)) (R.ofQ (mq S)) := by
  refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (rmul_le2 (R.le_of_eqv_of_le
    (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.ofQ_le (invSucc_le_one 1))) hc (R.ofQ_le (by decide))
    (R.abs_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq S)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

/-- **`(ix/2)·m_h(x) = e^{ihx/2} − 1`** (`x` clamped). -/
theorem mh_ftc (S : Nat) (hS : 1 ≤ S) {hq : Q} (hb : Q.Le (Q.abs hq) (mq S)) (x : R) :
    Eqv ((⟨R.ofQ 0, R.ofQ (invSucc 1) * clM S x⟩ : Cx) * mhS S hq hb x)
      (phs (R.ofQ (invSucc 1) * clM S x) (R.ofQ hq) + -phs (R.ofQ (invSucc 1) * clM S x) (R.ofQ 0)) := by
  have hθ := half_abs_le (clM_abs S x)
  have hP := uci_congr (uc2_t (uc2_phase S) x) (fun v => phH_phs v (clM S x))
  have hg := uci_cmul (⟨R.ofQ 0, R.ofQ (invSucc 1) * clM S x⟩ : Cx) hP
  have F := intI_ftc hg (phs_hasDerivRM hθ S) (fun a b h => exp_respects (mul_respects (eqv_refl _) (ofR_respects' h)))
    hS (zero_abs_le S) hb
  have C := intI_cmul _ hP hg (zero_abs_le S) hb
  have E := intI_congr (uc2_t (uc2_phase S) x) hP (zero_abs_le S) hb (zero_abs_le S) hb (fun v => phH_phs v (clM S x))
  exact eqv_trans (mul_respects (eqv_refl _) E) (eqv_trans (eqv_symm C) F)

/-- **`|x|·‖m_h(x)‖ ≤ 8`** (`x` clamped). -/
theorem mh_le_x (S : Nat) (hS : 1 ≤ S) {hq : Q} (hb : Q.Le (Q.abs hq) (mq S)) (x : R) :
    R.Le (R.abs (clM S x) * norm (mhS S hq hb x)) (R.ofQ (mq 8)) := by
  have h4 : R.Le (R.abs (R.ofQ (invSucc 1) * clM S x) * norm (mhS S hq hb x)) (R.ofQ (mq 4)) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_Imul _ _)) (R.le_of_eqv_of_le (norm_respects (mh_ftc S hS hb x))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _)))
        (R.le_trans (R.add_le_add (phs_norm _ _) (phs_norm _ _)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4)) fun _ => by
            simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA))))))
  have e : R.Eqv (R.abs (clM S x) * norm (mhS S hq hb x))
      (R.ofQ (mq 2) * (R.abs (R.ofQ (invSucc 1) * clM S x) * norm (mhS S hq hb x))) := by
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _)))) (R.eqv_refl _)))
    exact RE.eqv [R.abs (clM S x), norm (mhS S hq hb x)] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.const (mq 2)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))) fun _ => by simp only [RE.ev]; qeqA
  refine R.le_of_eqv_of_le e (R.le_trans (R.mul_le_mul_left' (mq_nn 2) h4) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq 2)) (.const (mq 4))) (e2 := .const (mq 8)) fun _ => by
      simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)))

/-- **`|Km|² = |K|²|m|²`** in `Re(z z̄)`. -/
theorem mulconj_mul (K m : Cx) : R.Eqv ((K * m) * conj (K * m)).re ((K * conj K).re * (m * conj m).re) := by
  refine R.eqv_trans (mulconj_re _) (R.eqv_trans ?_ (R.eqv_symm (R.mul_respects (mulconj_re K) (mulconj_re m))))
  exact RE.eqv [K.re, K.im, m.re, m.im]
    (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
    fun _ => by simp only [RE.ev]; qeqA

theorem mulconj_le_sq (m : Cx) : R.Le (m * conj m).re (norm m * norm m) :=
  R.le_of_eqv_of_le (mulconj_re m) (normSq_le_sq m)

theorem mulconj_nonneg (z : Cx) : R.Le (R.ofQ 0) (z * conj z).re :=
  R.le_trans (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)) (R.le_of_eqv (R.eqv_symm (mulconj_re z)))

/-- **`|Km|² ≤ |K|²H²`** for `‖m‖ ≤ H`. -/
theorem ksq_le_h (K : Cx) {m : Cx} {H : R} (hm : R.Le (norm m) H) :
    R.Le ((K * m) * conj (K * m)).re ((K * conj K).re * (H * H)) :=
  R.le_of_eqv_of_le (mulconj_mul K m) (R.mul_le_mul_left' (mulconj_nonneg K)
    (R.le_trans (mulconj_le_sq m) (rmul_le2 hm hm (R.le_trans (norm_nonneg m) hm) (norm_nonneg m))))

/-- **`x²|Km|² ≤ 64|K|²`** for `|x|·‖m‖ ≤ 8`. -/
theorem ksq_le_x (K : Cx) {m : Cx} {c : R} (hm : R.Le (R.abs c * norm m) (R.ofQ (mq 8))) :
    R.Le (R.abs c * R.abs c * ((K * m) * conj (K * m)).re) ((K * conj K).re * R.ofQ (mq 64)) := by
  have h0 := R.mul_nonneg (R.abs_nonneg c) (norm_nonneg m)
  have h1 : R.Le ((R.abs c * norm m) * (R.abs c * norm m)) (R.ofQ (mq 64)) :=
    R.le_trans (rmul_le2 hm hm (mq_nn 8) h0) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 8)) (.const (mq 8)))
      (e2 := .const (mq 64)) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA))
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (mulconj_mul K m)) (R.le_trans ?_
    (R.mul_le_mul_left' (mulconj_nonneg K) h1))
  have hs := R.mul_le_mul_left' (R.mul_nonneg (R.abs_nonneg c) (R.abs_nonneg c)) (mulconj_le_sq m)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (mulconj_nonneg K) hs) (R.le_of_eqv ?_))
  · exact RE.eqv [R.abs c, (K * conj K).re, (m * conj m).re] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 1) (.mul (.mul (.var 0) (.var 0)) (.var 2))) fun _ => by simp only [RE.ev]; qeqA
  · exact RE.eqv [R.abs c, (K * conj K).re, norm m]
      (e1 := .mul (.var 1) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2))))
      (e2 := .mul (.var 1) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive

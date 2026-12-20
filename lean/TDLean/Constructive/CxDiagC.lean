/-
  TDLean.Constructive.CxDiagC -- **D6 (Selberg): the universal constant, and the ε = 0 blocks**.

  * **`|C_ε| = |∫_{−S}^{S}R_ε| ≤ 32K_ε`** uniformly in `S = 4(L+1)` (`Cx.CR_bd`): geometric blocks of length 4
    (`intI_geoL`, `intI_geoR`) with `|R_ε| ≤ K_εe^{−i}` on the `i`-th block, by `Rpf_neg`, `Rpf_pos`.
  * **The ε = 0 diagonal on a block**: for `b + ℓ ≤ 0`, `e^{x/2}ψ(e^{x+ℓ}) = e^{−ℓ/2}G(x+ℓ)` is `½e^{−ℓ/2}` up to `5e^{x/2}`,
    so `|∫ₐᵇe^{x/2}ψ(e^{x+ℓ})dx − ½e^{−ℓ/2}(b−a)| ≤ 10e^{b/2}(b−a)` (`Cx.diag_blk`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDiagE
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem two_le_e : R.Le (R.ofQ (mq 2)) (R.exp (R.ofQ 1)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .add (.const 1) (.const 1)) fun _ => by
    simp only [RE.ev]; first | decide | (unfold Q.Eqv mq ofInt; decide) | qeqA)) (R.one_add_le_exp (R.ofQ_le (by decide)))

/-- `g_i = K e^{−i}` halves. -/
theorem geo_half (K : Nat) (i : Nat) :
    R.Le (R.ofQ (mq K) * R.exp (-R.ofQ (mq (i + 1))) + R.ofQ (mq K) * R.exp (-R.ofQ (mq (i + 1))))
      (R.ofQ (mq K) * R.exp (-R.ofQ (mq i))) := by
  have e1 : R.Eqv (R.exp (-R.ofQ (mq i))) (R.exp (-R.ofQ (mq (i + 1))) * R.exp (R.ofQ 1)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq i))) (e2 := .add (.neg (.const (mq (i + 1)))) (.const 1))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) (R.exp_add _ _)
  have h0 := R.exp_nonneg (-R.ofQ (mq (i + 1)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-R.ofQ (mq (i + 1)))] (e1 := .add (.mul (.const (mq K)) (.var 0))
    (.mul (.const (mq K)) (.var 0))) (e2 := .mul (.const (mq K)) (.mul (.var 0) (.const (mq 2)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
    (R.le_trans (R.mul_le_mul_left' (mq_nn K) (R.mul_le_mul_left' h0 two_le_e)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm e1))))

section Const
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **`|∫_{−S}^{S}R_ε| ≤ 32K_ε`**, `S = 4(L+1)`. -/
theorem CR_bd (e : Nat) (he : 1 ≤ e) {L M : Nat} (hSM : 4 * (L + 1) ≤ M) (hMA : M ≤ A) {ωR : Nat → Nat}
    (hR : UCI (Rpl A hy0 hcos e) M ωR) :
    R.Le (norm (intI (Rpl A hy0 hcos e) hR (negmq_abs_le' hSM) (mq_abs_le' hSM))) (R.ofQ (mq (32 * Kpf e))) := by
  have hg0 : ∀ i, R.Le (R.ofQ 0) (R.ofQ (mq (Kpf e)) * R.exp (-R.ofQ (mq i))) := fun i => R.mul_nonneg (mq_nn _) (R.exp_nonneg _)
  have hq0 : Q.Le (invSucc 3) ((1 + -invSucc e) * invSucc 1) := by
    unfold Q.Le invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  -- right half
  have R1 := intI_geoR hR (Rpl_resp A hy0 hcos e) (d := 4) (by omega) L 0 (4 * (L + 1)) (fun i => R.ofQ (mq (Kpf e)) * R.exp (-R.ofQ (mq i)))
    (by omega) hSM hg0 (geo_half _) (fun i _ y h1 h2 => by
      have hy0' : R.Le (R.ofQ 0) y := R.le_trans (mq_nn _) h1
      have hy : R.Le (R.abs y) (R.ofQ (mq A)) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg hy0')) (R.le_trans h2 (mqle (by omega)))
      refine R.le_of_eqv_of_le (norm_respects (Rpl_eqv A hy0 hcos e hy)) (R.le_trans (Rpf_pos e hy hy0')
        (R.mul_le_mul_left' (mq_nn _) (R.exp_mono (R.neg_le_neg (R.le_trans (mqle (by omega)) h1))))))
  -- left half
  have L1 := intI_geoL hR (Rpl_resp A hy0 hcos e) (d := 4) (by omega) L 0 (4 * (L + 1)) (fun i => R.ofQ (mq (Kpf e)) * R.exp (-R.ofQ (mq i)))
    (by omega) hSM hg0 (geo_half _) (fun i _ y h1 h2 => by
      have hyn : R.Le y (R.ofQ 0) := R.le_trans h2 (R.le_trans (R.neg_le_neg (mq_nn _)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
        (e2 := .const 0) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)))
      have hy : R.Le (R.abs y) (R.ofQ (mq A)) := R.le_trans (R.le_of_eqv (abs_of_nonpos' hyn)) (R.le_trans (R.neg_le_neg h1)
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq (0 + 4 * (i + 1))))) (e2 := .const (mq (0 + 4 * (i + 1))))
          fun _ => by simp only [RE.ev]; qeqA)) (mqle (by omega))))
      refine R.le_of_eqv_of_le (norm_respects (Rpl_eqv A hy0 hcos e hy)) (R.le_trans (Rpf_neg e hy hyn)
        (R.mul_le_mul_left' (mq_nn _) (R.exp_mono ?_)))
      -- `(1−ε)/2 · y ≤ −i` from `y ≤ −4i`
      have hy4 : R.Le y (-R.ofQ (mq (4 * i))) := R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .const (-mq (0 + 4 * i)))
        (e2 := .neg (.const (mq (4 * i)))) fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den]; push_cast; iring))
      have hqn : Q.Le 0 ((1 + -invSucc e) * invSucc 1) := Q.le_trans (invSucc_nonneg 3) hq0
      refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hqn) hy4) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const ((1 + -invSucc e) * invSucc 1)) (.neg (.const (mq (4 * i)))))
        (e2 := .neg (.mul (.const ((1 + -invSucc e) * invSucc 1)) (.const (mq (4 * i))))) fun _ => by simp only [RE.ev]; qeqA))
        (R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq i)) (e2 := .mul (.const (invSucc 3)) (.const (mq (4 * i))))
          fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring))
          (R.mul_le_mul_nonneg (R.ofQ_le hq0) (mq_nn _))))))
  have hz : Q.Le (Q.abs (mq 0)) (mq M) := mq_abs_le' (Nat.zero_le M)
  have sp := intI_split hR (Rpl_resp A hy0 hcos e) (negmq_abs_le' hSM) hz (mq_abs_le' hSM)
    (show Q.Lt (-mq (4 * (L + 1))) (mq 0) by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)
    (show Q.Lt (mq 0) (mq (4 * (L + 1))) by unfold Q.Lt mq ofInt; push_cast; omega)
  have eL := intI_endpoints hR hR (Rpl_resp A hy0 hcos e) (Q.eqv_refl (-mq (4 * (L + 1))))
    (show Q.Eqv (mq 0) (-mq 0) by unfold Q.Eqv mq ofInt; decide) (negmq_abs_le' hSM) hz (negmq_abs_le' hSM) (negmq_abs_le' (Nat.zero_le M))
  refine R.le_of_eqv_of_le (norm_respects sp) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (norm_respects eL) L1) R1) (R.le_of_eqv ?_)))
  have ee : R.Eqv (R.exp (-R.ofQ (mq 0))) (R.ofQ 1) := R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq 0)))
    (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)) R.exp_zero
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ee))
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ee))) ?_
  exact RE.eqv [] (e1 := .add (.mul (.mul (.const (mq 4)) (.const (mq 4))) (.mul (.const (mq (Kpf e))) (.const 1)))
    (.mul (.mul (.const (mq 4)) (.const (mq 4))) (.mul (.const (mq (Kpf e))) (.const 1))))
    (e2 := .const (mq (32 * Kpf e))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **The ε = 0 diagonal integrand** `e^{x/2}ψ(e^{x+ℓ})`. -/
abbrev D0g (ℓ : R) (x : R) : Cx := ofR (R.exp (R.ofQ (invSucc 1) * x)) * psL A hy0 hcos (x + ℓ)

include hy0 hcos in
theorem d0_pt {ℓ x : R} (hz : R.Le (R.abs (x + ℓ)) (R.ofQ (mq A))) :
    Eqv (D0g A hy0 hcos ℓ x) (ofR (R.exp (-(R.ofQ (invSucc 1) * ℓ))) * gzR A (x + ℓ)) := by
  refine eqv_trans (mul_respects (ofR_respects' ?_) (psL_eq A hy0 hcos hz)) (eqv_symm (ofR_mul_assoc _ _ _))
  refine R.eqv_trans ?_ (R.exp_add _ _)
  exact R.exp_respects (RE.eqv [x, ℓ] (e1 := .mul (.const (invSucc 1)) (.var 0))
    (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 1))) (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))) fun _ => by
      simp only [RE.ev]; qeqA)

include hy0 hcos in
/-- **`|∫ₐᵇe^{x/2}ψ(e^{x+ℓ})dx − ½e^{−ℓ/2}(b − a)| ≤ 10e^{b/2}(b − a)`** for `b + ℓ ≤ 0`. -/
theorem diag_blk {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) {M : Nat} (hMA : M + Rb ≤ A) (hM : 1 ≤ M)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) (hbl : R.Le (R.ofQ b + ℓ) (R.ofQ 0))
    {ω : Nat → Nat} (hD : UCI (D0g A hy0 hcos ℓ) M ω) :
    R.Le (norm (intI (D0g A hy0 hcos ℓ) hD ha hb + -((ofR (R.exp (-(R.ofQ (invSucc 1) * ℓ))) * ofR (R.ofQ (invSucc 1))) *
      ofR (R.ofQ b + -R.ofQ a))))
      (R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ b) * R.ofQ (Q.abs (b - a)) +
        R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ b) * R.ofQ (Q.abs (b - a))) := by
  iset c0 := ofR (R.exp (-(R.ofQ (invSucc 1) * ℓ))) * ofR (R.ofQ (invSucc 1))
  have hs := uci_sub hD (uciC c0 M)
  have hn : UCI (fun _ => -c0) M (fun _ => 0) := uci_neg (uciC c0 M)
  have e := intI_add hD hn hs ha hb
  have e2 := intI_neg (uciC c0 M) hn ha hb
  have e3 := intI_const c0 hM ha hb
  have hk0 := R.exp_nonneg (-(R.ofQ (invSucc 1) * ℓ))
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ b)) := R.mul_nonneg (mq_nn 5) (R.exp_nonneg _)
  have hB : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) →
      R.Le (norm (D0g A hy0 hcos ℓ y + -c0)) (R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ b)) := by
    intro y h1 h2
    have hy : R.Le (R.abs y) (R.ofQ (mq M)) := R.abs_le_of_both (R.le_trans h2 (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hb)))
      (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_ofQ_le ha))))
    have hz := abs_shift_le hy hℓ hMA
    have hz0 : R.Le (y + ℓ) (R.ofQ 0) := R.le_trans (R.add_le_add h2 (R.le_refl _)) hbl
    have hG := gz_neg hz hz0
    have ee : Eqv (D0g A hy0 hcos ℓ y + -c0) (ofR (R.exp (-(R.ofQ (invSucc 1) * ℓ))) * (gzR A (y + ℓ) + -ofR (R.ofQ (invSucc 1)))) :=
      eqv_trans (add_respects (d0_pt A hy0 hcos hz) (eqv_refl _)) (cmsub_alg _ _ _)
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects ee) (R.eqv_trans (norm_ofR_mul _ _)
      (R.mul_respects (R.abs_of_nonneg hk0) (R.eqv_refl _)))) (R.le_trans (R.mul_le_mul_left' hk0 hG) ?_)
    -- `e^{−ℓ/2}·5e^{(y+ℓ)/2} = 5e^{y/2} ≤ 5e^{b/2}`
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (-(R.ofQ (invSucc 1) * ℓ)), R.exp (R.ofQ (invSucc 1) * (y + ℓ))]
      (e1 := .mul (.var 0) (.mul (.const (mq 5)) (.var 1))) (e2 := .mul (.const (mq 5)) (.mul (.var 0) (.var 1))) fun _ => by
        simp only [RE.ev]; qeqA) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects
          (RE.eqv [y, ℓ] (e1 := .add (.neg (.mul (.const (invSucc 1)) (.var 1))) (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))))
            (e2 := .mul (.const (invSucc 1)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA))))))
      (R.mul_le_mul_left' (mq_nn 5) (R.exp_mono (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h2)))
  have hI := intI_bound_on hs ha hb hab hC0 hB
  refine R.le_of_eqv_of_le (norm_respects ?_) hI
  exact eqv_symm (eqv_trans e (add_respects (eqv_refl _) (eqv_trans e2 (neg_respects e3))))

end Const

end Cx

end TDLean.Constructive

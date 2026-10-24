/-
  TDLean.Constructive.CxZetaDNear1 -- **W348: EF11g, `ζ′` bounded through Cauchy's estimate**.

  * **`Cx.zetaD_cauchy`**: if `|ζ_C| ≤ M` on the box of half-width `4/(m+1)` around (a rational reading of) `s₀`,
    then `‖ζ_C′(s₀)‖ ≤ 8(m+1)(M+1)` (`Cx.deriv_err_pt` with the zero polynomial on the clamped `ζ_C`, `Cx.zT`).
  With `|ζ| = O(log T)` on `Re s ≥ 1 − 1/log T` (`Cx.zeta_log_bound`) and `m ≈ log T`, this is `ζ′ = O(log² T)` near
  the line `Re s = 1`, the input for `ζ′/ζ` there.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLeftLogd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem hz2_alg (X : Cx) : Eqv (X + -(ofR (R.ofQ 0) * ofR (R.ofQ 0))) (X) :=
  ⟨RE.eqv [(X).re, (X).im]
      (e1 := (.add (.var 0) (.neg (.add (.mul (.const 0) (.const 0)) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im]
      (e1 := (.add (.var 1) (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0))))))
      (e2 := (.var 1))
      fun v => by qr2⟩


section
variable {j S k m : Nat} {s0 : Cx}
  (hbox : ∀ s, Box (rqa (32 * m + 31) s0).1 (rqa (32 * m + 31) s0).2 (mq 4 * rho m) s → CDom j S k s)
  {Mz : Nat}
  (hZ : ∀ s (hs : CDom j S k s), Box (rqa (32 * m + 31) s0).1 (rqa (32 * m + 31) s0).2 (mq 4 * rho m) s →
    R.Le (norm (zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩)) (R.ofQ (mq Mz)))

include hZ in
/-- **Cauchy's estimate for `ζ_C′`.** -/
theorem zetaD_cauchy :
    R.Le (norm (zetaCD j S k s0 (hbox s0 (box_self m s0))))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc 0 * mq (Mz + 1))) := by
  have hT := zT_hasDeriv (hwb4 m) hbox (Q.le_refl _)
  have hG := mulD hT (const_hasDerivOnD _ (ofR (R.ofQ (invSucc Mz))))
    (BF := 2 * (k + 1) + etaB j S) (BF' := 2 * (k + 1) * (2 * (k + 1)) + etaDB j S) (BG := 1) (BG' := 0)
    (fun z _ => zT_bd (hwb4 m) hbox z) (fun z _ => zTD_bd (hwb4 m) hbox z)
    (fun _ _ => norm_ofR_invSucc_le _) (fun _ _ => norm_zero_le0)
  have hc := clampSq_eqv (box_self m s0)
  have de := deriv_err_pt (x := s0) hG
    (fun e => mul_respects (zetaC_resp (hbox _ (clampSq_box (hwb4 m) _)) (hbox _ (clampSq_box (hwb4 m) _)) (clampSq_respects _ _ _ e)) (eqv_refl _))
    (fun e => add_respects (mul_respects (zetaCD_resp (hbox _ (clampSq_box (hwb4 m) _)) (hbox _ (clampSq_box (hwb4 m) _)) (clampSq_respects _ _ _ e)) (eqv_refl _))
      (mul_respects (zetaC_resp (hbox _ (clampSq_box (hwb4 m) _)) (hbox _ (clampSq_box (hwb4 m) _)) (clampSq_respects _ _ _ e)) (eqv_refl _)))
    (fun z _ => bd_mul (zT_bd (hwb4 m) hbox z) (norm_ofR_invSucc_le _))
    (fun z _ => bd_add (bd_mul (zTD_bd (hwb4 m) hbox z) (norm_ofR_invSucc_le _)) (bd_mul (zT_bd (hwb4 m) hbox z)
      norm_zero_le0))
    (ctr (rqa (32 * m + 31) s0).1 (rqa (32 * m + 31) s0).2) (Rc := 4)
    (fun z hz => R.le_trans hz (R.ofQ_le (by unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)))
    (κ := ofR (R.ofQ 0)) (Cκ := 0) norm_zero_le0 [] (A := 0) (fun v _ => by
      have hb := hZ _ (hbox _ (clampSq_box (hwb4 m) v)) (clampSq_box (hwb4 m) v)
      refine R.le_of_eqv_of_le (norm_respects (hz2_alg _)) (R.le_trans (norm_mul_le _ _) (R.le_trans
        (rmul_le2 hb (norm_ofR_invSucc_le' Mz) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.ofQ_le (ns_le Mz)))))
  have e1 : Eqv (zTD (hwb4 m) hbox s0 * ofR (R.ofQ (invSucc Mz)) + zT (hwb4 m) hbox s0 * ofR (R.ofQ 0) +
      -Hp' (ctr (rqa (32 * m + 31) s0).1 (rqa (32 * m + 31) s0).2) (ofR (R.ofQ 0)) [] s0)
      (zetaCD j S k s0 (hbox s0 (box_self m s0)) * ofR (R.ofQ (invSucc Mz))) :=
    eqv_trans (fd2_alg _ _ _) (mul_respects (zetaCD_resp (hbox _ (clampSq_box (hwb4 m) _)) (hbox s0 (box_self m s0)) hc) (eqv_refl _))
  have t := R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects e1) (R.eqv_trans (norm_mul_ofR' _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.eqv_refl _))))) de
  have t2 := R.mul_le_mul_ofQ (ofInt_nonneg (Mz + 1)) t
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans t2 (R.le_of_eqv ?_))
  · exact RE.eqv [norm (zetaCD j S k s0 (hbox s0 (box_self m s0)))] (e1 := .var 0)
      (e2 := .mul (.const (mq (Mz + 1))) (.mul (.const (invSucc Mz)) (.var 0))) fun v => by qrpr
  · exact RE.eqv [] (e1 := .mul (.const (mq (Mz + 1))) (.const (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc 0)))
      (e2 := .const (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc 0 * mq (Mz + 1))) fun v => by qrpr

end

end Cx

end TDLean.Constructive

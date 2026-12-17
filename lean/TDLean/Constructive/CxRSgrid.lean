/-
  TDLean.Constructive.CxRSgrid -- **F2 (Selberg): grid sums against integrals**.

  On the clamped grid `t_i = T₀ + iδ` (`i ≤ K′ ≤ J_m`), the left Riemann sum of `[T₀, T₀ + (K′+1)δ]` with `K′+1` steps is
  `Σ_{i≤K′} f(t_i)δ`, so **`Σ_{i≤K′} Re f(t_i)·δ ≤ Re∫_{T₀}^{T₀+(K′+1)δ} f + (K′+1)δ/(k+1)`** once `δ ≤ 1/(ω(2k+1)+1)`
  (`Cx.rs_grid`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFk
import TDLean.Constructive.CxGamLine
import TDLean.Constructive.CxGamSharp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem step_grid (T0 δ : Q) (K' : Nat) : Q.Eqv (R.step T0 (T0 + mq (K' + 1) * δ) K') δ := by
  unfold R.step Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def]; push_cast; iring

theorem pt_grid (T0 δ : Q) (K' i : Nat) (Jm : Nat) (hi : i ≤ Jm) :
    Q.Eqv (R.pt T0 (T0 + mq (K' + 1) * δ) K' i) (tgc T0 δ Jm i) := by
  show Q.Eqv (T0 + ofInt (i : Int) * R.step T0 (T0 + mq (K' + 1) * δ) K') (T0 + mq (min i Jm) * δ)
  rw [Nat.min_eq_left hi]
  exact Q.add_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) (step_grid T0 δ K'))

/-- **Grid sums are Riemann sums.** -/
theorem rs_grid {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    {T0 δ : Q} (hδ : Q.Le 0 δ) {K' Jm : Nat} (hK : K' ≤ Jm) (ha : Q.Le (Q.abs T0) (mq M))
    (hb : Q.Le (Q.abs (T0 + mq (K' + 1) * δ)) (mq M)) (k : Nat) (hmesh : Q.Le δ (invSucc (ω (2 * k + 1)))) :
    R.Le (R.sumR (fun i => (f (R.ofQ (tgc T0 δ Jm i))).re) K' * R.ofQ δ)
      ((intI f hf ha hb).re + R.ofQ (invSucc k * (mq (K' + 1) * δ))) := by
  have hst := step_grid T0 δ K'
  have hm : Q.Le (Q.abs (R.step T0 (T0 + mq (K' + 1) * δ) K')) (invSucc (ω (2 * k + 1))) :=
    Q.le_of_eqv_of_le (Q.eqv_trans (Q.eqv_symm (Q.abs_of_nonneg hδ)) (Q.abs_respects (Q.eqv_symm hst))) hmesh
  have I1 := R.integral_spec (reUCI hf) ha hb k K' hm
  have hRS : R.Eqv (R.RS (fun x => (f x).re) T0 (T0 + mq (K' + 1) * δ) K')
      (R.sumR (fun i => (f (R.ofQ (tgc T0 δ Jm i))).re) K' * R.ofQ δ) := by
    unfold R.RS
    refine R.eqv_trans (R.sumR_congr fun i hi => R.mul_respects (hfe _ _ (R.ofQ_eqv (pt_grid T0 δ K' i Jm (by omega)))).1
      (R.ofQ_eqv hst)) (sumR_mulR _ _ K')
  have hlen : Q.Eqv (Q.abs (T0 + mq (K' + 1) * δ - T0)) (mq (K' + 1) * δ) := by
    refine Q.eqv_trans (Q.abs_respects ?_) (Q.abs_of_nonneg (Q.mul_nonneg (ofInt_nonneg _) hδ))
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, sub_def, mq, ofInt]; push_cast; iring
  refine R.le_trans (R.le_of_eqv (R.eqv_symm hRS)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [(intI f hf ha hb).re, R.RS (fun x => (f x).re) T0 (T0 + mq (K' + 1) * δ) K']
    (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun _ => by qfm))
    (R.add_le_add (R.le_refl _) (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
      (R.le_trans I1 (R.le_of_eqv (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) hlen))))))

/-- **Stirling at height `y` near `π/2`**: for `0 ≤ t ≤ T`, `π/2 − y ≤ 1/(T+1)`:
  `e^{ty/2}‖π^{−w}Γ(w)‖ ≥ G^{−1}·e^{−(¼log(T+1) + ½)}`, `G = kapG = 8` (W716, via `Cx.zgam_norm8`). -/
theorem kappa_lb {t : R} {T : Nat} (ht0 : R.Le (R.ofQ 0) t) (ht : R.Le t (R.ofQ (mq T)))
    (hZ : R.Le (R.ofQ (mq Z0)) (norm (wLine t))) {y : Q} (hy : R.Le R.piHalf (R.ofQ y + R.ofQ (invSucc T))) :
    R.Le (R.ofQ (invSucc (kapG - 1)) * R.exp (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1))))
      (R.exp (R.ofQ (invSucc 1) * t * R.ofQ y) * norm (zGam t)) := by
  have habs : R.Eqv (R.abs t) t := R.abs_of_nonneg ht0
  have hZG := zgam_norm8 t ht0 ht (wLine_im47 ht0 hZ)
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (kapG - 1))) := R.ofQ_le (invSucc_nonneg _)
  -- `π/2·t ≤ y t + 1`
  have h1 : R.Le (R.piHalf * t) (R.ofQ y * t + R.ofQ 1) := by
    refine R.le_trans (R.mul_le_mul_nonneg hy ht0) ?_
    have h2 : R.Le (R.ofQ (invSucc T) * t) (R.ofQ 1) := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg T)) ht)
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ y, R.ofQ (invSucc T), t] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) fun _ => by qfm)) (R.add_le_add (R.le_refl _) h2)
  have hexp : R.Le (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1)))
      (R.ofQ (invSucc 1) * t * R.ofQ y + -(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t))) := by
    refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.add_le_add (R.le_refl _)
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) habs)) h1)))))
    exact R.le_of_eqv (RE.eqv [t, R.ofQ y, R.lnat T] (e1 := .neg (.add (.mul (.const (invSucc 3)) (.var 2)) (.const (invSucc 1))))
      (e2 := .add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)) (.neg (.add (.mul (.const (invSucc 3)) (.var 2))
        (.mul (.const (invSucc 1)) (.add (.mul (.var 1) (.var 0)) (.const 1)))))) fun _ => by qfm)
  refine R.le_trans (R.mul_le_mul_left' hc0 (R.exp_mono hexp)) (R.le_trans (R.le_of_eqv ?_)
    (R.mul_le_mul_left' (R.exp_nonneg _) hZG))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)) ?_
  exact RE.eqv [R.ofQ (invSucc (kapG - 1)), R.exp (R.ofQ (invSucc 1) * t * R.ofQ y),
      R.exp (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t)))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun _ => by qfm

/-- **`Σ_{n≤N₀}(n+1)^{−½} ≤ 2(M+1)`** for `N₀ + 1 = M² + 2M`. -/
theorem X_le {N0 M : Nat} (hN : N0 + 1 = M * M + 2 * M) :
    R.Le (R.sumR (fun n => R.abs (xH n)) N0) (R.ofQ (mq 2) * R.ofQ (mq (M + 1))) := by
  have hmono : R.Le (R.rpowNeg (-R.ofQ (invSucc 1)) N0) (R.rpowNeg (-R.ofQ (invSucc 1)) (N0 + 1)) := by
    unfold R.rpowNeg
    refine R.exp_mono ?_
    have hl := R.lnat_le (Nat.le_succ N0)
    have e1 : R.Eqv (-(-R.ofQ (invSucc 1) * R.lnat N0)) (R.ofQ (invSucc 1) * R.lnat N0) :=
      RE.eqv [R.lnat N0] (e1 := .neg (.mul (.neg (.const (invSucc 1))) (.var 0))) (e2 := .mul (.const (invSucc 1)) (.var 0))
        fun _ => by qfm
    have e2 : R.Eqv (-(-R.ofQ (invSucc 1) * R.lnat (N0 + 1))) (R.ofQ (invSucc 1) * R.lnat (N0 + 1)) :=
      RE.eqv [R.lnat (N0 + 1)] (e1 := .neg (.mul (.neg (.const (invSucc 1))) (.var 0))) (e2 := .mul (.const (invSucc 1)) (.var 0))
        fun _ => by qfm
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hl) (R.le_of_eqv (R.eqv_symm e2)))
  have hsq : R.Eqv (R.rpowNeg (-R.ofQ (invSucc 1)) (N0 + 1) * R.rpowNeg (-R.ofQ (invSucc 1)) (N0 + 1))
      (R.ofQ (mq (M + 1)) * R.ofQ (mq (M + 1))) := by
    have e := rpow_sqM (-R.ofQ (invSucc 1)) hN
    refine R.eqv_trans (R.mul_respects e e) (R.eqv_trans (R.mul_respects (rpow_nhalf_sq M) (rpow_nhalf_sq M)) (R.eqv_refl _))
  have hpb : R.PosBound (R.ofQ (mq (M + 1))) := R.posBound_of_ge 0 (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; push_cast; omega))
  have hT : R.Le (R.rpowNeg (-R.ofQ (invSucc 1)) (N0 + 1)) (R.ofQ (mq (M + 1))) :=
    R.le_of_sq_le_pos hpb (R.exp_nonneg _) (R.le_of_eqv hsq)
  refine R.le_trans (R.le_of_eqv (R.sumR_congr fun n _ => R.abs_of_nonneg (R.exp_nonneg _))) (R.le_trans (hsum_le N0)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans hmono hT)))

end Cx

end TDLean.Constructive

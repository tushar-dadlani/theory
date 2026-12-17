/-
  TDLean.Constructive.CxLineSeries -- **integrals of series**: `∫ Σₘ fₘ = Σₘ ∫ fₘ`.

  Under a product bound `‖fₘ(u)‖ ≤ K (m+1)^{−1−δ} (n+1)^{−2}` for `|u| ≥ n`: tails of series with
  real coefficients (`Cx.dLim_tail_real`), the limit function is locally uniformly continuous and
  decays, and its integral is the limit of the integrals of the partial sums, which are finite sums
  of integrals.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGammaScale
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Tails with real constants -/

theorem dtail_real {f : Nat → Cx} {c : R} {j : Nat} (hc : R.Le (R.ofQ 0) c)
    (hf : ∀ m, R.Le (norm (f m)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m)) (M : Nat) :
    ∀ d, R.Le (norm (dsum f (M + d) + -dsum f M))
      (c * (R.ofQ (mq (j + 1)) * (R.rpowNeg (R.ofQ (invSucc j)) M +
        -R.rpowNeg (R.ofQ (invSucc j)) (M + d))))
  | 0 => by
    rw [Nat.add_zero]
    exact R.le_of_eqv_of_le (norm_zero_eqv ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩) (R.le_of_eqv
      (RE.eqv [c, R.rpowNeg (R.ofQ (invSucc j)) M] (e1 := .const 0)
        (e2 := .mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 1)))))
        fun v => by qringc))
  | d + 1 => by
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (dtail_real hc hf M d) (R.le_trans (hf (M + d + 1))
        (R.mul_le_mul_left' hc (R.rpow_tele' j (M + d))))) (R.le_of_eqv ?_)))
    exact RE.eqv [c, R.rpowNeg (R.ofQ (invSucc j)) M, R.rpowNeg (R.ofQ (invSucc j)) (M + d),
        R.rpowNeg (R.ofQ (invSucc j)) (M + d + 1)]
      (e1 := .add (.mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 2)))))
        (.mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 2) (.neg (.var 3))))))
      (e2 := .mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 3)))))
      fun v => by qring

/-- **The tail of a series**: `‖Σ fₘ − Σ_{m ≤ M} fₘ‖ ≤ c (j+1) (M+1)^{−δ}`. -/
theorem dLim_tail_real {f : Nat → Cx} {K j : Nat} (hf' : DBound f K j) {c : R}
    (hc : R.Le (R.ofQ 0) c)
    (hf : ∀ m, R.Le (norm (f m)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m)) (M : Nat) :
    R.Le (norm (dLim f hf' + -dsum f M))
      (c * (R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) M)) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf' k (M + dμ K j k) (Nat.le_add_left _ _)
  have t := dtail_real hc hf M (dμ K j k)
  have hr := R.rpow_nonneg (R.ofQ (invSucc j)) (M + dμ K j k)
  have hcm := R.mul_nonneg hc (R.ofQ_le (ofInt_nonneg (j + 1)))
  refine R.le_of_eqv_of_le (norm_respects (dlim_alg _ (dsum f (M + dμ K j k)) _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) e) t)
      ?_))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (RE.eqv [c,
    R.rpowNeg (R.ofQ (invSucc j)) M, R.rpowNeg (R.ofQ (invSucc j)) (M + dμ K j k)]
    (e1 := .mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 2)))))
    (e2 := .add (.mul (.var 0) (.mul (.const (mq (j + 1))) (.var 1)))
      (.neg (.mul (.mul (.var 0) (.const (mq (j + 1)))) (.var 2)))) fun v => by qring)
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg hcm hr)))
      (R.le_of_eqv (RE.eqv [c * (R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) M)]
        (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2)))))
    (R.le_of_eqv ?_)
  exact RE.eqv [c * (R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) M)]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-- `‖Σ fₘ‖ ≤ c (j+2)`. -/
theorem dLim_norm_real {f : Nat → Cx} {K j : Nat} (hf' : DBound f K j) {c : R}
    (hc : R.Le (R.ofQ 0) c)
    (hf : ∀ m, R.Le (norm (f m)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m)) :
    R.Le (norm (dLim f hf')) (c * R.ofQ (mq (j + 2))) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf' k (dμ K j k) (Nat.le_refl _)
  have b := dsum_le_real' hc hf (dμ K j k)
  refine R.le_of_eqv_of_le (norm_respects (dlsub_alg (dsum f (dμ K j k)) _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add b (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv
      (R.add_respects (R.eqv_refl _) (two_k_eqv k)))))

theorem dsum_neg' (g : Nat → Cx) : ∀ N, Eqv (dsum (fun n => -g n) N) (-dsum g N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_neg' g N) (eqv_refl _))
      ⟨RE.eqv [(dsum g N).re, (g (N + 1)).re] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
          (e2 := .neg (.add (.var 0) (.var 1))) fun v => by qring,
       RE.eqv [(dsum g N).im, (g (N + 1)).im] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
          (e2 := .neg (.add (.var 0) (.var 1))) fun v => by qring⟩

theorem nn_sub_alg (D L : Cx) : Eqv (-D + -(-L)) (-(D + -L)) :=
  ⟨RE.eqv [D.re, L.re] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring,
   RE.eqv [D.im, L.im] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring⟩

theorem dLim_neg {g : Nat → Cx} {K K' j j' : Nat} (hg : DBound g K j)
    (hng : DBound (fun n => -g n) K' j') : Eqv (dLim (fun n => -g n) hng) (-dLim g hg) :=
  dLim_eqv_of hng (C := 2) (fun k => dμ K j k) fun k N hN =>
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (dsum_neg' g N) (eqv_refl _))
      (nn_sub_alg _ _))) (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (dLim_spec hg k N hN)
        (R.le_of_eqv (two_k_eqv k))))

theorem DBound_neg {g : Nat → Cx} {K j : Nat} (hg : DBound g K j) : DBound (fun n => -g n) K j :=
  fun n => R.le_of_eqv_of_le (norm_neg _) (hg n)

/-- **Close integrands, close integrals**: `‖F − G‖ ≤ c (n+1)^{−2}` on `u ≥ n` gives
  `‖∫_0^∞ F − ∫_0^∞ G‖ ≤ 4c`. -/
theorem HInt_diff_le {F G : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC F ω)
    (hD : RDecay F K) (hU' : LocUC G ω') (hD' : RDecay G K') {c : R} (hc : R.Le (R.ofQ 0) c)
    (hb : ∀ n u, R.Le (R.ofQ (mq n)) u →
      R.Le (norm (F u + -G u)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)) :
    R.Le (norm (HInt F hU hD + -HInt G hU' hD')) (c * R.ofQ (mq 4)) := by
  have hp : ∀ n, R.Le (norm (hpiece F hU n + -hpiece G hU' n))
      ((R.ofQ (mq 2) * c) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
    intro n
    have u1 := pc_uc hU (argR_abs n)
    have u2 := pc_uc hU' (argR_abs n)
    have u2n := uci_neg u2
    have u12 := uci_add u1 u2n
    have e1 := intI_add u1 u2n u12 q_abs0 q_abs1
    have e2 := intI_neg u2 u2n q_abs0 q_abs1
    have hC := R.mul_nonneg hc (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n)
    have b := intI_bound_R u12 q_abs0 q_abs1 hC fun τ _ => hb n _ (argR_ge n τ)
    refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_trans b (R.le_of_eqv (R.eqv_trans (q10_eqv _) (RE.eqv
        [c, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
        (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) fun v => by qring))))
  have hDD := DBound_add (hpiece_bound hU hD) (DBound_neg (hpiece_bound hU' hD'))
  have eA := dLim_add (hpiece_bound hU hD) (DBound_neg (hpiece_bound hU' hD')) hDD
  have eN := dLim_neg (hpiece_bound hU' hD') (DBound_neg (hpiece_bound hU' hD'))
  have hN := dLim_norm_real hDD (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hc) hp
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans eA (add_respects (eqv_refl _) eN))))
    (R.le_trans hN (R.le_of_eqv (RE.eqv [c] (e1 := .mul (.mul (.const (mq 2)) (.var 0))
      (.const (mq (0 + 2)))) (e2 := .mul (.var 0) (.const (mq 4))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den]; first | iring | (push_cast; iring))))

/-! ## Finite sums of functions -/

theorem locuc_add {f g : R → Cx} {ω1 ω2 : Nat → Nat → Nat} (hf : LocUC f ω1) (hg : LocUC g ω2) :
    LocUC (fun u => f u + g u) (fun A k => ω1 A (2 * k + 1) + ω2 A (2 * k + 1)) :=
  fun A k x y hx hy hxy => R.le_of_eqv_of_le (norm_respects (add2_alg _ _ _ _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (hf A _ x y hx hy (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))
      (hg A _ x y hx hy (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1)))
        (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k)) fun v => by
          simp only [RE.ev]; exact invSucc_double k))))

/-- The modulus of a partial sum `Σ_{m ≤ M} fₘ`. -/
def ωS (ω : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0 => ω 0
  | M + 1 => fun A k => ωS ω M A (2 * k + 1) + ω (M + 1) A (2 * k + 1)

theorem locuc_dsum {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} (hU : ∀ m, LocUC (f m) (ω m)) :
    ∀ M, LocUC (fun u => dsum (fun m => f m u) M) (ωS ω M)
  | 0 => hU 0
  | M + 1 => locuc_add (locuc_dsum hU M) (hU (M + 1))

theorem rdecay_add {f g : R → Cx} {K K' : Nat} (hf : RDecay f K) (hg : RDecay g K') :
    RDecay (fun u => f u + g u) (K + K') := fun n u hu =>
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hf n u hu) (hg n u hu)) (R.le_of_eqv
    (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .add (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq K')) (.var 0)))
      (e2 := .mul (.const (mq (K + K'))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; first | iring | (push_cast; iring))))

theorem rdecay_dsum {f : Nat → R → Cx} {K : Nat} (hD : ∀ m, RDecay (f m) K) :
    ∀ M, RDecay (fun u => dsum (fun m => f m u) M) (K * (M + 1))
  | 0 => by rw [show K * (0 + 1) = K by omega]; exact hD 0
  | M + 1 => by
    rw [show K * (M + 1 + 1) = K * (M + 1) + K by iring]
    exact rdecay_add (rdecay_dsum hD M) (hD (M + 1))

/-- **Finite sums commute with `∫_0^∞`.** -/
theorem HInt_dsum {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} {K : Nat}
    (hU : ∀ m, LocUC (f m) (ω m)) (hD : ∀ m, RDecay (f m) K) : ∀ M,
    Eqv (HInt (fun u => dsum (fun m => f m u) M) (locuc_dsum hU M) (rdecay_dsum hD M))
      (dsum (fun m => HInt (f m) (hU m) (hD m)) M)
  | 0 => HInt_congr (locuc_dsum hU 0) (rdecay_dsum hD 0) (hU 0) (hD 0) fun _ => eqv_refl _
  | M + 1 => eqv_trans (HInt_add (locuc_dsum hU M) (rdecay_dsum hD M) (hU (M + 1)) (hD (M + 1))
      (locuc_dsum hU (M + 1)) (rdecay_dsum hD (M + 1)))
      (add_respects (HInt_dsum hU hD M) (eqv_refl _))

/-! ## Series of functions -/

/-- `(n+1)^{−2}`. -/
abbrev r2 (n : Nat) : R := R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n

/-- **The product bound** `‖fₘ(u)‖ ≤ K (m+1)^{−1−1/(j+1)} (n+1)^{−2}` for `|u| ≥ n`. -/
def TPB (f : Nat → R → Cx) (K j : Nat) : Prop :=
  ∀ m n u, R.Le (R.ofQ (mq n)) (R.abs u) →
    R.Le (norm (f m u)) ((R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) * r2 n)

theorem r2_zero : R.Eqv (r2 0) (R.ofQ 1) := rpow_zero_eqv _

theorem swap_alg (a b c : R) : R.Eqv ((a * b) * c) ((a * c) * b) :=
  RE.eqv [a, b, c] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by qring

theorem tpb_dbound {f : Nat → R → Cx} {K j : Nat} (hP : TPB f K j) (u : R) :
    DBound (fun m => f m u) K j := fun m =>
  R.le_trans (hP m 0 u (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg _)))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv
      [R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) fun v => by qringc)))

/-- **The sum** `F(u) = Σₘ fₘ(u)`. -/
def tsumF (f : Nat → R → Cx) {K j : Nat} (hP : TPB f K j) (u : R) : Cx :=
  dLim (fun m => f m u) (tpb_dbound hP u)

theorem tpb_at {f : Nat → R → Cx} {K j : Nat} (hP : TPB f K j) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) (R.abs u)) (m : Nat) :
    R.Le (norm (f m u)) ((R.ofQ (mq K) * r2 n) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) :=
  R.le_trans (hP m n u hu) (R.le_of_eqv (swap_alg _ _ _))

theorem c_nonneg (K n : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq K) * r2 n) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)

/-- **The tail**: `‖F(u) − Σ_{m ≤ M} fₘ(u)‖ ≤ K (n+1)^{−2} (j+1) (M+1)^{−δ}` for `|u| ≥ n`. -/
theorem tsum_tail {f : Nat → R → Cx} {K j : Nat} (hP : TPB f K j) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) (R.abs u)) (M : Nat) :
    R.Le (norm (tsumF f hP u + -dsum (fun m => f m u) M))
      ((R.ofQ (mq K) * r2 n) * (R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) M)) :=
  dLim_tail_real (tpb_dbound hP u) (c_nonneg K n) (tpb_at hP hu) M

theorem tdecay_tsum {f : Nat → R → Cx} {K j : Nat} (hP : TPB f K j) :
    TDecay (tsumF f hP) (K * (j + 2)) := fun n u hu =>
  R.le_trans (dLim_norm_real (tpb_dbound hP u) (c_nonneg K n) (tpb_at hP hu)) (R.le_of_eqv
    (RE.eqv [r2 n] (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.const (mq (j + 2))))
      (e2 := .mul (.const (mq (K * (j + 2)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)))

/-- The tail at `n = 0` is below `1/(k+1)` from `M = dμ K j k` on. -/
theorem tail0_small {K j k M : Nat} (hM : dμ K j k ≤ M) :
    R.Le ((R.ofQ (mq K) * r2 0) * (R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) M))
      (R.ofQ (invSucc k)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) r2_zero)
    (R.eqv_refl _)) (RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) M]
      (e1 := .mul (.mul (.const (mq K)) (.const 1)) (.mul (.const (mq (j + 1))) (.var 0)))
      (e2 := .mul (.const (mq (K * (j + 1)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))) (derr hM)

theorem three_alg (Fx Fy Sx Sy : Cx) :
    Eqv (Fx + -Fy) ((Fx + -Sx) + ((Sx + -Sy) + -(Fy + -Sy))) :=
  ⟨RE.eqv [Fx.re, Fy.re, Sx.re, Sy.re] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 3)))
        (.neg (.add (.var 1) (.neg (.var 3)))))) fun v => by qring,
   RE.eqv [Fx.im, Fy.im, Sx.im, Sy.im] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 3)))
        (.neg (.add (.var 1) (.neg (.var 3)))))) fun v => by qring⟩

/-- **The sum is locally uniformly continuous.** -/
theorem locuc_tsum {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} {K j : Nat}
    (hU : ∀ m, LocUC (f m) (ω m)) (hP : TPB f K j) :
    LocUC (tsumF f hP) (fun A k => ωS ω (dμ K j (3 * k + 2)) A (3 * k + 2)) := by
  intro A k x y hx hy hxy
  have h0x : R.Le (R.ofQ (mq 0)) (R.abs x) := R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg _)
  have h0y : R.Le (R.ofQ (mq 0)) (R.abs y) := R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg _)
  have tx := R.le_trans (tsum_tail hP h0x (dμ K j (3 * k + 2))) (tail0_small (Nat.le_refl _))
  have ty := R.le_trans (tsum_tail hP h0y (dμ K j (3 * k + 2))) (tail0_small (Nat.le_refl _))
  have mid := locuc_dsum hU (dμ K j (3 * k + 2)) A (3 * k + 2) x y hx hy hxy
  refine R.le_of_eqv_of_le (norm_respects (three_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add tx (R.le_trans (norm_add_le _ _) (R.add_le_add mid
      (R.le_of_eqv_of_le (norm_neg _) ty)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc (3 * k + 2))) (.add (.const (invSucc (3 * k + 2)))
      (.const (invSucc (3 * k + 2))))) (e2 := .const (invSucc k)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

theorem rpow_le_one' {x : R} (hx : R.Le (R.ofQ 0) x) (m : Nat) : R.Le (R.rpowNeg x m) (R.ofQ 1) :=
  R.le_trans (R.rpow_mono_n hx (Nat.zero_le m)) (R.le_of_eqv (rpow_zero_eqv _))

theorem rpowj_nonneg' (j : Nat) : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    fun v => by qr2)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (invSucc_nonneg _)))

theorem abs_ge_of_ge {n : Nat} {u : R} (hu : R.Le (R.ofQ (mq n)) u) : R.Le (R.ofQ (mq n)) (R.abs u) :=
  R.le_trans hu (R.le_abs_self' u)

theorem rdecay_m {f : Nat → R → Cx} {K j : Nat} (hP : TPB f K j) (m : Nat) : RDecay (f m) K :=
  fun n u hu => R.le_trans (hP m n u (abs_ge_of_ge hu)) (R.mul_le_mul_nonneg
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rpow_le_one' (rpowj_nonneg' j) m))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq K)) (.const 1)) (e2 := .const (mq K))
        fun v => by qr2))) (R.rpow_nonneg _ n))

/-- `‖∫_0^∞ h‖ ≤ 4c` from `‖h(u)‖ ≤ c (n+1)^{−2}` on `u ≥ n`. -/
theorem HInt_le {h : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC h ω) (hD : RDecay h K)
    {c : R} (hc : R.Le (R.ofQ 0) c)
    (hb : ∀ n u, R.Le (R.ofQ (mq n)) u → R.Le (norm (h u)) (c * r2 n)) :
    R.Le (norm (HInt h hU hD)) (c * R.ofQ (mq 4)) := by
  have hp : ∀ n, R.Le (norm (hpiece h hU n)) ((R.ofQ (mq 2) * c) * r2 n) := by
    intro n
    have hC := R.mul_nonneg hc (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n)
    exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => hb n _ (argR_ge n τ))
      (R.le_of_eqv (R.eqv_trans (q10_eqv _) (RE.eqv [c, r2 n]
        (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) fun v => by qring)))
  exact R.le_trans (dLim_norm_real (hpiece_bound hU hD) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hc)
    hp) (R.le_of_eqv (RE.eqv [c] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (0 + 2))))
      (e2 := .mul (.var 0) (.const (mq 4))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))

theorem hint_dbound {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} {K j : Nat}
    (hU : ∀ m, LocUC (f m) (ω m)) (hP : TPB f K j) :
    DBound (fun m => HInt (f m) (hU m) (rdecay_m hP m)) (4 * K) j := fun m =>
  R.le_trans (HInt_le (hU m) (rdecay_m hP m) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_nonneg _ m)) fun n u hu => hP m n u (abs_ge_of_ge hu)) (R.le_of_eqv (RE.eqv
      [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m]
      (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.const (mq 4)))
      (e2 := .mul (.const (mq (4 * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)))

/-- **`∫_0^∞ Σₘ fₘ = Σₘ ∫_0^∞ fₘ`.** -/
theorem HInt_tsum {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} {K j : Nat}
    (hU : ∀ m, LocUC (f m) (ω m)) (hP : TPB f K j) :
    Eqv (HInt (tsumF f hP) (locuc_tsum hU hP) (rdecay_of (tdecay_tsum hP)))
      (dLim (fun m => HInt (f m) (hU m) (rdecay_m hP m)) (hint_dbound hU hP)) := by
  refine eqv_symm (dLim_eqv_of (hint_dbound hU hP) (C := 4) (fun k => dμ K j k) fun k M hM => ?_)
  have e := HInt_dsum hU (rdecay_m hP) M
  have hcM : R.Le (R.ofQ 0) (R.ofQ (mq K) * (R.ofQ (mq (j + 1)) *
      R.rpowNeg (R.ofQ (invSucc j)) M)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.rpow_nonneg _ M))
  have d := HInt_diff_le (locuc_dsum hU M) (rdecay_dsum (rdecay_m hP) M) (locuc_tsum hU hP)
    (rdecay_of (tdecay_tsum hP)) hcM fun n u hu =>
      R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans (tsum_tail hP (abs_ge_of_ge hu) M)
        (R.le_of_eqv (RE.eqv [r2 n, R.rpowNeg (R.ofQ (invSucc j)) M]
          (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq (j + 1))) (.var 1)))
          (e2 := .mul (.mul (.const (mq K)) (.mul (.const (mq (j + 1))) (.var 1))) (.var 0))
          fun v => by qring)))
  have hc : R.Le (R.ofQ (mq K) * (R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) M))
      (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) M]
      (e1 := .mul (.const (mq K)) (.mul (.const (mq (j + 1))) (.var 0)))
      (e2 := .mul (.const (mq (K * (j + 1)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring))) (derr hM)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _)))
    (R.le_trans d (R.le_trans (R.mul_le_mul_nonneg hc (R.ofQ_le (ofInt_nonneg 4)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc k)) (.const (mq 4)))
        (e2 := .const (ofInt ((4 : Nat) : Int) * invSucc k)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
          first | iring | (push_cast; iring)))))

theorem tdecay_m {f : Nat → R → Cx} {K j : Nat} (hP : TPB f K j) (m : Nat) : TDecay (f m) K :=
  fun n u hu => R.le_trans (hP m n u hu) (R.mul_le_mul_nonneg
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rpow_le_one' (rpowj_nonneg' j) m))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq K)) (.const 1)) (e2 := .const (mq K))
        fun v => by qr2))) (R.rpow_nonneg _ n))

theorem tpb_neg {f : Nat → R → Cx} {K j : Nat} (hP : TPB f K j) : TPB (fun m u => f m (-u)) K j :=
  fun m n u hu => hP m n (-u) (R.le_trans hu (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u))))

theorem lint_dbound {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} {K j : Nat}
    (hU : ∀ m, LocUC (f m) (ω m)) (hP : TPB f K j) :
    DBound (fun m => LInt (f m) (hU m) (tdecay_m hP m)) (4 * K + 4 * K) j := by
  have h1 := hint_dbound hU hP
  have h2 := hint_dbound (fun m => locuc_neg (hU m)) (tpb_neg hP)
  intro m
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (h1 m) (by exact h2 m)) ?_)
  exact R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m]
    (e1 := .add (.mul (.const (mq (4 * K))) (.var 0)) (.mul (.const (mq (4 * K))) (.var 0)))
    (e2 := .mul (.const (mq (4 * K + 4 * K))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add, Int.natCast_mul]
      first | iring | (push_cast; iring))

/-- **`∫_ℝ Σₘ fₘ = Σₘ ∫_ℝ fₘ`** under the product bound. -/
theorem LInt_tsum {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} {K j : Nat}
    (hU : ∀ m, LocUC (f m) (ω m)) (hP : TPB f K j) :
    Eqv (LInt (tsumF f hP) (locuc_tsum hU hP) (tdecay_tsum hP))
      (dLim (fun m => LInt (f m) (hU m) (tdecay_m hP m)) (lint_dbound hU hP)) := by
  have hUn : ∀ m, LocUC (fun u => f m (-u)) (ω m) := fun m => locuc_neg (hU m)
  have hPn := tpb_neg hP
  have eR := HInt_tsum hU hP
  have eL := HInt_tsum hUn hPn
  have cL : Eqv (HInt (fun u => tsumF f hP (-u)) (locuc_neg (locuc_tsum hU hP))
      (rdecay_neg (tdecay_tsum hP)))
      (HInt (tsumF (fun m u => f m (-u)) hPn) (locuc_tsum hUn hPn) (rdecay_of (tdecay_tsum hPn))) :=
    HInt_congr _ _ _ _ fun u => by exact eqv_refl _
  have hA := dLim_add (hint_dbound hU hP) (hint_dbound hUn hPn)
    (DBound_add (hint_dbound hU hP) (hint_dbound hUn hPn))
  have hC := dLim_congr (DBound_add (hint_dbound hU hP) (hint_dbound hUn hPn))
    (lint_dbound hU hP) fun m => add_respects (HInt_congr _ _ _ _ fun _ => eqv_refl _)
      (HInt_congr _ _ _ _ fun u => by exact eqv_refl _)
  unfold LInt
  exact eqv_trans (add_respects eR (eqv_trans cL eL)) (eqv_trans (eqv_symm hA) hC)

end Cx

end TDLean.Constructive

/-
  TDLean.Millennium.BSD800LOneCx2 -- **BSD, conductor 800: `I₈'(1)` termwise, and bounds for the terms**
  (choice-free `L'(E, 1)`, part 2).

  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`); `λₘ = (β/5)(m+1) = e^{Lb8 m}`:
  * `gD c m u = |u| c(m+1) e^{|u| − λₘ e^{|u|}}` has the two-sided product bound (`gD_tpb`, from
    `u e^{u} ≤ e^{2u}` and `thB8_right`) and is locally uniformly continuous (`locuc_mulA`);
  * **`IvC8'_tsum`**: `I₈'(1) = ∫_0^∞ u e^u Ψ(u) du = Σₘ ∫_0^∞ gD c m` (`HInt_tsum`);
  * `HInt_re_nonneg`, **`HInt_re_mono`**: `Re ∫_0^∞` is monotone;
  * with `T_k = T_λ(k) = ∫_0^∞ e^{ku − λeᵘ} du` (`TT`, the tower's `Tint`), the recursion
    `λ T_k = e^{−λ} + (k − 1) T_{k−1}` in real form (`TT_rec`);
  * **`termB`**: `Re ∫ gD c m ≥ −|c(m+1)| T_{λₘ}(2)` (from `u e^u ≤ e^{2u}`), and
    **`term0B`**: if `c(1) = 1`, `Re ∫ gD c 0 ≥ T_{λ₀}(1) − T_{λ₀}(0)` (from `1 − e^{−u} ≤ u`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD800LOneCx1
import TDLean.Constructive.CxTheta1
import TDLean.Constructive.CxUciBd
import TDLean.Constructive.CxLiDef

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## Products with a locally bounded factor -/

theorem prodA_alg (a b c d : Cx) : Eqv (a * c + -(b * d)) ((a + -b) * c + b * (c + -d)) :=
  CE.eqv [a, b, c, d] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))))
    (fun v => by cering) (fun v => by cering)

/-- **Local uniform continuity of `f g`** with `‖f‖ ≤ A` on `[−A, A]` and `‖g‖ ≤ B₂`. -/
theorem locuc_mulA {f g : R → Cx} {ω1 ω2 : Nat → Nat → Nat} {B2 : Nat} (hf : LocUC f ω1)
    (hg : LocUC g ω2) (bf : ∀ A u, R.Le (R.abs u) (R.ofQ (mq A)) → R.Le (norm (f u)) (R.ofQ (mq A)))
    (bg : ∀ u, R.Le (norm (g u)) (R.ofQ (mq B2))) :
    LocUC (fun u => f u * g u)
      (fun A k => ω1 A (B2 * (2 * k + 1 + 1)) + ω2 A (A * (2 * k + 1 + 1))) := by
  intro A k x y hx hy h
  have h1 := hf A (B2 * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))
  have h2 := hg A (A * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (invSucc_anti
    (Nat.le_add_left _ _))))
  have cst : ∀ B : Nat, R.Le (R.ofQ (mq B) * R.ofQ (invSucc (B * (2 * k + 1 + 1))))
      (R.ofQ (invSucc (2 * k + 1))) := fun B =>
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (invSucc (B * (2 * k + 1 + 1)))))
      (e2 := .const (ofInt ((B : Nat) : Int) * invSucc (B * (2 * k + 1 + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))
  have s1 : R.Le (norm ((f x + -f y) * g x)) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
      (rmul_le2 (bg x) h1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (cst B2)))
  have s2 : R.Le (norm (f y * (g x + -g y))) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (bf A y hy) h2 (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (cst A))
  refine R.le_of_eqv_of_le (norm_respects (prodA_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add s1 s2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1)))
      (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k)) fun v => by
        simp only [RE.ev]; exact invSucc_double k))))

/-! ## The derivative integrand -/

/-- `|u| c(m+1) e^{|u| − (β/5)(m+1)e^{|u|}}`. -/
abbrev gD (c : Nat → Int) (m : Nat) (u : R) : Cx := ofR (R.abs u) * thBc8 c oneB m (R.abs u)

/-- `t eᵃ ≤ e^{t + a}` for `t ≥ 0`. -/
theorem tmul_exp {t : R} (ht : R.Le (R.ofQ 0) t) (a : R) : R.Le (t * R.exp a) (R.exp (t + a)) :=
  R.le_trans (R.mul_le_mul_nonneg (R.le_exp_self ht) (R.exp_nonneg a)) (R.le_of_eqv (R.eqv_symm (R.exp_add t a)))

theorem gD_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (gD c m u)) (R.ofQ (mq (2 * B)) * (R.ofQ (mq (m + 1)) *
      R.exp (R.ofQ (mq 2) * R.abs u + -(R.exp (Lb8 m) * R.exp (R.abs u))))) := by
  show R.Le (norm (ofR (R.abs u) * thBc8 c oneB m (R.abs u))) _
  have ht : R.Le (R.ofQ 0) (R.abs u) := R.abs_nonneg u
  have hn := thBc8_norm hc oneB m (R.abs u)
  generalize R.abs u = t at ht hn ⊢
  generalize R.exp (Lb8 m) * R.exp t = Y at hn ⊢
  have e1 : R.Le (norm (ofR t * thBc8 c oneB m t)) (t * (R.ofQ (mq (2 * B)) *
      (R.ofQ (mq (m + 1)) * R.exp (R.ofQ (mq 1) * t + -Y)))) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg ht))
      (norm_nonneg _)) (R.mul_le_mul_left' ht hn))
  refine R.le_trans e1 (R.le_trans (R.le_of_eqv (RE.eqv [t, R.exp (R.ofQ (mq 1) * t + -Y)]
    (e1 := .mul (.var 0) (.mul (.const (mq (2 * B))) (.mul (.const (mq (m + 1))) (.var 1))))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1)))) fun v => by qrv))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (tmul_exp ht _) (R.le_of_eqv (R.exp_respects (RE.eqv [t, Y]
        (e1 := .add (.var 0) (.add (.mul (.const (mq 1)) (.var 0)) (.neg (.var 1))))
        (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.var 1))) fun v => by qrv)))))))

/-- **The product bound** for the derivative integrand. -/
theorem gD_tpb {c : Nat → Int} {B : Nat} (hc : CBd c B) : TPB (gD c) (2 * B * K8 2) 0 := fun m n u hu =>
  R.le_trans (gD_norm hc m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thB8_right (S := 2) (R.le_refl _) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem thBc8_one_bd {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (thBc8 c oneB m (R.abs u))) (R.ofQ (mq (2 * B * K8 1))) := by
  have hr : R.Le (r2 m * r2 0) (R.ofQ 1) :=
    R.le_trans (rmul_le2 (rpow_le_one' (rpowj_nonneg' 0) m) (rpow_le_one' (rpowj_nonneg' 0) 0)
      (R.ofQ_le (by unfold Q.Le; decide)) (R.rpow_nonneg _ _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))
  refine R.le_trans (thBc8_norm hc oneB m (R.abs u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (thB8_right (S := 1) (n := 0) (R.le_refl _) (R.le_trans (R.ofQ_le (ofInt_nonneg 0))
      (R.abs_nonneg u))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hr))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (2 * B))) (.mul (.const (mq (K8 1))) (.const 1)))
    (e2 := .const (mq (2 * B * K8 1))) fun v => by
      simp only [RE.ev]; generalize K8 1 = K; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; ring_nf; try decide

theorem ofR_abs_locuc : LocUC (fun u => ofR (R.abs u)) (fun _ j => j) :=
  locuc_absB (f := fun u => ofR u) li_ofR_locuc

theorem ofR_abs_bd (A : Nat) (u : R) (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (ofR (R.abs u))) (R.ofQ (mq A)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.abs_nonneg u))) hu

/-- The modulus of `gD`. -/
abbrev gDω (c : Nat → Int) (B : Nat) (m : Nat) : Nat → Nat → Nat := fun A k =>
  (fun _ j => j) A ((2 * B * K8 1) * (2 * k + 1 + 1)) + thBcω8 c oneB m A (A * (2 * k + 1 + 1))

theorem gD_locuc {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) : LocUC (gD c m) (gDω c B m) :=
  by have h := locuc_mulA ofR_abs_locuc (locuc_absB (thBc8_locuc c oneB m)) ofR_abs_bd (thBc8_one_bd hc m)
     exact h

section T800

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`Σₘ gD c m (u) = u H₁(u) = u eᵘ Ψ(u)`** for `u ≥ 0`. -/
theorem gD_tsum {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (tsumF (gD c) (gD_tpb hc) u) (ofR u * HV8 c hc oneB u) := by
  unfold HV8 Hv8 tsumR tsumF
  refine eqv_trans (dLim_congr _ (DBound_cmul (ofR u) (rpb_dbound (hB8_rpb hc (norm_le_cxM oneB)) u))
    fun m => ?_) (dLim_cmul _ _ _)
  have h := mul_respects (ofR_respects' (R.abs_of_nonneg hu)) (locuc_respects (thBc8_locuc c oneB m)
    (R.eqv_trans (R.abs_of_nonneg hu) (R.eqv_symm (R.rpos_of_nonneg hu))))
  exact h

/-- The `m`-th term `∫_0^∞ u c(m+1) e^{u − λₘ eᵘ} du`. -/
abbrev termD (m : Nat) : Cx := HInt (gD c m) (gD_locuc hc m) (rdecay_m (gD_tpb hc) m)

/-- **`I₈'(1) = Σₘ ∫_0^∞ u c(m+1) e^{u − λₘ eᵘ} du`.** -/
theorem IvC8'_tsum : Eqv (IvC8' c hc oneB) (dLim (termD c hc) (hint_dbound (gD_locuc hc) (gD_tpb hc))) := by
  refine eqv_trans ?_ (HInt_tsum (gD_locuc hc) (gD_tpb hc))
  unfold IvC8' HInt
  exact dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => eqv_symm (gD_tsum c hc (argR_nonneg n τ))

end T800

/-! ## `Re ∫_0^∞` is monotone -/

theorem HInt_re_nonneg {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (h : ∀ u, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) (f u).re) : R.Le (R.ofQ 0) (HInt f hU hD).re :=
  dLim_re_ge _ 0 fun N _ => dsum_re_nonneg (fun n => intI_re_nonneg _ (Nat.le_refl 1) q_abs0 q_abs1
    (by unfold Q.Le; decide) fun y _ _ => h _ (argR_nonneg n y)) N

theorem HInt_re_mono {f g : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (hU' : LocUC g ω') (hD' : RDecay g K') (h : ∀ u, R.Le (R.ofQ 0) u → R.Le (f u).re (g u).re) :
    R.Le (HInt f hU hD).re (HInt g hU' hD').re := by
  have hUn := locuc_negf hU
  have hDn := rdecay_negf hD
  have hUs := locuc_add hU' hUn
  have hDs := rdecay_add hD' hDn
  have e := eqv_trans (HInt_add hU' hD' hUn hDn hUs hDs) (add_respects (eqv_refl _) (HInt_neg hU hD hUn hDn))
  have h0 := R.le_of_le_of_eqv (HInt_re_nonneg hUs hDs fun u hu => R.le_trans (R.le_of_eqv (RE.eqv [(f u).re]
    (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
    (R.add_le_add (h u hu) (R.le_refl _))) e.1
  generalize HInt f hU hD = F at h0 ⊢
  generalize HInt g hU' hD' = G at h0 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [F.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h0) (R.le_of_eqv (RE.eqv [F.re, G.re]
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qrc)))

/-! ## The ray integrals `T_λ(k)` for real `λ = e^L` -/

/-- `k` as a complex number. -/
abbrev vZ (k : Int) : Cx := ofR (R.ofQ (ofInt k))

/-- **`T_k = ∫_0^∞ e^{ku − e^L eᵘ} du`.** -/
abbrev TT (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) (k : Int) : Cx :=
  Tint (vZ k) (ofR (R.exp L)) (norm_le_cxM (vZ k)) hlam

theorem vZ_pred (k : Int) : Eqv (vZ k + -ofR (R.ofQ 1)) (vZ (k - 1)) :=
  ⟨RE.eqv [] (e1 := .add (.const (ofInt k)) (.neg (.const 1))) (e2 := .const (ofInt (k - 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt
      simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; ring,
   RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide⟩

/-- **The recursion in real form**: `e^L Re T_k = e^{−e^L} + (k − 1) Re T_{k−1}`. -/
theorem TT_rec (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) (k : Int) :
    R.Eqv (R.exp L * (TT L hlam k).re)
      (R.exp (-R.exp L) + R.ofQ (ofInt (k - 1)) * (TT L hlam (k - 1)).re) := by
  have h := Tint_rec (v := vZ k) (lam := ofR (R.exp L)) (norm_le_cxM (vZ k)) (norm_le_cxM _) hlam
  have e := Tint_resp (vZ_pred k) (eqv_refl (ofR (R.exp L))) (norm_le_cxM _) (norm_le_cxM (vZ (k - 1))) hlam hlam
  have h2 := eqv_trans h (add_respects (eqv_trans (exp_respects (neg_ofR_eqv _)) (exp_ofR _))
    (mul_respects (vZ_pred k) e))
  have h3 := h2.1
  show R.Eqv (R.exp L * (Tint (vZ k) (ofR (R.exp L)) (norm_le_cxM (vZ k)) hlam).re)
    (R.exp (-R.exp L) + R.ofQ (ofInt (k - 1)) * (Tint (vZ (k - 1)) (ofR (R.exp L)) (norm_le_cxM (vZ (k - 1))) hlam).re)
  generalize Tint (vZ k) (ofR (R.exp L)) (norm_le_cxM (vZ k)) hlam = T at h3 ⊢
  generalize Tint (vZ (k - 1)) (ofR (R.exp L)) (norm_le_cxM (vZ (k - 1))) hlam = T' at h3 ⊢
  refine R.eqv_trans (RE.eqv [R.exp L, T.re, T.im] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) fun v => by qrc)
    (R.eqv_trans h3 (RE.eqv [R.exp (-R.exp L), T'.re, T'.im]
      (e1 := .add (.var 0) (.add (.mul (.const (ofInt (k - 1))) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (e2 := .add (.var 0) (.mul (.const (ofInt (k - 1))) (.var 1))) fun v => by qrc))

/-- `e^{ku − e^L eᵘ}` is real. -/
theorem eE_real (k : Int) (E u : R) :
    Eqv (eE (vZ k) (-ofR E) u) (ofR (R.exp (R.ofQ (ofInt k) * u + -(E * R.exp u)))) := by
  refine eqv_trans (exp_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_ofR u))))
    (eqv_trans (exp_respects ?_) (exp_ofR _))
  exact ⟨RE.eqv [u, E, R.exp u]
      (e1 := .add (.add (.mul (.const (ofInt k)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.neg (.var 1)) (.var 2)) (.neg (.mul (.neg (.const 0)) (.const 0)))))
      (e2 := .add (.mul (.const (ofInt k)) (.var 0)) (.neg (.mul (.var 1) (.var 2)))) fun v => by qrc,
    RE.eqv [u, E, R.exp u]
      (e1 := .add (.add (.mul (.const (ofInt k)) (.const 0)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.neg (.var 1)) (.const 0)) (.mul (.neg (.const 0)) (.var 2))))
      (e2 := .const 0) fun v => by qrc⟩

/-- `gD c m u = c(m+1) |u| e^{|u| − λₘ e^{|u|}}` is real. -/
theorem gD_real (c : Nat → Int) (m : Nat) (u : R) :
    Eqv (gD c m u) (ofR (R.ofQ (ofInt (c (m + 1))) *
      (R.abs u * R.exp (R.abs u + -(R.exp (Lb8 m) * R.exp (R.abs u)))))) := by
  have e1 : Eqv (thB8 oneB m (R.abs u)) (ofR (R.exp (R.abs u + -(R.exp (Lb8 m) * R.exp (R.abs u))))) := by
    refine eqv_trans (exp_respects ⟨R.eqv_trans (thB8_re oneB m (R.abs u)) ?_, ?_⟩) (exp_ofR _)
    · exact RE.eqv [R.abs u, R.exp (Lb8 m) * R.exp (R.abs u)]
        (e1 := .add (.mul (.const (mq 1)) (.var 0)) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1)))
        fun v => by qrc
    · exact RE.eqv [R.abs u, R.exp (Lb8 m) * R.exp (R.abs u)]
        (e1 := .add (.add (.mul (.const (mq 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.neg (.const 0)))
        (e2 := .const 0) fun v => by qrc
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)) ?_
  generalize R.exp (R.abs u + -(R.exp (Lb8 m) * R.exp (R.abs u))) = X
  unfold ofZ
  exact ⟨RE.eqv [R.abs u, X]
      (e1 := .add (.mul (.var 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 1))))))
      (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.var 1))) fun v => by qrc,
    RE.eqv [R.abs u, X]
      (e1 := .add (.mul (.var 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 1))))
        (.mul (.const 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.var 1)) (.neg (.mul (.const 0) (.const 0))))))
      (e2 := .const 0) fun v => by qrc⟩

end TDLean.Millennium.BSD.MCx

/-
  TDLean.Millennium.BSDp5LOne2 -- **BSD rank 1 for `E_p : y² = x³ − p²x`: `I'(1)` termwise, and bounds for the
  terms** (choice-free `L'(E_p, 1)`, part 2), uniform in `p`.

  Generic in `p` and in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`); `λₘ = (β/p)(m+1) = e^{LbP p m}`
  (`β = 2π/√32`), `T_λ(k) = ∫_0^∞ e^{ku − λeᵘ} du` (`TT`):
  * `gDP p c m u = |u| c(m+1) e^{|u| − λₘ e^{|u|}}` has the two-sided product bound (`gDP_tpb`) and is locally
    uniformly continuous (`gDP_locuc`);
  * **`IvCP'_tsum`**: `I'(1) = ∫_0^∞ u eᵘ Ψ(u) du = Σₘ ∫_0^∞ gDP p c m` (`HInt_tsum`);
  * **`termBt`**: if `c(m+1) ≥ −t`, then `Re ∫ gDP p c m ≥ −t Re T_{λₘ}(2)` (from `u eᵘ ≤ e^{2u}`; in particular
    the terms with `c(m+1) ≥ 0` are `≥ 0`);
  * **`term0P`**: if `c(1) = 1`, then for every real `A`,
    `Re ∫ gDP p c 0 ≥ (A + ½) Re T_{λ₀}(1) − ½ e^{2A} Re T_{λ₀}(−1)` (from `u ≥ A + ½ − ½e^{2A − 2u}`, i.e.
    `1 + y ≤ eʸ` at `y = 2A − 2u`);
  * **`TTm1_le`**: `Re T_λ(−1) ≤ e^{−λ}` (from `λ T(0) = e^{−λ} − T(−1)`, `T(0) ≥ 0`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5LOne1
import TDLean.Millennium.BSD17LTwoCx5

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section GP

variable (p : Nat)

/-- `|u| c(m+1) e^{|u| − λₘ e^{|u|}}`, `λₘ = (β/p)(m+1)`. -/
abbrev gDP (c : Nat → Int) (m : Nat) (u : R) : Cx := ofR (R.abs u) * thBcP p c oneB m (R.abs u)

theorem gDP_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (gDP p c m u)) (R.ofQ (mq (2 * B)) * (R.ofQ (mq (m + 1)) *
      R.exp (R.ofQ (mq 2) * R.abs u + -(R.exp (LbP p m) * R.exp (R.abs u))))) := by
  show R.Le (norm (ofR (R.abs u) * thBcP p c oneB m (R.abs u))) _
  have ht : R.Le (R.ofQ 0) (R.abs u) := R.abs_nonneg u
  have hn := thBcP_norm p hc oneB m (R.abs u)
  generalize R.abs u = t at ht hn ⊢
  generalize R.exp (LbP p m) * R.exp t = Y at hn ⊢
  have e1 : R.Le (norm (ofR t * thBcP p c oneB m t)) (t * (R.ofQ (mq (2 * B)) *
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
theorem gDP_tpb {c : Nat → Int} {B : Nat} (hc : CBd c B) : TPB (gDP p c) (2 * B * KP p 2) 0 := fun m n u hu =>
  R.le_trans (gDP_norm p hc m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBP_right p (S := 2) (R.le_refl _) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem thBcP_one_bd {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (thBcP p c oneB m (R.abs u))) (R.ofQ (mq (2 * B * KP p 1))) := by
  have hr : R.Le (r2 m * r2 0) (R.ofQ 1) := rr_le1 m
  refine R.le_trans (thBcP_norm p hc oneB m (R.abs u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (thBP_right p (S := 1) (n := 0) (R.le_refl _) (R.le_trans (R.ofQ_le (ofInt_nonneg 0))
      (R.abs_nonneg u))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hr))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (2 * B))) (.mul (.const (mq (KP p 1))) (.const 1)))
    (e2 := .const (mq (2 * B * KP p 1))) fun v => by
      simp only [RE.ev]; generalize KP p 1 = K; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; ring_nf; try decide

/-- The modulus of `gDP`. -/
abbrev gDPω (c : Nat → Int) (B : Nat) (m : Nat) : Nat → Nat → Nat := fun A k =>
  (fun _ j => j) A ((2 * B * KP p 1) * (2 * k + 1 + 1)) + thBcωP p c oneB m A (A * (2 * k + 1 + 1))

theorem gDP_locuc {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) : LocUC (gDP p c m) (gDPω p c B m) :=
  by have h := locuc_mulA ofR_abs_locuc (locuc_absB (thBcP_locuc p c oneB m)) ofR_abs_bd (thBcP_one_bd p hc m)
     exact h

section TP

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`Σₘ gDP p c m (u) = u H₁(u) = u eᵘ Ψ(u)`** for `u ≥ 0`. -/
theorem gDP_tsum {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (tsumF (gDP p c) (gDP_tpb p hc) u) (ofR u * HVP p c hc oneB u) := by
  unfold HVP HvP tsumR tsumF
  refine eqv_trans (dLim_congr _ (DBound_cmul (ofR u) (rpb_dbound (hBP_rpb p hc (norm_le_cxM oneB)) u))
    fun m => ?_) (dLim_cmul _ _ _)
  have h := mul_respects (ofR_respects' (R.abs_of_nonneg hu)) (locuc_respects (thBcP_locuc p c oneB m)
    (R.eqv_trans (R.abs_of_nonneg hu) (R.eqv_symm (R.rpos_of_nonneg hu))))
  exact h

/-- The `m`-th term `∫_0^∞ u c(m+1) e^{u − λₘ eᵘ} du`. -/
abbrev termDP (m : Nat) : Cx := HInt (gDP p c m) (gDP_locuc p hc m) (rdecay_m (gDP_tpb p hc) m)

/-- **`I'(1) = Σₘ ∫_0^∞ u c(m+1) e^{u − λₘ eᵘ} du`.** -/
theorem IvCP'_tsum : Eqv (IvCP' p c hc oneB) (dLim (termDP p c hc) (hint_dbound (gDP_locuc p hc) (gDP_tpb p hc))) := by
  refine eqv_trans ?_ (HInt_tsum (gDP_locuc p hc) (gDP_tpb p hc))
  unfold IvCP' HInt
  exact dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => eqv_symm (gDP_tsum p c hc (argR_nonneg n τ))

end TP

/-- `gDP p c m u = c(m+1) |u| e^{|u| − λₘ e^{|u|}}` is real. -/
theorem gDP_real (c : Nat → Int) (m : Nat) (u : R) :
    Eqv (gDP p c m u) (ofR (R.ofQ (ofInt (c (m + 1))) *
      (R.abs u * R.exp (R.abs u + -(R.exp (LbP p m) * R.exp (R.abs u)))))) := by
  have e1 : Eqv (thBP p oneB m (R.abs u)) (ofR (R.exp (R.abs u + -(R.exp (LbP p m) * R.exp (R.abs u))))) := by
    refine eqv_trans (exp_respects ⟨R.eqv_trans (thBP_re p oneB m (R.abs u)) ?_, ?_⟩) (exp_ofR _)
    · exact RE.eqv [R.abs u, R.exp (LbP p m) * R.exp (R.abs u)]
        (e1 := .add (.mul (.const (mq 1)) (.var 0)) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1)))
        fun v => by qrc
    · exact RE.eqv [R.abs u, R.exp (LbP p m) * R.exp (R.abs u)]
        (e1 := .add (.add (.mul (.const (mq 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.neg (.const 0)))
        (e2 := .const 0) fun v => by qrc
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)) ?_
  generalize R.exp (R.abs u + -(R.exp (LbP p m) * R.exp (R.abs u))) = X
  unfold ofZ
  exact ⟨RE.eqv [R.abs u, X]
      (e1 := .add (.mul (.var 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 1))))))
      (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.var 1))) fun v => by qrc,
    RE.eqv [R.abs u, X]
      (e1 := .add (.mul (.var 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 1))))
        (.mul (.const 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.var 1)) (.neg (.mul (.const 0) (.const 0))))))
      (e2 := .const 0) fun v => by qrc⟩

/-- `λₘ ≥ 1/p`. -/
theorem hlamP (m : Nat) : R.Le (R.ofQ (invSucc (p - 1))) (R.exp (LbP p m)) := hlamA (p - 1) m

section TB

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **A term with `c(m+1) ≥ −t`**: `Re ∫ gDP p c m ≥ −t Re T_{λₘ}(2)`. -/
theorem termBt (m t : Nat) (hct : -((t : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (-mq t) * (TT (LbP p m) (hlamP p m) 2).re) (termDP p c hc m).re := by
  refine HInt_re_cmul_le _ _ _ _ _ fun u hu => ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (eE_re_abs _ _ hu))
    (R.le_of_le_of_eqv ?_ (R.eqv_symm (gDP_real p c m u).1))
  have ht := R.abs_nonneg u
  generalize R.abs u = s at ht ⊢
  generalize R.exp (LbP p m) * R.exp s = Y
  have hle := te_le ht Y
  have ha0 : R.Le (R.ofQ 0) (s * R.exp (s + -Y)) := R.mul_nonneg ht (R.exp_nonneg _)
  generalize s * R.exp (s + -Y) = a at hle ha0 ⊢
  generalize R.exp (R.ofQ (ofInt 2) * s + -Y) = b at hle ⊢
  have hq : Q.Le (-mq t) (ofInt (c (m + 1))) := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  refine R.le_trans ?_ (R.mul_le_mul_nonneg (R.ofQ_le hq) ha0)
  refine R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .mul (.const (-mq t)) (.var 0))
    (e2 := .neg (.mul (.const (mq t)) (.var 0))) fun v => by qrc))
    (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hle)) (R.le_of_eqv (RE.eqv [a]
      (e1 := .neg (.mul (.const (mq t)) (.var 0))) (e2 := .mul (.const (-mq t)) (.var 0)) fun v => by qrc)))

/-- `t e^{t − Y} ≤ E e^{2t − Y}` for `t ≥ 0`, from `t ≤ e^{t−1}` and `e^{−1} ≤ E`. -/
theorem te_leE {E : Q} (hE : R.Le (R.exp (-R.ofQ 1)) (R.ofQ E)) {t : R} (ht : R.Le (R.ofQ 0) t) (Y : R) :
    R.Le (t * R.exp (t + -Y)) (R.ofQ E * R.exp (R.ofQ (ofInt 2) * t + -Y)) := by
  have h1 : R.Le t (R.exp (-R.ofQ 1) * R.exp t) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .var 0)
      (e2 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) fun v => by qrc))
      (R.le_trans (one_add_le_exp' _) (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [t]
        (e1 := .add (.var 0) (.neg (.const 1))) (e2 := .add (.neg (.const 1)) (.var 0)) fun v => by qrc))
        (R.exp_add _ _))))
  have h2 : R.Le t (R.ofQ E * R.exp t) := R.le_trans h1 (R.mul_le_mul_nonneg hE (R.exp_nonneg _))
  refine R.le_trans (R.mul_le_mul_nonneg h2 (R.exp_nonneg _)) (R.le_of_eqv ?_)
  refine R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
    (R.exp_respects (RE.eqv [t, Y] (e1 := .add (.var 0) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const (ofInt 2)) (.var 0)) (.neg (.var 1))) fun v => by qrc))))

/-- **A term with `c(m+1) ≥ −t`, sharper**: `Re ∫ gDP p c m ≥ −t E Re T_{λₘ}(2)` for `e^{−1} ≤ E`. -/
theorem termBtE (m t : Nat) {E : Q} (hE : R.Le (R.exp (-R.ofQ 1)) (R.ofQ E))
    (hct : -((t : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (-(mq t * E)) * (TT (LbP p m) (hlamP p m) 2).re) (termDP p c hc m).re := by
  refine HInt_re_cmul_le _ _ _ _ _ fun u hu => ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (eE_re_abs _ _ hu))
    (R.le_of_le_of_eqv ?_ (R.eqv_symm (gDP_real p c m u).1))
  have ht := R.abs_nonneg u
  generalize R.abs u = s at ht ⊢
  generalize R.exp (LbP p m) * R.exp s = Y
  have hle := te_leE hE ht Y
  have ha0 : R.Le (R.ofQ 0) (s * R.exp (s + -Y)) := R.mul_nonneg ht (R.exp_nonneg _)
  generalize s * R.exp (s + -Y) = a at hle ha0 ⊢
  generalize R.exp (R.ofQ (ofInt 2) * s + -Y) = b at hle ⊢
  have hq : Q.Le (-mq t) (ofInt (c (m + 1))) := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  refine R.le_trans ?_ (R.mul_le_mul_nonneg (R.ofQ_le hq) ha0)
  have htE : R.Le (R.ofQ 0) (R.ofQ (mq t)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .mul (.const (-(mq t * E))) (.var 0))
    (e2 := .neg (.mul (.const (mq t)) (.mul (.const E) (.var 0)))) fun v => by qrc))
    (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' htE hle)) (R.le_of_eqv (RE.eqv [a]
      (e1 := .neg (.mul (.const (mq t)) (.var 0))) (e2 := .mul (.const (-mq t)) (.var 0)) fun v => by qrc)))

/-- `½`. -/
abbrev qhf5 : Q := ⟨1, 2, by decide⟩

/-- `t ≥ A + ½ − ½ e^{2A − 2t}`, pointwise, multiplied by `X ≥ 0`. -/
theorem t_ge_shift (A t X : R) (hX : R.Le (R.ofQ 0) X) :
    R.Le ((A + R.ofQ qhf5) * X + -((R.ofQ qhf5 * R.exp (R.ofQ (mq 2) * A)) * (R.exp (-(R.ofQ (mq 2) * t)) * X)))
      (t * X) := by
  have h1 := one_add_le_exp' (R.ofQ (mq 2) * A + -(R.ofQ (mq 2) * t))
  have e1 : R.Eqv (R.exp (R.ofQ (mq 2) * A + -(R.ofQ (mq 2) * t)))
      (R.exp (R.ofQ (mq 2) * A) * R.exp (-(R.ofQ (mq 2) * t))) := R.exp_add _ _
  have h3 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 qhf5 by decide)) (R.le_trans h1 (R.le_of_eqv e1))
  have hS : R.Le (A + R.ofQ qhf5 + -(R.ofQ qhf5 * (R.exp (R.ofQ (mq 2) * A) * R.exp (-(R.ofQ (mq 2) * t))))) t :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h3)) (R.le_of_eqv (RE.eqv [A, t]
      (e1 := .add (.add (.var 0) (.const qhf5)) (.neg (.mul (.const qhf5) (.add (.const 1)
        (.add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const (mq 2)) (.var 1))))))))
      (e2 := .var 1) fun v => by qrc))
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_nonneg hS hX)
  exact RE.eqv [A, X, R.exp (R.ofQ (mq 2) * A), R.exp (-(R.ofQ (mq 2) * t))]
    (e1 := .add (.mul (.add (.var 0) (.const qhf5)) (.var 1))
      (.neg (.mul (.mul (.const qhf5) (.var 2)) (.mul (.var 3) (.var 1)))))
    (e2 := .mul (.add (.add (.var 0) (.const qhf5)) (.neg (.mul (.const qhf5) (.mul (.var 2) (.var 3)))))
      (.var 1)) fun v => by qrc

/-- **The first term**: if `c(1) = 1`, then for every real `A`,
  `Re ∫ gDP p c 0 ≥ (A + ½) Re T_{λ₀}(1) − ½ e^{2A} Re T_{λ₀}(−1)`. -/
theorem term0P (h1 : c 1 = 1) (A : R) :
    R.Le ((A + R.ofQ qhf5) * (TT (LbP p 0) (hlamP p 0) 1).re +
      -((R.ofQ qhf5 * R.exp (R.ofQ (mq 2) * A)) * (TT (LbP p 0) (hlamP p 0) (-1)).re))
      (termDP p c hc 0).re := by
  have hU1 := eE_locuc (vZ 1) (ofR (R.exp (LbP p 0)))
  have hD1 := eE_rdecay (lam := ofR (R.exp (LbP p 0))) (norm_le_cxM (vZ 1)) (hlamP p 0)
  have hU0 := eE_locuc (vZ (-1)) (ofR (R.exp (LbP p 0)))
  have hD0 := eE_rdecay (lam := ofR (R.exp (LbP p 0))) (norm_le_cxM (vZ (-1))) (hlamP p 0)
  have hU1c := locuc_cmul (ofR (A + R.ofQ qhf5)) hU1
  have hD1c := rdecay_cmul' (ofR (A + R.ofQ qhf5)) hD1
  have hU0c := locuc_cmul (ofR (R.ofQ qhf5 * R.exp (R.ofQ (mq 2) * A))) hU0
  have hD0c := rdecay_cmul' (ofR (R.ofQ qhf5 * R.exp (R.ofQ (mq 2) * A))) hD0
  have hUn := locuc_negf hU0c
  have hDn := rdecay_negf hD0c
  have hUs := locuc_add hU1c hUn
  have hDs := rdecay_add hD1c hDn
  have e := eqv_trans (HInt_add hU1c hD1c hUn hDn hUs hDs) (add_respects (HInt_cmul _ hU1 hD1 hU1c hD1c)
    (eqv_trans (HInt_neg hU0c hD0c hUn hDn) (neg_respects (HInt_cmul _ hU0 hD0 hU0c hD0c))))
  have hm := HInt_re_mono hUs hDs (gDP_locuc p hc 0) (rdecay_m (gDP_tpb p hc) 0) fun u hu => by
    have hg := (gDP_real p c 0 u).1
    have h1' : c (0 + 1) = 1 := h1
    rw [h1'] at hg
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm hg)
    have hc1 := (add_respects (mul_respects (eqv_refl (ofR (A + R.ofQ qhf5))) (eE_abs 1 (R.exp (LbP p 0)) hu))
      (neg_respects (mul_respects (eqv_refl (ofR (R.ofQ qhf5 * R.exp (R.ofQ (mq 2) * A)))) (eE_abs (-1) (R.exp (LbP p 0)) hu)))).1
    refine R.le_of_eqv_of_le (R.eqv_trans hc1 (R.add_respects (re_ofR_mul _ _) (R.neg_respects (re_ofR_mul _ _)))) ?_
    show R.Le ((A + R.ofQ qhf5) * R.exp (R.ofQ (ofInt 1) * R.abs u + -(R.exp (LbP p 0) * R.exp (R.abs u))) +
      -((R.ofQ qhf5 * R.exp (R.ofQ (mq 2) * A)) *
        R.exp (R.ofQ (ofInt (-1)) * R.abs u + -(R.exp (LbP p 0) * R.exp (R.abs u))))) _
    generalize R.abs u = t
    generalize R.exp (LbP p 0) * R.exp t = Y
    have e1 : R.Eqv (R.exp (R.ofQ (ofInt 1) * t + -Y)) (R.exp (t + -Y)) :=
      R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (ofInt 1)) (.var 0)) (.neg (.var 1)))
        (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
    have e2 : R.Eqv (R.exp (R.ofQ (ofInt (-1)) * t + -Y)) (R.exp (-(R.ofQ (mq 2) * t)) * R.exp (t + -Y)) :=
      R.eqv_trans (R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (ofInt (-1))) (.var 0)) (.neg (.var 1)))
        (e2 := .add (.neg (.mul (.const (mq 2)) (.var 0))) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
        (R.exp_add _ _)
    refine R.le_of_eqv_of_le (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) e2))) ?_
    refine R.le_trans (t_ge_shift A t _ (R.exp_nonneg _)) (R.le_of_eqv ?_)
    exact RE.eqv [t, R.exp (t + -Y)] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.const (ofInt 1)) (.mul (.var 0) (.var 1))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv ?_) (R.le_of_eqv_of_le (R.eqv_symm e.1) hm)
  exact R.eqv_symm (R.add_respects (re_ofR_mul _ _) (R.neg_respects (re_ofR_mul _ _)))

/-- **`Re T_λ(−1) ≤ e^{−λ}`** (from `λ T(0) = e^{−λ} − T(−1)` and `T(0) ≥ 0`). -/
theorem TTm1_le (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) :
    R.Le (TT L hlam (-1)).re (R.exp (-R.exp L)) := by
  have hr := TT_rec L hlam 0
  have h0 := TT_nonneg L hlam 0
  have hE := R.exp_nonneg L
  have h2 : R.Eqv (TT L hlam (0 - 1)).re (TT L hlam (-1)).re := R.eqv_refl _
  generalize (TT L hlam 0).re = a at hr h0
  generalize (TT L hlam (0 - 1)).re = b at hr h2
  generalize (TT L hlam (-1)).re = b' at h2 ⊢
  have hm := R.mul_nonneg hE h0
  generalize R.exp L * a = P at hr hm
  generalize R.exp (-R.exp L) = ε at hr ⊢
  refine R.le_trans (R.le_of_eqv (R.eqv_symm h2)) ?_
  have e3 : R.Eqv b (ε + -(ε + R.ofQ (ofInt (0 - 1)) * b)) :=
    RE.eqv [b, ε] (e1 := .var 0) (e2 := .add (.var 1) (.neg (.add (.var 1) (.mul (.const (ofInt (0 - 1))) (.var 0)))))
      fun v => by qrc
  refine R.le_trans (R.le_of_eqv (R.eqv_trans e3 (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hr))))) ?_
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hm)) (R.le_of_eqv (RE.eqv [ε]
    (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc))

end TB

end GP

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.IvCP'_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCP'_tsum

/-- info: 'TDLean.Millennium.BSD.MCx.termBt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termBt

/-- info: 'TDLean.Millennium.BSD.MCx.term0P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0P

/-- info: 'TDLean.Millennium.BSD.MCx.TTm1_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.TTm1_le

/-- info: 'TDLean.Millennium.BSD.MCx.termBtE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termBtE

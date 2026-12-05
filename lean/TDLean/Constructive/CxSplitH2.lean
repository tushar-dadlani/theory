/-
  TDLean.Constructive.CxSplitH2 -- **C3-3, part 2: second-order remainders of the split series**
  (docs/c3_scoping.md §2.1 step 2, risk 1), choice-free.

  * Generic product-dominated lattice sums `Cx.LS2 t h = Σ_a Σ_b t(a,b)` (`h : Cx.LPD t KA KB`), with
    linearity (`Cx.LS2_add`, `Cx.LS2_neg`, `Cx.LS2_cmul`, `Cx.LS2_congr`) and the real-constant bound
    **`Cx.LS2_norm_le`**: `‖t(a,b)‖ ≤ η·(KA bRp(a))(KB bRp(b))` gives `‖Σ_a Σ_b t‖ ≤ 16 KA KB η`.
  * **The dual terms** (`Cx.du_rem`): with `λ = a + bi` and `v = πi(λ̄h + λh̄)`,
    `duT(z+h) = duT(z)·e^{v}`, so `‖duT(z+h) − duT(z) − duT(z)·πiλ̄·h − duT(z)·πiλ·h̄‖ ≤ ‖h‖²·…`.
  * **The Gaussian terms** (`Cx.gs_rem`): for `w`, `w + h` apart from `0` with rate `k` and `‖h‖ ≤ 1`,
    with `g = e^{−π|w|²}`, `ι = 1/w`,
    `‖g(w+h)ι(w+h) − gι − g(−πw̄ι − ι²)·h − g(−πwι)·h̄‖ ≤ ‖h‖²·KT(k)·‖g‖·e^{24‖w‖}`
    (from `e^{u} = 1 + u + O(u²)`, `u = −π(w̄h + wh̄ + hh̄)`, and `ι(w+h) = ι − ι²h + h²ι²ι(w+h)`);
    here `e^{24‖w‖}` is realised as `e^{12‖w‖}` with the norm `|re| + |im|`.
  * **Summation** (`Cx.LS2_rem4`, `Cx.Hs1_rem`, `Cx.Hs2_rem`) and **`Cx.Hs_rem`**: for `z`, `z + h` off `L`
    with rate `k`, `‖z‖ ≤ B`, `‖h‖ ≤ 1`,
    `‖Hs(z+h) − Hs(z) − hsA(z)·h − hsB(z)·h̄‖ ≤ K(k,B)·‖h‖²`, with the coefficient series
    `hsA = Σ_γ g(−π conj(z+γ)/(z+γ) − 1/(z+γ)²) − i Σ_λ duT·πiλ̄` and
    `hsB = Σ_γ g·(−π(z+γ)/(z+γ)) − i Σ_λ duT·πiλ`.
    The identification `hsB = −π` (the 2-D Poisson identity at a real shift) is not done here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSplitH

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Product-dominated lattice sums -/

/-- Product domination of a lattice family. -/
abbrev LPD (t : Int → Int → Cx) (KA KB : Nat) : Prop :=
  ∀ a b, R.Le (norm (t a b)) ((R.ofQ (mq KA) * bRp 0 (zi a)) * (R.ofQ (mq KB) * bRp 0 (zi b)))

/-- **`Σ_a Σ_b t(a,b)`** for a product-dominated family. -/
def LS2 (t : Int → Int → Cx) {KA KB : Nat} (h : LPD t KA KB) : Cx :=
  bzs (fun a => bzs (t a) (pd_row h a)) (pd_R h)

theorem Hs1_LS2 (k : Nat) (z : Cx) (hz : LA k z) :
    Hs1 k z hz = LS2 (hsT k z hz) (hsT_dom k (norm_le_cxM z) hz) := rfl

theorem Hs2_LS2 (z : Cx) : Hs2 z = LS2 (duT z) (duT_dom z) := rfl

theorem LS2_congr {t t' : Int → Int → Cx} {KA KB KA' KB' : Nat} (h : LPD t KA KB) (h' : LPD t' KA' KB')
    (e : ∀ a b, Eqv (t a b) (t' a b)) : Eqv (LS2 t h) (LS2 t' h') :=
  bzs_congr _ _ fun a => bzs_congr _ _ fun b => e a b

theorem lpd_add {t t' : Int → Int → Cx} {KA KB KA' KB' : Nat} (h : LPD t KA KB) (h' : LPD t' KA' KB') :
    LPD (fun a b => t a b + t' a b) (KA * KB + KA' * KB') 1 := fun a b => by
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (h a b) (h' a b)) (R.le_of_eqv ?_))
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .add (.mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1)))
      (.mul (.mul (.const (mq KA')) (.var 0)) (.mul (.const (mq KB')) (.var 1))))
    (e2 := .mul (.mul (.const (mq (KA * KB + KA' * KB'))) (.var 0)) (.mul (.const (mq 1)) (.var 1)))
    fun v => by qrell

theorem lpd_neg {t : Int → Int → Cx} {KA KB : Nat} (h : LPD t KA KB) : LPD (fun a b => -t a b) KA KB :=
  fun a b => R.le_of_eqv_of_le (norm_neg _) (h a b)

theorem lpd_cmul {t : Int → Int → Cx} {KA KB : Nat} (h : LPD t KA KB) (c : Cx) {C : Nat}
    (hc : R.Le (norm c) (R.ofQ (mq C))) : LPD (fun a b => c * t a b) (C * KA) KB := fun a b => by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hc (h a b) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.const (mq C)) (.mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1))))
    (e2 := .mul (.mul (.const (mq (C * KA))) (.var 0)) (.mul (.const (mq KB)) (.var 1))) fun v => by qrell

theorem LS2_add {t t' : Int → Int → Cx} {KA KB KA' KB' K1 K2 : Nat} (h : LPD t KA KB) (h' : LPD t' KA' KB')
    (hs : LPD (fun a b => t a b + t' a b) K1 K2) : Eqv (LS2 _ hs) (LS2 t h + LS2 t' h') := by
  unfold LS2
  have hr : ∀ a, Eqv (bzs (fun b => t a b + t' a b) (pd_row hs a)) (bzs (t a) (pd_row h a) + bzs (t' a) (pd_row h' a)) :=
    fun a => bzs_add (pd_row h a) (pd_row h' a) (pd_row hs a)
  have hR := zd_add (pd_R h) (pd_R h')
  exact eqv_trans (bzs_congr (pd_R hs) hR hr) (bzs_add (pd_R h) (pd_R h') hR)

theorem LS2_neg {t : Int → Int → Cx} {KA KB K1 K2 : Nat} (h : LPD t KA KB) (hs : LPD (fun a b => -t a b) K1 K2) :
    Eqv (LS2 _ hs) (-LS2 t h) := by
  unfold LS2
  have hr : ∀ a, Eqv (bzs (fun b => -t a b) (pd_row hs a)) (-bzs (t a) (pd_row h a)) :=
    fun a => bzs_neg (pd_row h a) (pd_row hs a)
  exact eqv_trans (bzs_congr (pd_R hs) (zd_neg (pd_R h)) hr) (bzs_neg (pd_R h) (zd_neg (pd_R h)))

theorem LS2_cmul (c : Cx) {t : Int → Int → Cx} {KA KB K1 K2 : Nat} (h : LPD t KA KB)
    (hs : LPD (fun a b => c * t a b) K1 K2) : Eqv (LS2 _ hs) (c * LS2 t h) := by
  unfold LS2
  have hr : ∀ a, Eqv (bzs (fun b => c * t a b) (pd_row hs a)) (c * bzs (t a) (pd_row h a)) :=
    fun a => bzs_cmul c (pd_row h a) (pd_row hs a)
  exact eqv_trans (bzs_congr (pd_R hs) (zd_cmul c (pd_R h)) hr) (bzs_cmul c (pd_R h) (zd_cmul c (pd_R h)))

/-- **The real-constant bound of a product-dominated sum.** -/
theorem LS2_norm_le {t : Int → Int → Cx} {KA KB : Nat} (h : LPD t KA KB) {η : R} (hη : R.Le (R.ofQ 0) η)
    {CA CB : Nat} (hb : ∀ a b, R.Le (norm (t a b)) (η * ((R.ofQ (mq CA) * bRp 0 (zi a)) * (R.ofQ (mq CB) * bRp 0 (zi b))))) :
    R.Le (norm (LS2 t h)) (η * R.ofQ (mq (16 * (CA * CB)))) := by
  have hrow : ∀ a, R.Le (norm (bzs (t a) (pd_row h a)))
      ((η * (R.ofQ (mq CA) * bRp 0 (zi a)) * R.ofQ (mq CB) + η * (R.ofQ (mq CA) * bRp 0 (zi a)) * R.ofQ (mq CB))
        * R.ofQ (mq (0 + 2))) := fun a =>
    bzs_norm_le (pd_row h a) (R.mul_nonneg (R.mul_nonneg hη (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.rpow_nonneg _ _))) (R.ofQ_le (ofInt_nonneg _))) fun b => R.le_trans (hb a b) (R.le_of_eqv
        (RE.eqv [η, bRp 0 (zi a), bRp 0 (zi b)]
          (e1 := .mul (.var 0) (.mul (.mul (.const (mq CA)) (.var 1)) (.mul (.const (mq CB)) (.var 2))))
          (e2 := .mul (.mul (.mul (.var 0) (.mul (.const (mq CA)) (.var 1))) (.const (mq CB))) (.var 2))
          fun v => by qrell))
  refine R.le_trans (bzs_norm_le (pd_R h) (c := η * R.ofQ (mq (4 * (CA * CB))))
    (R.mul_nonneg hη (R.ofQ_le (ofInt_nonneg _))) fun a => R.le_trans (hrow a) (R.le_of_eqv ?_)) (R.le_of_eqv ?_)
  · exact RE.eqv [η, bRp 0 (zi a)]
      (e1 := .mul (.add (.mul (.mul (.var 0) (.mul (.const (mq CA)) (.var 1))) (.const (mq CB)))
        (.mul (.mul (.var 0) (.mul (.const (mq CA)) (.var 1))) (.const (mq CB)))) (.const (mq (0 + 2))))
      (e2 := .mul (.mul (.var 0) (.const (mq (4 * (CA * CB))))) (.var 1)) fun v => by qrell
  · exact RE.eqv [η] (e1 := .mul (.add (.mul (.var 0) (.const (mq (4 * (CA * CB)))))
        (.mul (.var 0) (.const (mq (4 * (CA * CB)))))) (.const (mq (0 + 2))))
      (e2 := .mul (.var 0) (.const (mq (16 * (CA * CB))))) fun v => by qrell

/-! ## Weighted bounds at lattice points -/

/-- `e^{−πa²} e^{c|a|} ≤ K bRp(a)` (the weighted bound at `x = 0`). -/
theorem sh_w0 (c : Nat) (a : Int) :
    R.Le (R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1)) * R.exp (R.ofQ (mq c) * R.abs (R.ofQ (ofInt a))))
      (R.ofQ (mq (shKc 0 c * latKP 7)) * bRp 0 (zi a)) := by
  have hx : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_of_eqv (R.eqv_trans R.abs_zero_eqv (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)))
  refine R.le_trans (R.le_of_eqv ?_) (sh_w1' hx c a)
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  have ea : R.Eqv (R.abs (R.ofQ (ofInt a))) (R.abs (R.ofQ 0 + R.ofQ (ofInt a))) :=
    R.abs_respects (RE.eqv [] (e1 := .const (ofInt a)) (e2 := .add (.const 0) (.const (ofInt a))) fun v => by qrell)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ea)) ?_
  exact RE.eqv [R.pi, R.abs (R.ofQ 0 + R.ofQ (ofInt a))]
    (e1 := .add (.neg (.mul (.mul (.var 0) (.const (ofInt (a * a)))) (.const 1))) (.mul (.const (mq c)) (.var 1)))
    (e2 := .add (.neg (.mul (.var 0) (.mul (.add (.const 0) (.const (ofInt a))) (.add (.const 0) (.const (ofInt a))))))
      (.mul (.const (mq c)) (.var 1))) fun v => by qrell

theorem sh_nn (K : Nat) (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq K) * bRp 0 n) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)

/-- `x ≤ e^x` squared: `x² ≤ e^{2x}` for `x ≥ 0`. -/
theorem sh_sq_exp {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (x * x) (R.exp (x + x)) :=
  R.le_trans (rmul_le2 (R.le_exp_self hx) (R.le_exp_self hx) (R.exp_nonneg _) hx)
    (R.le_of_eqv (R.eqv_symm (R.exp_add _ _)))

/-! ## The dual terms -/

/-- The `h`-coefficient of the dual term: `duT·πiλ̄`. -/
abbrev duA (z : Cx) (a b : Int) : Cx := duT z a b * (ofR R.pi * cI * conj (lgm a b))
/-- The `h̄`-coefficient of the dual term: `duT·πiλ`. -/
abbrev duB (z : Cx) (a b : Int) : Cx := duT z a b * (ofR R.pi * cI * lgm a b)

/-- The phase increment: `2πi(a h_x + b h_y) = πi(λ̄h + λh̄)`. -/
theorem du_phase (a b : Int) (h : Cx) :
    Eqv (c2pi * ofR (R.ofQ (ofInt a) * h.re + R.ofQ (ofInt b) * h.im))
      (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h)) :=
  ⟨RE.eqv [R.pi, h.re, h.im]
      (e1 := .add (.mul (.const 0) (.add (.mul (.const (ofInt a)) (.var 1)) (.mul (.const (ofInt b)) (.var 2))))
        (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 1))))
          (.add (.add (.mul (.const (ofInt a)) (.var 1)) (.neg (.mul (.neg (.const (ofInt b))) (.var 2))))
            (.add (.mul (.const (ofInt a)) (.var 1)) (.neg (.mul (.const (ofInt b)) (.neg (.var 2)))))))
        (.neg (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.const 0) (.const 0)))
          (.add (.add (.mul (.const (ofInt a)) (.var 2)) (.mul (.neg (.const (ofInt b))) (.var 1)))
            (.add (.mul (.const (ofInt a)) (.neg (.var 2))) (.mul (.const (ofInt b)) (.var 1)))))))
      fun v => by qrell,
   RE.eqv [R.pi, h.re, h.im]
      (e1 := .add (.mul (.const 0) (.const 0))
        (.mul (.mul (.const 2) (.var 0)) (.add (.mul (.const (ofInt a)) (.var 1)) (.mul (.const (ofInt b)) (.var 2)))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 1))))
          (.add (.add (.mul (.const (ofInt a)) (.var 2)) (.mul (.neg (.const (ofInt b))) (.var 1)))
            (.add (.mul (.const (ofInt a)) (.neg (.var 2))) (.mul (.const (ofInt b)) (.var 1)))))
        (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.const 0) (.const 0)))
          (.add (.add (.mul (.const (ofInt a)) (.var 1)) (.neg (.mul (.neg (.const (ofInt b))) (.var 2))))
            (.add (.mul (.const (ofInt a)) (.var 1)) (.neg (.mul (.const (ofInt b)) (.neg (.var 2))))))))
      fun v => by qrell⟩

/-- `duT(z+h) = duT(z)·e^{πi(λ̄h + λh̄)}`. -/
theorem duT_shift (z h : Cx) (a b : Int) :
    Eqv (duT (z + h) a b) (duT z a b * exp (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h))) := by
  have e1 : Eqv (ee (R.ofQ (ofInt a) * (z + h).re + R.ofQ (ofInt b) * (z + h).im))
      (ee (R.ofQ (ofInt a) * z.re + R.ofQ (ofInt b) * z.im) * exp (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h))) := by
    refine eqv_trans (exp_respects (eqv_trans (mul_respects (eqv_refl _) (ofR_respects (RE.eqv [z.re, z.im, h.re, h.im]
      (e1 := .add (.mul (.const (ofInt a)) (.add (.var 0) (.var 2))) (.mul (.const (ofInt b)) (.add (.var 1) (.var 3))))
      (e2 := .add (.add (.mul (.const (ofInt a)) (.var 0)) (.mul (.const (ofInt b)) (.var 1)))
        (.add (.mul (.const (ofInt a)) (.var 2)) (.mul (.const (ofInt b)) (.var 3)))) fun v => by qrell)))
      (eqv_trans (mul_respects (eqv_refl _) (ofR_add _ _)) (CE.eqv [c2pi, ofR (R.ofQ (ofInt a) * z.re + R.ofQ (ofInt b) * z.im),
        ofR (R.ofQ (ofInt a) * h.re + R.ofQ (ofInt b) * h.im)]
        (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (fun v => by cering) (fun v => by cering))))) ?_
    exact eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (exp_respects (du_phase a b h)))
  show Eqv (conj (wA a b) * (gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b)) * ee (R.ofQ (ofInt a) * (z + h).re + R.ofQ (ofInt b) * (z + h).im)) _
  refine eqv_trans (mul_respects (eqv_refl _) e1) ?_
  exact CE.eqv [conj (wA a b) * (gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b)),
      ee (R.ofQ (ofInt a) * z.re + R.ofQ (ofInt b) * z.im), exp (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem du_rem_alg (D E P l h : Cx) :
    Eqv (D * E + -D + -((D * (P * cI * conj l)) * h) + -((D * (P * cI * l)) * conj h))
      (D * (E + -(ofR (R.ofQ 1) + P * cI * (conj l * h + l * conj h)))) := by
  exact CE.eqv [D, E, P, l, h]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0)))
      (.neg (.mul (.mul (.var 0) (.mul (.mul (.var 2) .ci) (.conj (.var 3)))) (.var 4))))
      (.neg (.mul (.mul (.var 0) (.mul (.mul (.var 2) .ci) (.var 3))) (.conj (.var 4)))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.add (.const 1) (.mul (.mul (.var 2) .ci)
      (.add (.mul (.conj (.var 3)) (.var 4)) (.mul (.var 3) (.conj (.var 4)))))))))
    (fun v => by cering) (fun v => by cering)

theorem sh_norm_conj (z : Cx) : R.Eqv (norm (conj z)) (norm z) := R.add_respects (R.eqv_refl _) (R.abs_neg_eqv _)

theorem sh_norm_pi : R.Le (norm (ofR R.pi)) (R.ofQ 4) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide))
    R.two_le_pi))) R.pi_le_four

theorem sh_norm_pici : R.Le (norm (ofR R.pi * cI)) (R.ofQ 4) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 sh_norm_pi norm_cI_le (R.ofQ_le (by unfold Q.Le; decide))
    (norm_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 4) (.const 1)) (e2 := .const 4) fun v => by qrell)))

/-- `‖πi(λ̄h + λh̄)‖ ≤ 8‖λ‖‖h‖`. -/
theorem du_v_le (l h : Cx) : R.Le (norm (ofR R.pi * cI * (conj l * h + l * conj h))) (R.ofQ (mq 8) * (norm l * norm h)) := by
  have h1 : R.Le (norm (conj l * h + l * conj h)) (norm l * norm h + norm l * norm h) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_mul_le _ _) (R.le_of_eqv
      (R.mul_respects (sh_norm_conj l) (R.eqv_refl _)))) (R.le_trans (norm_mul_le _ _) (R.le_of_eqv
        (R.mul_respects (R.eqv_refl _) (sh_norm_conj h)))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 sh_norm_pici h1 (R.ofQ_le (by unfold Q.Le; decide))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [norm l * norm h] (e1 := .mul (.const 4) (.add (.var 0) (.var 0))) (e2 := .mul (.const (mq 8)) (.var 0))
    fun v => by qrell

theorem du_D_le (z : Cx) (a b : Int) :
    R.Le (norm (duT z a b)) (R.ofQ 4 * (R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1)) *
      R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ 1)))) := by
  have hw : R.Le (norm (conj (wA a b))) (R.ofQ (mq 2)) := R.le_of_eqv_of_le (sh_norm_conj _) (wA_le a b)
  have hgg : R.Le (norm (gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b)))
      (R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1)) * R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_of_eqv (R.mul_respects (gq_norm _ _) (gq_norm _ _)))
  have hP := R.mul_nonneg (R.exp_nonneg (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1)))
    (R.exp_nonneg (-(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ 1)))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _)
    (rmul_le2 hw hgg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (norm_ee_le _)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hP) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1)) * R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ 1))]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (mq 2))) (e2 := .mul (.const 4) (.var 0)) fun v => by qrell

abbrev duKr : Nat := shKc 0 10 * latKP 7

/-- **The second-order remainder of a dual term.** -/
theorem du_rem (z h : Cx) (hh : R.Le (norm h) (R.ofQ 1)) (a b : Int) :
    R.Le (norm (duT (z + h) a b + -duT z a b + -(duA z a b * h) + -(duB z a b * conj h)))
      ((norm h * norm h) * ((R.ofQ (mq (256 * duKr)) * bRp 0 (zi a)) * (R.ofQ (mq duKr) * bRp 0 (zi b)))) := by
  have e : Eqv (duT (z + h) a b + -duT z a b + -(duA z a b * h) + -(duB z a b * conj h))
      (duT z a b * (exp (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h)) +
        -(ofR (R.ofQ 1) + ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h)))) :=
    eqv_trans (add_respects (add_respects (add_respects (duT_shift z h a b) (eqv_refl _)) (eqv_refl _)) (eqv_refl _))
      (du_rem_alg _ _ _ _ _)
  have hr := exp_rem_sharp (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h))
  have hv := du_v_le (lgm a b) h
  have hD := du_D_le z a b
  have hn := norm_nonneg h
  have hwa := sh_w0 10 a
  have hwb := sh_w0 10 b
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _) ?_)
  have hX0 := norm_nonneg (exp (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h)) +
    -(ofR (R.ofQ 1) + ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h)))
  generalize norm (exp (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h)) +
    -(ofR (R.ofQ 1) + ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h))) = X at hr hX0 ⊢
  have hV0 := norm_nonneg (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h))
  generalize norm (ofR R.pi * cI * (conj (lgm a b) * h + lgm a b * conj h)) = V at hr hv hV0 ⊢
  have hL : R.Eqv (norm (lgm a b)) (R.abs (R.ofQ (ofInt a)) + R.abs (R.ofQ (ofInt b))) := R.eqv_refl _
  have hA0 := R.abs_nonneg (R.ofQ (ofInt a))
  have hB0 := R.abs_nonneg (R.ofQ (ofInt b))
  rw [show norm (lgm a b) = R.abs (R.ofQ (ofInt a)) + R.abs (R.ofQ (ofInt b)) from rfl] at hv
  generalize R.abs (R.ofQ (ofInt a)) = A at hv hwa hA0 ⊢
  generalize R.abs (R.ofQ (ofInt b)) = B at hv hwb hB0 ⊢
  have hDn := norm_nonneg (duT z a b)
  generalize norm (duT z a b) = Dn at hD hDn ⊢
  generalize norm h = H at hh hn hv ⊢
  have hGa := R.exp_nonneg (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1))
  have hGb := R.exp_nonneg (-(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ 1))
  generalize R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1)) = Ga at hD hwa hGa ⊢
  generalize R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ 1)) = Gb at hD hwb hGb ⊢
  have hAB := ell_add_nn hA0 hB0
  -- V ≤ 8(A+B)H ≤ 8(A+B)
  have hV1 : R.Le V (R.ofQ (mq 8) * (A + B)) :=
    R.le_trans hv (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans
      (R.mul_le_mul_left' hAB hh) (R.le_of_eqv (RE.eqv [A + B] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun v => by qrell))))
  have hE : R.Le (R.exp V) (R.exp (R.ofQ (mq 8) * (A + B))) := R.exp_mono hV1
  have hsq := sh_sq_exp hAB
  -- X ≤ (8(A+B)H)² e^{8(A+B)}
  have hX : R.Le X ((R.ofQ (mq 8) * ((A + B) * H)) * (R.ofQ (mq 8) * ((A + B) * H)) * R.exp (R.ofQ (mq 8) * (A + B))) :=
    R.le_trans hr (rmul_le2 (rmul_le2 hv hv (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg hAB hn)) hV0)
      hE (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg hAB hn))
        (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg hAB hn))) (R.exp_nonneg _))
  have step1 : R.Le (Dn * X) ((R.ofQ 4 * (Ga * Gb)) *
      ((R.ofQ (mq 8) * ((A + B) * H)) * (R.ofQ (mq 8) * ((A + B) * H)) * R.exp (R.ofQ (mq 8) * (A + B)))) :=
    rmul_le2 hD hX (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg hGa hGb)) hX0
  have hE2 : R.Eqv (R.exp ((A + B) + (A + B)) * R.exp (R.ofQ (mq 8) * (A + B)))
      (R.exp (R.ofQ (mq 10) * A) * R.exp (R.ofQ (mq 10) * B)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [A, B]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.const (mq 8)) (.add (.var 0) (.var 1))))
      (e2 := .add (.mul (.const (mq 10)) (.var 0)) (.mul (.const (mq 10)) (.var 1))) fun v => by qrell)) (R.exp_add _ _))
  have hEn := R.exp_nonneg (R.ofQ (mq 8) * (A + B))
  generalize R.exp (R.ofQ (mq 8) * (A + B)) = E8 at step1 hE2 hEn
  generalize R.exp ((A + B) + (A + B)) = E2 at hsq hE2
  generalize R.exp (R.ofQ (mq 10) * A) = EA at hE2 hwa
  have hEB := R.exp_nonneg (R.ofQ (mq 10) * B)
  generalize R.exp (R.ofQ (mq 10) * B) = EB at hE2 hwb hEB
  have hH2 := R.mul_nonneg hn hn
  refine R.le_trans step1 (R.le_trans (R.le_of_eqv (RE.eqv [Ga, Gb, A + B, H, E8]
    (e1 := .mul (.mul (.const 4) (.mul (.var 0) (.var 1))) (.mul (.mul (.mul (.const (mq 8)) (.mul (.var 2) (.var 3)))
      (.mul (.const (mq 8)) (.mul (.var 2) (.var 3)))) (.var 4)))
    (e2 := .mul (.mul (.const (mq 256)) (.mul (.var 3) (.var 3))) (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))
      (.var 4))) fun v => by qrell)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hH2)
    (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.mul_nonneg hGa hGb) hsq) hEn)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (RE.eqv [Ga * Gb, E2, E8]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrell)
    (R.mul_respects (R.eqv_refl _) hE2)))) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (RE.eqv [Ga, Gb, EA, EB]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    fun v => by qrell))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hH2)
    (rmul_le2 hwa hwb (sh_nn _ _) (R.mul_nonneg hGb hEB))) (R.le_of_eqv ?_)
  exact RE.eqv [H, bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.mul (.const (mq 256)) (.mul (.var 0) (.var 0))) (.mul (.mul (.const (mq duKr)) (.var 1))
      (.mul (.const (mq duKr)) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.const (mq (256 * duKr))) (.var 1))
      (.mul (.const (mq duKr)) (.var 2)))) fun v => by qrell

/-! ## The Gaussian terms -/

/-- The `h`-coefficient of `g ι`: `g·(−πw̄ι − ι²)`. -/
abbrev gsA (w ι : Cx) : Cx := cgs w * (-(ofR R.pi * conj w * ι) + -(ι * ι))
/-- The `h̄`-coefficient of `g ι`: `g·(−πwι)` (`= −πg`). -/
abbrev gsB (w ι : Cx) : Cx := cgs w * -(ofR R.pi * (w * ι))

/-- `e^{−π(w+h)(w̄+h̄)} = e^{−πww̄}·e^{u}`, `u = −π(w̄h + wh̄ + hh̄)`. -/
theorem cgs_shift (w h : Cx) :
    Eqv (cgs (w + h)) (cgs w * exp (-(ofR R.pi * (conj w * h + w * conj h + h * conj h)))) :=
  eqv_trans (exp_respects (CE.eqv [ofR R.pi, w, h]
    (e1 := .neg (.mul (.var 0) (.mul (.add (.var 1) (.var 2)) (.conj (.add (.var 1) (.var 2))))))
    (e2 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.conj (.var 1)))))
      (.neg (.mul (.var 0) (.add (.add (.mul (.conj (.var 1)) (.var 2)) (.mul (.var 1) (.conj (.var 2))))
        (.mul (.var 2) (.conj (.var 2)))))))
    (fun v => by cering) (fun v => by cering))) (exp_add _ _)

set_option maxHeartbeats 4000000 in
theorem gs_rem_alg (g E P w h ι ι' : Cx) :
    Eqv (g * E * ι' + -(g * ι) + -((g * (-(P * conj w * ι) + -(ι * ι))) * h) + -((g * -(P * (w * ι))) * conj h))
      (g * ((E + -(ofR (R.ofQ 1) + -(P * (conj w * h + w * conj h + h * conj h)))) * ι' +
        (-(P * (conj w * h + w * conj h + h * conj h)) + -(-(P * (conj w * h + w * conj h)))) * ι' +
        -(P * (conj w * h + w * conj h)) * (ι' + -ι) + (ι' + -ι + ι * ι * h))) :=
  CE.eqv [g, E, P, w, h, ι, ι']
    (e1 := .add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.var 6)) (.neg (.mul (.var 0) (.var 5))))
      (.neg (.mul (.mul (.var 0) (.add (.neg (.mul (.mul (.var 2) (.conj (.var 3))) (.var 5)))
        (.neg (.mul (.var 5) (.var 5))))) (.var 4))))
      (.neg (.mul (.mul (.var 0) (.neg (.mul (.var 2) (.mul (.var 3) (.var 5))))) (.conj (.var 4)))))
    (e2 := .mul (.var 0) (.add (.add (.add
      (.mul (.add (.var 1) (.neg (.add (.const 1) (.neg (.mul (.var 2) (.add (.add (.mul (.conj (.var 3)) (.var 4))
        (.mul (.var 3) (.conj (.var 4)))) (.mul (.var 4) (.conj (.var 4))))))))) (.var 6))
      (.mul (.add (.neg (.mul (.var 2) (.add (.add (.mul (.conj (.var 3)) (.var 4)) (.mul (.var 3) (.conj (.var 4))))
        (.mul (.var 4) (.conj (.var 4)))))) (.neg (.neg (.mul (.var 2) (.add (.mul (.conj (.var 3)) (.var 4))
          (.mul (.var 3) (.conj (.var 4)))))))) (.var 6)))
      (.mul (.neg (.mul (.var 2) (.add (.mul (.conj (.var 3)) (.var 4)) (.mul (.var 3) (.conj (.var 4))))))
        (.add (.var 6) (.neg (.var 5)))))
      (.add (.add (.var 6) (.neg (.var 5))) (.mul (.mul (.var 5) (.var 5)) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

section InvDiff

variable {w h ι ι' : Cx} (r1 : Eqv (w * ι) (ofR (R.ofQ 1))) (r2 : Eqv ((w + h) * ι') (ofR (R.ofQ 1)))

include r1 r2 in
/-- `ι(w+h) − ι(w) = −hι(w)ι(w+h)`. -/
theorem inv_diff : Eqv (ι' + -ι) (-(h * ι * ι')) := by
  refine eqv_trans (add_respects (eqv_trans (eqv_symm (mul_one_eqv ι')) (mul_respects (eqv_refl _) (eqv_symm r1)))
    (neg_respects (eqv_trans (eqv_symm (mul_one_eqv ι)) (mul_respects (eqv_refl _) (eqv_symm r2))))) ?_
  exact CE.eqv [ι', w, ι, h] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2)))
      (.neg (.mul (.var 2) (.mul (.add (.var 1) (.var 3)) (.var 0)))))
    (e2 := .neg (.mul (.mul (.var 3) (.var 2)) (.var 0))) (fun v => by cering) (fun v => by cering)

include r1 r2 in
/-- `ι(w+h) − ι(w) + ι(w)²h = h²ι(w)²ι(w+h)`. -/
theorem inv_rem2 : Eqv (ι' + -ι + ι * ι * h) (h * h * ι * ι * ι') := by
  have d := inv_diff r1 r2
  refine eqv_trans (add_respects d (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [ι', ι, h] (e1 := .add (.neg (.mul (.mul (.var 2) (.var 1)) (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.var 2)))
    (e2 := .mul (.mul (.var 2) (.var 1)) (.neg (.add (.var 0) (.neg (.var 1)))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (neg_respects d)) ?_
  exact CE.eqv [ι', ι, h] (e1 := .mul (.mul (.var 2) (.var 1)) (.neg (.neg (.mul (.mul (.var 2) (.var 1)) (.var 0)))))
    (e2 := .mul (.mul (.mul (.mul (.var 2) (.var 2)) (.var 1)) (.var 1)) (.var 0)) (fun v => by cering) (fun v => by cering)

end InvDiff

/-- The constant of the Gaussian remainder (`I = 2(k+1)` bounds `‖1/w‖`). -/
abbrev gsKT (I : Nat) : Nat := 16 * eB 6 * I + 4 * I + 8 * (I * I) + I * I * I

theorem gs_W1 {N : R} (hN : R.Le (R.ofQ 0) N) : R.Le (R.ofQ 1) (R.exp (R.ofQ (mq 12) * N)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm R.exp_zero)) (R.exp_mono (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hN))

theorem gs_WN {N : R} (hN : R.Le (R.ofQ 0) N) : R.Le N (R.exp (R.ofQ (mq 12) * N)) :=
  R.le_trans (R.le_exp_self hN) (R.exp_mono (R.le_of_sub_nonneg (R.le_of_le_of_eqv
    (R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; decide : Q.Le 0 (mq 11))) hN)
    (RE.eqv [N] (e1 := .mul (.const (mq 11)) (.var 0)) (e2 := .add (.mul (.const (mq 12)) (.var 0)) (.neg (.var 0)))
      fun v => by qrell))))

/-- **The real-number bookkeeping of the Gaussian remainder.** -/
theorem gs_crunch {I : Nat} {N H U X Ub U1 J J' : R} (hN : R.Le (R.ofQ 0) N) (hH : R.Le (R.ofQ 0) H)
    (hH1 : R.Le H (R.ofQ 1)) (hU0 : R.Le (R.ofQ 0) U)
    (hU : R.Le U (R.ofQ 4 * ((N * H + N * H) + H * H))) (hX : R.Le X (U * U * R.exp U))
    (hUb : R.Le Ub (R.ofQ 4 * (H * H))) (hU1 : R.Le U1 (R.ofQ 4 * (N * H + N * H)))
    (hJ0 : R.Le (R.ofQ 0) J) (hJ : R.Le J (R.ofQ (mq I))) (hJ0' : R.Le (R.ofQ 0) J') (hJ' : R.Le J' (R.ofQ (mq I)))
    (hX0 : R.Le (R.ofQ 0) X) (hUb0 : R.Le (R.ofQ 0) Ub) (hU10 : R.Le (R.ofQ 0) U1) :
    R.Le (X * J' + Ub * J' + U1 * (H * J * J') + H * H * J * J * J')
      ((H * H) * (R.ofQ (mq (gsKT I)) * R.exp (R.ofQ (mq 12) * N))) := by
  have hI0 : R.Le (R.ofQ 0) (R.ofQ (mq I)) := R.ofQ_le (ofInt_nonneg _)
  have hHH : R.Le (H * H) H := R.le_of_le_of_eqv (R.mul_le_mul_left' hH hH1) (RE.eqv [H] (e1 := .mul (.var 0) (.const 1))
    (e2 := .var 0) fun v => by qrell)
  have hA0 : R.Le (R.ofQ 0) ((R.ofQ (mq 2)) * N + R.ofQ 1) := ell_add_nn (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hN)
    (R.ofQ_le (by unfold Q.Le; decide))
  generalize hA : (R.ofQ (mq 2)) * N + R.ofQ 1 = A at hA0
  -- U ≤ 4AH ≤ 4A
  have hUa : R.Le U (R.ofQ 4 * (A * H)) := by
    refine R.le_trans hU (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.add_le_add (R.le_refl _) hHH))
      (R.le_of_eqv ?_))
    rw [← hA]; exact RE.eqv [N, H] (e1 := .mul (.const 4) (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 1)))
      (e2 := .mul (.const 4) (.mul (.add (.mul (.const (mq 2)) (.var 0)) (.const 1)) (.var 1))) fun v => by qrell
  have hUa1 : R.Le U (R.ofQ 4 * A) := R.le_trans hUa (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide))
    (R.le_of_le_of_eqv (R.mul_le_mul_left' hA0 hH1) (RE.eqv [A] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      fun v => by qrell)))
  have h4AH : R.Le (R.ofQ 0) (R.ofQ 4 * (A * H)) := R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg hA0 hH)
  have hXa : R.Le X ((R.ofQ 4 * (A * H)) * (R.ofQ 4 * (A * H)) * R.exp (R.ofQ 4 * A)) :=
    R.le_trans hX (rmul_le2 (rmul_le2 hUa hUa h4AH hU0) (R.exp_mono hUa1) (R.mul_nonneg h4AH h4AH) (R.exp_nonneg _))
  have hsq := sh_sq_exp hA0
  have hW1 := gs_W1 hN
  have hWN := gs_WN hN
  have hE6 : R.Le (R.exp (R.ofQ (mq 6))) (R.ofQ (mq (eB 6))) := R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
  have hEE : R.Eqv (R.exp (A + A) * R.exp (R.ofQ 4 * A)) (R.exp (R.ofQ (mq 6)) * R.exp (R.ofQ (mq 12) * N)) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    rw [← hA]; exact RE.eqv [N] (e1 := .add (.add (.add (.mul (.const (mq 2)) (.var 0)) (.const 1))
        (.add (.mul (.const (mq 2)) (.var 0)) (.const 1))) (.mul (.const 4) (.add (.mul (.const (mq 2)) (.var 0)) (.const 1))))
      (e2 := .add (.const (mq 6)) (.mul (.const (mq 12)) (.var 0))) fun v => by qrell
  have hW0 := R.exp_nonneg (R.ofQ (mq 12) * N)
  have hE40 := R.exp_nonneg (R.ofQ 4 * A)
  have hEAA := R.exp_nonneg (A + A)
  generalize R.exp (R.ofQ (mq 12) * N) = W at hW1 hWN hEE hW0 ⊢
  generalize R.exp (R.ofQ 4 * A) = E4 at hXa hEE hE40
  generalize R.exp (A + A) = E2 at hsq hEE hEAA
  generalize R.exp (R.ofQ (mq 6)) = E6 at hE6 hEE
  have hHH0 := R.mul_nonneg hH hH
  -- each term
  have tA : R.Le (X * J') ((H * H) * ((R.ofQ (mq (16 * eB 6 * I))) * W)) := by
    refine R.le_trans (rmul_le2 hXa hJ' (R.mul_nonneg (R.mul_nonneg h4AH h4AH) hE40) hJ0') ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [A, H, E4, R.ofQ (mq I)]
      (e1 := .mul (.mul (.mul (.mul (.const 4) (.mul (.var 0) (.var 1))) (.mul (.const 4) (.mul (.var 0) (.var 1)))) (.var 2)) (.var 3))
      (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.mul (.const (mq 16)) (.var 3)) (.mul (.mul (.var 0) (.var 0)) (.var 2))))
      fun v => by qrell)) ?_
    refine R.le_trans (R.mul_le_mul_left' hHH0 (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hI0)
      (R.mul_le_mul_nonneg hsq hE40))) ?_
    refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hEE))) ?_
    refine R.le_trans (R.mul_le_mul_left' hHH0 (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hI0)
      (R.mul_le_mul_nonneg hE6 hW0))) (R.le_of_eqv ?_)
    exact RE.eqv [H, W] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.const (mq 16)) (.const (mq I)))
        (.mul (.const (mq (eB 6))) (.var 1))))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (16 * eB 6 * I))) (.var 1))) fun v => by qrell
  have tB : R.Le (Ub * J') ((H * H) * ((R.ofQ (mq (4 * I))) * W)) := by
    refine R.le_trans (rmul_le2 hUb hJ' (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hHH0) hJ0') ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [H, R.ofQ (mq I)] (e1 := .mul (.mul (.const 4) (.mul (.var 0) (.var 0))) (.var 1))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.const 4) (.var 1)) (.const 1))) fun v => by qrell)) ?_
    refine R.le_trans (R.mul_le_mul_left' hHH0 (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hI0)
      hW1)) (R.le_of_eqv ?_)
    exact RE.eqv [H, W] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.const 4) (.const (mq I))) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (4 * I))) (.var 1))) fun v => by qrell
  have tC : R.Le (U1 * (H * J * J')) ((H * H) * ((R.ofQ (mq (8 * (I * I)))) * W)) := by
    have hJJ : R.Le (H * J * J') (H * R.ofQ (mq I) * R.ofQ (mq I)) :=
      rmul_le2 (R.mul_le_mul_left' hH hJ) hJ' (R.mul_nonneg hH hI0) hJ0'
    refine R.le_trans (rmul_le2 hU1 hJJ (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide))
      (ell_add_nn (R.mul_nonneg hN hH) (R.mul_nonneg hN hH))) (R.mul_nonneg (R.mul_nonneg hH hJ0) hJ0')) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [N, H, R.ofQ (mq I)]
      (e1 := .mul (.mul (.const 4) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) (.mul (.mul (.var 1) (.var 2)) (.var 2)))
      (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.mul (.const (mq 8)) (.mul (.var 2) (.var 2))) (.var 0))) fun v => by qrell)) ?_
    refine R.le_trans (R.mul_le_mul_left' hHH0 (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg hI0 hI0)) hWN)) (R.le_of_eqv ?_)
    exact RE.eqv [H, W] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.const (mq 8)) (.mul (.const (mq I)) (.const (mq I)))) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (8 * (I * I)))) (.var 1))) fun v => by qrell
  have tD : R.Le (H * H * J * J * J') ((H * H) * ((R.ofQ (mq (I * I * I))) * W)) := by
    have hJJJ : R.Le (J * J * J') (R.ofQ (mq I) * R.ofQ (mq I) * R.ofQ (mq I)) :=
      rmul_le2 (rmul_le2 hJ hJ hI0 hJ0) hJ' (R.mul_nonneg hI0 hI0) hJ0'
    refine R.le_trans (R.le_of_eqv (RE.eqv [H, J, J'] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 1)) (.var 2))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 2))) fun v => by qrell)) ?_
    refine R.le_trans (R.mul_le_mul_left' hHH0 (R.le_trans hJJJ (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.mul (.const (mq I)) (.const (mq I))) (.const (mq I))) (e2 := .mul (.const (mq (I * I * I))) (.const 1))
      fun v => by qrell)))) ?_
    exact R.mul_le_mul_left' hHH0 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hW1)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add tA tB) tC) tD) (R.le_of_eqv ?_)
  exact RE.eqv [H, W]
    (e1 := .add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (16 * eB 6 * I))) (.var 1)))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (4 * I))) (.var 1))))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (8 * (I * I)))) (.var 1))))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (I * I * I))) (.var 1))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (gsKT I))) (.var 1))) fun v => by qrell

theorem sh_pi_mul (S : Cx) : R.Le (norm (ofR R.pi * S)) (R.ofQ 4 * norm S) :=
  R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg sh_norm_pi (norm_nonneg _))

theorem sh_s2 (w h : Cx) : R.Le (norm (conj w * h + w * conj h)) (norm w * norm h + norm w * norm h) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_mul_le _ _) (R.le_of_eqv
    (R.mul_respects (sh_norm_conj w) (R.eqv_refl _)))) (R.le_trans (norm_mul_le _ _) (R.le_of_eqv
      (R.mul_respects (R.eqv_refl _) (sh_norm_conj h)))))

theorem sh_s3 (w h : Cx) : R.Le (norm (conj w * h + w * conj h + h * conj h))
    ((norm w * norm h + norm w * norm h) + norm h * norm h) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (sh_s2 w h) (R.le_trans (norm_mul_le _ _) (R.le_of_eqv
    (R.mul_respects (R.eqv_refl _) (sh_norm_conj h)))))

theorem sh_ub (P w h : Cx) : Eqv (-(P * (conj w * h + w * conj h + h * conj h)) + -(-(P * (conj w * h + w * conj h))))
    (-(P * (h * conj h))) :=
  CE.eqv [P, w, h] (e1 := .add (.neg (.mul (.var 0) (.add (.add (.mul (.conj (.var 1)) (.var 2)) (.mul (.var 1) (.conj (.var 2))))
      (.mul (.var 2) (.conj (.var 2)))))) (.neg (.neg (.mul (.var 0) (.add (.mul (.conj (.var 1)) (.var 2))
        (.mul (.var 1) (.conj (.var 2))))))))
    (e2 := .neg (.mul (.var 0) (.mul (.var 2) (.conj (.var 2))))) (fun v => by cering) (fun v => by cering)

/-- **The second-order remainder of a Gaussian term** `e^{−π|w|²}/w`, for `w`, `w + h` apart from `0`
with rate `k` and `‖h‖ ≤ 1`. -/
theorem gs_rem {k : Nat} {w h : Cx} (aw : R.Le (R.ofQ (invSucc k)) (norm w))
    (awh : R.Le (R.ofQ (invSucc k)) (norm (w + h))) (hh : R.Le (norm h) (R.ofQ 1)) :
    R.Le (norm (cgs (w + h) * inv (w + h) ⟨k, awh⟩ + -(cgs w * inv w ⟨k, aw⟩) + -(gsA w (inv w ⟨k, aw⟩) * h)
        + -(gsB w (inv w ⟨k, aw⟩) * conj h)))
      ((norm h * norm h) * (R.ofQ (mq (gsKT (2 * (k + 1)))) * (norm (cgs w) * R.exp (R.ofQ (mq 12) * norm w)))) := by
  have r1 := mul_inv w ⟨k, aw⟩
  have r2 := mul_inv (w + h) ⟨k, awh⟩
  have hJ : R.Le (norm (inv w ⟨k, aw⟩)) (R.ofQ (mq (2 * (k + 1)))) := inv_bdK _ rfl
  have hJ' : R.Le (norm (inv (w + h) ⟨k, awh⟩)) (R.ofQ (mq (2 * (k + 1)))) := inv_bdK _ rfl
  have hJ0 := norm_nonneg (inv w ⟨k, aw⟩)
  have hJ0' := norm_nonneg (inv (w + h) ⟨k, awh⟩)
  generalize inv w ⟨k, aw⟩ = ι at r1 hJ hJ0 ⊢
  generalize inv (w + h) ⟨k, awh⟩ = ι' at r2 hJ' hJ0' ⊢
  have e : Eqv (cgs (w + h) * ι' + -(cgs w * ι) + -(gsA w ι * h) + -(gsB w ι * conj h))
      (cgs w * ((exp (-(ofR R.pi * (conj w * h + w * conj h + h * conj h))) +
          -(ofR (R.ofQ 1) + -(ofR R.pi * (conj w * h + w * conj h + h * conj h)))) * ι' +
        (-(ofR R.pi * (conj w * h + w * conj h + h * conj h)) + -(-(ofR R.pi * (conj w * h + w * conj h)))) * ι' +
        -(ofR R.pi * (conj w * h + w * conj h)) * (-(h * ι * ι')) + h * h * ι * ι * ι')) := by
    refine eqv_trans (add_respects (add_respects (add_respects (mul_respects (cgs_shift w h) (eqv_refl _))
      (eqv_refl _)) (eqv_refl _)) (eqv_refl _)) (eqv_trans (gs_rem_alg _ _ _ _ _ _ _) ?_)
    exact mul_respects (eqv_refl _) (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (inv_diff r1 r2))) (inv_rem2 r1 r2))
  have hr := exp_rem_sharp (-(ofR R.pi * (conj w * h + w * conj h + h * conj h)))
  have hU : R.Le (norm (-(ofR R.pi * (conj w * h + w * conj h + h * conj h))))
      (R.ofQ 4 * ((norm w * norm h + norm w * norm h) + norm h * norm h)) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (sh_pi_mul _) (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide))
      (sh_s3 w h)))
  have hU1 : R.Le (norm (-(ofR R.pi * (conj w * h + w * conj h)))) (R.ofQ 4 * (norm w * norm h + norm w * norm h)) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (sh_pi_mul _) (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide))
      (sh_s2 w h)))
  have hUb : R.Le (norm (-(ofR R.pi * (conj w * h + w * conj h + h * conj h)) + -(-(ofR R.pi * (conj w * h + w * conj h)))))
      (R.ofQ 4 * (norm h * norm h)) :=
    R.le_of_eqv_of_le (norm_respects (sh_ub _ w h)) (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (sh_pi_mul _)
      (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (norm_mul_le _ _)
        (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (sh_norm_conj h)))))))
  have tA := norm_mul_le (exp (-(ofR R.pi * (conj w * h + w * conj h + h * conj h))) +
    -(ofR (R.ofQ 1) + -(ofR R.pi * (conj w * h + w * conj h + h * conj h)))) ι'
  have tB := norm_mul_le (-(ofR R.pi * (conj w * h + w * conj h + h * conj h)) + -(-(ofR R.pi * (conj w * h + w * conj h)))) ι'
  have tC : R.Le (norm (-(ofR R.pi * (conj w * h + w * conj h)) * (-(h * ι * ι'))))
      (norm (-(ofR R.pi * (conj w * h + w * conj h))) * (norm h * norm ι * norm ι')) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) (R.le_of_eqv_of_le (norm_neg _)
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (norm_mul_le _ _) (norm_nonneg _)))))
  have tD : R.Le (norm (h * h * ι * ι * ι')) (norm h * norm h * norm ι * norm ι * norm ι') :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _)))
      (norm_nonneg _))
  have hsum := R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add tA tB)) tC)) tD)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left'
    (norm_nonneg _) hsum) ?_))
  have cr := gs_crunch (I := 2 * (k + 1)) (norm_nonneg w) (norm_nonneg h) hh (norm_nonneg _) hU hr hUb hU1 hJ0 hJ hJ0' hJ'
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  refine R.le_trans (R.mul_le_mul_left' (norm_nonneg _) cr) (R.le_of_eqv ?_)
  exact RE.eqv [norm (cgs w), norm h, R.exp (R.ofQ (mq 12) * norm w)]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.mul (.const (mq (gsKT (2 * (k + 1))))) (.var 2))))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.const (mq (gsKT (2 * (k + 1))))) (.mul (.var 0) (.var 2)))) fun v => by qrell

/-! ## Summation: the remainder of the split series -/

theorem sh_inv_resp {z z' : Cx} (h : Eqv z z') (a : Apart0 z) (a' : Apart0 z') : Eqv (inv z a) (inv z' a') :=
  eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (mul_inv z' a')))
    (eqv_trans (CE.eqv [inv z a, z', inv z' a'] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) (fun v => by cering) (fun v => by cering))
      (eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm h) (eqv_refl _)) (mul_inv z a)) (eqv_refl _))
        (one_mul_eqv _))))

theorem sh_conj_resp {a b : Cx} (h : Eqv a b) : Eqv (conj a) (conj b) := ⟨h.1, R.neg_respects h.2⟩

theorem sh_h1 {h : Cx} (hh : R.Le (norm h) (R.ofQ 1)) : R.Le (norm h) (R.ofQ (mq 1)) :=
  R.le_trans hh (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)))

theorem sh_ch1 {h : Cx} (hh : R.Le (norm h) (R.ofQ 1)) : R.Le (norm (conj h)) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (sh_norm_conj h) (sh_h1 hh)

/-- **Summing a four-part remainder**: termwise bounds of
`t₁ − t₂ − c t₃ − d t₄` give the bound of `Σt₁ − Σt₂ − cΣt₃ − dΣt₄`. -/
theorem LS2_rem4 {t1 t2 t3 t4 : Int → Int → Cx} {K1 K2 K3 K4 K5 K6 K7 K8 : Nat}
    (p1 : LPD t1 K1 K2) (p2 : LPD t2 K3 K4) (p3 : LPD t3 K5 K6) (p4 : LPD t4 K7 K8) (c d : Cx) {C D : Nat}
    (hc : R.Le (norm c) (R.ofQ (mq C))) (hd : R.Le (norm d) (R.ofQ (mq D))) {η : R} (hη : R.Le (R.ofQ 0) η)
    {CA CB : Nat} (hb : ∀ a b, R.Le (norm (t1 a b + -t2 a b + -(c * t3 a b) + -(d * t4 a b)))
      (η * ((R.ofQ (mq CA) * bRp 0 (zi a)) * (R.ofQ (mq CB) * bRp 0 (zi b))))) :
    R.Le (norm (LS2 t1 p1 + -LS2 t2 p2 + -(c * LS2 t3 p3) + -(d * LS2 t4 p4))) (η * R.ofQ (mq (16 * (CA * CB)))) := by
  have p3' := lpd_cmul p3 c hc
  have p4' := lpd_cmul p4 d hd
  have q12 := lpd_add p1 (lpd_neg p2)
  have q123 := lpd_add q12 (lpd_neg p3')
  have q := lpd_add q123 (lpd_neg p4')
  have e : Eqv (LS2 _ q) (LS2 t1 p1 + -LS2 t2 p2 + -(c * LS2 t3 p3) + -(d * LS2 t4 p4)) :=
    eqv_trans (LS2_add q123 (lpd_neg p4') q) (add_respects (eqv_trans (LS2_add q12 (lpd_neg p3') q123)
      (add_respects (eqv_trans (LS2_add p1 (lpd_neg p2) q12) (add_respects (eqv_refl _) (LS2_neg p2 _)))
        (eqv_trans (LS2_neg p3' _) (neg_respects (LS2_cmul c p3 _)))))
      (eqv_trans (LS2_neg p4' _) (neg_respects (LS2_cmul d p4 _))))
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (LS2_norm_le q hη hb)

/-! ### The dual series -/

abbrev duCK : Nat := shKc 0 1 * latKP 7

theorem du_coef_dom (z c : Cx) (a b : Int)
    (hc : R.Le (norm c) (R.ofQ 4 * (R.abs (R.ofQ (ofInt a)) + R.abs (R.ofQ (ofInt b))))) :
    R.Le (norm (duT z a b * c)) ((R.ofQ (mq (16 * duCK)) * bRp 0 (zi a)) * (R.ofQ (mq duCK) * bRp 0 (zi b))) := by
  have hD := du_D_le z a b
  have hwa := sh_w0 1 a
  have hwb := sh_w0 1 b
  have hA0 := R.abs_nonneg (R.ofQ (ofInt a))
  have hB0 := R.abs_nonneg (R.ofQ (ofInt b))
  have hc0 := norm_nonneg c
  have hDn := norm_nonneg (duT z a b)
  refine R.le_trans (norm_mul_le _ _) ?_
  generalize norm (duT z a b) = Dn at hD hDn ⊢
  generalize norm c = Cn at hc hc0 ⊢
  generalize R.abs (R.ofQ (ofInt a)) = A at hc hwa hA0
  generalize R.abs (R.ofQ (ofInt b)) = B at hc hwb hB0
  have hGa := R.exp_nonneg (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1))
  have hGb := R.exp_nonneg (-(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ 1))
  generalize R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ 1)) = Ga at hD hwa hGa
  generalize R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ 1)) = Gb at hD hwb hGb
  have hAB := ell_add_nn hA0 hB0
  have hE : R.Le (A + B) (R.exp (R.ofQ (mq 1) * A) * R.exp (R.ofQ (mq 1) * B)) :=
    R.le_trans (R.le_exp_self hAB) (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [A, B]
      (e1 := .add (.var 0) (.var 1)) (e2 := .add (.mul (.const (mq 1)) (.var 0)) (.mul (.const (mq 1)) (.var 1)))
      fun v => by qrell)) (R.exp_add _ _)))
  have hEA := R.exp_nonneg (R.ofQ (mq 1) * A)
  have hEB := R.exp_nonneg (R.ofQ (mq 1) * B)
  generalize R.exp (R.ofQ (mq 1) * A) = EA at hE hwa hEA
  generalize R.exp (R.ofQ (mq 1) * B) = EB at hE hwb hEB
  have h4 : R.Le (R.ofQ 0) (R.ofQ 4) := R.ofQ_le (by unfold Q.Le; decide)
  refine R.le_trans (rmul_le2 hD hc (R.mul_nonneg h4 (R.mul_nonneg hGa hGb)) hc0) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg h4 (R.mul_nonneg hGa hGb)) (R.mul_le_mul_left' h4 hE)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [Ga, Gb, EA, EB]
    (e1 := .mul (.mul (.const 4) (.mul (.var 0) (.var 1))) (.mul (.const 4) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.const (mq 16)) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))) fun v => by qrell)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 hwa hwb (sh_nn _ _)
    (R.mul_nonneg hGb hEB))) (R.le_of_eqv ?_)
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.const (mq 16)) (.mul (.mul (.const (mq duCK)) (.var 0)) (.mul (.const (mq duCK)) (.var 1))))
    (e2 := .mul (.mul (.const (mq (16 * duCK))) (.var 0)) (.mul (.const (mq duCK)) (.var 1))) fun v => by qrell

theorem duA_dom (z : Cx) : LPD (duA z) (16 * duCK) duCK := fun a b =>
  du_coef_dom z _ a b (R.le_trans (norm_mul_le _ _) (rmul_le2 sh_norm_pici (R.le_of_eqv (sh_norm_conj _))
    (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _)))

theorem duB_dom (z : Cx) : LPD (duB z) (16 * duCK) duCK := fun a b =>
  du_coef_dom z _ a b (R.le_trans (norm_mul_le _ _) (rmul_le2 sh_norm_pici (R.le_refl _)
    (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _)))

/-- The `h`-coefficient of the dual series: `Σ_λ duT(z,λ)·πiλ̄`. -/
def duAs (z : Cx) : Cx := LS2 (duA z) (duA_dom z)
/-- The `h̄`-coefficient of the dual series: `Σ_λ duT(z,λ)·πiλ`. -/
def duBs (z : Cx) : Cx := LS2 (duB z) (duB_dom z)

theorem du_rem' (z h : Cx) (hh : R.Le (norm h) (R.ofQ 1)) (a b : Int) :
    R.Le (norm (duT (z + h) a b + -duT z a b + -(h * duA z a b) + -(conj h * duB z a b)))
      ((norm h * norm h) * ((R.ofQ (mq (256 * duKr)) * bRp 0 (zi a)) * (R.ofQ (mq duKr) * bRp 0 (zi b)))) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_refl _) (neg_respects (mul_comm' _ _)))
    (neg_respects (mul_comm' _ _)))) (du_rem z h hh a b)

/-- **The second-order remainder of the dual series.** -/
theorem Hs2_rem (z h : Cx) (hh : R.Le (norm h) (R.ofQ 1)) :
    R.Le (norm (Hs2 (z + h) + -Hs2 z + -(h * duAs z) + -(conj h * duBs z)))
      ((norm h * norm h) * R.ofQ (mq (16 * ((256 * duKr) * duKr)))) :=
  LS2_rem4 (duT_dom (z + h)) (duT_dom z) (duA_dom z) (duB_dom z) h (conj h) (sh_h1 hh) (sh_ch1 hh)
    (R.mul_nonneg (norm_nonneg h) (norm_nonneg h)) (du_rem' z h hh)

/-! ### The Gaussian series -/

theorem gsY_A (w ι : Cx) {I : Nat} (hJ : R.Le (norm ι) (R.ofQ (mq I))) :
    R.Le (norm (-(ofR R.pi * conj w * ι) + -(ι * ι))) (R.ofQ (mq (4 * I + I * I)) * R.exp (R.ofQ (mq 12) * norm w)) := by
  have hI0 : R.Le (R.ofQ 0) (R.ofQ (mq I)) := R.ofQ_le (ofInt_nonneg _)
  have hJ0 := norm_nonneg ι
  have h1 : R.Le (norm (-(ofR R.pi * conj w * ι))) ((R.ofQ 4 * norm w) * R.ofQ (mq I)) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (sh_pi_mul _)
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (sh_norm_conj w)))) hJ
      (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _)) hJ0))
  have h2 : R.Le (norm (-(ι * ι))) (R.ofQ (mq I) * R.ofQ (mq I)) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hJ hJ hI0 hJ0))
  have hN := norm_nonneg w
  have hWN := gs_WN hN
  have hW1 := gs_W1 hN
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 h2) ?_)
  have hW0 := R.exp_nonneg (R.ofQ (mq 12) * norm w)
  generalize R.exp (R.ofQ (mq 12) * norm w) = W at hWN hW1 hW0 ⊢
  generalize norm w = N at hN hWN ⊢
  refine R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv [N, R.ofQ (mq I)] (e1 := .mul (.mul (.const 4) (.var 0)) (.var 1))
    (e2 := .mul (.mul (.const 4) (.var 1)) (.var 0)) fun v => by qrell)) (R.le_of_eqv (RE.eqv [R.ofQ (mq I)]
      (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.mul (.var 0) (.var 0)) (.const 1)) fun v => by qrell))) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hI0) hWN)
    (R.mul_le_mul_left' (R.mul_nonneg hI0 hI0) hW1)) (R.le_of_eqv ?_)
  exact RE.eqv [W] (e1 := .add (.mul (.mul (.const 4) (.const (mq I))) (.var 0))
      (.mul (.mul (.const (mq I)) (.const (mq I))) (.var 0)))
    (e2 := .mul (.const (mq (4 * I + I * I))) (.var 0)) fun v => by qrell

theorem gsY_B (w ι : Cx) {I : Nat} (hJ : R.Le (norm ι) (R.ofQ (mq I))) :
    R.Le (norm (-(ofR R.pi * (w * ι)))) (R.ofQ (mq (4 * I)) * R.exp (R.ofQ (mq 12) * norm w)) := by
  have hN := norm_nonneg w
  have hWN := gs_WN hN
  refine R.le_of_eqv_of_le (norm_neg _) (R.le_trans (sh_pi_mul _) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (norm_mul_le _ _) (rmul_le2 hWN hJ (R.exp_nonneg _)
      (norm_nonneg _)))) (R.le_of_eqv ?_)))
  exact RE.eqv [R.exp (R.ofQ (mq 12) * norm w)] (e1 := .mul (.const 4) (.mul (.var 0) (.const (mq I))))
    (e2 := .mul (.const (mq (4 * I))) (.var 0)) fun v => by qrell

abbrev gsCK (B : Nat) : Nat := shKc B 12 * latKP 7

theorem gs_coef_dom {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (Y : Int → Int → Cx) {C : Nat}
    (hY : ∀ a b, R.Le (norm (Y a b)) (R.ofQ (mq C) * R.exp (R.ofQ (mq 12) * norm (z + lgm a b)))) :
    LPD (fun a b => cgs (z + lgm a b) * Y a b) (C * (2 * gsCK B)) (gsCK B) := fun a b => by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (hY a b)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (cgs (z + lgm a b)), R.exp (R.ofQ (mq 12) * norm (z + lgm a b))]
    (e1 := .mul (.var 0) (.mul (.const (mq C)) (.var 1))) (e2 := .mul (.const (mq C)) (.mul (.var 0) (.var 1)))
    fun v => by qrell)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (sh_gw hB 12 a b)) (R.le_of_eqv ?_)
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.const (mq C)) (.mul (.mul (.const (mq (2 * gsCK B))) (.var 0)) (.mul (.const (mq (gsCK B))) (.var 1))))
    (e2 := .mul (.mul (.const (mq (C * (2 * gsCK B)))) (.var 0)) (.mul (.const (mq (gsCK B))) (.var 1))) fun v => by qrell

theorem gsA_dom (k : Nat) {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) :
    LPD (fun a b => gsA (z + lgm a b) (inv (z + lgm a b) ⟨k, hz a b⟩))
      ((4 * (2 * (k + 1)) + 2 * (k + 1) * (2 * (k + 1))) * (2 * gsCK B)) (gsCK B) :=
  gs_coef_dom hB _ fun a b => gsY_A _ _ (inv_bdK _ rfl)

theorem gsB_dom (k : Nat) {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) :
    LPD (fun a b => gsB (z + lgm a b) (inv (z + lgm a b) ⟨k, hz a b⟩)) ((4 * (2 * (k + 1))) * (2 * gsCK B)) (gsCK B) :=
  gs_coef_dom hB _ fun a b => gsY_B _ _ (inv_bdK _ rfl)

/-- The `h`-coefficient of the Gaussian series: `Σ_γ g(−π conj(z+γ)/(z+γ) − 1/(z+γ)²)`. -/
def gsAs (k : Nat) (z : Cx) (hz : LA k z) : Cx := LS2 _ (gsA_dom k (norm_le_cxM z) hz)
/-- The `h̄`-coefficient of the Gaussian series: `Σ_γ g·(−π(z+γ)/(z+γ))`. -/
def gsBs (k : Nat) (z : Cx) (hz : LA k z) : Cx := LS2 _ (gsB_dom k (norm_le_cxM z) hz)

theorem hs_rem_t (k : Nat) {B : Nat} {z h : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) (hzh : LA k (z + h))
    (hh : R.Le (norm h) (R.ofQ 1)) (a b : Int) :
    R.Le (norm (hsT k (z + h) hzh a b + -hsT k z hz a b + -(h * gsA (z + lgm a b) (inv (z + lgm a b) ⟨k, hz a b⟩))
        + -(conj h * gsB (z + lgm a b) (inv (z + lgm a b) ⟨k, hz a b⟩))))
      ((norm h * norm h) * ((R.ofQ (mq (gsKT (2 * (k + 1)) * (2 * gsCK B))) * bRp 0 (zi a)) *
        (R.ofQ (mq (gsCK B)) * bRp 0 (zi b)))) := by
  have ew : Eqv ((z + h) + lgm a b) ((z + lgm a b) + h) :=
    CE.eqv [z, h, lgm a b] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.add (.var 0) (.var 2)) (.var 1))
      (fun v => by cering) (fun v => by cering)
  have awh : R.Le (R.ofQ (invSucc k)) (norm ((z + lgm a b) + h)) := R.le_of_le_of_eqv (hzh a b) (norm_respects ew)
  have e1 : Eqv (hsT k (z + h) hzh a b) (cgs ((z + lgm a b) + h) * inv ((z + lgm a b) + h) ⟨k, awh⟩) :=
    mul_respects (exp_respects (neg_respects (mul_respects (eqv_refl _) (mul_respects ew (sh_conj_resp ew)))))
      (sh_inv_resp ew _ _)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (add_respects e1 (eqv_refl _))
    (neg_respects (mul_comm' _ _))) (neg_respects (mul_comm' _ _)))) ?_
  refine R.le_trans (gs_rem (hz a b) awh hh) ?_
  have hn := norm_nonneg h
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hn hn) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (sh_gw hB 12 a b))) (R.le_of_eqv ?_)
  exact RE.eqv [norm h, bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (gsKT (2 * (k + 1)))))
      (.mul (.mul (.const (mq (2 * gsCK B))) (.var 1)) (.mul (.const (mq (gsCK B))) (.var 2)))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.const (mq (gsKT (2 * (k + 1)) * (2 * gsCK B)))) (.var 1))
      (.mul (.const (mq (gsCK B))) (.var 2)))) fun v => by qrell

/-- **The second-order remainder of the Gaussian series.** -/
theorem Hs1_rem (k : Nat) {B : Nat} {z h : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) (hzh : LA k (z + h))
    (hh : R.Le (norm h) (R.ofQ 1)) :
    R.Le (norm (Hs1 k (z + h) hzh + -Hs1 k z hz + -(h * gsAs k z hz) + -(conj h * gsBs k z hz)))
      ((norm h * norm h) * R.ofQ (mq (16 * ((gsKT (2 * (k + 1)) * (2 * gsCK B)) * gsCK B)))) :=
  LS2_rem4 (hsT_dom k (norm_le_cxM (z + h)) hzh) (hsT_dom k (norm_le_cxM z) hz) (gsA_dom k (norm_le_cxM z) hz)
    (gsB_dom k (norm_le_cxM z) hz) h (conj h) (sh_h1 hh) (sh_ch1 hh) (R.mul_nonneg (norm_nonneg h) (norm_nonneg h))
    (hs_rem_t k hB hz hzh hh)

/-! ### The split series -/

/-- The `h`-coefficient of `Hs`. -/
def hsA (k : Nat) (z : Cx) (hz : LA k z) : Cx := gsAs k z hz + -(cI * duAs z)
/-- The `h̄`-coefficient of `Hs`. -/
def hsB (k : Nat) (z : Cx) (hz : LA k z) : Cx := gsBs k z hz + -(cI * duBs z)

/-- The constant of the remainder of `Hs`. -/
abbrev hsKR (k B : Nat) : Nat := 16 * ((gsKT (2 * (k + 1)) * (2 * gsCK B)) * gsCK B) + 16 * ((256 * duKr) * duKr)

set_option maxHeartbeats 1000000 in
theorem hs_rem_alg (P1 Q1 P2 Q2 A1 A2 B1 B2 h hc : Cx) :
    Eqv (P1 + -(cI * P2) + -(Q1 + -(cI * Q2)) + -(h * (A1 + -(cI * A2))) + -(hc * (B1 + -(cI * B2))))
      ((P1 + -Q1 + -(h * A1) + -(hc * B1)) + -(cI * (P2 + -Q2 + -(h * A2) + -(hc * B2)))) :=
  CE.eqv [P1, Q1, P2, Q2, A1, A2, B1, B2, h, hc]
    (e1 := .add (.add (.add (.add (.var 0) (.neg (.mul .ci (.var 2)))) (.neg (.add (.var 1) (.neg (.mul .ci (.var 3))))))
      (.neg (.mul (.var 8) (.add (.var 4) (.neg (.mul .ci (.var 5)))))))
      (.neg (.mul (.var 9) (.add (.var 6) (.neg (.mul .ci (.var 7)))))))
    (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 8) (.var 4)))) (.neg (.mul (.var 9) (.var 6))))
      (.neg (.mul .ci (.add (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 8) (.var 5))))
        (.neg (.mul (.var 9) (.var 7)))))))
    (fun v => by cering) (fun v => by cering)

/-- **The second-order (Wirtinger) remainder of the split series**: for `z`, `z + h` off `L` with rate `k`,
`‖z‖ ≤ B` and `‖h‖ ≤ 1`,
`‖Hs(z+h) − Hs(z) − hsA(z)·h − hsB(z)·h̄‖ ≤ K(k,B)·‖h‖²`. -/
theorem Hs_rem (k : Nat) {B : Nat} {z h : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) (hzh : LA k (z + h))
    (hh : R.Le (norm h) (R.ofQ 1)) :
    R.Le (norm (Hs k (z + h) hzh + -Hs k z hz + -(h * hsA k z hz) + -(conj h * hsB k z hz)))
      ((norm h * norm h) * R.ofQ (mq (hsKR k B))) := by
  refine R.le_of_eqv_of_le (norm_respects (hs_rem_alg _ _ _ _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _) ?_)
  have r1 := Hs1_rem k hB hz hzh hh
  have r2 := Hs2_rem z h hh
  have r2' : R.Le (norm (-(cI * (Hs2 (z + h) + -Hs2 z + -(h * duAs z) + -(conj h * duBs z)))))
      ((norm h * norm h) * R.ofQ (mq (16 * ((256 * duKr) * duKr)))) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 norm_cI_le r2
      (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv [norm h * norm h]
        (e1 := .mul (.const 1) (.mul (.var 0) (.const (mq (16 * ((256 * duKr) * duKr))))))
        (e2 := .mul (.var 0) (.const (mq (16 * ((256 * duKr) * duKr))))) fun v => by qrell))))
  refine R.le_trans (R.add_le_add r1 r2') (R.le_of_eqv ?_)
  exact RE.eqv [norm h * norm h]
    (e1 := .add (.mul (.var 0) (.const (mq (16 * ((gsKT (2 * (k + 1)) * (2 * gsCK B)) * gsCK B)))))
      (.mul (.var 0) (.const (mq (16 * ((256 * duKr) * duKr))))))
    (e2 := .mul (.var 0) (.const (mq (hsKR k B)))) fun v => by qrell

end Cx

end TDLean.Constructive

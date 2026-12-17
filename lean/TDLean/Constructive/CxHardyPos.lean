/-
  TDLean.Constructive.CxHardyPos -- **G7d (Hardy): lower bounds for real parts of integrals**.

  `Re ∫ₐᵇ f ≥ c(b − a)` from `c ≤ Re f ≤ C` on `[a, b]` (`Cx.intI_re_ge`), the tool for the positivity side.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyGs
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`|Re ∫ₐᵇ f| ≤ C|b − a|`** from `|Re f| ≤ C` on `[a, b]` only. -/
theorem intI_re_bound_on {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hB : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (R.abs (f y).re) C) :
    R.Le (R.abs (intI f h ha hb).re) (C * R.ofQ (Q.abs (b - a))) := by
  have hc := uci_clamp h ha hb hab
  have e : Eqv (intI f h ha hb) (intI _ hc ha hb) :=
    intI_congr_on h hc ha hb ha hb hab fun q h1 h2 => by
      have : R.Eqv (R.clampQ a b (R.ofQ q)) (R.ofQ q) := R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)
      exact eqv_symm (uci_eqv h (clamp_abs_le ha hb hab _) (R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm this))
        (clamp_abs_le ha hb hab _)) this)
  exact R.le_of_eqv_of_le (R.abs_respects e.1) (R.integral_abs_le_R (reUCI hc) hC (fun y _ =>
    hB _ (R.clampQ_lo a b y) (R.clampQ_hi hab y)) ha hb)

theorem uci_ofRre {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (m : R) :
    UCI (fun y => ofR (f y).re + ofR m) M ω := fun k x y hx hy hxy => by
  have E : R.Eqv (norm ((ofR (f x).re + ofR m) + -(ofR (f y).re + ofR m))) (R.abs (f x + -f y).re) := by
    refine R.eqv_trans (norm_respects (show Eqv ((ofR (f x).re + ofR m) + -(ofR (f y).re + ofR m)) (ofR (f x + -f y).re) from
      ⟨RE.eqv [(f x).re, (f y).re, m] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
        (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring,
       RE.eqv [] (e1 := .add (.add (.const 0) (.const 0)) (.neg (.add (.const 0) (.const 0)))) (e2 := .const 0)
        fun v => by simp only [RE.ev]; decide⟩)) (norm_ofR _)
  exact R.le_trans (R.le_of_eqv E) (R.le_trans (abs_re_le _) (h k x y hx hy hxy))

/-- **`Re ∫ₐᵇ f ≥ c(b − a)`** from `c ≤ Re f ≤ C` on `[a, b]`. -/
theorem intI_re_ge {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {c C : R}
    (hlo : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le c (f y).re)
    (hhi : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (f y).re C) :
    R.Le (c * R.ofQ (Q.abs (b - a))) (intI f h ha hb).re := by
  let m : R := (c + C) * R.ofQ (invSucc 1)
  let D : R := (C + -c) * R.ofQ (invSucc 1)
  have hR := uci_ofRre h (R.ofQ 0)
  have hg := uci_ofRre h (-m)
  have hR' : UCI (fun y => ofR (f y).re) M ω := fun k x y hx hy hxy => by
    have E : R.Eqv (norm (ofR (f x).re + -ofR (f y).re)) (R.abs (f x + -f y).re) := by
      refine R.eqv_trans (norm_respects (show Eqv (ofR (f x).re + -ofR (f y).re) (ofR (f x + -f y).re) from
        ⟨R.eqv_refl _,
         RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩)) (norm_ofR _)
    exact R.le_trans (R.le_of_eqv E) (R.le_trans (abs_re_le _) (h k x y hx hy hxy))
  have add := intI_add hR' (uciC (ofR (-m)) M) hg ha hb
  have cst := intI_const (ofR (-m)) hM ha hb
  have e0 : R.Eqv (intI (fun y => ofR (f y).re) hR' ha hb).re (intI f h ha hb).re := R.eqv_refl _
  have hab' : R.Eqv (R.ofQ b + -R.ofQ a) (R.ofQ (Q.abs (b - a))) := by
    have hq : Q.Le 0 (b - a) := by
      unfold Q.Le at hab ⊢; show (0 : Q).num * ((b + -a).den : Int) ≤ (b + -a).num * ((0 : Q).den : Int)
      simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      rw [Int.zero_mul]; push_cast; rw [Int.mul_one]; have e : -a.num * (b.den : Int) = -(a.num * b.den) := by iring
      omega
    exact R.eqv_trans (R.eqv_symm (R.eqv_trans (R.ofQ_eqv (Q.abs_of_nonneg hq)) (R.eqv_symm (qofQ_sub b a)))) (R.eqv_refl _)
  have hcC : R.Le c C := R.le_trans (hlo _ (R.le_refl _) (R.ofQ_le hab)) (hhi _ (R.le_refl _) (R.ofQ_le hab))
  have hD0 : R.Le (R.ofQ 0) D := R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [c] (e1 := .const 0)
    (e2 := .add (.var 0) (.neg (.var 0))) fun v => by simp only [RE.ev]; qeq)) (R.add_le_add hcC (R.le_refl _)))
    (R.ofQ_le (invSucc_nonneg _))
  have bnd := intI_re_bound_on hg ha hb hab hD0 fun y a1 b1 => by
    have u := hhi y a1 b1
    have l := hlo y a1 b1
    refine R.abs_le_of_both (R.le_trans (R.add_le_add u (R.le_refl _)) (R.le_of_eqv ?_))
      (R.le_trans (R.neg_le_neg (R.add_le_add l (R.le_refl _))) (R.le_of_eqv ?_))
    · exact RE.eqv [c, C] (e1 := .add (.var 1) (.neg (.mul (.add (.var 0) (.var 1)) (.const (invSucc 1)))))
        (e2 := .mul (.add (.var 1) (.neg (.var 0))) (.const (invSucc 1))) fun v => by simp only [RE.ev]; qeq
    · exact RE.eqv [c, C] (e1 := .neg (.add (.var 0) (.neg (.mul (.add (.var 0) (.var 1)) (.const (invSucc 1))))))
        (e2 := .mul (.add (.var 1) (.neg (.var 0))) (.const (invSucc 1))) fun v => by simp only [RE.ev]; qeq
  have rel : R.Eqv (intI _ hg ha hb).re ((intI f h ha hb).re + ((-m) * (R.ofQ b + -R.ofQ a) + -(R.ofQ 0 * R.ofQ 0))) :=
    R.eqv_trans add.1 (R.add_respects e0 cst.1)
  have eq1 : R.Eqv (c * R.ofQ (Q.abs (b - a))) (-(D * R.ofQ (Q.abs (b - a))) + -((-m) * (R.ofQ b + -R.ofQ a) + -(R.ofQ 0 * R.ofQ 0))) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm hab')) (R.eqv_refl _))))
    exact RE.eqv [c, C, R.ofQ (Q.abs (b - a))] (e1 := .mul (.var 0) (.var 2))
      (e2 := .add (.neg (.mul (.mul (.add (.var 1) (.neg (.var 0))) (.const (invSucc 1))) (.var 2)))
        (.neg (.add (.mul (.neg (.mul (.add (.var 0) (.var 1)) (.const (invSucc 1)))) (.var 2)) (.neg (.mul (.const 0) (.const 0))))))
      fun v => by simp only [RE.ev]; qeq
  have eq2 : R.Eqv ((intI _ hg ha hb).re + -((-m) * (R.ofQ b + -R.ofQ a) + -(R.ofQ 0 * R.ofQ 0))) (intI f h ha hb).re := by
    refine R.eqv_trans (R.add_respects rel (R.eqv_refl _)) ?_
    exact RE.eqv [(intI f h ha hb).re, (-m) * (R.ofQ b + -R.ofQ a) + -(R.ofQ 0 * R.ofQ 0)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qring
  exact R.le_trans (R.le_of_eqv eq1) (R.le_trans (R.add_le_add (R.le_trans (R.neg_le_neg bnd) (Cx.fb_negabs_le _)) (R.le_refl _))
    (R.le_of_eqv eq2))

/-! ### The weight is real -/

/-- `λ(t) = cosh(ht) − cos(h/2)` as a real number. -/
abbrev lamHR (h : Q) (t : R) : R :=
  R.ofQ (invSucc 1) * R.exp (R.ofQ h * t) + R.ofQ (invSucc 1) * R.exp (-(R.ofQ h * t)) + -R.cos (R.ofQ (invSucc 1) * R.ofQ h)

theorem lam_ofR (h : Q) (t : R) : Eqv (lamTh h t) (ofR (lamHR h t)) :=
  eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) (exp_ofR _)) (mul_respects (eqv_refl _) (exp_ofR _))) (eqv_refl _))
    (⟨RE.eqv [(R.exp (R.ofQ h * t)), (R.exp (-(R.ofQ h * t))), (R.cos (R.ofQ (invSucc 1) * R.ofQ h))]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.const (invSucc 1)) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.var 2))))
      (e2 := (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1))) (.neg (.var 2))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(R.exp (R.ofQ h * t)), (R.exp (-(R.ofQ h * t))), (R.cos (R.ofQ (invSucc 1) * R.ofQ h))]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 1)))) (.neg (.const 0))))
      (e2 := (.const 0))
      fun v => by simp only [RE.ev]; qeq⟩ : Eqv (ofR (R.ofQ (invSucc 1)) * ofR (R.exp (R.ofQ h * t)) + ofR (R.ofQ (invSucc 1)) * ofR (R.exp (-(R.ofQ h * t))) +
      -ofR (R.cos (R.ofQ (invSucc 1) * R.ofQ h))) (ofR (lamHR h t)))

theorem gEa_ofR (a t : R) : Eqv (gEa a t) (ofR (R.exp (-(a * (t * t))))) :=
  eqv_trans (exp_respects (⟨RE.eqv [(a), (t)]
      (e1 := (.neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1))))))))
      (e2 := (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(a), (t)]
      (e1 := (.neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))))))
      (e2 := (.const 0))
      fun v => by simp only [RE.ev]; qeq⟩ : Eqv (-(ofR a * (ofR t * ofR t))) (ofR (-(a * (t * t)))))) (exp_ofR _)

/-- The real weight `e^{−at²}λ(t)ⁿe^{αt}`. -/
abbrev wHR (a : R) (h α : Q) (n : Nat) (t : R) : R :=
  (R.exp (-(a * (t * t))) * R.pw (lamHR h t) n) * R.exp (R.ofQ (bJ α h 0) * t)

theorem wt_comb (g P w : R) (B : Cx) : Eqv ((ofR g * B) * (ofR P * ofR w)) (ofR (g * P * w) * B) :=
  ⟨RE.eqv [(g), (P), (w), (B).re, (B).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.const 0) (.var 4)))) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.const 0) (.var 3))) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2)))))))
      (e2 := (.add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(g), (P), (w), (B).re, (B).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.const 0) (.var 4)))) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2)))) (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.const 0) (.var 3))) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 4)) (.mul (.const 0) (.var 3))))
      fun v => by simp only [RE.ev]; qeq⟩

/-- **The `t`-integrand of `Δ′ⁿΛ` is `w(t)·Bot(t)` with `w` real.** -/
theorem wt_ofR (a : R) (h α : Q) (n : Nat) (t : R) (B : Cx) :
    Eqv ((gEa a t * B) * (pow (lamTh h t) n * wJ α h t 0)) (ofR (wHR a h α n t) * B) :=
  eqv_trans (mul_respects (mul_respects (gEa_ofR a t) (eqv_refl _)) (mul_respects (eqv_trans (pow_respects (lam_ofR h t) n)
    (pow_ofR _ n)) (exp_ofR _))) (wt_comb _ _ _ B)

theorem re_ofR_mul (r : R) (B : Cx) : R.Eqv (ofR r * B).re (r * B.re) :=
  RE.eqv [r, B.re, B.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1))
    fun v => by simp only [RE.ev]; qeq

/-! ### Bounds on `λ` -/

theorem cos_le1 (y : R) : R.Le (R.cos y) (R.ofQ 1) := R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)

/-- **`λ(t) ≥ (ht)²/8`** for `ht ≥ 0`. -/
theorem lam_lo {h : Q} {t : R} (hx : R.Le (R.ofQ 0) (R.ofQ h * t)) :
    R.Le (R.ofQ (invSucc 7) * ((R.ofQ h * t) * (R.ofQ h * t))) (lamHR h t) := by
  have hx2 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * (R.ofQ h * t)) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) hx
  have e1 : R.Eqv (R.exp (R.ofQ h * t)) (R.exp (R.ofQ (invSucc 1) * (R.ofQ h * t)) * R.exp (R.ofQ (invSucc 1) * (R.ofQ h * t))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ h * t] (e1 := .var 0)
      (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) fun v => by simp only [RE.ev]; qeq))
      (R.exp_add _ _)
  have a1 := R.one_add_le_exp hx2
  have hp : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc 1) * (R.ofQ h * t)) :=
    R.add_nonneg' (R.ofQ_le (by decide)) hx2
  have l1 := R.le_of_le_of_eqv (rmul_le2 a1 a1 (R.exp_nonneg _) hp) (R.eqv_symm e1)
  have l2 := R.one_sub_le_exp_neg hx
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) l1)
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) l2)) (R.neg_le_neg (cos_le1 _)))
  exact RE.eqv [R.ofQ h * t] (e1 := .mul (.const (invSucc 7)) (.mul (.var 0) (.var 0)))
    (e2 := .add (.add (.mul (.const (invSucc 1)) (.mul (.add (.const 1) (.mul (.const (invSucc 1)) (.var 0)))
      (.add (.const 1) (.mul (.const (invSucc 1)) (.var 0))))) (.mul (.const (invSucc 1)) (.add (.const 1) (.neg (.var 0)))))
      (.neg (.const 1))) fun v => by simp only [RE.ev]; qeq

/-- The constant of the quadratic remainder of `exp` on `[−1, 1]`. -/
abbrev cQ : R := R.ofQ (ofInt (Cbd (1 + 2) : Int))

theorem cQ_nonneg : R.Le (R.ofQ 0) cQ := R.ofQ_le (ofInt_nonneg _)

/-- **`|λ(t)| ≤ c_Q(ht)² + ½(h/2)²`** for `|ht| ≤ 1`, `|h/2| ≤ 1`. -/
theorem lam_abs {h : Q} {t : R} (hx : R.Le (R.abs (R.ofQ h * t)) (R.ofQ (mq 1)))
    (hy : R.Le (R.abs (R.ofQ (invSucc 1) * R.ofQ h)) (R.ofQ (mq 1))) :
    R.Le (R.abs (lamHR h t)) (cQ * R.abs ((R.ofQ h * t) * (R.ofQ h * t)) +
      R.ofQ (invSucc 1) * ((R.ofQ (invSucc 1) * R.ofQ h) * (R.ofQ (invSucc 1) * R.ofQ h))) := by
  have r1 := R.exp_rem hx
  have hnx : R.Le (R.abs (-(R.ofQ h * t))) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (R.abs_neg_eqv _) hx
  have r2 := R.exp_rem hnx
  have sq : R.Eqv (R.abs (-(R.ofQ h * t) * -(R.ofQ h * t))) (R.abs ((R.ofQ h * t) * (R.ofQ h * t))) :=
    R.abs_respects (RE.eqv [R.ofQ h * t] (e1 := .mul (.neg (.var 0)) (.neg (.var 0))) (e2 := .mul (.var 0) (.var 0))
      fun v => by qring)
  have r2' := R.le_of_le_of_eqv r2 (R.mul_respects (R.eqv_refl _) sq)
  have cq := R.cos_ge_quad (Nat.le_refl 1) hy
  have cl := cos_le1 (R.ofQ (invSucc 1) * R.ofQ h)
  -- `λ = ½A + ½B + D`
  have alg : R.Eqv (lamHR h t) (R.ofQ (invSucc 1) * (R.exp (R.ofQ h * t) + -(R.ofQ 1 * (R.ofQ h * t) + R.ofQ 1)) +
      R.ofQ (invSucc 1) * (R.exp (-(R.ofQ h * t)) + -(R.ofQ 1 * -(R.ofQ h * t) + R.ofQ 1)) +
      (R.ofQ 1 + -R.cos (R.ofQ (invSucc 1) * R.ofQ h))) :=
    RE.eqv [R.exp (R.ofQ h * t), R.exp (-(R.ofQ h * t)), R.cos (R.ofQ (invSucc 1) * R.ofQ h), R.ofQ h * t]
      (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1))) (.neg (.var 2)))
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.add (.mul (.const 1) (.var 3)) (.const 1)))))
        (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.add (.mul (.const 1) (.neg (.var 3))) (.const 1))))))
        (.add (.const 1) (.neg (.var 2)))) fun v => by simp only [RE.ev]; qeq
  have hD0 : R.Le (R.ofQ 0) (R.ofQ 1 + -R.cos (R.ofQ (invSucc 1) * R.ofQ h)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 1) (.neg (.const 1))) fun v => by
      simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg cl))
  have hD1 : R.Le (R.ofQ 1 + -R.cos (R.ofQ (invSucc 1) * R.ofQ h))
      (R.ofQ (invSucc 1) * ((R.ofQ (invSucc 1) * R.ofQ h) * (R.ofQ (invSucc 1) * R.ofQ h))) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg cq)) (R.le_of_eqv (RE.eqv [(R.ofQ (invSucc 1) * R.ofQ h)]
      (e1 := .add (.const 1) (.neg (.add (.const 1) (.neg (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0)))))))
      (e2 := .mul (.const (invSucc 1)) (.mul (.var 0) (.var 0))) fun v => by simp only [RE.ev]; qeq))
  have h2 := R.ofQ_le (invSucc_nonneg 1)
  have bA := R.mul_le_mul_left' h2 (R.le_trans (R.le_abs_self' _) r1)
  have bB := R.mul_le_mul_left' h2 (R.le_trans (R.le_abs_self' _) r2')
  have negle : ∀ z : R, R.Le (-z) (R.abs z) := fun z => R.le_trans (R.le_abs_self' (-z)) (R.le_of_eqv (R.abs_neg_eqv z))
  have cA := R.mul_le_mul_left' h2 (R.le_trans (negle _) r1)
  have cB := R.mul_le_mul_left' h2 (R.le_trans (negle _) r2')
  have Y0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * ((R.ofQ (invSucc 1) * R.ofQ h) * (R.ofQ (invSucc 1) * R.ofQ h))) :=
    R.mul_nonneg h2 (R.mul_self_nonneg _)
  have fin : R.Eqv (R.ofQ (invSucc 1) * (cQ * R.abs ((R.ofQ h * t) * (R.ofQ h * t))) +
      R.ofQ (invSucc 1) * (cQ * R.abs ((R.ofQ h * t) * (R.ofQ h * t))) +
      R.ofQ (invSucc 1) * ((R.ofQ (invSucc 1) * R.ofQ h) * (R.ofQ (invSucc 1) * R.ofQ h)))
      (cQ * R.abs ((R.ofQ h * t) * (R.ofQ h * t)) +
        R.ofQ (invSucc 1) * ((R.ofQ (invSucc 1) * R.ofQ h) * (R.ofQ (invSucc 1) * R.ofQ h))) :=
    RE.eqv [cQ, R.abs ((R.ofQ h * t) * (R.ofQ h * t)), R.ofQ (invSucc 1) * ((R.ofQ (invSucc 1) * R.ofQ h) * (R.ofQ (invSucc 1) * R.ofQ h))]
      (e1 := .add (.add (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1)))) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 1)) (.var 2)) fun v => by simp only [RE.ev]; qeq
  refine R.abs_le_of_both (R.le_of_eqv_of_le alg (R.le_trans (R.add_le_add (R.add_le_add bA bB) hD1) (R.le_of_eqv fin))) ?_
  refine R.le_trans (R.le_of_eqv (R.neg_respects alg)) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.add_le_add (R.add_le_add cA cB) (R.le_trans (R.neg_le_neg hD0) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) Y0))) (R.le_of_eqv fin)))
  exact RE.eqv [R.exp (R.ofQ h * t) + -(R.ofQ 1 * (R.ofQ h * t) + R.ofQ 1),
      R.exp (-(R.ofQ h * t)) + -(R.ofQ 1 * -(R.ofQ h * t) + R.ofQ 1), R.ofQ 1 + -R.cos (R.ofQ (invSucc 1) * R.ofQ h)]
    (e1 := .neg (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1))) (.var 2)))
    (e2 := .add (.add (.mul (.const (invSucc 1)) (.neg (.var 0))) (.mul (.const (invSucc 1)) (.neg (.var 1)))) (.neg (.var 2)))
    fun v => by simp only [RE.ev]; qeq

theorem R.abs_pwE (x : R) : ∀ k, R.Eqv (R.abs (R.pw x k)) (R.pw (R.abs x) k)
  | 0 => R.abs_of_nonneg (R.ofQ_le (by decide))
  | k + 1 => R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_pwE x k) (R.eqv_refl _))

/-- **`|λ(t)| ≤ e^{|ht|} + 1`**. -/
theorem lam_crude (h : Q) (t : R) : R.Le (R.abs (lamHR h t)) (R.exp (R.abs (R.ofQ h * t)) + R.ofQ 1) := by
  have h2 := R.ofQ_le (invSucc_nonneg 1)
  have u1 : R.Le (R.exp (R.ofQ h * t)) (R.exp (R.abs (R.ofQ h * t))) := R.exp_mono (R.le_abs_self' _)
  have u2 : R.Le (R.exp (-(R.ofQ h * t))) (R.exp (R.abs (R.ofQ h * t))) :=
    R.exp_mono (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
  have nc : R.Le (-R.cos (R.ofQ (invSucc 1) * R.ofQ h)) (R.ofQ 1) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_cos_le_one _))
  refine R.abs_le_of_both (R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_left' h2 u1) (R.mul_le_mul_left' h2 u2)) nc)
    (R.le_of_eqv (RE.eqv [R.exp (R.abs (R.ofQ h * t))] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0))
      (.mul (.const (invSucc 1)) (.var 0))) (.const 1)) (e2 := .add (.var 0) (.const 1)) fun v => by simp only [RE.ev]; qeq))) ?_
  have e1 := R.exp_nonneg (R.ofQ h * t)
  have e2 := R.exp_nonneg (-(R.ofQ h * t))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ h * t), R.exp (-(R.ofQ h * t)), R.cos (R.ofQ (invSucc 1) * R.ofQ h)]
    (e1 := .neg (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1))) (.neg (.var 2))))
    (e2 := .add (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1)))) (.var 2))
    fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_trans (R.neg_le_neg (R.add_nonneg' (R.mul_nonneg h2 e1)
      (R.mul_nonneg h2 e2))) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; decide)) (R.exp_nonneg _))) (R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)))

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxDirPoly -- **S1 (Selberg): phases `e^{iθt}` and their integrals**.

  `e^{iθt}` has derivative `iθe^{iθt}` (`Cx.phs_hasDerivRM`), and `|θ|·|∫ₐᵇ e^{iθt} dt| ≤ 4`
  (`Cx.intI_phs_bd`): the off-diagonal terms of the mean value theorem for Dirichlet polynomials.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyThm
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The phase `e^{iθt}`. -/
abbrev phs (θ t : R) : Cx := exp (⟨R.ofQ 0, θ⟩ * ofR t)

theorem phs_cis (θ t : R) : Eqv (phs θ t) (cis (θ * t)) :=
  eqv_trans (exp_respects (show Eqv (⟨R.ofQ 0, θ⟩ * ofR t) ⟨R.ofQ 0, θ * t⟩ from ⟨RE.eqv [θ, t] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.const 0))))
    (e2 := .const 0) fun v => by simp only [RE.ev]; qeq, RE.eqv [θ, t]
    (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.var 1)) fun v => by
      simp only [RE.ev]; qeq⟩)) (exp_I_mul _)

theorem phs_norm (θ t : R) : R.Le (norm (phs θ t)) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (norm_respects (phs_cis θ t)) (R.le_trans (R.add_le_add (R.abs_cos_le_one _) (R.abs_sin_le_one _))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide)))

theorem norm_Ith (θ : R) : R.Eqv (norm (⟨R.ofQ 0, θ⟩ : Cx)) (R.abs θ) :=
  R.eqv_trans (R.add_respects (R.abs_of_nonneg (R.le_refl _)) (R.eqv_refl _))
    (RE.eqv [R.abs θ] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)

theorem norm_Imul (θ : R) (z : Cx) : R.Eqv (norm ((⟨R.ofQ 0, θ⟩ : Cx) * z)) (R.abs θ * norm z) := by
  show R.Eqv (R.abs (R.ofQ 0 * z.re + -(θ * z.im)) + R.abs (R.ofQ 0 * z.im + θ * z.re)) (R.abs θ * (R.abs z.re + R.abs z.im))
  refine R.eqv_trans (R.add_respects (R.abs_respects (RE.eqv [θ, z.re, z.im]
    (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
      simp only [RE.ev]; qeq)) (R.abs_respects (RE.eqv [θ, z.re, z.im]
    (e1 := .add (.mul (.const 0) (.var 2)) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.var 1)) fun v => by
      simp only [RE.ev]; qeq))) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _)) (R.abs_mul_eqv _ _)) ?_
  exact RE.eqv [R.abs θ, R.abs z.re, R.abs z.im] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qring

/-- `ω` for the phase derivative. -/
abbrev phsω (B : Nat) (k : Nat) : Nat := 2 * (B * B * eB B) * (k + 1)

/-- **`(e^{iθt})′ = iθe^{iθt}`**, with a modulus depending only on a bound `|θ| ≤ B`. -/
theorem phs_hasDerivRM {θ : R} {B : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq B))) (M : Nat) :
    HasDerivRM (phs θ) (fun t => ⟨R.ofQ 0, θ⟩ * phs θ t) M (phsω B) := by
  intro k x h _ hh hs
  have ha := R.abs_nonneg h
  have hadd : Eqv (phs θ (x + h)) (phs θ x * exp (⟨R.ofQ 0, θ⟩ * ofR h)) :=
    eqv_trans (exp_respects (eqv_trans (mul_respects (eqv_refl _) (ofR_add x h)) (dist_alg _ _ _))) (exp_add _ _)
  have hw : R.Le (norm (⟨R.ofQ 0, θ⟩ * ofR h)) (R.ofQ (mq B) * R.abs h) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (norm_Ith θ) hθ) (norm_nonneg _))
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR h))))
  have hs1 : R.Le (R.abs h) (R.ofQ 1) := R.le_trans hs (R.ofQ_le (invSucc_le_one _))
  have hwB : R.Le (norm (⟨R.ofQ 0, θ⟩ * ofR h)) (R.ofQ (mq B)) :=
    R.le_trans hw (R.le_trans (R.mul_le_mul_left' (mq_nn B) hs1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq B)) (.const 1)) (e2 := .const (mq B)) fun v => by simp only [RE.ev]; qeq)))
  have hn0 := norm_nonneg (⟨R.ofQ 0, θ⟩ * ofR h)
  have hX : R.Le (R.exp (norm (⟨R.ofQ 0, θ⟩ * ofR h))) (R.ofQ (mq (eB B))) := R.le_trans (R.exp_mono hwB) (exp_le_eB B)
  have hX0 := R.exp_nonneg (norm (⟨R.ofQ 0, θ⟩ * ofR h))
  have hrem := exp_rem_sharp (⟨R.ofQ 0, θ⟩ * ofR h)
  have hE := phs_norm θ x
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (add_respects hadd (eqv_refl _)) (eqv_refl _))
    (expd_alg _ _ _ _))) (R.le_trans (norm_mul_le_of hE) ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hrem) ?_
  generalize norm (⟨R.ofQ 0, θ⟩ * ofR h) = nn at hw hn0 hX hX0 hwB
  generalize R.exp nn = X at hX hX0
  generalize R.abs h = a at ha hs hw hs1 ⊢
  have h1 : R.Le (nn * nn * X) ((R.ofQ (mq B) * a) * (R.ofQ (mq B) * a) * R.ofQ (mq (eB B))) :=
    R.le_trans (R.mul_le_mul_nonneg (R.sq_le hn0 hw) hX0) (R.mul_le_mul_left'
      (R.mul_nonneg (R.ofQ_mul_nonneg (ofInt_nonneg _) ha) (R.ofQ_mul_nonneg (ofInt_nonneg _) ha)) hX)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h1) (R.le_of_eqv_of_le (RE.eqv [a]
    (e1 := .mul (.const (mq 2)) (.mul (.mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq B)) (.var 0))) (.const (mq (eB B)))))
    (e2 := .mul (.mul (.const (mq (2 * (B * B * eB B)))) (.var 0)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize eB B = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)
    (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hs)
      (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .mul (.const (mq (2 * (B * B * eB B)))) (.const (invSucc (phsω B k))))
        (e2 := .const (ofInt ((2 * (B * B * eB B) : Nat) : Int) * invSucc (phsω B k))) fun _ => Q.eqv_refl _)
        (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))) ha))

/-- **Uniform continuity from a derivative bound**. -/
theorem uci_of_derivRM {G g : R → Cx} {M : Nat} {ω : Nat → Nat} (hM : 1 ≤ M) (hG : HasDerivRM G g M ω)
    {Bg : Nat} (hg : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (norm (g x)) (R.ofQ (mq Bg)))
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) :
    UCI G M (fun k => ω 0 + (Bg + 1) * (k + 1)) := by
  intro k x y hx hy hxy
  have h1 : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω 0))) := R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hM' : R.Le (R.abs (x + -y)) (R.ofQ (mq M)) := R.le_trans h1 (R.le_trans (R.ofQ_le (invSucc_le_one _))
    (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)))
  have D := hG 0 y (x + -y) hy hM' h1
  have hx' : Eqv (G (y + (x + -y))) (G x) := hGe _ _ (RE.eqv [x, y] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    (e2 := .var 0) fun v => by qring)
  have b : R.Le (norm (G x + -G y)) ((R.ofQ (invSucc 0) + R.ofQ (mq Bg)) * R.abs (x + -y)) := by
    refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm hx') (eqv_refl _))) (R.le_of_eqv_of_le (norm_respects
      (diff_eqv _ _ (g y) (ofR (x + -y)))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add D (R.le_trans (norm_mul_le _ _)
        (R.mul_le_mul_nonneg (hg y hy) (norm_nonneg _)))) (R.le_of_eqv ?_))))
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (norm_ofR _)))
      (RE.eqv [R.ofQ (mq Bg), R.abs (x + -y)] (e1 := .add (.mul (.const (invSucc 0)) (.var 1)) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.add (.const (invSucc 0)) (.var 0)) (.var 1)) fun v => by qring)
  refine R.le_trans b (R.le_trans (R.mul_le_mul_left' (R.add_nonneg' (R.ofQ_le (invSucc_nonneg 0)) (mq_nn Bg)) hxy) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (ofInt_mul_invSucc_le (S := Bg + 1) (p := ω 0 + (Bg + 1) * (k + 1)) (m := k)
    (by have : (Bg + 1) * (k + 1) ≤ ω 0 + (Bg + 1) * (k + 1) := Nat.le_add_left _ _; omega)))
  exact RE.eqv [] (e1 := .mul (.add (.const (invSucc 0)) (.const (mq Bg))) (.const (invSucc (ω 0 + (Bg + 1) * (k + 1)))))
    (e2 := .const (ofInt ((Bg + 1 : Nat) : Int) * invSucc (ω 0 + (Bg + 1) * (k + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

theorem phs_resp (θ : R) (x y : R) (e : R.Eqv x y) : Eqv (phs θ x) (phs θ y) :=
  exp_respects (mul_respects (eqv_refl _) (ofR_respE e))

theorem phs_resp' {θ θ' : R} (h : R.Eqv θ θ') (t : R) : Eqv (phs θ t) (phs θ' t) :=
  exp_respects (mul_respects (⟨R.eqv_refl _, h⟩ : Eqv (⟨R.ofQ 0, θ⟩ : Cx) ⟨R.ofQ 0, θ'⟩) (eqv_refl _))

theorem uci_phs {θ : R} {B : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq B))) {M : Nat} (hM : 1 ≤ M) :
    UCI (phs θ) M (fun k => phsω B 0 + (2 * B + 1) * (k + 1)) :=
  uci_of_derivRM hM (phs_hasDerivRM hθ M) (fun x _ => R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2
    (R.le_of_eqv_of_le (norm_Ith θ) hθ) (phs_norm θ x) (mq_nn _) (norm_nonneg _)) (R.le_of_eqv (mqmul _ _) |> fun h =>
      R.le_trans h (R.le_of_eqv (R.ofQ_eqv (by rw [Nat.mul_comm]; exact Q.eqv_refl _)))))) (phs_resp θ)

/-- **`|θ|·|∫ₐᵇ e^{iθt} dt| ≤ 4`**. -/
theorem intI_phs_bd {θ : R} {B : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq B))) {M : Nat} (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Le (R.abs θ * norm (intI (phs θ) (uci_phs hθ hM) ha hb)) (R.ofQ (mq 4)) := by
  have hc := uci_cmul (⟨R.ofQ 0, θ⟩ : Cx) (uci_phs hθ hM)
  have f := intI_ftc hc (phs_hasDerivRM hθ M) (phs_resp θ) hM ha hb
  have m := intI_cmul (⟨R.ofQ 0, θ⟩ : Cx) (uci_phs hθ hM) hc ha hb
  have e : Eqv ((⟨R.ofQ 0, θ⟩ : Cx) * intI (phs θ) (uci_phs hθ hM) ha hb) (phs θ (R.ofQ b) + -phs θ (R.ofQ a)) :=
    eqv_trans (eqv_symm m) f
  have n : R.Eqv (norm ((⟨R.ofQ 0, θ⟩ : Cx) * intI (phs θ) (uci_phs hθ hM) ha hb))
      (R.abs θ * norm (intI (phs θ) (uci_phs hθ hM) ha hb)) := norm_Imul θ _
  refine R.le_of_eqv_of_le (R.eqv_symm n) (R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (phs_norm _ _) (R.le_of_eqv_of_le (norm_neg _) (phs_norm _ _))) (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4)) fun v => by simp only [RE.ev]; decide

/-! ### Finite sums under the integral -/

/-- The modulus of a finite sum. -/
def ωDS (ω : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => ω 0
  | N + 1 => fun k => ωDS ω N (2 * k + 1) + ω (N + 1) (2 * k + 1)

theorem uci_dsum {F : Nat → R → Cx} {M : Nat} {ω : Nat → Nat → Nat} (hF : ∀ k, UCI (F k) M (ω k)) :
    ∀ N, UCI (fun t => dsum (fun k => F k t) N) M (ωDS ω N)
  | 0 => hF 0
  | N + 1 => uci_add (uci_dsum hF N) (hF (N + 1))

theorem intI_dsum {F : Nat → R → Cx} {M : Nat} {ω : Nat → Nat → Nat} (hF : ∀ k, UCI (F k) M (ω k)) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    ∀ N, Eqv (intI _ (uci_dsum hF N) ha hb) (dsum (fun k => intI (F k) (hF k) ha hb) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (intI_add (uci_dsum hF N) (hF (N + 1)) (uci_dsum hF (N + 1)) ha hb)
      (add_respects (intI_dsum hF ha hb N) (eqv_refl _))

/-! ### The logarithm gaps -/

/-- **`log(l+1) − log(k+1) ≥ (l − k)/(l + 1)`** for `k ≤ l`. -/
theorem lnat_diff (k : Nat) : ∀ d l : Nat, k + d = l →
    R.Le (R.ofQ (mq d * invSucc l)) (R.lnat l + -R.lnat k)
  | 0, l, h => by
    subst h
    refine R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (mq 0 * invSucc (k + 0)) 0 by
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring)) ?_)
    exact RE.eqv [R.lnat k] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (Q.add_neg_self _)
  | d + 1, l, h => by
    have ih := lnat_diff k d (k + d) rfl
    have g := R.lnat_gap (k + d)
    have hl : k + d + 1 = l := by omega
    subst hl
    have g' : R.Le (R.ofQ (invSucc (k + d + 1))) (R.lnat (k + d + 1) + -R.lnat (k + d)) := g
    have ih' : R.Le (R.ofQ (mq d * invSucc (k + d + 1))) (R.lnat (k + d) + -R.lnat k) :=
      R.le_trans (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti (Nat.le_succ _)))) ih
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add ih' g') (R.le_of_eqv ?_))
    · exact RE.eqv [] (e1 := .const (mq (d + 1) * invSucc (k + d + 1)))
        (e2 := .add (.const (mq d * invSucc (k + d + 1))) (.const (invSucc (k + d + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring
    · exact RE.eqv [R.lnat (k + d), R.lnat k, R.lnat (k + d + 1)]
        (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 0))))
        (e2 := .add (.var 2) (.neg (.var 1))) fun v => by qring

/-! ### Dirichlet polynomials -/

/-- `D(t) = Σ_{k≤N} a_k (k+1)^{−it}`. -/
abbrev DP (a : Nat → Cx) (N : Nat) (t : R) : Cx := dsum (fun k => a k * phs (-R.lnat k) t) N

theorem conj_add' (x y : Cx) : Eqv (conj (x + y)) (conj x + conj y) :=
  ⟨R.eqv_refl _, RE.eqv [x.im, y.im] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1)))
    fun v => by qring⟩

theorem conj_mul' (z w : Cx) : Eqv (conj (z * w)) (conj z * conj w) :=
  ⟨RE.eqv [z.re, z.im, w.re, w.im] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.neg (.var 3))))) fun v => by qring,
   RE.eqv [z.re, z.im, w.re, w.im] (e1 := .neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
    (e2 := .add (.mul (.var 0) (.neg (.var 3))) (.mul (.neg (.var 1)) (.var 2))) fun v => by qring⟩

theorem conj_dsum (f : Nat → Cx) : ∀ N, Eqv (conj (dsum f N)) (dsum (fun k => conj (f k)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (conj_add' _ _) (add_respects (conj_dsum f N) (eqv_refl _))

theorem conj_phs (θ t : R) : Eqv (conj (phs θ t)) (phs (-θ) t) := by
  have e1 := phs_cis θ t
  have e2 := phs_cis (-θ) t
  refine eqv_trans (show Eqv (conj (phs θ t)) (conj (cis (θ * t))) from ⟨e1.1, R.neg_respects e1.2⟩) (eqv_trans ?_ (eqv_symm e2))
  have hn : R.Eqv (-θ * t) (-(θ * t)) := RE.eqv [θ, t] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
    fun v => by qring
  exact ⟨R.eqv_symm (R.eqv_trans (R.cos_respects hn) (R.cos_neg _)), R.eqv_symm (R.eqv_trans (R.sin_respects hn) (R.sin_neg _))⟩

theorem phs_mul (θ θ' t : R) : Eqv (phs θ t * phs θ' t) (phs (θ + θ') t) :=
  eqv_symm (eqv_trans (exp_respects (show Eqv ((⟨R.ofQ 0, θ + θ'⟩ : Cx) * ofR t) ((⟨R.ofQ 0, θ⟩ : Cx) * ofR t + (⟨R.ofQ 0, θ'⟩ : Cx) * ofR t) from
    ⟨RE.eqv [θ, θ', t] (e1 := .add (.mul (.const 0) (.var 2)) (.neg (.mul (.add (.var 0) (.var 1)) (.const 0))))
      (e2 := .add (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.var 0) (.const 0)))) (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      fun v => by simp only [RE.ev]; qeq,
     RE.eqv [θ, θ', t] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.add (.var 0) (.var 1)) (.var 2)))
      (e2 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 2))) (.add (.mul (.const 0) (.const 0)) (.mul (.var 1) (.var 2))))
      fun v => by simp only [RE.ev]; qeq⟩)) (exp_add _ _))

theorem mul4E (a b P Q : Cx) : Eqv ((a * P) * (b * Q)) ((a * b) * (P * Q)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem dsum_prod (f g : Nat → Cx) (N M : Nat) :
    Eqv (dsum f N * dsum g M) (dsum (fun k => dsum (fun l => f k * g l) M) N) :=
  eqv_trans (eqv_symm (dsum_mulr f _ N)) (dsum_congr_le N fun k _ => eqv_symm (dsum_cmul _ _ M))

/-- **`|D|² = Σ_k Σ_l a_k ā_l e^{i(λ_l − λ_k)t}`**. -/
theorem DP_sq (a : Nat → Cx) (N : Nat) (t : R) :
    Eqv (DP a N t * conj (DP a N t))
      (dsum (fun k => dsum (fun l => (a k * conj (a l)) * phs (R.lnat l + -R.lnat k) t) N) N) := by
  refine eqv_trans (mul_respects (eqv_refl _) (conj_dsum _ N)) (eqv_trans (dsum_prod _ _ N N) ?_)
  refine dsum_congr_le N fun k _ => dsum_congr_le N fun l _ => ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (conj_mul' _ _) (mul_respects (eqv_refl _) (conj_phs _ _)))) ?_
  refine eqv_trans (mul4E _ _ _ _) (mul_respects (eqv_refl _) (eqv_trans (phs_mul _ _ _) (phs_resp' ?_ t)))
  exact RE.eqv [R.lnat k, R.lnat l] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0)))
    fun v => by qring

/-- The phase gap `λ_l − λ_k` and its bound. -/
theorem gap_bd (k l : Nat) : R.Le (R.abs (R.lnat l + -R.lnat k)) (R.ofQ (mq (2 ^ l + 2 ^ k))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (lnat_abs l) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (lnat_abs k)))
    (R.le_of_eqv (mqadd _ _)))

/-- The integrand of term `(k, l)`. -/
abbrev Gkl (a : Nat → Cx) (k l : Nat) (t : R) : Cx := (a k * conj (a l)) * phs (R.lnat l + -R.lnat k) t

/-- Its modulus. -/
abbrev ωkl (a : Nat → Cx) (k l : Nat) (m : Nat) : Nat :=
  phsω (2 ^ l + 2 ^ k) 0 + (2 * (2 ^ l + 2 ^ k) + 1) * (cxM (a k * conj (a l)) * (m + 1) + 1)

theorem uci_Gkl (a : Nat → Cx) {M : Nat} (hM : 1 ≤ M) (k l : Nat) : UCI (Gkl a k l) M (ωkl a k l) := by
  have h := uci_cmul (a k * conj (a l)) (uci_phs (gap_bd k l) hM)
  exact h

/-- The inner sums `Σ_l G_{kl}`. -/
theorem uci_Gk (a : Nat → Cx) {M : Nat} (hM : 1 ≤ M) (N k : Nat) :
    UCI (fun t => dsum (fun l => Gkl a k l t) N) M (ωDS (fun l => ωkl a k l) N) :=
  uci_dsum (fun l => uci_Gkl a hM k l) N

/-- **`∫ |D|² = Σ_k Σ_l a_k ā_l ∫ e^{i(λ_l−λ_k)t}`**. -/
theorem intI_DP_sq (a : Nat → Cx) {M : Nat} (hM : 1 ≤ M) (N : Nat) {a0 b0 : Q} (ha : Q.Le (Q.abs a0) (mq M))
    (hb : Q.Le (Q.abs b0) (mq M)) {ω : Nat → Nat} (h : UCI (fun t => DP a N t * conj (DP a N t)) M ω) :
    Eqv (intI _ h ha hb)
      (dsum (fun k => dsum (fun l => (a k * conj (a l)) * intI (phs (R.lnat l + -R.lnat k)) (uci_phs (gap_bd k l) hM) ha hb) N) N) := by
  have hO := uci_dsum (fun k => uci_Gk a hM N k) N
  refine eqv_trans (intI_congr h hO ha hb ha hb fun t => DP_sq a N t) ?_
  refine eqv_trans (intI_dsum (fun k => uci_Gk a hM N k) ha hb N) (dsum_congr_le N fun k _ => ?_)
  refine eqv_trans (intI_dsum (fun l => uci_Gkl a hM k l) ha hb N) (dsum_congr_le N fun l _ => ?_)
  exact intI_cmul _ (uci_phs (gap_bd k l) hM) (uci_Gkl a hM k l) ha hb

/-- **Off-diagonal**: `|θ| ≥ (e+1)/(N+1)` ⇒ `|∫ e^{iθt}| ≤ 4(N+1)/(e+1)`. -/
theorem offdiag_bd {θ : R} {B : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq B))) {N e : Nat}
    (hq : R.Le (R.ofQ (mq (e + 1) * invSucc N)) (R.abs θ)) {M : Nat} (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Le (norm (intI (phs θ) (uci_phs hθ hM) ha hb)) (R.ofQ (mq (4 * (N + 1)) * invSucc e)) := by
  have i4 := intI_phs_bd hθ hM ha hb
  have q1 : Q.Le (invSucc N) (mq (e + 1) * invSucc N) := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    have : (1 : Int) ≤ (e : Int) + 1 := by omega
    have h2 : (0 : Int) ≤ (N : Int) + 1 := by omega
    have := Int.mul_le_mul_of_nonneg_right this h2
    rw [Int.one_mul] at this; rw [Int.one_mul, Int.one_mul, Int.mul_one]; exact this
  refine R.le_cancel (R.ofQ_le q1) (R.le_trans (R.mul_le_mul_nonneg hq (norm_nonneg _)) (R.le_trans i4 (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm (ofQ_mulE _ _))
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- `λ_l − λ_k ≥ (e+1)/(N+1)` for `l = k + e + 1 ≤ N`. -/
theorem gap_lo {k e N : Nat} (h : k + e + 1 ≤ N) :
    R.Le (R.ofQ (mq (e + 1) * invSucc N)) (R.abs (R.lnat (k + e + 1) + -R.lnat k)) :=
  R.le_trans (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti h))) (R.le_trans (lnat_diff k (e + 1) (k + e + 1)
    (by omega)) (R.le_abs_self' _))

theorem gap_lo' {l e N : Nat} (h : l + e + 1 ≤ N) :
    R.Le (R.ofQ (mq (e + 1) * invSucc N)) (R.abs (R.lnat l + -R.lnat (l + e + 1))) :=
  R.le_trans (gap_lo h) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _)) (R.abs_respects (RE.eqv [R.lnat (l + e + 1), R.lnat l]
    (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring))))

/-- **Diagonal**: `∫_a^b e^{i(λ_k − λ_k)t} dt = b − a`. -/
theorem diag_int (k : Nat) {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (phs (R.lnat k + -R.lnat k)) (uci_phs (gap_bd k k) hM) ha hb) (ofR (R.ofQ b + -R.ofQ a)) := by
  have one : ∀ t, Eqv (phs (R.lnat k + -R.lnat k) t) (ofR (R.ofQ 1)) := fun t =>
    eqv_trans (exp_respects (show Eqv ((⟨R.ofQ 0, R.lnat k + -R.lnat k⟩ : Cx) * ofR t) (ofR (R.ofQ 0)) from
      ⟨RE.eqv [R.lnat k, t] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.add (.var 0) (.neg (.var 0))) (.const 0))))
        (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
       RE.eqv [R.lnat k, t] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.add (.var 0) (.neg (.var 0))) (.var 1)))
        (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩)) (eqv_trans (exp_ofR _) (ofR_respE R.exp_zero))
  refine eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 1)) M) ha hb ha hb one) (eqv_trans (intI_const _ hM ha hb) ?_)
  exact ⟨RE.eqv [R.ofQ b + -R.ofQ a] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .var 0) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [R.ofQ b + -R.ofQ a] (e1 := .add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; qeq⟩

end Cx

end TDLean.Constructive

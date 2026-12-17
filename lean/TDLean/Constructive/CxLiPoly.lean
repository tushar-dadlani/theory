/-
  TDLean.Constructive.CxLiPoly -- **W1032: moments of a cubic Taylor model on a piece** (move 14, L2).

  For the certified theta moments: on a piece `[m − δ, m + δ] ⊂ [0, ∞)`, if `g` is within `K (x − m)⁴` of the
  cubic `T₃(x) = e₀ + e₁(x − m) + e₂(x − m)² + e₃(x − m)³`, then for every `k`

      | ∫_{m−δ}^{m+δ} xᵏ g(x) dx − Σ_{t ≤ 3} E_t ((m+δ)^{k+t+1} − (m−δ)^{k+t+1})/(k+t+1) | ≤ (2/5) K (m+δ)ᵏ δ⁵

  (`Cx.li_piece`), where `E_t` are the coefficients of `T₃` in powers of `x` (`Cx.liE`). Tools:

  * `Cx.li_pw_der`: `(x^{p+1})′ = (p+1)xᵖ` along `[−M, M]`, by the product rule;
  * polynomials `Σ c_t x^{k+t}` as lists (`Cx.lpoly`), their antiderivatives (`Cx.lanti`), and
    `∫_a^b Σ c_t x^{k+t} = Σ c_t (b^{k+t+1} − a^{k+t+1})/(k+t+1)` (`Cx.li_lpoly_int`, the fundamental theorem of calculus);
  * `Cx.li_dom4`: a pointwise bound `K (x − m)⁴` bounds the integral by `(2/5) K δ⁵`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiDef
import TDLean.Constructive.CxMidpoint3
import TDLean.Constructive.CxXiEval
import TDLean.Constructive.DerivRules
import TDLean.Constructive.PiFacts
import TDLean.Constructive.CxRSVert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Powers of rationals -/

/-- `qⁿ`. -/
def liPq (q : Q) : Nat → Q
  | 0 => 1
  | n + 1 => liPq q n * q

theorem li_pw_ofQ (q : Q) : ∀ n, R.Eqv (R.pw (R.ofQ q) n) (R.ofQ (liPq q n))
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.mul_respects (li_pw_ofQ q n) (R.eqv_refl _))
      (RE.eqv [] (e1 := .mul (.const (liPq q n)) (.const q)) (e2 := .const (liPq q n * q)) fun _ => Q.eqv_refl _)

theorem li_pw_le {x : R} {c : Q} (h0 : R.Le (R.ofQ 0) x) (hx : R.Le x (R.ofQ c)) :
    ∀ n, R.Le (R.pw x n) (R.ofQ (liPq c n))
  | 0 => R.le_refl _
  | n + 1 => prod_hi (li_pw_le h0 hx n) hx (R.pw_nonneg h0 n) h0

/-! ## Derivatives of powers -/

theorem li_rr3_alg (a b c d : R) : Eqv (ofR a + -ofR b + -(ofR c * ofR d)) (ofR (a + -b + -(c * d))) :=
  ⟨RE.eqv [a, b, c, d]
      (e1 := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))))
      fun v => by qrc,
    RE.eqv [a, b, c, d]
      (e1 := (.add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 3))))))
      (e2 := (.const 0))
      fun v => by qrc⟩

/-- A real derivative lifts to `ofR`. -/
theorem li_derRM {F G : R → R} {M : Nat} {ω : Nat → Nat} (h : R.HasDerivOnR F G M ω) :
    HasDerivRM (fun x => ofR (F x)) (fun x => ofR (G x)) M ω := fun k x h' hx hh hs =>
  R.le_of_eqv_of_le (R.eqv_trans (norm_respects (li_rr3_alg (F (x + h')) (F x) (G x) h')) (norm_ofR _))
    (h k x h' hx hh hs)

theorem li_mq_le {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; simp only [Int.mul_one, Int.natCast_one]; exact Int.ofNat_le.mpr h

theorem li_nat_b1 (M p : Nat) : (2 * M) ^ (p + 1) ≤ (p + 2) * (2 * M + 1) ^ (p + 1) :=
  Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.le_mul_of_pos_left _ (by omega))

theorem li_nat_b2 (M p : Nat) : M ≤ (p + 2) * (2 * M + 1) ^ (p + 1) := by
  have h1 : 2 * M + 1 ≤ (2 * M + 1) ^ (p + 1) := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  exact Nat.le_trans (by omega) (Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (by omega)))

theorem li_nat_b3 (M p : Nat) : (p + 1) * M ^ p ≤ (p + 2) * (2 * M + 1) ^ (p + 1) := by
  have h1 : M ^ p ≤ (2 * M + 1) ^ p := Nat.pow_le_pow_left (by omega) _
  have h2 : (2 * M + 1) ^ p ≤ (2 * M + 1) ^ (p + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_trans h1 h2)

theorem li_nat_b4 (M p : Nat) : 1 ≤ (p + 2) * (2 * M + 1) ^ (p + 1) :=
  Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

theorem li_abs_add2 {x h : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hh : R.Le (R.abs h) (R.ofQ (mq M))) :
    R.Le (R.abs (x + h)) (R.ofQ (mq (2 * M))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq M)) (.const (mq M))) (e2 := .const (mq (2 * M))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)))

/-- **`(x^{p+1})′ = (p+1)xᵖ`** along `[−M, M]`. -/
theorem li_pw_der (M : Nat) : ∀ p, ∃ ω, R.HasDerivOnR (fun x => R.pw x (p + 1))
    (fun x => R.ofQ (mq (p + 1)) * R.pw x p) M ω
  | 0 => ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.const_mul (R.ofQ 1) (R.HasDerivOnR.id M (fun k => k)))
      (fun t => RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .mul (.const (mq (0 + 1))) (.const 1))
        fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)⟩
  | p + 1 => by
    obtain ⟨ω, h⟩ := li_pw_der M p
    have hm := R.HasDerivOnR.mul (B := (p + 2) * (2 * M + 1) ^ (p + 1)) h (R.HasDerivOnR.id M (fun k => k))
      (fun x h hx hh => R.le_mq_up (li_abs_pw_le (li_abs_add2 hx hh) (p + 1)) (li_nat_b1 M p))
      (fun x hx => R.le_mq_up hx (li_nat_b2 M p))
      (fun x hx => R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (rmul_le2
        (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))) (li_abs_pw_le hx p)
        (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq (p + 1))) (.const (mq (M ^ p)))) (e2 := .const (mq ((p + 1) * M ^ p)))
          fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
          (R.ofQ_le (li_mq_le (li_nat_b3 M p))))))
      (fun x _ => R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (by decide)))
        (R.ofQ_le (Q.le_trans (by decide) (li_mq_le (li_nat_b4 M p)))))
    refine ⟨_, R.HasDerivOnR.congr hm (fun x => ?_)⟩
    show R.Eqv ((R.ofQ (mq (p + 1)) * R.pw x p) * x + (R.pw x p * x) * R.ofQ 1) (R.ofQ (mq (p + 1 + 1)) * (R.pw x p * x))
    exact RE.eqv [R.pw x p, x] (e1 := .add (.mul (.mul (.const (mq (p + 1))) (.var 0)) (.var 1))
        (.mul (.mul (.var 0) (.var 1)) (.const 1)))
      (e2 := .mul (.const (mq (p + 1 + 1))) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-! ## Polynomials as lists -/

/-- **`Σ_t c_t x^{k+t}`.** -/
def lpoly : List Cx → Nat → R → Cx
  | [], _, _ => ofR (R.ofQ 0)
  | c :: cs, k, x => c * ofR (R.pw x k) + lpoly cs (k + 1) x

/-- Its antiderivative `Σ_t c_t x^{k+t+1}/(k+t+1)`. -/
def lanti : List Cx → Nat → R → Cx
  | [], _, _ => ofR (R.ofQ 0)
  | c :: cs, k, x => c * ofR (R.ofQ (invSucc k) * R.pw x (k + 1)) + lanti cs (k + 1) x

/-- The antiderivative at a rational point. -/
def lantiQ : List Cx → Nat → Q → Cx
  | [], _, _ => ofR (R.ofQ 0)
  | c :: cs, k, q => c * ofR (R.ofQ (invSucc k * liPq q (k + 1))) + lantiQ cs (k + 1) q

theorem li_lpoly_uci (M : Nat) : ∀ (cs : List Cx) (k : Nat), ∃ ω, UCI (lpoly cs k) M ω
  | [], _ => ⟨_, uciC _ M⟩
  | c :: cs, k => by
    obtain ⟨ω, h⟩ := li_lpoly_uci M cs (k + 1)
    exact ⟨_, uci_add (uci_cmul c (li_pw_locuc k M)) h⟩

theorem li_lanti_der (M : Nat) : ∀ (cs : List Cx) (k : Nat), ∃ ω, HasDerivRM (lanti cs k) (lpoly cs k) M ω
  | [], _ => ⟨_, li_derRM (R.HasDerivOnR.const (R.ofQ 0) M (fun k => k))⟩
  | c :: cs, k => by
    obtain ⟨ω, h⟩ := li_lanti_der M cs (k + 1)
    obtain ⟨ω', h'⟩ := li_pw_der M k
    have h1 := hasDerivRM_cmul c (li_derRM (R.HasDerivOnR.const_mul (R.ofQ (invSucc k)) h'))
    have h2 := hasDerivRM_congr h1 (g' := fun t => c * ofR (R.pw t k)) (fun t => mul_respects (eqv_refl c)
      (ofR_respects' (RE.eqv [R.pw t k] (e1 := .mul (.const (invSucc k)) (.mul (.const (mq (k + 1))) (.var 0)))
        (e2 := .var 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)))
    exact ⟨_, hasDerivRM_add h2 h⟩

theorem li_lanti_resp : ∀ (cs : List Cx) (k : Nat) (x y : R), R.Eqv x y → Eqv (lanti cs k x) (lanti cs k y)
  | [], _, _, _, _ => eqv_refl _
  | c :: cs, k, x, y, h => add_respects (mul_respects (eqv_refl c) (ofR_respects' (R.mul_respects (R.eqv_refl _)
      (R.pw_respects h (k + 1))))) (li_lanti_resp cs (k + 1) x y h)

theorem li_lanti_ofQ : ∀ (cs : List Cx) (k : Nat) (q : Q), Eqv (lanti cs k (R.ofQ q)) (lantiQ cs k q)
  | [], _, _ => eqv_refl _
  | c :: cs, k, q => add_respects (mul_respects (eqv_refl c) (ofR_respects' (R.eqv_trans (R.mul_respects
      (R.eqv_refl _) (li_pw_ofQ q (k + 1))) (RE.eqv [] (e1 := .mul (.const (invSucc k)) (.const (liPq q (k + 1))))
        (e2 := .const (invSucc k * liPq q (k + 1))) fun _ => Q.eqv_refl _)))) (li_lanti_ofQ cs (k + 1) q)

/-- **`∫_a^b Σ c_t x^{k+t} = Σ c_t (b^{k+t+1} − a^{k+t+1})/(k+t+1)`.** -/
theorem li_lpoly_int {M : Nat} (hM : 1 ≤ M) (cs : List Cx) (k : Nat) {ω : Nat → Nat} (hU : UCI (lpoly cs k) M ω)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (lpoly cs k) hU ha hb) (lantiQ cs k b + -lantiQ cs k a) := by
  obtain ⟨ωd, hd⟩ := li_lanti_der M cs k
  exact eqv_trans (intI_ftc hU hd (li_lanti_resp cs k) hM ha hb)
    (add_respects (li_lanti_ofQ cs k b) (neg_respects (li_lanti_ofQ cs k a)))

/-! ## Domination by `K (x − m)⁴` -/

/-- **`‖g‖ ≤ K (x − m)⁴` on the piece ⇒ `‖∫ g‖ ≤ (2/5) K δ⁵`.** -/
theorem li_dom4 {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) (hM : 1 ≤ M) {m δ : Q} (hδ : Q.Le 0 δ)
    (hm : Q.Le (Q.abs m) (mq M)) (ha : Q.Le (Q.abs (m + -δ)) (mq M)) (hb : Q.Le (Q.abs (m + δ)) (mq M)) {K : Q}
    (hrem : ∀ x : R, R.Le (R.ofQ (m + -δ)) x → R.Le x (R.ofQ (m + δ)) →
      R.Le (norm (g x)) (R.ofQ K * ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m)))) :
    R.Le (norm (intI g hg ha hb)) (R.ofQ (K * (δ * δ * δ * δ * δ) * (invSucc 4 + invSucc 4))) := by
  have hab : Q.Le (m + -δ) (m + δ) := Q.add_le_add (Q.le_refl m) (Q.le_trans (Q.neg_le_neg' hδ)
    (Q.le_trans (Q.le_of_eqv neg0_eqv) hδ))
  have hRc := uci_clamp hg ha hb hab
  have E : Eqv (intI g hg ha hb) (intI _ hRc ha hb) :=
    intI_congr_on hg hRc ha hb ha hb hab fun q h1 h2 => hge _ _ (R.eqv_symm (clamp_self h1 h2))
  have hG := uci_clamp (uci_four (ofR (R.ofQ K)) hm) ha hb hab
  have eG : Eqv (intI _ hG ha hb) (ofR (R.ofQ K) * ofR (R.ofQ (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4)))) :=
    eqv_trans (intI_congr_on hG (uci_four (ofR (R.ofQ K)) hm) ha hb ha hb hab fun q h1 h2 =>
      fourG_respects _ m _ _ (clamp_self h1 h2)) (intI_four (ofR (R.ofQ K)) hM hm ha hb)
  have hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) →
      R.Le (R.abs ((fun x => g (R.clampQ (m + -δ) (m + δ) x)) y).re +
        R.abs ((fun x => g (R.clampQ (m + -δ) (m + δ) x)) y).im)
        ((fun x => fourG (ofR (R.ofQ K)) m (R.clampQ (m + -δ) (m + δ) x)) y).re := fun y _ => by
    have h := hrem (R.clampQ (m + -δ) (m + δ) y) (R.clampQ_lo _ _ y) (R.clampQ_hi hab y)
    show R.Le (norm (g (R.clampQ (m + -δ) (m + δ) y)))
      (R.ofQ K * ((R.clampQ (m + -δ) (m + δ) y + -R.ofQ m) * (R.clampQ (m + -δ) (m + δ) y + -R.ofQ m) *
        (R.clampQ (m + -δ) (m + δ) y + -R.ofQ m) * (R.clampQ (m + -δ) (m + δ) y + -R.ofQ m)) + -(R.ofQ 0 * R.ofQ 0))
    refine R.le_of_le_of_eqv h ?_
    generalize R.clampQ (m + -δ) (m + δ) y + -R.ofQ m = u
    exact RE.eqv [u] (e1 := .mul (.const K) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))
      (e2 := .add (.mul (.const K) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))) (.neg (.mul (.const 0) (.const 0))))
      fun v => by qrc
  have dom := R.integral_dom2 (reUCI hRc) (imUCI hRc) (reUCI hG) ha hb hab hB
  refine R.le_of_eqv_of_le (norm_respects E) (R.le_trans dom (R.le_of_eqv ?_))
  refine R.eqv_trans eG.1 ?_
  exact RE.eqv [] (e1 := .add (.mul (.const K) (.const (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4)))) (.neg (.mul (.const 0) (.const 0))))
    (e2 := .const (K * (δ * δ * δ * δ * δ) * (invSucc 4 + invSucc 4))) fun v => by qrc

/-! ## Products, uniformly continuous on `[−M, M]` -/

theorem li_uci_mul {f g : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} {B1 B2 : Nat} (hf : UCI f M ω1) (hg : UCI g M ω2)
    (bf : ∀ u, R.Le (R.abs u) (R.ofQ (mq M)) → R.Le (norm (f u)) (R.ofQ (mq B1)))
    (bg : ∀ u, R.Le (R.abs u) (R.ofQ (mq M)) → R.Le (norm (g u)) (R.ofQ (mq B2))) :
    UCI (fun u => f u * g u) M (fun k => ω1 (B2 * (2 * k + 1 + 1)) + ω2 (B1 * (2 * k + 1 + 1))) := by
  intro k x y hx hy h
  have h1 := hf (B2 * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have h2 := hg (B1 * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have cst : ∀ B : Nat, R.Le (R.ofQ (mq B) * R.ofQ (invSucc (B * (2 * k + 1 + 1))))
      (R.ofQ (invSucc (2 * k + 1))) := fun B =>
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (invSucc (B * (2 * k + 1 + 1)))))
      (e2 := .const (ofInt ((B : Nat) : Int) * invSucc (B * (2 * k + 1 + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))
  have s1 : R.Le (norm ((f x + -f y) * g x)) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
      (rmul_le2 (bg x hx) h1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (cst B2)))
  have s2 : R.Le (norm (f y * (g x + -g y))) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (bf y hy) h2 (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (cst B1))
  refine R.le_of_eqv_of_le (norm_respects (li_prod_sub_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add s1 s2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1)))
      (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k)) fun v => by
        simp only [RE.ev]; exact invSucc_double k))))

/-! ## The piece -/

/-- The cubic `e₀ + e₁(x − m) + e₂(x − m)² + e₃(x − m)³`. -/
abbrev liT3 (e0 e1 e2 e3 : Cx) (m : Q) (x : R) : Cx :=
  e0 + e1 * ofR (x + -R.ofQ m) + e2 * ofR ((x + -R.ofQ m) * (x + -R.ofQ m)) +
    e3 * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m))

/-- **Its coefficients in powers of `x`.** -/
abbrev liE (e0 e1 e2 e3 : Cx) (m : Q) : List Cx :=
  [e0 + -(ofR (R.ofQ m) * e1) + ofR (R.ofQ (m * m)) * e2 + -(ofR (R.ofQ (m * m * m)) * e3),
   e1 + -(ofR (R.ofQ (mq 2 * m)) * e2) + ofR (R.ofQ (mq 3 * m * m)) * e3,
   e2 + -(ofR (R.ofQ (mq 3 * m)) * e3),
   e3]

set_option maxHeartbeats 4000000 in
theorem li_T3_alg (e0 e1 e2 e3 : Cx) (m : Q) (k : Nat) (x : R) :
    Eqv (ofR (R.pw x k) * liT3 e0 e1 e2 e3 m x) (lpoly (liE e0 e1 e2 e3 m) k x) :=
  ⟨RE.eqv [(e0).re, (e0).im, (e1).re, (e1).im, (e2).re, (e2).im, (e3).re, (e3).im, R.pw x k, x]
      (e1 := (.add (.mul (.var 8) (.add (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 9) (.neg (.const m)))) (.neg (.mul (.var 3) (.const 0))))) (.add (.mul (.var 4) (.mul (.add (.var 9) (.neg (.const m))) (.add (.var 9) (.neg (.const m))))) (.neg (.mul (.var 5) (.const 0))))) (.add (.mul (.var 6) (.mul (.mul (.add (.var 9) (.neg (.const m))) (.add (.var 9) (.neg (.const m)))) (.add (.var 9) (.neg (.const m))))) (.neg (.mul (.var 7) (.const 0)))))) (.neg (.mul (.const 0) (.add (.add (.add (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.add (.var 9) (.neg (.const m)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.mul (.add (.var 9) (.neg (.const m))) (.add (.var 9) (.neg (.const m))))))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.mul (.mul (.add (.var 9) (.neg (.const m))) (.add (.var 9) (.neg (.const m)))) (.add (.var 9) (.neg (.const m)))))))))))
      (e2 := (.add (.add (.mul (.add (.add (.add (.var 0) (.neg (.add (.mul (.const m) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.mul (.const (m * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.add (.mul (.const (m * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.var 8)) (.neg (.mul (.add (.add (.add (.var 1) (.neg (.add (.mul (.const m) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.mul (.const (m * m)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.add (.mul (.const (m * m * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const 0)))) (.add (.add (.mul (.add (.add (.var 2) (.neg (.add (.mul (.const (mq 2 * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))) (.add (.mul (.const (mq 3 * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7))))) (.mul (.var 8) (.var 9))) (.neg (.mul (.add (.add (.var 3) (.neg (.add (.mul (.const (mq 2 * m)) (.var 5)) (.mul (.const 0) (.var 4))))) (.add (.mul (.const (mq 3 * m * m)) (.var 7)) (.mul (.const 0) (.var 6)))) (.const 0)))) (.add (.add (.mul (.add (.var 4) (.neg (.add (.mul (.const (mq 3 * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.mul (.mul (.var 8) (.var 9)) (.var 9))) (.neg (.mul (.add (.var 5) (.neg (.add (.mul (.const (mq 3 * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const 0)))) (.add (.add (.mul (.var 6) (.mul (.mul (.mul (.var 8) (.var 9)) (.var 9)) (.var 9))) (.neg (.mul (.var 7) (.const 0)))) (.const 0))))))
      fun v => by qrc,
    RE.eqv [(e0).re, (e0).im, (e1).re, (e1).im, (e2).re, (e2).im, (e3).re, (e3).im, R.pw x k, x]
      (e1 := (.add (.mul (.var 8) (.add (.add (.add (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.add (.var 9) (.neg (.const m)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.mul (.add (.var 9) (.neg (.const m))) (.add (.var 9) (.neg (.const m))))))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.mul (.mul (.add (.var 9) (.neg (.const m))) (.add (.var 9) (.neg (.const m)))) (.add (.var 9) (.neg (.const m)))))))) (.mul (.const 0) (.add (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 9) (.neg (.const m)))) (.neg (.mul (.var 3) (.const 0))))) (.add (.mul (.var 4) (.mul (.add (.var 9) (.neg (.const m))) (.add (.var 9) (.neg (.const m))))) (.neg (.mul (.var 5) (.const 0))))) (.add (.mul (.var 6) (.mul (.mul (.add (.var 9) (.neg (.const m))) (.add (.var 9) (.neg (.const m)))) (.add (.var 9) (.neg (.const m))))) (.neg (.mul (.var 7) (.const 0))))))))
      (e2 := (.add (.add (.mul (.add (.add (.add (.var 0) (.neg (.add (.mul (.const m) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.mul (.const (m * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.add (.mul (.const (m * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const 0)) (.mul (.add (.add (.add (.var 1) (.neg (.add (.mul (.const m) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.mul (.const (m * m)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.add (.mul (.const (m * m * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.var 8))) (.add (.add (.mul (.add (.add (.var 2) (.neg (.add (.mul (.const (mq 2 * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))) (.add (.mul (.const (mq 3 * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7))))) (.const 0)) (.mul (.add (.add (.var 3) (.neg (.add (.mul (.const (mq 2 * m)) (.var 5)) (.mul (.const 0) (.var 4))))) (.add (.mul (.const (mq 3 * m * m)) (.var 7)) (.mul (.const 0) (.var 6)))) (.mul (.var 8) (.var 9)))) (.add (.add (.mul (.add (.var 4) (.neg (.add (.mul (.const (mq 3 * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const 0)) (.mul (.add (.var 5) (.neg (.add (.mul (.const (mq 3 * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.mul (.mul (.var 8) (.var 9)) (.var 9)))) (.add (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.mul (.mul (.mul (.var 8) (.var 9)) (.var 9)) (.var 9)))) (.const 0))))))
      fun v => by qrc⟩

theorem li_dist_alg (a b c : Cx) : Eqv (a * b + -(a * c)) (a * (b + -c)) :=
  CE.eqv [a, b, c] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem li_sub_alg (F P L : Cx) : Eqv (F + -L) ((F + -P) + (P + -L)) :=
  CE.eqv [F, P, L] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **The `k`-th moment of a piece against a cubic model.** -/
theorem li_piece {g : R → Cx} {M : Nat} {ω : Nat → Nat} {B : Nat} (hg : UCI g M ω)
    (hgB : ∀ u, R.Le (R.abs u) (R.ofQ (mq M)) → R.Le (norm (g u)) (R.ofQ (mq B)))
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) (hM : 1 ≤ M) {m δ : Q} (hδ : Q.Le 0 δ) (h0 : Q.Le 0 (m + -δ))
    (hm : Q.Le (Q.abs m) (mq M)) (ha : Q.Le (Q.abs (m + -δ)) (mq M)) (hb : Q.Le (Q.abs (m + δ)) (mq M))
    (e0 e1 e2 e3 : Cx) {K : Q} (hK : Q.Le 0 K)
    (hrem : ∀ x : R, R.Le (R.ofQ (m + -δ)) x → R.Le x (R.ofQ (m + δ)) →
      R.Le (norm (g x + -liT3 e0 e1 e2 e3 m x))
        (R.ofQ K * ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m))))
    (k : Nat) :
    R.Le (norm (intI (fun x => ofR (R.pw x k) * g x)
        (li_uci_mul (li_pw_locuc k M) hg (fun u hu => li_pw_bd k u hu) hgB) ha hb +
        -(lantiQ (liE e0 e1 e2 e3 m) k (m + δ) + -lantiQ (liE e0 e1 e2 e3 m) k (m + -δ))))
      (R.ofQ (K * liPq (m + δ) k * (δ * δ * δ * δ * δ) * (invSucc 4 + invSucc 4))) := by
  have hf := li_uci_mul (li_pw_locuc k M) hg (fun u hu => li_pw_bd k u hu) hgB
  obtain ⟨ωP, hP⟩ := li_lpoly_uci M (liE e0 e1 e2 e3 m) k
  have hd := uci_add hf (uci_neg hP)
  have e1' := intI_add hf (uci_neg hP) hd ha hb
  have e2' := intI_neg hP (uci_neg hP) ha hb
  have eP := li_lpoly_int hM (liE e0 e1 e2 e3 m) k hP ha hb
  have hde : ∀ x y, R.Eqv x y → Eqv (ofR (R.pw x k) * g x + -lpoly (liE e0 e1 e2 e3 m) k x)
      (ofR (R.pw y k) * g y + -lpoly (liE e0 e1 e2 e3 m) k y) := fun x y h =>
    add_respects (mul_respects (ofR_respects' (R.pw_respects h k)) (hge x y h)) (neg_respects (eqv_trans
      (eqv_symm (li_T3_alg e0 e1 e2 e3 m k x)) (eqv_trans (mul_respects (ofR_respects' (R.pw_respects h k))
        (add_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (ofR_respects'
          (R.add_respects h (R.eqv_refl _))))) (mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects
            (R.add_respects h (R.eqv_refl _)) (R.add_respects h (R.eqv_refl _)))))) (mul_respects (eqv_refl _)
              (ofR_respects' (R.mul_respects (R.mul_respects (R.add_respects h (R.eqv_refl _))
                (R.add_respects h (R.eqv_refl _))) (R.add_respects h (R.eqv_refl _)))))))
        (li_T3_alg e0 e1 e2 e3 m k y))))
  have hK' : Q.Le 0 (K * liPq (m + δ) k) := Q.mul_nonneg hK (R.ofQ_le_reflect (R.le_trans (R.pw_nonneg
    (R.ofQ_le (Q.le_trans h0 (Q.add_le_add (Q.le_refl m) (Q.le_trans (Q.neg_le_neg' hδ)
      (Q.le_trans (Q.le_of_eqv neg0_eqv) hδ))))) k) (li_pw_le (R.ofQ_le (Q.le_trans h0
        (Q.add_le_add (Q.le_refl m) (Q.le_trans (Q.neg_le_neg' hδ) (Q.le_trans (Q.le_of_eqv neg0_eqv) hδ)))))
        (R.le_refl _) k)))
  have hdom := li_dom4 hd hde hM hδ hm ha hb (K := K * liPq (m + δ) k) fun x hx1 hx2 => by
    have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le h0) hx1
    have r := hrem x hx1 hx2
    have hp : R.Le (norm (ofR (R.pw x k))) (R.ofQ (liPq (m + δ) k)) :=
      R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.pw_nonneg hx0 k))) (li_pw_le hx0 hx2 k)
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects
      (eqv_symm (li_T3_alg e0 e1 e2 e3 m k x)))) (li_dist_alg _ _ _))) (R.le_trans (norm_mul_le _ _)
        (R.le_trans (rmul_le2 hp r (R.ofQ_le (R.ofQ_le_reflect (R.le_trans (norm_nonneg _) hp))) (norm_nonneg _))
          (R.le_of_eqv ?_)))
    generalize x + -R.ofQ m = u
    exact RE.eqv [u] (e1 := .mul (.const (liPq (m + δ) k)) (.mul (.const K) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))))
      (e2 := .mul (.const (K * liPq (m + δ) k)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))) fun v => by qrc
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (li_sub_alg _ (intI (lpoly (liE e0 e1 e2 e3 m) k) hP ha hb) _)
    (eqv_trans (add_respects (eqv_symm (eqv_trans e1' (add_respects (eqv_refl _) e2'))) (eqv_trans
      (add_respects eP (eqv_refl _)) (sub_self_zero _))) (eqv_symm (cz_eqv _))))) hdom

end Cx

end TDLean.Constructive

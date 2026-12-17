/-
  TDLean.Constructive.CxIntHolo -- **integrals of holomorphic families are holomorphic**.

  The chain rule on a set (`Cx.compD`), so `exp ∘ F` is holomorphic where `F` is
  (`Cx.holo_exp`); and differentiation under the integral sign: if `f(z, τ)` is holomorphic in
  `z` on `D` with one modulus and bounds for all `|τ| ≤ 1`, then `∫₀¹ f(z, τ) dτ` is holomorphic
  on `D` (`Cx.holo_intI`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTailSum
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {D : Cx → Prop}

/-- **The chain rule on a set**: `(F ∘ K)' = (F' ∘ K) · K'`, for `K` mapping `D` into `E`. -/
theorem compD {E : Cx → Prop} (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b) {F G : Cx → Cx}
    {ωF : Nat → Nat} (hF : HasDerivOnD E (fun y _ => F y) (fun y _ => G y) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    {K GK : (z : Cx) → D z → Cx} {ωK : Nat → Nat} (hK : HasDerivOnD D K GK ωK)
    (hKE : ∀ z hz, E (K z hz)) {B : Nat}
    (hGb : ∀ z hz, R.Le (norm (G (K z hz))) (R.ofQ (mq B)))
    (hGK : ∀ z hz, R.Le (norm (GK z hz)) (R.ofQ (mq B))) :
    HasDerivOnD D (fun z hz => F (K z hz)) (fun z hz => G (K z hz) * GK z hz)
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k z h hz hzh hs
  have hB := ofInt_nonneg B
  have DK := hK _ z h hz hzh (norm_small_mono hs (Nat.le_add_right _ _))
  have hw := norm_small_mono hs
    (Nat.le_add_left ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) _)
  have hn := norm_nonneg h
  have hη1 := R.le_of_eqv_of_le (norm_respects (diff_eqv (K (z + h) hzh) (K z hz) (GK z hz) h))
    (R.le_trans (norm_add_le _ _) (R.add_le_add DK (norm_mul_le_of (hGK z hz))))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + mq B) := add_nonneg (invSucc_nonneg _) hB
  have hη2 : R.Le (norm (K (z + h) hzh + -K z hz))
      (R.ofQ ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
        invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) := by
    refine R.le_trans (R.le_of_le_of_eqv hη1 ?_) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ cnn hw) ?_)
    · exact RE.eqv [norm h] (e1 := .add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0))
          (.mul (.const (mq B)) (.var 0)))
        (e2 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + mq B)) (.var 0)) fun v => by qring
    · exact RE.eqv [] (e1 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + mq B))
          (.const (invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))))
        (e2 := .const ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
          invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) fun _ => Q.eqv_refl _
  have cη : Q.Le ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
      invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))
      (invSucc (ωF ((B + 1) * (2 * k + 1 + 1)))) := by
    refine Q.le_trans (Q.mul_le_mul cnn (Q.add_le_add (invSucc_le_one _) (Q.le_refl _))
      (invSucc_nonneg _) (Q.le_refl _)) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := B + 1) (Nat.le_succ _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)
  have hηs := R.le_trans hη2 (R.ofQ_le cη)
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) (K z hz) (K (z + h) hzh + -K z hz) (hKE z hz)
    (hEe (shift_eqv _ _) (hKE _ hzh)) hηs
  have e1 := add_respects (add_respects (hFe (shift_eqv (K (z + h) hzh) (K z hz)))
    (eqv_refl (-F (K z hz)))) (eqv_refl (-((G (K z hz) * GK z hz) * h)))
  have P1 := R.le_trans DF (R.mul_le_mul_ofQ (invSucc_nonneg _) hη1)
  have P2 := R.le_trans (norm_mul_le_of (hGb z hz)) (R.mul_le_mul_ofQ hB DK)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e1 (chain_rem_eqv _ _ _ _ _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  generalize norm h = n at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0))
          (.mul (.const (mq B)) (.var 0))))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0))))
    (e2 := .mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) +
      mq B) + mq B * invSucc (B * (2 * k + 1 + 1)))) (.var 0)) fun v => by qring))
    (R.mul_le_mul_nonneg (R.ofQ_le (comp_K_le B k)) hn)

/-- **`exp ∘ F` is holomorphic** where `F` is. -/
theorem holo_exp {K : (z : Cx) → D z → Cx} (hK : HoloOn D K) :
    HoloOn D (fun z hz => exp (K z hz)) := by
  obtain ⟨GK, ωK, BK, BK', hd, hb, hb'⟩ := hK
  exact ⟨_, _, 2 * eB BK, 2 * eB BK * (2 * eB BK + BK'),
    compD (E := fun y => R.Le (norm y) (R.ofQ (mq BK)))
      (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (exp_hasDerivOnD BK)
      (fun e => exp_respects e) hd hb (B := 2 * eB BK + BK')
      (fun z hz => R.le_mq_up (norm_exp_ball (hb z hz)) (Nat.le_add_right _ _))
      (fun z hz => R.le_mq_up (hb' z hz) (Nat.le_add_left _ _)),
    fun z hz => norm_exp_ball (hb z hz),
    fun z hz => bd_mul (norm_exp_ball (hb z hz)) (R.le_mq_up (hb' z hz) (Nat.le_add_left _ _))⟩

theorem cmr_alg (c a b g h : Cx) :
    Eqv (c * a + -(c * b) + -((c * g) * h)) (c * (a + -b + -(g * h))) :=
  ⟨RE.eqv [c.re, c.im, a.re, a.im, b.re, b.im, g.re, g.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add
      (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))) (.neg (.add (.mul (.add (.mul
      (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var
      0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))))))
    (e2 := (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.mul (.var 6)
      (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.neg (.mul (.var 1) (.add (.add (.var 3)
      (.neg (.var 5))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))))
    fun v => by qring,
  RE.eqv [c.re, c.im, a.re, a.im, b.re, b.im, g.re, g.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul
      (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var
      6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul
      (.var 1) (.var 6))) (.var 8))))))
    (e2 := (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul (.var 6)
      (.var 9)) (.mul (.var 7) (.var 8)))))) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4)))
      (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))))
    fun v => by qring⟩

/-- **Constant multiples**: `(c F)' = c F'`. -/
theorem cmulD {F G : (z : Cx) → D z → Cx} {ω : Nat → Nat} (hF : HasDerivOnD D F G ω) (c : Cx)
    {C : Nat} (hc : R.Le (norm c) (R.ofQ (mq C))) :
    HasDerivOnD D (fun z hz => c * F z hz) (fun z hz => c * G z hz)
      (fun k => ω (C * (k + 1))) := by
  intro k z h hz hzh hh
  have d := hF _ z h hz hzh hh
  have hn := norm_nonneg h
  refine R.le_of_eqv_of_le (norm_respects (cmr_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of hc)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) d) ?_))
  generalize norm h = n at hn ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (mq C)) (.mul (.const (invSucc (C * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((C : Nat) : Int) * invSucc (C * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

/-- The derivative may be replaced by an equal one. -/
theorem hasDerivOnD_congrG {F G G' : (z : Cx) → D z → Cx} {ω : Nat → Nat}
    (hF : HasDerivOnD D F G ω) (e : ∀ z hz, Eqv (G z hz) (G' z hz)) : HasDerivOnD D F G' ω :=
  fun k z h hz hzh hh => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
    (neg_respects (mul_respects (eqv_symm (e z hz)) (eqv_refl h))))) (hF k z h hz hzh hh)

/-! ## Differentiation under the integral sign -/

/-- **A family holomorphic uniformly in a parameter**: `f(·, τ)` has the derivative
  `G(·, τ)` on `D` with one modulus for all `|τ| ≤ 1`, both bounded, and `G(z, ·)` uniformly
  continuous. -/
def HoloI (D : Cx → Prop) (f : Cx → R → Cx) : Prop :=
  ∃ (G : (z : Cx) → D z → R → Cx) (ω : Nat → Nat) (ωG : (z : Cx) → D z → Nat → Nat) (B B' : Nat),
    (∀ τ, R.Le (R.abs τ) (R.ofQ (mq 1)) →
      HasDerivOnD D (fun z _ => f z τ) (fun z hz => G z hz τ) ω) ∧
    (∀ z, D z → ∀ τ, R.Le (R.abs τ) (R.ofQ (mq 1)) → R.Le (norm (f z τ)) (R.ofQ (mq B))) ∧
    (∀ z hz τ, R.Le (R.abs τ) (R.ofQ (mq 1)) → R.Le (norm (G z hz τ)) (R.ofQ (mq B'))) ∧
    (∀ z hz, UCI (G z hz) 1 (ωG z hz))

theorem abs10_alg (c : Q) : Q.Eqv (c * Q.abs (1 - 0) + c * Q.abs (1 - 0)) (c + c) := by
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
    show (Q.abs (1 - 0)).num = 1 from rfl, show (Q.abs (1 - 0)).den = 1 from rfl,
    Int.natCast_mul]; first | iring | (push_cast; iring)

/-- `‖∫₀¹ g‖ ≤ 2B` for `‖g‖ ≤ B`. -/
theorem intI01_bd {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 1 ω) {B : Nat}
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq 1)) → R.Le (norm (g y)) (R.ofQ (mq B))) :
    R.Le (norm (intI g hg q_abs0 q_abs1)) (R.ofQ (mq (B + B))) :=
  R.le_trans (intI_bound hg q_abs0 q_abs1 (ofInt_nonneg _) hB) (R.ofQ_le (Q.le_of_eqv
    (Q.eqv_trans (abs10_alg _) (by
      unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)))))

/-- **Differentiation under the integral sign**: `z ↦ ∫₀¹ f(z, τ) dτ` is holomorphic. -/
theorem holo_intI {f : Cx → R → Cx} {ωf : Cx → Nat → Nat} (hu : ∀ z, UCI (f z) 1 (ωf z))
    (h : HoloI D f) : HoloOn D (fun z _ => intI (f z) (hu z) q_abs0 q_abs1) := by
  obtain ⟨G, ω, ωG, B, B', hd, hb, hb', hG⟩ := h
  refine ⟨fun z hz => intI (G z hz) (hG z hz) q_abs0 q_abs1, fun k => ω (2 * k + 1), B + B,
    B' + B', ?_, fun z hz => intI01_bd (hu z) (hb z hz),
    fun z hz => intI01_bd (hG z hz) (hb' z hz)⟩
  intro k z h hz hzh hh
  have hn := norm_nonneg h
  have uA := hu (z + h)
  have uB : UCI (fun τ => -f z τ) 1 (ωf z) := uc_neg (hu z)
  have uAB := uc_add uA uB
  have uGh := uc_mul (hG z hz) (uc_const h) (B1 := B') (B2 := cxM h) (hb' z hz)
    (fun _ _ => norm_le_cxM h)
  have uhG := uc_mul (uc_const h) (hG z hz) (B1 := cxM h) (B2 := B') (fun _ _ => norm_le_cxM h)
    (hb' z hz)
  have uN := uc_neg uGh
  have uR := uc_add uAB uN
  have e1 := intI_add uAB uN uR q_abs0 q_abs1
  have e2 := intI_add uA uB uAB q_abs0 q_abs1
  have e3 := intI_neg (hu z) uB q_abs0 q_abs1
  have e4 := intI_neg uGh uN q_abs0 q_abs1
  have e5 := intI_congr uGh uhG q_abs0 q_abs1 q_abs0 q_abs1 (fun τ => mul_comm' _ _)
  have e6 := intI_cmul h (hG z hz) uhG q_abs0 q_abs1
  have E : Eqv (intI (f (z + h)) (hu (z + h)) q_abs0 q_abs1 + -intI (f z) (hu z) q_abs0 q_abs1 +
      -(intI (G z hz) (hG z hz) q_abs0 q_abs1 * h)) (intI _ uR q_abs0 q_abs1) :=
    eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2 (add_respects (eqv_refl _) e3))
      (eqv_trans e4 (neg_respects (eqv_trans e5 (eqv_trans e6 (mul_comm' _ _)))))))
  have hC : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * k + 1)) * norm h) :=
    R.ofQ_mul_nonneg (invSucc_nonneg _) hn
  have bd := intI_bound_R uR q_abs0 q_abs1 hC fun y hy => hd y hy (2 * k + 1) z h hz hzh hh
  refine R.le_of_eqv_of_le (norm_respects E) (R.le_trans bd (R.le_of_eqv ?_))
  generalize norm h = n
  exact RE.eqv [n]
    (e1 := .add (.mul (.mul (.const (invSucc (2 * k + 1))) (.var 0)) (.const (Q.abs (1 - 0))))
      (.mul (.mul (.const (invSucc (2 * k + 1))) (.var 0)) (.const (Q.abs (1 - 0)))))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, invSucc, show (Q.abs (1 - 0)).num = 1 from rfl,
        show (Q.abs (1 - 0)).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

end

end Cx

end TDLean.Constructive

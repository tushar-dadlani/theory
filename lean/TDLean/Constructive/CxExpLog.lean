/-
  TDLean.Constructive.CxExpLog -- **`exp ∫ γ'/γ = γ(b)/γ(a)`** for a path `γ` with a uniform
  derivative, bounded away from `0` on `[a, b]`: no logarithm needed. On each of `N` pieces,
  `γ(t + Δ) − e^{∫_t^{t+Δ} γ'/γ} γ(t) = o(Δ)`, and the quantities
  `D_k = e^{−∫_a^{t_k} γ'/γ} γ(t_k)` telescope.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem uciC (c : Cx) (M : Nat) : UCI (fun _ => c) M (fun _ => 0) :=
  fun k _ _ _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero c)))
    (R.ofQ_le (invSucc_nonneg k))

theorem elin_alg (c : Cx) (x h : R) : Eqv (c * ofR (x + h) + -(c * ofR x) + -(c * ofR h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [c.re, c.im, x, h]
      (e1 := .add (.add (.add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.mul (.var 1) (.const 0))))
        (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
        (.neg (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0))))))
      (e2 := .const 0) fun v => by qringc,
   RE.eqv [c.re, c.im, x, h]
      (e1 := .add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.var 3))))
        (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))))
        (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))))
      (e2 := .const 0) fun v => by qringc⟩

theorem lin_hasDerivRM (c : Cx) (M : Nat) :
    HasDerivRM (fun s => c * ofR s) (fun _ => c) M (fun _ => 0) := fun k x h _ _ _ =>
  R.le_trans (R.le_of_eqv (norm_zero_eqv (elin_alg c x h))) (R.ofQ_mul_nonneg (invSucc_nonneg k)
    (R.abs_nonneg _))

theorem csub_alg2 (c : Cx) (a b : R) : Eqv (c * ofR b + -(c * ofR a)) (c * ofR (b + -a)) :=
  ⟨RE.eqv [c.re, c.im, a, b]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0))))
        (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
      (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 2)))) (.neg (.mul (.var 1) (.const 0))))
      fun v => by qringc,
   RE.eqv [c.re, c.im, a, b]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))
        (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))))
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 3) (.neg (.var 2)))))
      fun v => by qringc⟩

/-- **`∫_a^b c = c (b − a)`.** -/
theorem intI_const (c : Cx) {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (fun _ => c) (uciC c M) ha hb) (c * ofR (R.ofQ b + -R.ofQ a)) :=
  eqv_trans (intI_ftc (uciC c M) (lin_hasDerivRM c M)
    (fun _ _ h => mul_respects (eqv_refl _) (ofR_respects' h)) hM ha hb) (csub_alg2 c _ _)

theorem clamp_abs_le {t t' : Q} {M : Nat} (ht : Q.Le (Q.abs t) (mq M)) (ht' : Q.Le (Q.abs t') (mq M))
    (htt : Q.Le t t') (s : R) : R.Le (R.abs (R.clampQ t t' s)) (R.ofQ (mq M)) :=
  R.abs_le_of_both (R.le_trans (R.clampQ_hi htt s) (R.le_trans (R.le_abs_self' _)
    (R.le_of_eqv_of_le (R.eqv_symm (RE.eqv [] (e1 := .abs (.const t')) (e2 := .const (Q.abs t'))
      fun _ => Q.eqv_refl _)) (R.ofQ_le ht'))))
    (R.le_trans (R.neg_le_neg (R.clampQ_lo t t' s)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const t)) (e2 := .neg (.const t)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
        (R.le_of_eqv_of_le (R.eqv_symm (RE.eqv [] (e1 := .abs (.const t)) (e2 := .const (Q.abs t))
          fun _ => Q.eqv_refl _)) (R.ofQ_le ht)))))

/-- The integrand clamped to `[t, t']`. -/
theorem uci_clamp {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {t t' : Q}
    (ht : Q.Le (Q.abs t) (mq M)) (ht' : Q.Le (Q.abs t') (mq M)) (htt : Q.Le t t') :
    UCI (fun s => g (R.clampQ t t' s)) M ω := fun k x y _ _ h =>
  hg k _ _ (clamp_abs_le ht ht' htt x) (clamp_abs_le ht ht' htt y)
    (R.le_trans (R.abs_clampQ_sub _ _ x y) h)

theorem abs_ofQ_le {t : Q} {M : Nat} (ht : Q.Le (Q.abs t) (mq M)) : R.Le (R.abs (R.ofQ t)) (R.ofQ (mq M)) :=
  R.le_of_eqv_of_le (R.eqv_symm (RE.eqv [] (e1 := .abs (.const t)) (e2 := .const (Q.abs t))
    fun _ => Q.eqv_refl _) |> R.eqv_symm |> R.eqv_symm) (R.ofQ_le ht)

theorem clamp_dev {t t' : Q} (htt : Q.Le t t') (y : R) :
    R.Le (R.abs (R.clampQ t t' y + -R.ofQ t)) (R.ofQ (t' + -t)) := by
  have h0 : R.Le (R.ofQ 0) (R.clampQ t t' y + -R.ofQ t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const t) (.neg (.const t)))
      fun v => by qringc)) (R.add_le_add (R.clampQ_lo t t' y) (R.le_refl _))
  exact R.le_of_eqv_of_le (R.abs_of_nonneg h0) (R.le_trans (R.add_le_add (R.clampQ_hi htt y)
    (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofQ_sub _ _))))

/-- **`‖∫_t^{t'} g − g(t)(t' − t)‖ ≤ 2(t' − t)/(K+1)`** for `t' − t` below the modulus. -/
theorem int_dev {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) (hM : 1 ≤ M) {t t' : Q} (ht : Q.Le (Q.abs t) (mq M))
    (ht' : Q.Le (Q.abs t') (mq M)) (htt : Q.Le t t') {K : Nat}
    (hΔ : Q.Le (t' + -t) (invSucc (ω K))) :
    R.Le (norm (intI g hg ht ht' + -(g (R.ofQ t) * ofR (R.ofQ t' + -R.ofQ t))))
      (R.ofQ (invSucc K * Q.abs (t' - t) + invSucc K * Q.abs (t' - t))) := by
  have hc := uci_clamp hg ht ht' htt
  have e1 : Eqv (intI g hg ht ht') (intI _ hc ht ht') :=
    intI_congr_on hg hc ht ht' ht ht' htt fun q h1 h2 => hge _ _ (R.eqv_symm (clamp_self h1 h2))
  have hn := uci_neg (uciC (g (R.ofQ t)) M)
  have hs := uci_add hc hn
  have e3 := intI_add hc hn hs ht ht'
  have e4 := intI_neg (uciC (g (R.ofQ t)) M) hn ht ht'
  have e2 := intI_const (g (R.ofQ t)) hM ht ht'
  have eq : Eqv (intI g hg ht ht' + -(g (R.ofQ t) * ofR (R.ofQ t' + -R.ofQ t))) (intI _ hs ht ht') :=
    eqv_symm (eqv_trans e3 (add_respects (eqv_symm e1) (eqv_trans e4 (neg_respects e2))))
  refine R.le_of_eqv_of_le (norm_respects eq) (intI_bound hs ht ht' (invSucc_nonneg K) fun y _ => ?_)
  exact hg K _ _ (clamp_abs_le ht ht' htt y) (abs_ofQ_le ht)
    (R.le_trans (clamp_dev htt y) (R.ofQ_le hΔ))

theorem el_dec_alg (P G D E I g h : Cx) :
    Eqv (P + -(E * G)) (((P + -G) + -(D * h)) + -((E + -(ofR (R.ofQ 1) + I)) * G) +
      -((I + -(g * h)) * G) + (D + -(g * G)) * h) :=
  ⟨RE.eqv [P.re, P.im, G.re, G.im, D.re, D.im, E.re, E.im, I.re, I.im, g.re, g.im, h.re, h.im]
      (e1 := (.add (.var 0) (.neg (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))))))
      (e2 := (.add (.add (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 12)) (.neg (.mul (.var 5) (.var 13)))))) (.neg (.add (.mul (.add (.var 6) (.neg (.add (.const 1) (.var 8)))) (.var 2)) (.neg (.mul (.add (.var 7) (.neg (.add (.const 0) (.var 9)))) (.var 3)))))) (.neg (.add (.mul (.add (.var 8) (.neg (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13)))))) (.var 2)) (.neg (.mul (.add (.var 9) (.neg (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))))) (.var 3)))))) (.add (.mul (.add (.var 4) (.neg (.add (.mul (.var 10) (.var 2)) (.neg (.mul (.var 11) (.var 3)))))) (.var 12)) (.neg (.mul (.add (.var 5) (.neg (.add (.mul (.var 10) (.var 3)) (.mul (.var 11) (.var 2))))) (.var 13)))))) fun v => by qringc,
    RE.eqv [P.re, P.im, G.re, G.im, D.re, D.im, E.re, E.im, I.re, I.im, g.re, g.im, h.re, h.im]
      (e1 := (.add (.var 1) (.neg (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))))
      (e2 := (.add (.add (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 13)) (.mul (.var 5) (.var 12))))) (.neg (.add (.mul (.add (.var 6) (.neg (.add (.const 1) (.var 8)))) (.var 3)) (.mul (.add (.var 7) (.neg (.add (.const 0) (.var 9)))) (.var 2))))) (.neg (.add (.mul (.add (.var 8) (.neg (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13)))))) (.var 3)) (.mul (.add (.var 9) (.neg (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))))) (.var 2))))) (.add (.mul (.add (.var 4) (.neg (.add (.mul (.var 10) (.var 2)) (.neg (.mul (.var 11) (.var 3)))))) (.var 13)) (.mul (.add (.var 5) (.neg (.add (.mul (.var 10) (.var 3)) (.mul (.var 11) (.var 2))))) (.var 12))))) fun v => by qringc⟩

/-- **A derivative along the rational interval `[a, b]`.** -/
def HasDerivI (γ γ' : R → Cx) (a b : Q) (ω : Nat → Nat) : Prop :=
  ∀ k (t t' : Q), Q.Le a t → Q.Le t t' → Q.Le t' b → Q.Le (t' + -t) (invSucc (ω k)) →
    R.Le (norm (γ (R.ofQ t') + -γ (R.ofQ t) + -(γ' (R.ofQ t) * ofR (R.ofQ t' + -R.ofQ t))))
      (R.ofQ (invSucc k) * R.abs (R.ofQ t' + -R.ofQ t))

section
variable {γ γ' : R → Cx} {M : Nat} {ωd ωg : Nat → Nat} {c B B' : Nat} {aI bI : Q}
  (hd : HasDerivI γ γ' aI bI ωd) (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
  (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (γ t)))
  (hB : ∀ t, R.Le (norm (γ t)) (R.ofQ (mq B))) (hB' : ∀ t, R.Le (norm (γ' t)) (R.ofQ (mq B')))
  (hgu : UCI (fun t => γ' t * inv (γ t) ⟨c, hlow t⟩) M ωg)
  (hge : ∀ x y, R.Eqv x y → Eqv (γ' x * inv (γ x) ⟨c, hlow x⟩) (γ' y * inv (γ y) ⟨c, hlow y⟩))

/-- The bound `C = B' · 2(c+1)` of `γ'/γ`. -/
abbrev elC (c B' : Nat) : Nat := B' * (2 * (c + 1))

include hB' in
theorem lg_bd (t : R) : R.Le (norm (γ' t * inv (γ t) ⟨c, hlow t⟩)) (R.ofQ (mq (elC c B'))) :=
  bd_mul (hB' t) (norm_inv_le _ _)

include hd hγe hB hB' hge in
/-- **The local step**: `‖γ(t') − e^{∫_t^{t'} γ'/γ} γ(t)‖ ≤ Δ(1 + 2B)/(K+1) + 4C²e^{2C}BΔ²`. -/
theorem lstep (hM : 1 ≤ M) (K : Nat) {t t' : Q} (ht : Q.Le (Q.abs t) (mq M))
    (ht' : Q.Le (Q.abs t') (mq M)) (htt : Q.Le t t') (hat : Q.Le aI t) (htb : Q.Le t' bI) (hΔd : Q.Le (t' + -t) (invSucc (ωd K)))
    (hΔg : Q.Le (t' + -t) (invSucc (ωg K))) (hΔ1 : Q.Le (t' + -t) 1) :
    R.Le (norm (γ (R.ofQ t') + -(exp (intI _ hgu ht ht') * γ (R.ofQ t))))
      (R.ofQ ((t' + -t) * (invSucc K * mq (1 + 2 * B)) +
        (t' + -t) * (t' + -t) * mq (4 * elC c B' * elC c B' * eB (2 * elC c B') * B))) := by
  have hΔ0 : Q.Le 0 (t' + -t) := Q.sub_nonneg' htt
  have hAbs : Q.Eqv (Q.abs (t' - t)) (t' + -t) := Q.abs_of_nonneg hΔ0
  have hh : R.Eqv (R.ofQ t' + -R.ofQ t) (R.ofQ (t' + -t)) := R.eqv_symm (ofQ_sub _ _)
  have hhabs : R.Le (R.abs (R.ofQ t' + -R.ofQ t)) (R.ofQ (t' + -t)) :=
    R.le_of_eqv_of_le (R.abs_respects hh) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hΔ0)))
  have hM1 : Q.Le (t' + -t) (mq M) := Q.le_trans hΔ1 (ofInt_le (Int.ofNat_le.2 hM))
  -- the four terms
  have T1 := hd K t t' hat htt htb hΔd
  have T3 := int_dev hgu hge hM ht ht' htt hΔg
  have hI := intI_bound hgu ht ht' (ofInt_nonneg (elC c B')) fun y _ => lg_bd hlow hB' y
  have T2 := exp_rem_sharp (intI _ hgu ht ht')
  have T4 : Eqv (γ' (R.ofQ t) + -((γ' (R.ofQ t) * inv (γ (R.ofQ t)) ⟨c, hlow _⟩) * γ (R.ofQ t)))
      (ofR (R.ofQ 0)) :=
    sub_zero_of (eqv_symm (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _)
      (eqv_trans (mul_comm' _ _) (mul_inv _ _))) (mul_one_eqv _))))
  generalize intI _ hgu ht ht' = I at T2 T3 hI ⊢
  generalize γ' (R.ofQ t) * inv (γ (R.ofQ t)) ⟨c, hlow _⟩ = g at T3 T4
  have hG := hB (R.ofQ t)
  generalize γ (R.ofQ t) = G at T1 T4 hG ⊢
  generalize γ' (R.ofQ t) = D at T1 T4
  rw [show (Q.abs (t' - t)) = Q.abs (t' - t) from rfl] at T3 hI
  generalize hA : Q.abs (t' - t) = A at T3 hI hAbs
  generalize t' + -t = Δ at hΔ0 hAbs hh hhabs hΔ1 ⊢
  -- `‖I‖ ≤ 2CΔ ≤ 2C`
  have hI' : R.Le (norm I) (R.ofQ (mq (2 * elC c B') * Δ)) :=
    R.le_trans hI (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (mq (elC c B') * A + mq (elC c B') * A)
      (mq (2 * elC c B') * Δ) by
        refine Q.eqv_trans (Q.add_respects (Q.mul_respects (Q.eqv_refl _) hAbs)
          (Q.mul_respects (Q.eqv_refl _) hAbs)) ?_
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring))))
  have hI2 : R.Le (norm I) (R.ofQ (mq (2 * elC c B'))) :=
    R.le_trans hI' (R.ofQ_le (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (ofInt_nonneg _) hΔ1)
      (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))
  have hn0 := norm_nonneg I
  have e2 : R.Le (norm (exp I + -(ofR (R.ofQ 1) + I)))
      (R.ofQ (mq (2 * elC c B') * Δ) * R.ofQ (mq (2 * elC c B') * Δ) * R.ofQ (mq (eB (2 * elC c B')))) :=
    R.le_trans T2 (rmul_le2 (rmul_le2 hI' hI' (R.le_trans hn0 hI') hn0)
      (rexp_le_eB' hI2) (R.mul_nonneg (R.le_trans hn0 hI') (R.le_trans hn0 hI')) (R.exp_nonneg _))
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (mq B)) := R.ofQ_le (ofInt_nonneg _)
  have n1 : R.Le (norm ((γ (R.ofQ t') + -G) + -(D * ofR (R.ofQ t' + -R.ofQ t)))) (R.ofQ (invSucc K * Δ)) :=
      (R.le_trans T1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg K)) hhabs)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc K)) (.const Δ)) (e2 := .const (invSucc K * Δ))
          fun _ => Q.eqv_refl _))))
  have n2 : R.Le (norm (-((exp I + -(ofR (R.ofQ 1) + I)) * G)))
      ((R.ofQ (mq (2 * elC c B') * Δ) * R.ofQ (mq (2 * elC c B') * Δ) * R.ofQ (mq (eB (2 * elC c B')))) *
        R.ofQ (mq B)) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 e2 hG
      (R.le_trans (norm_nonneg _) e2) (norm_nonneg _)))
  have n3 : R.Le (norm (-((I + -(g * ofR (R.ofQ t' + -R.ofQ t))) * G)))
      (R.ofQ (invSucc K * A + invSucc K * A) * R.ofQ (mq B)) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 T3 hG
      (R.le_trans (norm_nonneg _) T3) (norm_nonneg _)))
  have n4 : R.Le (norm ((D + -(g * G)) * ofR (R.ofQ t' + -R.ofQ t))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects T4 (eqv_refl _)) (zero_mul_eqv _)))
  refine R.le_of_eqv_of_le (norm_respects (el_dec_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
      (R.add_le_add n1 n2)) n3)) n4) (R.le_of_eqv ?_)))
  have hA' : R.Eqv (R.ofQ (invSucc K * A + invSucc K * A)) (R.ofQ (invSucc K * Δ + invSucc K * Δ)) :=
    R.ofQ_eqv (Q.add_respects (Q.mul_respects (Q.eqv_refl _) hAbs) (Q.mul_respects (Q.eqv_refl _) hAbs))
  refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects hA' (R.eqv_refl _)))
    (R.eqv_refl _)) ?_
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc K * Δ)) (.mul (.mul (.mul
      (.const (mq (2 * elC c B') * Δ)) (.const (mq (2 * elC c B') * Δ))) (.const (mq (eB (2 * elC c B')))))
      (.const (mq B)))) (.mul (.const (invSucc K * Δ + invSucc K * Δ)) (.const (mq B)))) (.const 0))
    (e2 := .const (Δ * (invSucc K * mq (1 + 2 * B)) +
      Δ * Δ * mq (4 * elC c B' * elC c B' * eB (2 * elC c B') * B))) fun v => by
      simp only [RE.ev]; generalize elC c B' = C; generalize eB (2 * C) = E
      unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end

/-! ## The partition `t_k = a + min(k, N+1) Δ`, `Δ = (b − a)/(N+1)` -/

abbrev pΔ (a b : Q) (N : Nat) : Q := (b + -a) * invSucc N
abbrev ptk (a b : Q) (N k : Nat) : Q := a + mq (min k (N + 1)) * pΔ a b N

theorem pΔ_nonneg {a b : Q} (hab : Q.Le a b) (N : Nat) : Q.Le 0 (pΔ a b N) :=
  Q.mul_nonneg (Q.sub_nonneg' hab) (invSucc_nonneg N)

theorem pt_step {a b : Q} {N k : Nat} (hk : k ≤ N) : Q.Eqv (ptk a b N (k + 1) + -ptk a b N k) (pΔ a b N) := by
  unfold ptk; rw [Nat.min_eq_left (by omega : k + 1 ≤ N + 1), Nat.min_eq_left (by omega : k ≤ N + 1)]
  generalize pΔ a b N = d
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem pt_zero (a b : Q) (N : Nat) : Q.Eqv (ptk a b N 0) a := by
  unfold ptk; rw [Nat.min_eq_left (Nat.zero_le _)]
  generalize pΔ a b N = d
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem pt_last (a b : Q) (N : Nat) : Q.Eqv (ptk a b N (N + 1)) b := by
  unfold ptk pΔ; rw [Nat.min_self]
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
  first | iring | (push_cast; iring)

theorem pt_ge {a b : Q} (hab : Q.Le a b) (N k : Nat) : Q.Le a (ptk a b N k) :=
  le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (pΔ_nonneg hab N))

theorem pt_le {a b : Q} (hab : Q.Le a b) (N k : Nat) : Q.Le (ptk a b N k) b := by
  have hm : min k (N + 1) ≤ N + 1 := Nat.min_le_right _ _
  have hd := pΔ_nonneg hab N
  have h1 : Q.Le (mq (min k (N + 1)) * pΔ a b N) (mq (N + 1) * pΔ a b N) :=
    Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hd
      (ofInt_le (Int.ofNat_le.2 hm))) (Q.mul_comm _ _))
  refine Q.le_trans (Q.add_le_add (Q.le_refl a) h1) (Q.le_of_eqv ?_)
  unfold pΔ Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
  first | iring | (push_cast; iring)

theorem pt_abs {a b : Q} {M : Nat} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (N k : Nat) : Q.Le (Q.abs (ptk a b N k)) (mq M) :=
  R.ofQ_le_reflect (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (Q.abs (ptk a b N k)))
    (e2 := .abs (.const (ptk a b N k))) fun _ => Q.eqv_refl _) (R.abs_le_of_both
      (R.le_trans (R.ofQ_le (pt_le hab N k)) (R.le_trans (R.le_abs_self' _) (abs_ofQ_le hb)))
      (R.le_trans (R.neg_le_neg (R.ofQ_le (pt_ge hab N k))) (R.le_trans (R.le_trans (R.le_abs_self' _)
        (R.le_of_eqv (R.abs_neg_eqv _))) (abs_ofQ_le ha)))))

theorem pΔ_pos {a b : Q} (hab : Q.Lt a b) (N : Nat) : Q.Lt 0 (pΔ a b N) := by
  have h := pos_num_of_lt hab
  unfold pΔ Q.Lt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]
  change 0 < (b + -a).num at h
  push_cast; omega

theorem pt_succ {a b : Q} {N k : Nat} (hk : k ≤ N) :
    Q.Eqv (ptk a b N (k + 1)) (ptk a b N k + pΔ a b N) := by
  unfold ptk; rw [Nat.min_eq_left (by omega : k + 1 ≤ N + 1), Nat.min_eq_left (by omega : k ≤ N + 1)]
  generalize pΔ a b N = d
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem pt_lt {a b : Q} (hab : Q.Lt a b) {N k : Nat} (hk : k ≤ N) :
    Q.Lt (ptk a b N k) (ptk a b N (k + 1)) :=
  lt_of_lt_of_le (Q.lt_add_of_pos (pΔ_pos hab N)) (Q.le_of_eqv (Q.eqv_symm (pt_succ hk)))

theorem ptk_mono {a b : Q} (hab : Q.Le a b) (N : Nat) {k k' : Nat} (h : k ≤ k') :
    Q.Le (ptk a b N k) (ptk a b N k') :=
  Q.add_le_add (Q.le_refl a) (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
    (Q.mul_le_mul_left' (pΔ_nonneg hab N) (ofInt_le (Int.ofNat_le.2 (show min k (N + 1) ≤ min k' (N + 1) by omega))))
    (Q.mul_comm _ _)))

theorem el_step_alg (X P E G : Cx) : Eqv (X * P + -((X * E) * G)) (X * (P + -(E * G))) :=
  ⟨RE.eqv [X.re, X.im, P.re, P.im, E.re, E.im, G.re, G.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))) fun v => by qringc,
    RE.eqv [X.re, X.im, P.re, P.im, E.re, E.im, G.re, G.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))) (.mul (.var 1) (.add (.var 2) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))) fun v => by qringc⟩

theorem el_neg_alg (S I : Cx) : Eqv (-(S + I) + I) (-S) :=
  ⟨RE.eqv [S.re, S.im, I.re, I.im]
      (e1 := (.add (.neg (.add (.var 0) (.var 2))) (.var 2)))
      (e2 := (.neg (.var 0))) fun v => by qringc,
    RE.eqv [S.re, S.im, I.re, I.im]
      (e1 := (.add (.neg (.add (.var 1) (.var 3))) (.var 3)))
      (e2 := (.neg (.var 1))) fun v => by qringc⟩

section
variable {γ γ' : R → Cx} {M : Nat} {ωd ωg : Nat → Nat} {c B B' : Nat} {a b : Q}
  (hd : HasDerivI γ γ' a b ωd) (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
  (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (γ t)))
  (hB : ∀ t, R.Le (norm (γ t)) (R.ofQ (mq B))) (hB' : ∀ t, R.Le (norm (γ' t)) (R.ofQ (mq B')))
  (hgu : UCI (fun t => γ' t * inv (γ t) ⟨c, hlow t⟩) M ωg)
  (hge : ∀ x y, R.Eqv x y → Eqv (γ' x * inv (γ x) ⟨c, hlow x⟩) (γ' y * inv (γ y) ⟨c, hlow y⟩))
  (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))

/-- The `k`-th piece `∫_{t_k}^{t_{k+1}} γ'/γ`. -/
def piece (N k : Nat) : Cx :=
  intI _ hgu (pt_abs (Q.le_of_lt hab) ha hb N k) (pt_abs (Q.le_of_lt hab) ha hb N (k + 1))

include hge in
/-- **The pieces add up**: `Σ_{k ≤ n} ∫_{t_k}^{t_{k+1}} = ∫_{t_0}^{t_{n+1}}`. -/
theorem piece_sum (N : Nat) : ∀ n, n ≤ N →
    Eqv (esum (piece hlow hgu hab ha hb N) (n + 1))
      (intI _ hgu (pt_abs (Q.le_of_lt hab) ha hb N 0) (pt_abs (Q.le_of_lt hab) ha hb N (n + 1)))
  | 0, _ => eqv_trans (add_comm' _ _) (eqv_symm (cz_eqv _))
  | n + 1, hn => by
    have ih := piece_sum N n (by omega)
    have h0 : Q.Lt (ptk a b N 0) (ptk a b N (n + 1)) :=
      lt_of_lt_of_le (pt_lt hab (Nat.zero_le N)) (ptk_mono (Q.le_of_lt hab) N (by omega))
    have sp := intI_split hgu hge (pt_abs (Q.le_of_lt hab) ha hb N 0) (pt_abs (Q.le_of_lt hab) ha hb N (n + 1))
      (pt_abs (Q.le_of_lt hab) ha hb N (n + 2)) h0 (pt_lt hab hn)
    exact eqv_trans (add_respects ih (eqv_refl _)) (eqv_symm sp)


include hB' in
theorem pcB (N : Nat) {k : Nat} (hk : k ≤ N) :
    R.Le (norm (piece hlow hgu hab ha hb N k)) (R.ofQ (mq (2 * elC c B') * pΔ a b N)) := by
  have hI := intI_bound hgu (pt_abs (Q.le_of_lt hab) ha hb N k) (pt_abs (Q.le_of_lt hab) ha hb N (k + 1))
    (ofInt_nonneg (elC c B')) fun y _ => lg_bd hlow hB' y
  have e := pt_step (a := a) (b := b) hk
  have hA : Q.Eqv (Q.abs (ptk a b N (k + 1) - ptk a b N k)) (pΔ a b N) :=
    Q.eqv_trans (Q.abs_of_nonneg (Q.le_of_le_of_eqv (pΔ_nonneg (Q.le_of_lt hab) N) (Q.eqv_symm e))) e
  refine R.le_trans hI (R.le_of_eqv (R.ofQ_eqv (Q.eqv_trans (Q.add_respects (Q.mul_respects
    (Q.eqv_refl _) hA) (Q.mul_respects (Q.eqv_refl _) hA)) ?_)))
  generalize pΔ a b N = d
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

include hB' in
theorem pcS (N : Nat) : ∀ n, n ≤ N + 1 →
    R.Le (norm (esum (piece hlow hgu hab ha hb N) n)) (R.ofQ (mq n * (mq (2 * elC c B') * pΔ a b N)))
  | 0, _ => R.le_trans norm_zero_le' (R.ofQ_le (Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))
  | n + 1, hn => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (pcS N n (by omega))
      (pcB hlow hB' hgu hab ha hb N (by omega))) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_add' _ _))
        (R.ofQ_eqv (by generalize mq (2 * elC c B') * pΔ a b N = d
                       unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]
                       push_cast; iring_nf)))))

include ha hb in
theorem width_le (N : Nat) : Q.Le (mq (N + 1) * pΔ a b N) (mq (2 * M)) := by
  have e : Q.Eqv (mq (N + 1) * pΔ a b N) (b + -a) := by
    unfold pΔ Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
    first | iring | (push_cast; iring)
  refine Q.le_of_eqv_of_le (Q.eqv_symm e) (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (ofQ_sub _ _))
    (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) (abs_ofQ_le hb))
      (R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_ofQ_le ha))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq M))) (e2 := .const (mq (2 * M)))
        fun v => by qr2)))))


include hB' in
theorem psum_mq (N : Nat) {n : Nat} (hn : n ≤ N + 1) :
    R.Le (norm (esum (piece hlow hgu hab ha hb N) n)) (R.ofQ (mq (2 * elC c B' * (2 * M)))) := by
  have hX : Q.Le 0 (mq (2 * elC c B') * pΔ a b N) := Q.mul_nonneg (ofInt_nonneg _) (pΔ_nonneg (Q.le_of_lt hab) N)
  refine R.le_trans (pcS hlow hB' hgu hab ha hb N n hn) (R.ofQ_le (Q.le_trans (Q.le_of_eqv_of_le
    (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hX (ofInt_le (Int.ofNat_le.2 hn)))
      (Q.mul_comm _ _))) ?_))
  have w := width_le ha hb N
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv _ (mq (2 * elC c B') * (mq (N + 1) * pΔ a b N)) by
    generalize pΔ a b N = d; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))
    (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) w) (Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring))))

/-- `D_k = e^{−∫_{t_0}^{t_k} γ'/γ} γ(t_k)`. -/
def Dk (N n : Nat) : Cx :=
  exp (-(esum (piece hlow hgu hab ha hb N) n)) * γ (R.ofQ (ptk a b N n))

abbrev elE2 (c B B' : Nat) : Nat := 4 * elC c B' * elC c B' * eB (2 * elC c B') * B
abbrev elXB (c B' M : Nat) : Nat := 2 * eB (2 * elC c B' * (2 * M))

theorem D_core {S I P G : Cx} {XB : Nat} {L : R} (hX : R.Le (norm (exp (-(S + I)))) (R.ofQ (mq XB)))
    (hL : R.Le (norm (P + -(exp I * G))) L) :
    R.Le (norm (exp (-(S + I)) * P + -(exp (-S) * G))) (R.ofQ (mq XB) * L) := by
  have ee : Eqv (exp (-S)) (exp (-(S + I)) * exp I) :=
    eqv_trans (exp_respects (eqv_symm (el_neg_alg _ _))) (exp_add _ _)
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects
    (mul_respects ee (eqv_refl _)))) (el_step_alg _ _ _ _))) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hX hL (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))

include hd hγe hB hB' hge in
theorem D_step (hM : 1 ≤ M) (K N : Nat) {k : Nat} (hk : k ≤ N)
    (hΔd : Q.Le (pΔ a b N) (invSucc (ωd K))) (hΔg : Q.Le (pΔ a b N) (invSucc (ωg K)))
    (hΔ1 : Q.Le (pΔ a b N) 1) :
    R.Le (norm (Dk hlow hgu hab ha hb N (k + 1) + -Dk hlow hgu hab ha hb N k))
      (R.ofQ (mq (elXB c B' M)) * R.ofQ (pΔ a b N * (invSucc K * mq (1 + 2 * B)) +
        pΔ a b N * pΔ a b N * mq (elE2 c B B'))) := by
  have e := pt_step (a := a) (b := b) hk
  have ls := lstep hd hγe hlow hB hB' hgu hge hM K (pt_abs (Q.le_of_lt hab) ha hb N k)
    (pt_abs (Q.le_of_lt hab) ha hb N (k + 1)) (Q.le_of_lt (pt_lt hab hk)) (pt_ge (Q.le_of_lt hab) N k)
    (pt_le (Q.le_of_lt hab) N (k + 1)) (Q.le_of_eqv_of_le (Q.eqv_symm e) hΔd)
    (Q.le_of_eqv_of_le (Q.eqv_symm e) hΔg) (Q.le_of_eqv_of_le (Q.eqv_symm e) hΔ1)
  have hX := norm_exp_ball (bd_neg (psum_mq hlow hB' hgu hab ha hb N (n := k + 1) (by omega)))
  have ls' := R.le_trans ls (R.le_of_eqv (R.ofQ_eqv (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
    (Q.mul_respects (Q.mul_respects e e) (Q.eqv_refl _)))))
  exact D_core hX ls'



include hd hγe hB hB' hge in
theorem D_tele (hM : 1 ≤ M) (K N : Nat) (hΔd : Q.Le (pΔ a b N) (invSucc (ωd K)))
    (hΔg : Q.Le (pΔ a b N) (invSucc (ωg K))) (hΔ1 : Q.Le (pΔ a b N) 1) : ∀ n, n ≤ N + 1 →
    R.Le (norm (Dk hlow hgu hab ha hb N n + -Dk hlow hgu hab ha hb N 0))
      (R.ofQ (mq n * (mq (elXB c B' M) * (pΔ a b N * (invSucc K * mq (1 + 2 * B)) +
        pΔ a b N * pΔ a b N * mq (elE2 c B B')))))
  | 0, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))
  | n + 1, hn => by
    have ih := D_tele hM K N hΔd hΔg hΔ1 n (by omega)
    have st := D_step hd hγe hlow hB hB' hgu hge hab ha hb hM K N (k := n) (by omega) hΔd hΔg hΔ1
    refine R.le_of_eqv_of_le (norm_respects (tri_alg _ _ (Dk hlow hgu hab ha hb N n)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add st ih) (R.le_of_eqv ?_)))
    generalize pΔ a b N * (invSucc K * mq (1 + 2 * B)) + pΔ a b N * pΔ a b N * mq (elE2 c B B') = E
    refine R.eqv_trans (R.add_respects (RE.eqv [] (e1 := .mul (.const (mq (elXB c B' M))) (.const E))
      (e2 := .const (mq (elXB c B' M) * E)) fun _ => Q.eqv_refl _) (R.eqv_refl _))
      (R.eqv_trans (R.eqv_symm (ofQ_add' _ _)) (R.ofQ_eqv ?_))
    generalize mq (elXB c B' M) * E = F
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)


include ha hb in
theorem pΔ_small (N T : Nat) (h : 2 * M * (T + 1) ≤ N + 1) : Q.Le (pΔ a b N) (invSucc T) := by
  have w := width_le ha hb 0
  have e : Q.Eqv (mq (0 + 1) * pΔ a b 0) (b + -a) := by
    unfold pΔ Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
    first | iring | (push_cast; iring)
  have hw : Q.Le (b + -a) (mq (2 * M)) := Q.le_of_eqv_of_le e w
  refine Q.le_trans (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
    (Q.mul_le_mul_left' (invSucc_nonneg N) hw) (Q.mul_comm _ _))) (ofInt_mul_invSucc_le h)

/-- The index for accuracy `1/(K+1)`. -/
abbrev elN (M : Nat) (ωd ωg : Nat → Nat) (E2 K : Nat) : Nat := 2 * M * (ωd K + ωg K + E2 * (K + 1) + 1)

abbrev elCt (c B B' M : Nat) : Nat := elXB c B' M * (2 * M) * (2 + 2 * B)

include hd hγe hB hB' hge in
/-- `‖e^{−∫_a^b γ'/γ} γ(b) − γ(a)‖ ≤ C/(K+1)`. -/
theorem exp_ld_approx (hM : 1 ≤ M) (K : Nat) :
    R.Le (norm (Dk hlow hgu hab ha hb (elN M ωd ωg (elE2 c B B') K) (elN M ωd ωg (elE2 c B B') K + 1) +
      -Dk hlow hgu hab ha hb (elN M ωd ωg (elE2 c B B') K) 0))
      (R.ofQ (ofInt ((elCt c B B' M : Nat) : Int) * invSucc K)) := by
  generalize hN : elN M ωd ωg (elE2 c B B') K = N
  have hNd : 2 * M * (ωd K + 1) ≤ N + 1 := by
    rw [← hN]; unfold elN; have := Nat.mul_le_mul_left (2 * M) (show ωd K + 1 ≤ ωd K + ωg K +
      elE2 c B B' * (K + 1) + 1 by omega); omega
  have hNg : 2 * M * (ωg K + 1) ≤ N + 1 := by
    rw [← hN]; unfold elN; have := Nat.mul_le_mul_left (2 * M) (show ωg K + 1 ≤ ωd K + ωg K +
      elE2 c B B' * (K + 1) + 1 by omega); omega
  have hN1 : 2 * M * (0 + 1) ≤ N + 1 := by
    rw [← hN]; unfold elN; have := Nat.mul_le_mul_left (2 * M) (show 0 + 1 ≤ ωd K + ωg K +
      elE2 c B B' * (K + 1) + 1 by omega); omega
  have hNE : 2 * M * (elE2 c B B' * (K + 1) + 1) ≤ N + 1 := by
    rw [← hN]; unfold elN; have := Nat.mul_le_mul_left (2 * M) (show elE2 c B B' * (K + 1) + 1 ≤ ωd K + ωg K +
      elE2 c B B' * (K + 1) + 1 by omega); omega
  have hΔd := pΔ_small ha hb N _ hNd
  have hΔg := pΔ_small ha hb N _ hNg
  have hΔ1 : Q.Le (pΔ a b N) 1 := Q.le_trans (pΔ_small ha hb N 0 hN1) (Q.le_of_eqv (by unfold Q.Eqv invSucc; decide))
  have hΔE : Q.Le (pΔ a b N * mq (elE2 c B B')) (invSucc K) :=
    Q.le_trans (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.mul_le_mul_left' (ofInt_nonneg _)
      (pΔ_small ha hb N _ hNE))) (qsmall _ K)
  have t := D_tele hd hγe hlow hB hB' hgu hge hab ha hb hM K N hΔd hΔg hΔ1 (N + 1) (Nat.le_refl _)
  refine R.le_trans t (R.ofQ_le ?_)
  have w := width_le ha hb N
  have hΔ0 := pΔ_nonneg (Q.le_of_lt hab) N
  generalize pΔ a b N = Δ at w hΔ0 hΔE ⊢
  have hX0 : Q.Le 0 (mq (N + 1) * Δ) := Q.mul_nonneg (ofInt_nonneg _) hΔ0
  generalize hX : mq (N + 1) * Δ = X at w hX0
  have e : Q.Eqv (mq (N + 1) * (mq (elXB c B' M) * (Δ * (invSucc K * mq (1 + 2 * B)) +
      Δ * Δ * mq (elE2 c B B')))) (mq (elXB c B' M) * (X * (invSucc K * mq (1 + 2 * B) +
        Δ * mq (elE2 c B B')))) := by
    rw [← hX]; generalize elXB c B' M = XB; generalize elE2 c B B' = E2
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)
  have he1 : Q.Le 0 (invSucc K * mq (1 + 2 * B) + invSucc K) :=
    add_nonneg (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _)
  have sa := Q.add_le_add (Q.le_refl (invSucc K * mq (1 + 2 * B))) hΔE
  have sb := Q.mul_le_mul_left' hX0 sa
  have sc : Q.Le (X * (invSucc K * mq (1 + 2 * B) + invSucc K))
      (mq (2 * M) * (invSucc K * mq (1 + 2 * B) + invSucc K)) :=
    Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' he1 w) (Q.mul_comm _ _))
  have sd := Q.mul_le_mul_left' (ofInt_nonneg (elXB c B' M)) (Q.le_trans (Q.le_of_le_of_eqv sb
    (Q.mul_respects (Q.eqv_refl _) (Q.add_respects (Q.eqv_refl _) (Q.eqv_refl _)))) sc)
  refine Q.le_of_eqv_of_le (Q.eqv_symm e) (Q.le_trans sd (Q.le_of_eqv ?_))
  unfold elCt; generalize elXB c B' M = XB
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)


include hγe hge in
theorem D_last (N : Nat) :
    Eqv (Dk hlow hgu hab ha hb N (N + 1)) (exp (-(intI _ hgu ha hb)) * γ (R.ofQ b)) :=
  mul_respects (exp_respects (neg_respects (eqv_trans (piece_sum hlow hgu hge hab ha hb N N (Nat.le_refl _))
    (intI_endpoints hgu hgu hge (pt_zero a b N) (pt_last a b N) _ _ ha hb))))
    (hγe _ _ (R.ofQ_eqv (pt_last a b N)))

include hγe in
theorem D_first (N : Nat) : Eqv (Dk hlow hgu hab ha hb N 0) (γ (R.ofQ a)) :=
  eqv_trans (mul_respects (eqv_trans (exp_respects neg_zero_eqv) exp_zero) (hγe _ _ (R.ofQ_eqv (pt_zero a b N))))
    (one_mul_eqv' _)

include hd hγe hB hB' hge hab in
/-- **`e^{∫_a^b γ'/γ} γ(a) = γ(b)`** for a path with a uniform derivative, bounded away from `0`. -/
theorem exp_logderiv (hM : 1 ≤ M) : Eqv (exp (intI _ hgu ha hb) * γ (R.ofQ a)) (γ (R.ofQ b)) := by
  have h : Eqv (exp (-(intI _ hgu ha hb)) * γ (R.ofQ b)) (γ (R.ofQ a)) :=
    eqv_of_norm_sub (R.le_of_le_add_small (c := elCt c B B' M) fun K => by
      have t := exp_ld_approx hd hγe hlow hB hB' hgu hge hab ha hb hM K
      refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (D_last hγe hlow hgu hge hab ha hb _))
        (neg_respects (eqv_symm (D_first hγe hlow hgu hab ha hb _))))) (R.le_trans t (R.le_of_eqv ?_))
      exact RE.eqv [] (e1 := .const (ofInt ((elCt c B B' M : Nat) : Int) * invSucc K))
        (e2 := .add (.const 0) (.const (ofInt ((elCt c B B' M : Nat) : Int) * invSucc K))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm h)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_respects (exp_mul_exp_neg' _) (eqv_refl _)) (one_mul_eqv' _)))

end

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxKdec -- **D17 (Selberg): the kernel split into its pieces**.

  On the line `u = x − θ + iy`, `H(u) = ½e^{−u/4} − e^{u/4}ψ_T(u)` and `ψ_T = Σ_{n≤N₁} + tail`, so
  **`K = K₁ − (K₂ + K₃)`** (`Cx.Kmol_dec`): `K₁ = ½Σc e^{−u/4}` (the `φ(1)φ(0)` part), `K₂ = Σ_p g_p` (the truncated
  θ-parts of W514), `K₃` the θ-tails.  Then `|K|² ≤ 3(|K₁|² + |K₂|² + |K₃|²)` (`Cx.sq3_le`, pointwise in `Re(z z̄)`),
  `‖K₁(x)‖ ≤ Σ|c|e^{θ/4}·e^{−x/4}` (`Cx.K1_bd`) and, on the box, `‖K₃(x)‖ ≤ Σ|c|·2e^{(x−θ)/4}(K+1)/(N₁+1)`
  (`Cx.K3_bd`): the tail is made negligible by `N₁`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQuadS
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem hline_alg (c : R) (h E1 E2 P D : Cx) :
    Eqv (ofR c * (h * E1 + -(E2 * P))) (ofR c * (h * E1) + -(ofR c * (E2 * D) + ofR c * (E2 * (P + -D)))) :=
  ⟨RE.eqv [c, (h).re, (h).im, (E1).re, (E1).im, (E2).re, (E2).im, (P).re, (P).im, (D).re, (D).im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 4)))) (.neg (.add (.mul (.var 5) (.var 7)) (.neg (.mul (.var 6) (.var 8))))))) (.neg (.mul (.const 0) (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 3))) (.neg (.add (.mul (.var 5) (.var 8)) (.mul (.var 6) (.var 7)))))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 4))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 3)))))) (.neg (.add (.add (.mul (.var 0) (.add (.mul (.var 5) (.var 9)) (.neg (.mul (.var 6) (.var 10))))) (.neg (.mul (.const 0) (.add (.mul (.var 5) (.var 10)) (.mul (.var 6) (.var 9)))))) (.add (.mul (.var 0) (.add (.mul (.var 5) (.add (.var 7) (.neg (.var 9)))) (.neg (.mul (.var 6) (.add (.var 8) (.neg (.var 10))))))) (.neg (.mul (.const 0) (.add (.mul (.var 5) (.add (.var 8) (.neg (.var 10)))) (.mul (.var 6) (.add (.var 7) (.neg (.var 9)))))))))))) fun _ => by simp only [RE.ev]; qeqA,
    RE.eqv [c, (h).re, (h).im, (E1).re, (E1).im, (E2).re, (E2).im, (P).re, (P).im, (D).re, (D).im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 3))) (.neg (.add (.mul (.var 5) (.var 8)) (.mul (.var 6) (.var 7)))))) (.mul (.const 0) (.add (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 4)))) (.neg (.add (.mul (.var 5) (.var 7)) (.neg (.mul (.var 6) (.var 8)))))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 3)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 4)))))) (.neg (.add (.add (.mul (.var 0) (.add (.mul (.var 5) (.var 10)) (.mul (.var 6) (.var 9)))) (.mul (.const 0) (.add (.mul (.var 5) (.var 9)) (.neg (.mul (.var 6) (.var 10)))))) (.add (.mul (.var 0) (.add (.mul (.var 5) (.add (.var 8) (.neg (.var 10)))) (.mul (.var 6) (.add (.var 7) (.neg (.var 9)))))) (.mul (.const 0) (.add (.mul (.var 5) (.add (.var 7) (.neg (.var 9)))) (.neg (.mul (.var 6) (.add (.var 8) (.neg (.var 10)))))))))))) fun _ => by simp only [RE.ev]; qeqA⟩

theorem sum_dec3 (X Y Z : Nat → Nat → Cx) (N : Nat) :
    Eqv (dsum (fun a => dsum (fun b => X a b + -(Y a b + Z a b)) N) N)
      (dsum (fun a => dsum (fun b => X a b) N) N + -(dsum (fun a => dsum (fun b => Y a b) N) N +
        dsum (fun a => dsum (fun b => Z a b) N) N)) := by
  refine eqv_trans (dsum_congr_le N fun a _ => eqv_trans (dsum_add' _ _ N) (add_respects (eqv_refl _)
    (eqv_trans (dsum_neg' _ N) (neg_respects (dsum_add' _ _ N))))) ?_
  refine eqv_trans (dsum_add' _ _ N) (add_respects (eqv_refl _) ?_)
  exact eqv_trans (dsum_congr_le N fun a _ => eqv_refl _) (eqv_trans (dsum_neg' _ N) (neg_respects (dsum_add' _ _ N)))

section Kdec
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (yq : Q) (c θ : Nat → Nat → R) (N N1 : Nat)

/-- `K₁ = ½Σc e^{−u/4}`. -/
abbrev K1f (x : R) : Cx :=
  dsum (fun a => dsum (fun b => ofR (c a b) * (ofR (R.ofQ (invSucc 1)) * eq4 (-⟨x + -θ a b, R.ofQ yq⟩))) N) N

/-- `K₂ = Σ_p g_p`, the truncated θ-parts. -/
abbrev K2N (x : R) : Cx := dsum (fun a => dsum (fun b => gTr (c a b) (θ a b) (R.ofQ yq) N1 x) N) N

/-- `K₃`, the θ-tails. -/
abbrev K3T (x : R) : Cx :=
  dsum (fun a => dsum (fun b => ofR (c a b) * (eq4 ⟨x + -θ a b, R.ofQ yq⟩ * (psiT A hy0 hcos ⟨x + -θ a b, R.ofQ yq⟩ +
    -dsum (fun n => tmC n ⟨x + -θ a b, R.ofQ yq⟩) N1))) N) N

theorem gTr_eq (cc θθ y : R) (x : R) :
    Eqv (gTr cc θθ y N1 x) (ofR cc * (eq4 ⟨x + -θθ, y⟩ * dsum (fun n => tmC n ⟨x + -θθ, y⟩) N1)) :=
  eqv_trans (dsum_cmul _ _ N1) (mul_respects (eqv_refl _) (dsum_cmul _ _ N1))

/-- **`K = K₁ − (K₂ + K₃)`.** -/
theorem Kmol_dec (x : R) :
    Eqv (Kmol A hy0 hcos yq c θ N x) (K1f yq c θ N x + -(K2N yq c θ N N1 x + K3T A hy0 hcos yq c θ N N1 x)) := by
  refine eqv_trans (dsum_congr_le N fun a _ => dsum_congr_le N fun b _ => ?_) (sum_dec3 _ _ _ N)
  exact eqv_trans (hline_alg (c a b) _ _ _ _ (dsum (fun n => tmC n ⟨x + -θ a b, R.ofQ yq⟩) N1))
    (add_respects (eqv_refl _) (neg_respects (add_respects (eqv_symm (gTr_eq N1 _ _ _ x)) (eqv_refl _))))

/-- **`‖K₁(x)‖ ≤ Σ|c|e^{θ/4}·e^{−x/4}`.** -/
theorem K1_bd (x : R) :
    R.Le (norm (K1f yq c θ N x))
      (R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * R.exp (R.ofQ (invSucc 3) * θ a b)) N) N * R.exp (-(R.ofQ (invSucc 3) * x))) := by
  refine R.le_trans (norm_dsum_le _ N) (R.le_trans (R.sumR_le fun a _ => R.le_trans (norm_dsum_le _ N) (R.sumR_le
    (c := fun b => R.abs (c a b) * R.exp (R.ofQ (invSucc 3) * θ a b) * R.exp (-(R.ofQ (invSucc 3) * x))) fun b _ => ?_))
    (R.le_trans (R.sumR_le fun a _ => R.le_of_eqv (sumR_mulR _ _ N)) (R.le_of_eqv (sumR_mulR _ _ N))))
  have he := eq4_norm_le (-(⟨x + -θ a b, R.ofQ yq⟩ : Cx))
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (norm_ofR_mul _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _))))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) he)) (R.le_of_eqv ?_)
  have e2 : R.Eqv (R.exp (R.ofQ (invSucc 3) * (-(⟨x + -θ a b, R.ofQ yq⟩ : Cx)).re))
      (R.exp (R.ofQ (invSucc 3) * θ a b) * R.exp (-(R.ofQ (invSucc 3) * x))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [x, θ a b] (e1 := .mul (.const (invSucc 3)) (.neg (.add (.var 0) (.neg (.var 1)))))
      (e2 := .add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.const (invSucc 3)) (.var 0)))) fun _ => by simp only [RE.ev]; qeqA))
      (R.exp_add _ _)
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) e2))) ?_
  exact RE.eqv [R.abs (c a b), R.exp (R.ofQ (invSucc 3) * θ a b), R.exp (-(R.ofQ (invSucc 3) * x))]
    (e1 := .mul (.var 0) (.mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA

include hy0 hcos in
/-- **On the box, `‖K₃(x)‖ ≤ Σ|c|·2e^{(x−θ)/4}·(K+1)/(N₁+1)`** (`K = bK A C₀`). -/
theorem K3_bd (x : R) (hbox : ∀ a b, a ≤ N → b ≤ N → sBox A y0 ⟨x + -θ a b, R.ofQ yq⟩) :
    R.Le (norm (K3T A hy0 hcos yq c θ N N1 x))
      (R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * (x + -θ a b)))) N) N *
        (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1))) := by
  refine R.le_trans (norm_dsum_le _ N) (R.le_trans (R.sumR_le fun a ha => R.le_trans (norm_dsum_le _ N) (R.sumR_le
    (c := fun b => R.abs (c a b) * (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * (x + -θ a b))) *
      (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1))) fun b hb => ?_))
    (R.le_trans (R.sumR_le fun a _ => R.le_of_eqv (sumR_mulR _ _ N)) (R.le_of_eqv (sumR_mulR _ _ N))))
  have hu := hbox a b ha hb
  have hD := tmC_dbound (sbox_hk A hcos) hu
  have ht := dLim_tail_real hD (R.ofQ_le (ofInt_nonneg _)) hD N1
  have hp := psiT_eq A hy0 hcos hu
  have hT : R.Le (norm (psiT A hy0 hcos ⟨x + -θ a b, R.ofQ yq⟩ + -dsum (fun n => tmC n ⟨x + -θ a b, R.ofQ yq⟩) N1))
      (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1)) := by
    refine R.le_of_eqv_of_le (norm_respects (add_respects hp (eqv_refl _))) (R.le_trans ht (R.le_of_eqv (R.mul_respects (R.eqv_refl _) ?_)))
    refine R.eqv_trans (RE.eqv [R.rpowNeg (R.ofQ (invSucc 0)) N1] (e1 := .mul (.const (mq (0 + 1))) (.var 0)) (e2 := .var 0)
      fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring) ?_
    exact R.eqv_trans (R.exp_respects (RE.eqv [R.lnat N1] (e1 := .neg (.mul (.const (invSucc 0)) (.var 0))) (e2 := .neg (.var 0))
      fun _ => by simp only [RE.ev]; qeqA)) (exp_neg_lnat N1)
  have he := eq4_norm_le (⟨x + -θ a b, R.ofQ yq⟩ : Cx)
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 he hT (R.mul_nonneg (mq_nn 2) (R.exp_nonneg _)) (norm_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [R.abs (c a b), R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * (x + -θ a b)), R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA

end Kdec

/-- **`|a − (b + c)|² ≤ 3(|a|² + |b|² + |c|²)`** in `Re(z z̄)`. -/
theorem sq3_le (a b c : Cx) :
    R.Le ((a + -(b + c)) * conj (a + -(b + c))).re
      (R.ofQ (mq 3) * ((a * conj a).re + (b * conj b).re + (c * conj c).re)) := by
  refine R.le_of_eqv_of_le (mulconj_re _) (R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.add_respects (R.eqv_symm (mulconj_re a)) (R.eqv_symm (mulconj_re b))) (R.eqv_symm (mulconj_re c))))))
  have s1 := R.add_nonneg' (R.add_nonneg' (R.mul_self_nonneg (a.re + b.re)) (R.mul_self_nonneg (a.re + c.re)))
    (R.mul_self_nonneg (b.re + -c.re))
  have s2 := R.add_nonneg' (R.add_nonneg' (R.mul_self_nonneg (a.im + b.im)) (R.mul_self_nonneg (a.im + c.im)))
    (R.mul_self_nonneg (b.im + -c.im))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl ((a + -(b + c)).re * (a + -(b + c)).re +
    (a + -(b + c)).im * (a + -(b + c)).im)) (R.add_nonneg' s1 s2)) (R.le_of_eqv ?_))
  · exact RE.eqv [(a + -(b + c)).re * (a + -(b + c)).re + (a + -(b + c)).im * (a + -(b + c)).im] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA
  · show R.Eqv ((a.re + -(b.re + c.re)) * (a.re + -(b.re + c.re)) + (a.im + -(b.im + c.im)) * (a.im + -(b.im + c.im)) + _) _
    exact RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
      (e1 := .add (.add (.mul (.add (.var 0) (.neg (.add (.var 2) (.var 4)))) (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
          (.mul (.add (.var 1) (.neg (.add (.var 3) (.var 5)))) (.add (.var 1) (.neg (.add (.var 3) (.var 5))))))
        (.add (.add (.add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))) (.mul (.add (.var 0) (.var 4)) (.add (.var 0) (.var 4))))
          (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))))
          (.add (.add (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))) (.mul (.add (.var 1) (.var 5)) (.add (.var 1) (.var 5))))
          (.mul (.add (.var 3) (.neg (.var 5))) (.add (.var 3) (.neg (.var 5)))))))
      (e2 := .mul (.const (mq 3)) (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5)))))
      fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive

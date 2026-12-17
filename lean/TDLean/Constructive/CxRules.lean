/-
  TDLean.Constructive.CxRules -- the product and chain rules for complex derivatives.

  The proofs are those of `DerivRules` with `‖·‖` for `|·|` and `‖z w‖ ≤ ‖z‖ ‖w‖`; the error
  constants are the same rational inequalities (`prod_K_le`, `comp_K_le`).

  * **`(F₁ F₂)' = G₁ F₂ + F₁ G₂`**: the remainder is
    `F₁(z+h) D₂ + F₂(z) D₁ + G₂(z) (F₁(z+h) − F₁ z) h`;
  * **`(F ∘ K)' = (G ∘ K) · G_K`**: with `η = K(z+h) − K z`, the remainder is
    `D_F(K z, η) + G(K z) D_K`, and `‖η‖ ≤ (1/(k₂+1) + B) ‖h‖`.

  The componentwise identities were generated (real and imaginary parts as `RE` expressions).
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem prod_rem_eqv (a b c d g1 g2 h : Cx) :
    Eqv (a * b + -(c * d) + -((g1 * d + c * g2) * h))
      (a * (b + -d + -(g2 * h)) + d * (a + -c + -(g1 * h)) + g2 * ((a + -c) * h)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im, g1.re, g1.im, g2.re, g2.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add
      (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.add (.mul (.add (.add
      (.mul (.var 8) (.var 6)) (.neg (.mul (.var 9) (.var 7)))) (.add (.mul (.var 4) (.var 10))
      (.neg (.mul (.var 5) (.var 11))))) (.var 12)) (.neg (.mul (.add (.add (.mul (.var 8) (.var
      7)) (.mul (.var 9) (.var 6))) (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10))))
      (.var 13)))))))
    (e2 := (.add (.add (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 6))) (.neg (.add
      (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))) (.neg (.mul (.var 1) (.add
      (.add (.var 3) (.neg (.var 7))) (.neg (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var
      12)))))))) (.add (.mul (.var 6) (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.mul
      (.var 8) (.var 12)) (.neg (.mul (.var 9) (.var 13))))))) (.neg (.mul (.var 7) (.add (.add
      (.var 1) (.neg (.var 5))) (.neg (.add (.mul (.var 8) (.var 13)) (.mul (.var 9) (.var
      12))))))))) (.add (.mul (.var 10) (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 12))
      (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 13))))) (.neg (.mul (.var 11) (.add (.mul
      (.add (.var 0) (.neg (.var 4))) (.var 13)) (.mul (.add (.var 1) (.neg (.var 5))) (.var
      12))))))))
    fun v => by qring,
  RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im, g1.re, g1.im, g2.re, g2.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul
      (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.neg (.add (.mul (.add (.add (.mul (.var 8)
      (.var 6)) (.neg (.mul (.var 9) (.var 7)))) (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var
      5) (.var 11))))) (.var 13)) (.mul (.add (.add (.mul (.var 8) (.var 7)) (.mul (.var 9) (.var
      6))) (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10)))) (.var 12))))))
    (e2 := (.add (.add (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 7))) (.neg (.add
      (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12)))))) (.mul (.var 1) (.add (.add (.var
      2) (.neg (.var 6))) (.neg (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var
      13)))))))) (.add (.mul (.var 6) (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.mul
      (.var 8) (.var 13)) (.mul (.var 9) (.var 12)))))) (.mul (.var 7) (.add (.add (.var 0) (.neg
      (.var 4))) (.neg (.add (.mul (.var 8) (.var 12)) (.neg (.mul (.var 9) (.var 13)))))))))
      (.add (.mul (.var 10) (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 13)) (.mul (.add
      (.var 1) (.neg (.var 5))) (.var 12)))) (.mul (.var 11) (.add (.mul (.add (.var 0) (.neg
      (.var 4))) (.var 12)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 13))))))))
    fun v => by qring⟩

theorem diff_eqv (a c g h : Cx) : Eqv (a + -c) ((a + -c + -(g * h)) + g * h) :=
  ⟨RE.eqv [a.re, a.im, c.re, c.im, g.re, g.im, h.re, h.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg
      (.mul (.var 5) (.var 7)))))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var
      7))))))
    fun v => by qring,
  RE.eqv [a.re, a.im, c.re, c.im, g.re, g.im, h.re, h.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul
      (.var 5) (.var 6))))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))
    fun v => by qring⟩

theorem chain_rem_eqv (fe fk gy kzh kz gkz h : Cx) :
    Eqv (fe + -fk + -((gy * gkz) * h))
      ((fe + -fk + -(gy * (kzh + -kz))) + gy * ((kzh + -kz) + -(gkz * h))) :=
  ⟨RE.eqv [fe.re, fe.im, fk.re, fk.im, gy.re, gy.im, kzh.re, kzh.im, kz.re, kz.im, gkz.re,
      gkz.im, h.re, h.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.add (.mul (.var 4) (.var 10))
      (.neg (.mul (.var 5) (.var 11)))) (.var 12)) (.neg (.mul (.add (.mul (.var 4) (.var 11))
      (.mul (.var 5) (.var 10))) (.var 13)))))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.add (.var 6)
      (.neg (.var 8)))) (.neg (.mul (.var 5) (.add (.var 7) (.neg (.var 9)))))))) (.add (.mul
      (.var 4) (.add (.add (.var 6) (.neg (.var 8))) (.neg (.add (.mul (.var 10) (.var 12)) (.neg
      (.mul (.var 11) (.var 13))))))) (.neg (.mul (.var 5) (.add (.add (.var 7) (.neg (.var 9)))
      (.neg (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))))))))))
    fun v => by qring,
  RE.eqv [fe.re, fe.im, fk.re, fk.im, gy.re, gy.im, kzh.re, kzh.im, kz.re, kz.im, gkz.re,
      gkz.im, h.re, h.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.add (.mul (.var 4) (.var 10))
      (.neg (.mul (.var 5) (.var 11)))) (.var 13)) (.mul (.add (.mul (.var 4) (.var 11)) (.mul
      (.var 5) (.var 10))) (.var 12))))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.add (.var 7)
      (.neg (.var 9)))) (.mul (.var 5) (.add (.var 6) (.neg (.var 8))))))) (.add (.mul (.var 4)
      (.add (.add (.var 7) (.neg (.var 9))) (.neg (.add (.mul (.var 10) (.var 13)) (.mul (.var 11)
      (.var 12)))))) (.mul (.var 5) (.add (.add (.var 6) (.neg (.var 8))) (.neg (.add (.mul (.var
      10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))))))
    fun v => by qring⟩

theorem shift_eqv (kzh kz : Cx) : Eqv kzh (kz + (kzh + -kz)) :=
  ⟨RE.eqv [kzh.re, kzh.im, kz.re, kz.im]
    (e1 := (.var 0))
    (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
    fun v => by qring,
  RE.eqv [kzh.re, kzh.im, kz.re, kz.im]
    (e1 := (.var 1))
    (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
    fun v => by qring⟩

theorem mul_comm' (x y : Cx) : Eqv (x * y) (y * x) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im]
    (e1 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
    (e2 := (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))
    fun v => by qring,
  RE.eqv [x.re, x.im, y.re, y.im]
    (e1 := (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
    (e2 := (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))
    fun v => by qring⟩

/-- `‖u v‖ ≤ c ‖v‖` from `‖u‖ ≤ c`. -/
theorem norm_mul_le_of {u v : Cx} {c : Q} (hu : R.Le (norm u) (R.ofQ c)) :
    R.Le (norm (u * v)) (R.ofQ c * norm v) :=
  R.le_trans (norm_mul_le u v) (R.mul_le_mul_nonneg hu (norm_nonneg v))

/-! ## The product rule -/

/-- **The product rule**: `(F₁ F₂)' = G₁ F₂ + F₁ G₂`, for `F₁` (on `z + h`), `F₂`, `G₁`, `G₂`
  bounded by `B`, with the modulus of `R.HasDerivOnR.mul`. -/
theorem HasDerivOn.mul {F1 G1 F2 G2 : Cx → Cx} {M B : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : HasDerivOn F1 G1 M ω1) (h2 : HasDerivOn F2 G2 M ω2)
    (hF1 : ∀ z h, R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm h) (R.ofQ (mq M)) →
      R.Le (norm (F1 (z + h))) (R.ofQ (mq B)))
    (hF2 : ∀ z, R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm (F2 z)) (R.ofQ (mq B)))
    (hG1 : ∀ z, R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm (G1 z)) (R.ofQ (mq B)))
    (hG2 : ∀ z, R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm (G2 z)) (R.ofQ (mq B))) :
    HasDerivOn (fun z => F1 z * F2 z) (fun z => G1 z * F2 z + F1 z * G2 z) M
      (fun k => ω1 (B * (2 * (2 * k + 1) + 1 + 1)) + ω2 (B * (2 * (2 * k + 1) + 1 + 1)) +
        B * (B + 1) * (2 * k + 1 + 1)) := by
  intro k z h hz hh hs
  have D1 := h1 _ z h hz hh (norm_small_mono hs (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)))
  have D2 := h2 _ z h hz hh (norm_small_mono hs (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_add_right _ _)))
  have hw := norm_small_mono hs (Nat.le_add_left (B * (B + 1) * (2 * k + 1 + 1)) _)
  have hn := norm_nonneg h
  have P1 := R.le_trans (norm_mul_le_of (hF1 z h hz hh)) (R.mul_le_mul_ofQ (ofInt_nonneg _) D2)
  have P2 := R.le_trans (norm_mul_le_of (hF2 z hz)) (R.mul_le_mul_ofQ (ofInt_nonneg _) D1)
  have Q1 := R.le_of_eqv_of_le (norm_respects (diff_eqv (F1 (z + h)) (F1 z) (G1 z) h))
    (R.le_trans (norm_add_le _ _) (R.add_le_add D1 (norm_mul_le_of (hG1 z hz))))
  have Q2 := R.le_of_eqv_of_le (norm_respects (mul_comm' _ h))
    (R.le_trans (norm_mul_le_of hw) (R.mul_le_mul_ofQ (invSucc_nonneg _) Q1))
  have P3 := R.le_trans (norm_mul_le_of (hG2 z hz)) (R.mul_le_mul_ofQ (ofInt_nonneg _) Q2)
  refine R.le_of_eqv_of_le (norm_respects (prod_rem_eqv _ _ _ _ _ _ _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_add_le _ _) (R.le_refl _))
      (R.le_trans (R.add_le_add (R.add_le_add P1 P2) P3) ?_)))
  generalize norm h = n at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.add (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 +
        1)))) (.var 0)))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.var 0))))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.var 0))
          (.mul (.const (mq B)) (.var 0))))))
    (e2 := .mul (.const ((mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1)) +
        mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) +
      mq B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) *
        (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + mq B)))) (.var 0)) fun v => by qring))
    (R.mul_le_mul_nonneg (R.ofQ_le (prod_K_le B k)) hn)

/-! ## The chain rule -/

/-- **The chain rule**: `(F ∘ K)' = (G ∘ K) · G_K`, for `F` respecting equality, `K` mapping
  `‖z‖ ≤ M` into `‖w‖ ≤ M_F`, and `G`, `G_K` bounded by `B`, with the modulus of
  `R.HasDerivOnR.comp`. -/
theorem HasDerivOn.comp {F G K GK : Cx → Cx} {M MF B : Nat} {ωF ωK : Nat → Nat}
    (hF : HasDerivOn F G MF ωF) (hK : HasDerivOn K GK M ωK)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hKb : ∀ z, R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm (K z)) (R.ofQ (mq MF)))
    (hGb : ∀ y, R.Le (norm y) (R.ofQ (mq MF)) → R.Le (norm (G y)) (R.ofQ (mq B)))
    (hGK : ∀ z, R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm (GK z)) (R.ofQ (mq B)))
    (hMF : 1 ≤ MF) :
    HasDerivOn (fun z => F (K z)) (fun z => G (K z) * GK z) M
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k z h hz hh hs
  have hB := ofInt_nonneg B
  have DK := hK _ z h hz hh (norm_small_mono hs (Nat.le_add_right _ _))
  have hw := norm_small_mono hs (Nat.le_add_left ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) _)
  have hn := norm_nonneg h
  -- `η = K(z+h) − K z` is small
  have hη1 := R.le_of_eqv_of_le (norm_respects (diff_eqv (K (z + h)) (K z) (GK z) h))
    (R.le_trans (norm_add_le _ _) (R.add_le_add DK (norm_mul_le_of (hGK z hz))))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + mq B) := add_nonneg (invSucc_nonneg _) hB
  have hη2 : R.Le (norm (K (z + h) + -K z))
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
  have hηM := R.le_trans hηs (R.ofQ_le (Q.le_trans (invSucc_le_one _)
    (ofInt_le (Int.ofNat_le.2 hMF))))
  -- the remainder of `F` at `K z` with increment `η`
  have hy := hKb z hz
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) (K z) (K (z + h) + -K z) hy hηM hηs
  have e1 := add_respects (add_respects (hFe (shift_eqv (K (z + h)) (K z)))
    (eqv_refl (-F (K z)))) (eqv_refl (-((G (K z) * GK z) * h)))
  have P1 := R.le_trans DF (R.mul_le_mul_ofQ (invSucc_nonneg _) hη1)
  have P2 := R.le_trans (norm_mul_le_of (hGb _ hy)) (R.mul_le_mul_ofQ hB DK)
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

/-! ## An example: `exp (c z)` -/

theorem norm_ofR_one : R.Eqv (norm (ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.eqv_trans (norm_ofR _) (RE.eqv [] (e1 := .abs (.const 1)) (e2 := .const 1) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide)

/-- **`(exp (c z))' = exp (c z) · c`** on `‖z‖ ≤ M`, for `‖c‖ ≤ B_c` (the chain rule). -/
theorem exp_mul_hasDeriv {M Bc : Nat} (c : Cx) (hc : R.Le (norm c) (R.ofQ (mq Bc))) :
    ∃ ω, HasDerivOn (fun z => exp (c * z)) (fun z => exp (c * z) * (c * ofR (R.ofQ 1))) M ω := by
  have hK := HasDerivOn.const_mul (M := M) c hc (HasDerivOn.id M (fun _ => 0))
  have hKb : ∀ z, R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm (c * z)) (R.ofQ (mq (Bc * M + 1))) :=
    fun z hz => R.le_trans (norm_mul_le_of hc) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hz)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq Bc)) (.const (mq M)))
        (e2 := .const (mq (Bc * M))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
            Int.natCast_mul]; first | iring | (push_cast; iring))) (R.le_mq_up (R.le_refl _) (Nat.le_succ _))))
  exact ⟨_, HasDerivOn.comp (B := cxB (Bc * M + 1) + Bc) (Cx.exp_hasDeriv (Bc * M + 1)) hK
    (fun h => exp_respects h) hKb
    (fun y hy => R.le_mq_up (norm_exp_le hy) (Nat.le_add_right _ _))
    (fun _ _ => R.le_mq_up (R.le_trans (norm_mul_le_of hc) (R.le_of_le_of_eqv
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_of_eqv norm_ofR_one)) (RE.eqv []
        (e1 := .mul (.const (mq Bc)) (.const 1)) (e2 := .const (mq Bc)) fun v => by
          simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) (one_mul' _))))
      (Nat.le_add_left _ _)) (by omega)⟩

end Cx

end TDLean.Constructive

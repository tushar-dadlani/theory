/-
  TDLean.Constructive.CxUC -- a calculus of uniform continuity on `[−1, 1]`, constant integrals,
  and `∮ c dw = 0`.

  * **Uniform continuity, with moduli as data** (`Cx.UC01`): constants, sums, negatives, products
    of bounded functions (`Cx.uc_mul`), composition of a uniformly continuous `F` on a set `D`
    with a path that is Lipschitz at small scales (`Cx.uc_comp`), and inverses of paths apart from
    `0` with a uniform rate (`Cx.uc_inv`, from `1/a − 1/b = (b − a)/(ab)`).
  * **`∫₀¹ c = c`** (`Cx.int01_const`) and **`∮ c dw = 0`** (`Cx.circ_const_zero`), the latter as
    `∮ (c z)' = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCircle
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem iv_alg (ia ib a b : Cx) :
    Eqv (ia + -ib) ((ia * ib) * (b + -a) + ia * (ofR (R.ofQ 1) + -(b * ib)) +
      -(ib * (ofR (R.ofQ 1) + -(a * ia)))) :=
  ⟨RE.eqv [ia.re, ia.im, ib.re, ib.im, a.re, a.im, b.re, b.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.add (.var 6) (.neg (.var 4)))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1)
      (.var 2))) (.add (.var 7) (.neg (.var 5)))))) (.add (.mul (.var 0) (.add (.const 1) (.neg
      (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3))))))) (.neg (.mul (.var 1)
      (.add (.const 0) (.neg (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))))))) (.neg
      (.add (.mul (.var 2) (.add (.const 1) (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var
      5) (.var 1))))))) (.neg (.mul (.var 3) (.add (.const 0) (.neg (.add (.mul (.var 4) (.var 1))
      (.mul (.var 5) (.var 0)))))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [ia.re, ia.im, ib.re, ib.im, a.re, a.im, b.re, b.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.add (.var 7) (.neg (.var 5)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var
      2))) (.add (.var 6) (.neg (.var 4))))) (.add (.mul (.var 0) (.add (.const 0) (.neg (.add
      (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))))) (.mul (.var 1) (.add (.const 1) (.neg
      (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3))))))))) (.neg (.add (.mul (.var
      2) (.add (.const 0) (.neg (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))) (.mul
      (.var 3) (.add (.const 1) (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var
      1)))))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem add2_alg (A B C D : Cx) : Eqv ((A + B) + -(C + D)) ((A + -C) + (B + -D)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6)))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7)))))
    fun v => by qring⟩

theorem neg2_alg' (A C : Cx) : Eqv (-A + -(-C)) (-(A + -C)) :=
  ⟨RE.eqv [A.re, A.im, C.re, C.im]
    (e1 := (.add (.neg (.var 0)) (.neg (.neg (.var 2)))))
    (e2 := (.neg (.add (.var 0) (.neg (.var 2)))))
    fun v => by qring,
  RE.eqv [A.re, A.im, C.re, C.im]
    (e1 := (.add (.neg (.var 1)) (.neg (.neg (.var 3)))))
    (e2 := (.neg (.add (.var 1) (.neg (.var 3)))))
    fun v => by qring⟩

theorem lin_alg (c x h : Cx) : Eqv (c * (x + h) + -(c * x) + -(c * h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [c.re, c.im, x.re, x.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add
      (.var 3) (.var 5))))) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3)))))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [c.re, c.im, x.re, x.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var
      2) (.var 4)))) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) (.neg (.add
      (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem id_alg (z h : Cx) : Eqv (z + h + -z + -(ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [z.re, z.im, h.re, h.im]
    (e1 := (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 0))) (.neg (.add (.mul (.const 1)
      (.var 2)) (.neg (.mul (.const 0) (.var 3)))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [z.re, z.im, h.re, h.im]
    (e1 := (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 1))) (.neg (.add (.mul (.const 1)
      (.var 3)) (.mul (.const 0) (.var 2))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-! ## Uniform continuity -/

theorem uc_const (c : Cx) : UC01 (fun _ => c) (fun _ => 0) :=
  fun k _ _ _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero c)))
    (R.ofQ_le (invSucc_nonneg k))

theorem uc_add {g1 g2 : R → Cx} {ω1 ω2 : Nat → Nat} (h1 : UC01 g1 ω1) (h2 : UC01 g2 ω2) :
    UC01 (fun t => g1 t + g2 t) (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k s t hs ht hst
  have e1 := h1 (2 * k + 1) s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))
  have e2 := h2 (2 * k + 1) s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti
    (Nat.le_add_left _ _))))
  exact R.le_of_eqv_of_le (norm_respects (add2_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
      (invSucc_double k))))))

theorem uc_neg {g : R → Cx} {ω : Nat → Nat} (h : UC01 g ω) : UC01 (fun t => -g t) ω :=
  fun k s t hs ht hst => R.le_of_eqv_of_le (R.eqv_trans (norm_respects (neg2_alg' _ _))
    (norm_neg _)) (h k s t hs ht hst)

/-- **Products of bounded uniformly continuous functions.** -/
theorem uc_mul {g1 g2 : R → Cx} {ω1 ω2 : Nat → Nat} {B1 B2 : Nat} (h1 : UC01 g1 ω1)
    (h2 : UC01 g2 ω2)
    (hB1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (g1 t)) (R.ofQ (mq B1)))
    (hB2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (g2 t)) (R.ofQ (mq B2))) :
    UC01 (fun t => g1 t * g2 t)
      (fun k => ω1 (B2 * (2 * k + 1 + 1)) + ω2 (B1 * (2 * k + 1 + 1))) := by
  intro k s t hs ht hst
  have e1 := h1 _ s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have e2 := h2 _ s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have T1 := R.le_trans (norm_mul_le_of e1) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
    (hB2 s hs)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
      (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  have T2 := R.le_trans (norm_mul_le_of (hB1 t ht)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    e2) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq B1))
      (.const (invSucc (B1 * (2 * k + 1 + 1))))) (e2 := .const (ofInt ((B1 : Nat) : Int) *
        invSucc (B1 * (2 * k + 1 + 1)))) fun _ => Q.eqv_refl _)
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  exact R.le_of_eqv_of_le (norm_respects (uci_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add T1 T2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
      (invSucc_double k))))))

/-- A path is **Lipschitz at small scales**: `‖p s − p t‖ ≤ L |s − t|` for `|s − t| ≤ 1/(δ₀+1)`. -/
def LipP (p : R → Cx) (δ0 L : Nat) : Prop :=
  ∀ s t, R.Le (R.abs s) (R.ofQ (mq 1)) → R.Le (R.abs t) (R.ofQ (mq 1)) →
    R.Le (R.abs (s + -t)) (R.ofQ (invSucc δ0)) →
    R.Le (norm (p s + -p t)) (R.ofQ (mq L) * R.abs (s + -t))

/-- **Composition** of a uniformly continuous `F` on `D` with a Lipschitz path in `D`. -/
theorem uc_comp {D : Cx → Prop} {F : Cx → Cx} {p : R → Cx} {ωF : Nat → Nat} {δ0 L : Nat}
    (hF : ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωF k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hp : LipP p δ0 L) (hmem : ∀ t, D (p t)) :
    UC01 (fun t => F (p t)) (fun k => δ0 + L * (ωF k + 1)) := by
  intro k s t hs ht hst
  have h1 := R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have h2 := R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  exact hF k _ _ (hmem s) (hmem t) (R.le_trans (hp s t hs ht h1) (small_mul h2))

theorem R.abs_sub_comm' (s t : R) : R.Eqv (R.abs (t + -s)) (R.abs (s + -t)) :=
  R.eqv_trans (R.abs_respects (RE.eqv [s, t] (e1 := .add (.var 1) (.neg (.var 0)))
    (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring)) (R.abs_neg_eqv _)

/-- `‖1/a − 1/b‖ ≤ ‖1/a‖ ‖1/b‖ ‖b − a‖`. -/
theorem inv_diff_le {a b ia ib : Cx} {P : Nat} (ha : Eqv (a * ia) (ofR (R.ofQ 1)))
    (hb : Eqv (b * ib) (ofR (R.ofQ 1))) (hP : R.Le (norm (ia * ib)) (R.ofQ (mq P))) :
    R.Le (norm (ia + -ib)) (R.ofQ (mq P) * norm (b + -a)) := by
  have h0 : R.Le (norm (ia * (ofR (R.ofQ 1) + -(b * ib)) +
      -(ib * (ofR (R.ofQ 1) + -(a * ia))))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _)
      (eqv_trans (add_respects (eqv_refl _) (neg_respects hb)) (sub_self_zero _)))
      (mul_zero_eqv _)) (neg_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_trans
        (add_respects (eqv_refl _) (neg_respects ha)) (sub_self_zero _))) (mul_zero_eqv _))))
      (eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (zero_add' _))))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (iv_alg ia ib a b) (assoc_add _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_mul_le_of hP) h0)
      (R.le_of_eqv (R.add_zero0 _))))

/-- **Inverses** of a Lipschitz path apart from `0` with a uniform rate `1/(K+1)`. -/
theorem uc_inv {p : R → Cx} {δ0 L K : Nat} (hp : LipP p δ0 L)
    (ha : ∀ t, R.Le (R.ofQ (invSucc K)) (norm (p t))) :
    UC01 (fun t => inv (p t) ⟨K, ha t⟩)
      (fun k => δ0 + (2 * (K + 1)) * (2 * (K + 1)) * L * (k + 1)) := by
  intro k s t hs ht hst
  have h1 := R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have h2 := R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hL : R.Le (norm (p t + -p s)) (R.ofQ (mq L) * R.abs (s + -t)) :=
    R.le_of_le_of_eqv (hp t s ht hs (R.le_of_eqv_of_le (R.abs_sub_comm' s t) h1))
      (R.mul_respects (R.eqv_refl _) (R.abs_sub_comm' s t))
  have hP : R.Le (norm (inv (p s) ⟨K, ha s⟩ * inv (p t) ⟨K, ha t⟩))
      (R.ofQ (mq ((2 * (K + 1)) * (2 * (K + 1))))) :=
    R.le_trans (norm_mul_le_of (norm_inv_le _ _)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (norm_inv_le _ _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (2 * (K + 1)))) (.const (mq (2 * (K + 1)))))
        (e2 := .const (mq ((2 * (K + 1)) * (2 * (K + 1))))) fun v => by qr2)))
  have hD := inv_diff_le (mul_inv (p s) ⟨K, ha s⟩) (mul_inv (p t) ⟨K, ha t⟩) hP
  generalize R.abs (s + -t) = a at hL h2
  refine R.le_trans hD (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hL) ?_)
  refine R.le_of_eqv_of_le (RE.eqv [a]
    (e1 := .mul (.const (mq ((2 * (K + 1)) * (2 * (K + 1))))) (.mul (.const (mq L)) (.var 0)))
    (e2 := .mul (.const (mq ((2 * (K + 1)) * (2 * (K + 1)) * L))) (.var 0)) fun v => by qr2)
    (small_mul h2)

/-! ## Constant integrals -/

/-- **`∫₀¹ c = c`.** -/
theorem int01_const (c : Cx) {ω : Nat → Nat} (h : UC01 (fun _ => c) ω) :
    Eqv (int01 (fun _ => c) h) c := by
  have hd : HasDerivR (fun t => c * ofR t) (fun _ => c) (fun _ => 0) := by
    intro k x h' _ _ _
    exact R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (add_respects
      (mul_respects (eqv_refl _) (ofR_add x h')) (eqv_refl _)) (eqv_refl _)) (lin_alg _ _ _))))
      (R.ofQ_mul_nonneg (invSucc_nonneg k) (R.abs_nonneg _))
  refine eqv_trans (int01_ftc h hd (fun x y hxy => mul_respects (eqv_refl _) (ofR_respects hxy)))
    ?_
  exact eqv_trans (add_respects (mul_one_eqv c) (neg_respects (mul_zero_eqv c)))
    (eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (eqv_symm (add_zero' _)))

/-- `z ↦ z` has derivative `1` on every set. -/
theorem id_hasDerivOnD (D : Cx → Prop) :
    HasDerivOnD D (fun z _ => z) (fun _ _ => ofR (R.ofQ 1)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (id_alg z h)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

/-- **`∮ 1 dw = 0`.** -/
theorem circ_one_zero {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {Br : Nat}
    {z0 : Cx} {r : R} (hr : R.Le (R.abs r) (R.ofQ (mq Br))) (hmem : ∀ t, D (cpath z0 r t))
    {ω : Nat → Nat} (hg : UC01 (circG (fun _ => ofR (R.ofQ 1)) z0 r) ω) :
    Eqv (circ (fun _ => ofR (R.ofQ 1)) z0 r hg) (ofR (R.ofQ 0)) :=
  circ_deriv_zero (BG := 1) hDe (id_hasDerivOnD D) (fun h => h) hr hmem
    (fun _ => R.le_of_eqv norm_ofR_one) hg

end Cx

end TDLean.Constructive

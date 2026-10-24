/-
  TDLean.Constructive.CxFarLogd -- **W333: EF10b, the far roots' part of `p′/p`, by Landau's lemma**.

  For far roots `a` with `b = 1/a`: `1/(x − a) = b/(xb − 1) = b·kern₁(xb)` (the kernel at `1`, exact since
  `‖xb‖ ≤ q < 1`). With `w = xb` and `(1 − w)(−S_K′(w)) = 1 − w^K` (`Cx.lS_geo`):
  `b·kern₁(w) = b·S_K′(w) + b·w^K·kern₁(w)` (`Cx.geo_kern`), so the far sum `Σ_b b·kern₁(xb)` (`Cx.fLk`) is the
  derivative `g′(x)` of the Borel–Carathéodory polynomial (`Cx.gLD`) plus a tail of size `|B|·β·q^K·2(m+1)`:
  * **`Cx.far_logd`**: `R₀·‖Σ_{b} b·kern₁(xb)‖ ≤ 4(λ₀+2)(n+1)² + R₀·|B|·(β·q^K·2(m+1))`, under the hypotheses of
    `Cx.borel_low` (samples `‖h‖ ≤ e^{λ₀}` on the circle `R₀`), `‖b‖ ≤ β`, `‖xb‖ ≤ q`, `q + 1/(m+1) ≤ 1`.
  The first term is Landau's `O(λ₀/R₀)`; the tail tends to `0` as the truncation `K` grows.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLandauBC

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem geo_ring1 (w L P k : Cx) :
    Eqv ((w + -ofR (R.ofQ 1)) * (L + P * k)) ((w + -ofR (R.ofQ 1)) * L + P * ((w + -ofR (R.ofQ 1)) * k)) :=
  eqv_trans (mul_add _ _ _) (add_respects (eqv_refl _) (eqv_trans (mul_comm _ _) (eqv_trans (mul_assoc' _ _ _)
    (mul_respects (eqv_refl _) (mul_comm _ _)))))
where
  mul_assoc' (a b c : Cx) : Eqv ((a * b) * c) (a * (b * c)) := mul_assoc a b c

theorem geo_flip (w L : Cx) : Eqv ((ofR (R.ofQ 1) + -w) * -L) ((w + -ofR (R.ofQ 1)) * L) :=
  ⟨RE.eqv [w.re, w.im, L.re, L.im]
      (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.var 2)))
        (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.var 3)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 3))))
      fun v => by qrpr,
    RE.eqv [w.re, w.im, L.re, L.im]
      (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.var 3)))
        (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.var 2))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.var 3)) (.mul (.add (.var 1) (.neg (.const 0))) (.var 2)))
      fun v => by qrpr⟩

theorem one_sub_add (P : Cx) : Eqv ((ofR (R.ofQ 1) + -P) + P * ofR (R.ofQ 1)) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [P.re, P.im] (e1 := .add (.add (.const 1) (.neg (.var 0))) (.add (.mul (.var 0) (.const 1))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .const 1) fun v => by qrpr,
    RE.eqv [P.re, P.im] (e1 := .add (.add (.const 0) (.neg (.var 1))) (.add (.mul (.var 0) (.const 0))
      (.mul (.var 1) (.const 1)))) (e2 := .const 0) fun v => by qrpr⟩

theorem cancel_lin (a X k : Cx) : Eqv (X * (a * k)) ((a * X) * k) :=
  ⟨RE.eqv [a.re, a.im, X.re, X.im, k.re, k.im]
      (e1 := .add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))
        (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
        (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) fun v => by qrpr,
    RE.eqv [a.re, a.im, X.re, X.im, k.re, k.im]
      (e1 := .add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
        (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5))
        (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) fun v => by qrpr⟩

/-- **`k = S_K′(w) + w^K k`** where `(w − 1)k = 1`. -/
theorem geo_kern {w k : Cx} (K : Nat) (hk : Eqv ((w + -ofR (R.ofQ 1)) * k) (ofR (R.ofQ 1))) :
    Eqv k (lSd K w + pow w K * k) := by
  have hg := eqv_trans (eqv_symm (geo_flip w (lSd K w))) (lS_geo w K)
  have hX : Eqv ((w + -ofR (R.ofQ 1)) * (lSd K w + pow w K * k)) (ofR (R.ofQ 1)) :=
    eqv_trans (geo_ring1 _ _ _ _) (eqv_trans (add_respects hg (mul_respects (eqv_refl _) hk)) (one_sub_add _))
  refine eqv_symm (eqv_trans (eqv_symm (bc_m1 _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hk))
    (eqv_trans (cancel_lin _ _ _) (eqv_trans (mul_respects hX (eqv_refl _)) (bl_1m _)))))

/-- The far sum `Σ_b b·kern₁(xb)`. -/
def fLk (m : Nat) : List Cx → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | b :: B, x => b * kern 1 0 m (x * b) + fLk m B x

/-- Its tail `Σ_b b·(xb)^K·kern₁(xb)`. -/
def fLt (K m : Nat) : List Cx → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | b :: B, x => b * (pow (x * b) K * kern 1 0 m (x * b)) + fLt K m B x

theorem far1 {q : Q} {mq_ : Nat} (hqQ : Q.Le q (1 + -invSucc mq_)) {w : Cx} (hw : R.Le (norm w) (R.ofQ q)) :
    Far 1 0 mq_ w :=
  Or.inl (farHi hqQ (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le w) hw)))

theorem bsum_alg (A B C D : Cx) : Eqv ((A + B) + (C + D)) ((A + C) + (B + D)) := bc_add2 A B C D

/-- **The far sum is Landau's derivative plus a tail.** -/
theorem fLk_split {q : Q} {mq_ : Nat} (hqQ : Q.Le q (1 + -invSucc mq_)) (K : Nat) (x : Cx) :
    ∀ B : List Cx, (∀ b, b ∈ B → R.Le (norm (x * b)) (R.ofQ q)) →
      Eqv (fLk (mq_ + 1) B x) (gLD K B x + fLt K (mq_ + 1) B x)
  | [], _ => eqv_symm (bl_0add _)
  | b :: B, h => by
    have hw := h b List.mem_cons_self
    have hk := kern_mul (far_dsq (Nat.le_refl mq_) (far1 hqQ hw))
    have ih := fLk_split hqQ K x B (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    show Eqv (b * kern 1 0 (mq_ + 1) (x * b) + fLk (mq_ + 1) B x)
      ((b * lSd K (x * b) + gLD K B x) + (b * (pow (x * b) K * kern 1 0 (mq_ + 1) (x * b)) + fLt K (mq_ + 1) B x))
    refine eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _) (geo_kern K hk)) (mul_add _ _ _)) ih)
      (bsum_alg _ _ _ _)

theorem fLt_bd {q : Q} {mq_ : Nat} (hqQ : Q.Le q (1 + -invSucc mq_)) (K : Nat) (x : Cx) {β : R}
    (hβ0 : R.Le (R.ofQ 0) β) :
    ∀ B : List Cx, (∀ b, b ∈ B → R.Le (norm (x * b)) (R.ofQ q)) → (∀ b, b ∈ B → R.Le (norm b) β) →
      R.Le (norm (fLt K (mq_ + 1) B x))
        (R.ofQ (mq B.length) * (β * (R.pw (R.ofQ q) K * R.ofQ (mq (2 * (mq_ + 1))))))
  | [], _, _ => R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))
      (R.le_of_eqv (RE.eqv [β * (R.pw (R.ofQ q) K * R.ofQ (mq (2 * (mq_ + 1))))]
        (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qrpr))
  | b :: B, h, hb => by
    have hw := h b List.mem_cons_self
    have hq0 : R.Le (R.ofQ 0) (R.ofQ q) := R.le_trans (norm_nonneg _) hw
    have hkb := kern_near_gen (E := mq_) (Nat.le_refl _) (far1 hqQ hw)
    have t : R.Le (norm (b * (pow (x * b) K * kern 1 0 (mq_ + 1) (x * b))))
        (β * (R.pw (R.ofQ q) K * R.ofQ (mq (2 * (mq_ + 1))))) :=
      R.le_trans (norm_mul_le _ _) (rmul_le2 (hb b List.mem_cons_self) (R.le_trans (norm_mul_le _ _)
        (rmul_le2 (R.le_trans (norm_pow_le_pw _ _) (R.pw_mono (norm_nonneg _) hw K)) hkb (R.pw_nonneg hq0 K)
          (norm_nonneg _))) hβ0 (norm_nonneg _))
    have ih := fLt_bd hqQ K x hβ0 B (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add t ih) (R.le_of_eqv ?_))
    show R.Eqv _ (R.ofQ (mq (B.length + 1)) * (β * (R.pw (R.ofQ q) K * R.ofQ (mq (2 * (mq_ + 1))))))
    exact RE.eqv [β * (R.pw (R.ofQ q) K * R.ofQ (mq (2 * (mq_ + 1))))]
      (e1 := .add (.var 0) (.mul (.const (mq B.length)) (.var 0)))
      (e2 := .mul (.const (mq (B.length + 1))) (.var 0)) fun v => by qrpr

/-- **The far roots' part of `p′/p`**, by Landau's lemma. -/
theorem far_logd {B : List Cx} {K m n mq_ : Nat} {q θ R0 : Q} {lam0 : R} {x : Cx} {β : R}
    (hq0 : Q.Le 0 q) (hq : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1)) (hqQ : Q.Le q (1 + -invSucc mq_))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) B.length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hR0 : Q.Le 0 R0) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc n)) (R.ofQ 1))
    (hub : ∀ j, j < 2 ^ m → ∀ b, b ∈ B → R.Le (norm ((ofR (R.ofQ R0) * pow (ωm m) j) * b)) (R.ofQ q))
    (hxb : ∀ b, b ∈ B → R.Le (norm (x * b)) (R.ofQ q)) (hβ0 : R.Le (R.ofQ 0) β) (hβ : ∀ b, b ∈ B → R.Le (norm b) β)
    (hl0 : R.Le (R.ofQ 0) lam0)
    (hs : ∀ j, j < 2 ^ m → R.Le (norm (prodL B (ofR (R.ofQ R0) * pow (ωm m) j))) (R.exp lam0))
    (hx : R.Le (norm x) (R.ofQ θ * R.ofQ R0)) :
    R.Le (R.ofQ R0 * norm (fLk (mq_ + 1) B x))
      ((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) +
        R.ofQ R0 * (R.ofQ (mq B.length) * (β * (R.pw (R.ofQ q) K * R.ofQ (mq (2 * (mq_ + 1))))))) := by
  have bl := borel_logd hq0 hq hε hK hR0 hθ0 hθ hub hl0 hs hx
  have tl := fLt_bd hqQ K x hβ0 B hxb hβ
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hR0) (R.le_of_eqv_of_le (norm_respects (fLk_split hqQ K x B hxb))
    (norm_add_le _ _))) ?_
  refine R.le_of_eqv_of_le (RE.eqv [R.ofQ R0, norm (gLD K B x), norm (fLt K (mq_ + 1) B x)]
    (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    fun v => by qrpr) (R.add_le_add bl (R.mul_le_mul_left' (R.ofQ_le hR0) tl))

end Cx

end TDLean.Constructive

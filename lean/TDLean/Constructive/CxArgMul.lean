/-
  TDLean.Constructive.CxArgMul -- **the argument is additive over products**, toward splitting `ξ` into
  its factors for `N(T)`.

  Where `|A|, |B|, |AB|` are bounded below, the regularised log-derivative of `F = AB` with
  `F' = A'B + AB'` splits pointwise: `(A'B + AB')/(AB) = A'/A + B'/B` (`Cx.ld_mul_pt`, `Cx.wF_mul`). So
  **the integral of `F'/F` along a side is the sum of those of `A'/A` and `B'/B`** (`Cx.intI_ld_mul`,
  `Cx.intI_ld_mulI` for vertical sides), as are their imaginary parts, the changes of argument; and
  **the contour integral `∮ F'/F` is the sum of `∮ A'/A` and `∮ B'/B`** (`Cx.windI_mul`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiSym

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem m4_alg (a b u v : Cx) : Eqv ((a * b) * (u * v)) ((a * u) * (b * v)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, u.re, u.im, v.re, v.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) fun v => by qringc,
  RE.eqv [a.re, a.im, b.re, b.im, u.re, u.im, v.re, v.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) fun v => by qringc⟩

theorem one11_alg : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1)) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
    (e1 := (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))))
    (e2 := (.const 1)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩

theorem ldp_alg (a' b a b' u v : Cx) : Eqv ((a' * b + a * b') * (u * v)) (a' * u * (b * v) + b' * v * (a * u)) :=
  ⟨RE.eqv [a'.re, a'.im, b.re, b.im, a.re, a.im, b'.re, b'.im, u.re, u.im, v.re, v.im]
    (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))))) (.add (.mul (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))) (.neg (.mul (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))) fun v => by qringc,
  RE.eqv [a'.re, a'.im, b.re, b.im, a.re, a.im, b'.re, b'.im, u.re, u.im, v.re, v.im]
    (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9)))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11)))))) (.add (.mul (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))) (.mul (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))))))) fun v => by qringc⟩

theorem onesum_alg (x y : Cx) : Eqv (x * ofR (R.ofQ 1) + y * ofR (R.ofQ 1)) (x + y) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im]
    (e1 := (.add (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))))
    (e2 := (.add (.var 0) (.var 2))) fun v => by qringc,
  RE.eqv [x.re, x.im, y.re, y.im]
    (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))))
    (e2 := (.add (.var 1) (.var 3))) fun v => by qringc⟩

theorem addmul_alg (x y p : Cx) : Eqv ((x + y) * p) (x * p + y * p) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im, p.re, p.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3)) (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) fun v => by qringc,
  RE.eqv [x.re, x.im, y.re, y.im, p.re, p.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3)) (.var 4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))) fun v => by qringc⟩

/-- `1/(AB) = (1/A)(1/B)`. -/
theorem inv_mul_split {A B : Cx} (a : Apart0 A) (b : Apart0 B) (ab : Apart0 (A * B)) :
    Eqv (inv (A * B) ab) (inv A a * inv B b) :=
  inv_unique (mul_inv _ ab) (eqv_trans (m4_alg _ _ _ _)
    (eqv_trans (mul_respects (mul_inv A a) (mul_inv B b)) one11_alg))

/-- **`(A'B + AB')/(AB) = A'/A + B'/B`** with the regularised inverses. -/
theorem ld_mul_pt {A B A' B' : Cx} {cA cB cF EA EB EF : Nat} (hEA : 2 * (2 * cA + 1) + 1 ≤ EA)
    (hEB : 2 * (2 * cB + 1) + 1 ≤ EB) (hEF : 2 * (2 * cF + 1) + 1 ≤ EF)
    (hA : R.Le (R.ofQ (invSucc cA)) (norm A)) (hB : R.Le (R.ofQ (invSucc cB)) (norm B))
    (hF : R.Le (R.ofQ (invSucc cF)) (norm (A * B))) :
    Eqv ((A' * B + A * B') * kern 0 0 (EF + 1) (A * B)) (A' * kern 0 0 (EA + 1) A + B' * kern 0 0 (EB + 1) B) := by
  have kA := kern0_inv hEA hA
  have kB := kern0_inv hEB hB
  have kF := kern0_inv hEF hF
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans kF (inv_mul_split ⟨cA, hA⟩ ⟨cB, hB⟩ _))) ?_
  refine eqv_trans (ldp_alg _ _ _ _ _ _) (eqv_trans (add_respects (mul_respects (eqv_refl _) (mul_inv B _))
    (mul_respects (eqv_refl _) (mul_inv A _))) (eqv_trans (onesum_alg _ _) ?_))
  exact add_respects (mul_respects (eqv_refl _) (eqv_symm kA)) (mul_respects (eqv_refl _) (eqv_symm kB))

/-- The integrand of `∮ F'/F` splits at a point where `F = AB`, `F' = A'B + AB'`. -/
theorem wF_mul {F F' A A' B B' : Cx → Cx} {z : Cx} {cA cB cF EA EB EF : Nat} (hEA : 2 * (2 * cA + 1) + 1 ≤ EA)
    (hEB : 2 * (2 * cB + 1) + 1 ≤ EB) (hEF : 2 * (2 * cF + 1) + 1 ≤ EF)
    (e : Eqv (F z) (A z * B z)) (e' : Eqv (F' z) (A' z * B z + A z * B' z))
    (hA : R.Le (R.ofQ (invSucc cA)) (norm (A z))) (hB : R.Le (R.ofQ (invSucc cB)) (norm (B z)))
    (hF : R.Le (R.ofQ (invSucc cF)) (norm (F z))) :
    Eqv (wF F F' (EF + 1) z) (wF A A' (EA + 1) z + wF B B' (EB + 1) z) :=
  eqv_trans (mul_respects e' (kern_respects 0 0 _ e))
    (ld_mul_pt hEA hEB hEF hA hB (R.le_trans hF (R.le_of_eqv (norm_respects e))))

/-- `∫ f = ∫ g + ∫ h` when `f = g + h` pointwise. -/
theorem intI_split3 {f g h : R → Cx} {M : Nat} {ωf ωg ωh : Nat → Nat} (hf : UCI f M ωf) (hg : UCI g M ωg)
    (hh : UCI h M ωh) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (pt : ∀ t, Eqv (f t) (g t + h t)) : Eqv (intI f hf ha hb) (intI g hg ha hb + intI h hh ha hb) :=
  eqv_trans (intI_congr hf (uci_add hg hh) ha hb ha hb pt) (intI_add hg hh (uci_add hg hh) ha hb)

/-- **Along a path `γ`, `∫ F'/F = ∫ A'/A + ∫ B'/B`** for `F = AB` bounded below with its factors. -/
theorem intI_ld_mul {F F' A A' B B' : Cx → Cx} {γ : R → Cx} {cA cB cF EA EB EF : Nat}
    (hEA : 2 * (2 * cA + 1) + 1 ≤ EA) (hEB : 2 * (2 * cB + 1) + 1 ≤ EB) (hEF : 2 * (2 * cF + 1) + 1 ≤ EF)
    (e : ∀ t, Eqv (F (γ t)) (A (γ t) * B (γ t))) (e' : ∀ t, Eqv (F' (γ t)) (A' (γ t) * B (γ t) + A (γ t) * B' (γ t)))
    (hA : ∀ t, R.Le (R.ofQ (invSucc cA)) (norm (A (γ t)))) (hB : ∀ t, R.Le (R.ofQ (invSucc cB)) (norm (B (γ t))))
    (hF : ∀ t, R.Le (R.ofQ (invSucc cF)) (norm (F (γ t)))) {M : Nat} {ωF ωA ωB : Nat → Nat}
    (uF : UCI (fun t => wF F F' (EF + 1) (γ t)) M ωF) (uA : UCI (fun t => wF A A' (EA + 1) (γ t)) M ωA)
    (uB : UCI (fun t => wF B B' (EB + 1) (γ t)) M ωB) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI _ uF ha hb) (intI _ uA ha hb + intI _ uB ha hb) :=
  intI_split3 uF uA uB ha hb fun t => wF_mul hEA hEB hEF (e t) (e' t) (hA t) (hB t) (hF t)

/-- The same along a vertical path, with the factor `i` of `dz = i dy`. -/
theorem intI_ld_mulI {F F' A A' B B' : Cx → Cx} {γ : R → Cx} {cA cB cF EA EB EF : Nat}
    (hEA : 2 * (2 * cA + 1) + 1 ≤ EA) (hEB : 2 * (2 * cB + 1) + 1 ≤ EB) (hEF : 2 * (2 * cF + 1) + 1 ≤ EF)
    (e : ∀ t, Eqv (F (γ t)) (A (γ t) * B (γ t))) (e' : ∀ t, Eqv (F' (γ t)) (A' (γ t) * B (γ t) + A (γ t) * B' (γ t)))
    (hA : ∀ t, R.Le (R.ofQ (invSucc cA)) (norm (A (γ t)))) (hB : ∀ t, R.Le (R.ofQ (invSucc cB)) (norm (B (γ t))))
    (hF : ∀ t, R.Le (R.ofQ (invSucc cF)) (norm (F (γ t)))) {M : Nat} {ωF ωA ωB : Nat → Nat}
    (uF : UCI (fun t => wF F F' (EF + 1) (γ t) * cI) M ωF) (uA : UCI (fun t => wF A A' (EA + 1) (γ t) * cI) M ωA)
    (uB : UCI (fun t => wF B B' (EB + 1) (γ t) * cI) M ωB) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI _ uF ha hb) (intI _ uA ha hb + intI _ uB ha hb) :=
  intI_split3 uF uA uB ha hb fun t => eqv_trans (mul_respects (wF_mul hEA hEB hEF (e t) (e' t) (hA t) (hB t) (hF t))
    (eqv_refl _)) (addmul_alg _ _ _)

/-- **`∮_{∂r} F'/F = ∮_{∂r} A'/A + ∮_{∂r} B'/B`** for `F = AB` on `r`, all three bounded below on `∂r`. -/
theorem windI_mul {r : Rct} {F F' A A' B B' : Cx → Cx} (hF : HoloR r F F') (hA : HoloR r A A') (hB : HoloR r B B')
    {cA cB cF M : Nat} (hM : r.Bd M) (e : ∀ z, r.In z → Eqv (F z) (A z * B z))
    (e' : ∀ z, r.In z → Eqv (F' z) (A' z * B z + A z * B' z))
    (lA : BdLowF r A cA) (lB : BdLowF r B cB) (lF : BdLowF r F cF) :
    Eqv (windI hF (2 * (2 * cF + 1) + 1 + 1) hM)
      (windI hA (2 * (2 * cA + 1) + 1 + 1) hM + windI hB (2 * (2 * cB + 1) + 1 + 1) hM) := by
  have hS := ucs_add ((hA.ucs (2 * (2 * cA + 1) + 1 + 1)).2) ((hB.ucs (2 * (2 * cB + 1) + 1 + 1)).2)
  have pt : ∀ z, r.In z → (R.Le (R.ofQ (invSucc cA)) (norm (A z)) ∧ R.Le (R.ofQ (invSucc cB)) (norm (B z)) ∧
      R.Le (R.ofQ (invSucc cF)) (norm (F z))) →
      Eqv (wF F F' (2 * (2 * cF + 1) + 1 + 1) z)
        (wF A A' (2 * (2 * cA + 1) + 1 + 1) z + wF B B' (2 * (2 * cB + 1) + 1 + 1) z) :=
    fun z hz h => wF_mul (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (e z hz) (e' z hz) h.1 h.2.1 h.2.2
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) (rint_add _ _ hS hM)
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) ⟨(lA t).1, (lB t).1, (lF t).1⟩
    · exact pt _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) ⟨(lA t).2.1, (lB t).2.1, (lF t).2.1⟩
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) ⟨(lA t).2.2.1, (lB t).2.2.1, (lF t).2.2.1⟩
    · exact pt _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) ⟨(lA t).2.2.2, (lB t).2.2.2, (lF t).2.2.2⟩

end Cx

end TDLean.Constructive

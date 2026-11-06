/-
  TDLean.PureReal.CDeriv -- **F1: derivatives of complex-valued functions of a real variable, with no
  axioms at all** (the calculus kit for the Taylor bound of the complex exponential, F2).

  * real derivatives: negation, constant multiples, a change of variable `v ↦ c v` with `|c| ≤ 1`
    (`R.HasDerivOnR.neg`, `.cmul`, `.scale`), the function itself up to equality (`.congrF`), and the
    powers `(v^{k+1})' = (k+1) v^k` on `[−1, 1]` (`R.pw_deriv`);
  * the `ℓ¹` size `C.n1 z = |Re z| + |Im z|`, with `n1(z + w) ≤ n1 z + n1 w`, `n1(z w) ≤ n1 z · n1 w`;
  * **`C.DerivB F G M B`**: `F : R → C` has derivative `G` on `[−M, M]` (both parts), the four parts bounded
    by `B`; closed under sums, products and changes within equality (`C.DerivB.add`, `.mul`, `.congr`,
    `.congrF`), with constants and real functions (`.const`, `.ofR`), and the **mean value inequality**
    for both parts (`C.DerivB.mvt`).

  Guards: `TDLean/Audit/PureRealWave28.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Zeta2

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Bounds by naturals -/

theorem Q.zero_le_qn (B : Nat) : Q.Le (Q.abs 0) (qn B) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (show Q.Eqv (Q.abs 0) 0 by decide)) (Q.ofNat_nonneg B)

theorem R.abs_zero_qn (B : Nat) : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn B)) := R.abs_ofQ_le (Q.zero_le_qn B)

theorem R.one_mul_le {a b : R} (h : R.Le a b) : R.Le (R.ofQ 1 * a) b :=
  R.le_of_eqv_of_le (RE.eqv [a] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v =>
    show Q.Eqv (1 * v 0) (v 0) by generalize v 0 = x; pring) h

/-- `|X| ≤ A`, `|Y| ≤ B` give `|X Y| ≤ A B`. -/
theorem R.abs_mul_qn {X Y : R} {A B : Nat} (hX : R.Le (R.abs X) (R.ofQ (qn A))) (hY : R.Le (R.abs Y) (R.ofQ (qn B))) :
    R.Le (R.abs (X * Y)) (R.ofQ (qn (A * B))) :=
  R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg A) hX) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (Q.ofNat_nonneg A) hY)
    (RE.eqv [] (e1 := .mul (.const (qn A)) (.const (qn B))) (e2 := .const (qn (A * B))) fun _ =>
      show Q.Eqv (qn A * qn B) (qn (A * B)) by pring))

theorem R.abs_add_qn {X Y : R} {A B : Nat} (hX : R.Le (R.abs X) (R.ofQ (qn A))) (hY : R.Le (R.abs Y) (R.ofQ (qn B))) :
    R.Le (R.abs (X + Y)) (R.ofQ (qn (A + B))) :=
  R.le_trans (R.abs_add_le X Y) (R.le_of_le_of_eqv (R.add_le_add hX hY)
    (RE.eqv [] (e1 := .add (.const (qn A)) (.const (qn B))) (e2 := .const (qn (A + B))) fun _ =>
      show Q.Eqv (qn A + qn B) (qn (A + B)) by pring))

theorem R.abs_neg_le {X : R} {c : R} (h : R.Le (R.abs X) c) : R.Le (R.abs (-X)) c :=
  R.le_of_eqv_of_le (R.abs_neg_eqv X) h

/-! ### Real derivatives -/

theorem R.HasDerivOnR.neg {F G : R → R} {M : Nat} {ω : Nat → Nat} (hD : R.HasDerivOnR F G M ω) :
    R.HasDerivOnR (fun x => -F x) (fun x => -G x) M ω := fun k x h hx hh hs =>
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [F (x + h), F x, G x, h]
    (e1 := .add (.add (.neg (.var 0)) (.neg (.neg (.var 1)))) (.neg (.mul (.neg (.var 2)) (.var 3))))
    (e2 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))) fun v => by
      show Q.Eqv (-v 0 + - -v 1 + -(-v 2 * v 3)) (-(v 0 + -v 1 + -(v 2 * v 3)))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring)) (R.abs_neg_eqv _))
    (hD k x h hx hh hs)

/-- **Constant multiples**, `|a| ≤ 1`. -/
theorem R.HasDerivOnR.cmul {F G : R → R} {M : Nat} {ω : Nat → Nat} (hD : R.HasDerivOnR F G M ω) {a : R}
    (ha : R.Le (R.abs a) (R.ofQ 1)) : R.HasDerivOnR (fun x => a * F x) (fun x => a * G x) M ω := fun k x h hx hh hs => by
  have e : R.Eqv (a * F (x + h) + -(a * F x) + -(a * G x * h)) (a * (F (x + h) + -F x + -(G x * h))) :=
    RE.eqv [a, F (x + h), F x, G x, h]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
      (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4))))) fun v => by
        show Q.Eqv (v 0 * v 1 + -(v 0 * v 2) + -(v 0 * v 3 * v 4)) (v 0 * (v 1 + -v 2 + -(v 3 * v 4)))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; generalize v 4 = f; pring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of (by decide) ha) (R.one_mul_le (hD k x h hx hh hs)))

/-- **Changing the function within equality.** -/
theorem R.HasDerivOnR.congrF {F F' G : R → R} {M : Nat} {ω : Nat → Nat} (hD : R.HasDerivOnR F G M ω)
    (hF : ∀ t, R.Eqv (F t) (F' t)) : R.HasDerivOnR F' G M ω := fun k x h hx hh hs =>
  R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects (R.eqv_symm (hF (x + h))) (R.neg_respects (R.eqv_symm (hF x))))
    (R.eqv_refl _))) (hD k x h hx hh hs)

/-- **The change of variable `v ↦ c v`**, `|c| ≤ 1`. -/
theorem R.HasDerivOnR.scale {F G : R → R} {M : Nat} {ω : Nat → Nat} (hD : R.HasDerivOnR F G M ω)
    (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) {c : R} (hc : R.Le (R.abs c) (R.ofQ 1)) :
    R.HasDerivOnR (fun v => F (c * v)) (fun v => c * G (c * v)) M ω := fun k x h hx hh hs => by
  have m : ∀ {y : R} {b : R}, R.Le (R.abs y) b → R.Le (R.abs (c * y)) b := fun hy =>
    R.le_trans (R.abs_mul_le_of (by decide) hc) (R.one_mul_le hy)
  have D := hD k (c * x) (c * h) (m hx) (m hh) (m hs)
  have e : R.Eqv (F (c * (x + h)) + -F (c * x) + -(c * G (c * x) * h)) (F (c * x + c * h) + -F (c * x) + -(G (c * x) * (c * h))) :=
    R.add_respects (R.add_respects (hF (RE.eqv [c, x, h] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by
        show Q.Eqv (v 0 * (v 1 + v 2)) (v 0 * v 1 + v 0 * v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)) (R.eqv_refl _))
      (R.neg_respects (RE.eqv [c, G (c * x), h] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by
          show Q.Eqv (v 0 * v 1 * v 2) (v 1 * (v 0 * v 2))
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring))
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans D (R.mul_le_mul_ofQ (Q.invSucc_nonneg k) (m (R.le_refl _))))

/-- `v ↦ v`. -/
theorem R.HasDerivOnR.id (M : Nat) (ω : Nat → Nat) : R.HasDerivOnR (fun x => x) (fun _ => R.ofQ 1) M ω := fun k x h _ _ _ =>
  R.rem_zero_le (RE.eqv [x, h] (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.const 1) (.var 1))))
    (e2 := .const 0) fun v => by
      show Q.Eqv (v 0 + v 1 + -v 0 + -(1 * v 1)) 0
      generalize v 0 = a; generalize v 1 = b; pring) k

/-! ### Powers -/

theorem R.pw_respects {x y : R} (h : R.Eqv x y) : ∀ k, R.Eqv (R.pw x k) (R.pw y k)
  | 0 => R.eqv_refl _
  | k + 1 => R.mul_respects (R.pw_respects h k) h

theorem R.pw_abs {x : R} {A : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn A))) : ∀ k, R.Le (R.abs (R.pw x k)) (R.ofQ (qn (A ^ k)))
  | 0 => R.abs_ofQ_le (show Q.Le (Q.abs 1) (qn 1) by decide)
  | k + 1 => R.abs_mul_qn (R.pw_abs hx k) hx

theorem nat_one_le_pow2 : ∀ k : Nat, 1 ≤ 2 ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (nat_one_le_pow2 k) (Nat.le_mul_of_pos_right _ (by decide))

theorem nat_pw_bound (k : Nat) : (k + 1) * 1 ^ k ≤ (k + 2) * 2 ^ (k + 1) :=
  Nat.mul_le_mul (Nat.le_succ _) (Nat.le_trans (show 1 ^ k ≤ 1 from Nat.le_of_eq (Nat.one_pow k))
    (nat_one_le_pow2 _))

/-- **`(v^{k+1})' = (k+1) v^k`** on `[−1, 1]`. -/
theorem R.pw_deriv : ∀ k : Nat, ∃ ω : Nat → Nat,
    R.HasDerivOnR (fun v => R.pw v (k + 1)) (fun v => R.ofQ (qn (k + 1)) * R.pw v k) 1 ω
  | 0 => ⟨fun _ => 0, fun k x h _ _ _ =>
      R.rem_zero_le (RE.eqv [x, h]
        (e1 := .add (.add (.mul (.const 1) (.add (.var 0) (.var 1))) (.neg (.mul (.const 1) (.var 0))))
          (.neg (.mul (.mul (.const (qn 1)) (.const 1)) (.var 1))))
        (e2 := .const 0) fun v => by
          show Q.Eqv (1 * (v 0 + v 1) + -(1 * v 0) + -(qn 1 * 1 * v 1)) 0
          generalize v 0 = a; generalize v 1 = b; pring) k⟩
  | k + 1 => by
    obtain ⟨ω, hk⟩ := R.pw_deriv k
    have hB1 : 1 ≤ (k + 2) * 2 ^ (k + 1) := Nat.le_trans (nat_one_le_pow2 (k + 1)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have D := R.HasDerivOnR.mul (B := (k + 2) * 2 ^ (k + 1)) hk (R.HasDerivOnR.id 1 (fun _ => 0))
      (fun x h hx hh => R.le_mq (R.pw_abs (R.abs_add_mq hx hh) (k + 1)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (fun x hx => R.le_mq hx hB1)
      (fun x hx => R.le_mq (R.abs_mul_qn (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (Q.ofNat_nonneg (k + 1)))))
        (R.pw_abs hx k)) (nat_pw_bound k))
      (fun _ _ => R.le_mq (R.abs_ofQ_le (show Q.Le (Q.abs 1) (qn 1) by decide)) hB1)
    exact ⟨_, R.HasDerivOnR.congr D fun t => RE.eqv [R.pw t k, t]
      (e1 := .add (.mul (.mul (.const (qn (k + 1))) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.const 1)))
      (e2 := .mul (.const (qn (k + 1 + 1))) (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (qn (k + 1) * v 0 * v 1 + v 0 * v 1 * 1) (qn (k + 1 + 1) * (v 0 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring⟩

/-! ### The `ℓ¹` size of a complex number -/

namespace C

def n1 (z : C) : R := R.abs z.re + R.abs z.im

theorem n1_respects {z w : C} (h : Eqv z w) : R.Eqv (n1 z) (n1 w) :=
  R.add_respects (R.abs_respects h.1) (R.abs_respects h.2)

theorem re_le_n1 (z : C) : R.Le (R.abs z.re) (n1 z) :=
  RE.le [z.re, z.im] (e1 := .abs (.var 0)) (e2 := .add (.abs (.var 0)) (.abs (.var 1))) fun _ =>
    Q.le_add_of_nonneg_right (Q.abs_nonneg _)

theorem im_le_n1 (z : C) : R.Le (R.abs z.im) (n1 z) :=
  RE.le [z.re, z.im] (e1 := .abs (.var 1)) (e2 := .add (.abs (.var 0)) (.abs (.var 1))) fun _ =>
    Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.abs_nonneg _)) (Q.add_comm _ _)

theorem n1_nonneg (z : C) : R.Le (R.ofQ 0) (n1 z) :=
  R.le_trans (R.abs_nonneg _) (re_le_n1 z)

theorem Q.n1_add (a b c d : Q) : Q.Le (Q.abs (a + c) + Q.abs (b + d)) ((Q.abs a + Q.abs b) + (Q.abs c + Q.abs d)) :=
  Q.le_trans (Q.add_le_add (Q.abs_add_le a c) (Q.abs_add_le b d))
    (Q.le_of_eqv (by generalize Q.abs a = x; generalize Q.abs b = y; generalize Q.abs c = z; generalize Q.abs d = u; pring))

theorem n1_add_le (z w : C) : R.Le (n1 (z + w)) (n1 z + n1 w) :=
  RE.le [z.re, z.im, w.re, w.im] (e1 := .add (.abs (.add (.var 0) (.var 2))) (.abs (.add (.var 1) (.var 3))))
    (e2 := .add (.add (.abs (.var 0)) (.abs (.var 1))) (.add (.abs (.var 2)) (.abs (.var 3)))) fun v =>
      Q.n1_add (v 0) (v 1) (v 2) (v 3)

theorem Q.n1_mul (a b c d : Q) :
    Q.Le (Q.abs (a * c + -(b * d)) + Q.abs (a * d + b * c)) ((Q.abs a + Q.abs b) * (Q.abs c + Q.abs d)) := by
  have h1 : Q.Le (Q.abs (a * c + -(b * d))) (Q.abs a * Q.abs c + Q.abs b * Q.abs d) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_of_eqv (Q.abs_mul a c))
      (Q.le_of_eqv (Q.eqv_trans' (Q.abs_neg _) (Q.abs_mul b d))))
  have h2 : Q.Le (Q.abs (a * d + b * c)) (Q.abs a * Q.abs d + Q.abs b * Q.abs c) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_of_eqv (Q.abs_mul a d)) (Q.le_of_eqv (Q.abs_mul b c)))
  exact Q.le_trans (Q.add_le_add h1 h2)
    (Q.le_of_eqv (by generalize Q.abs a = x; generalize Q.abs b = y; generalize Q.abs c = z; generalize Q.abs d = u; pring))

/-- **`n1(z w) ≤ n1 z · n1 w`.** -/
theorem n1_mul_le (z w : C) : R.Le (n1 (z * w)) (n1 z * n1 w) :=
  RE.le [z.re, z.im, w.re, w.im]
    (e1 := .add (.abs (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.abs (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.add (.abs (.var 0)) (.abs (.var 1))) (.add (.abs (.var 2)) (.abs (.var 3)))) fun v =>
      Q.n1_mul (v 0) (v 1) (v 2) (v 3)

theorem n1_mul_le_of {z w : C} {a b : Q} (hz : R.Le (n1 z) (R.ofQ a)) (hw : R.Le (n1 w) (R.ofQ b)) :
    R.Le (n1 (z * w)) (R.ofQ (a * b)) :=
  R.le_trans (n1_mul_le z w) (R.le_trans (R.mul_le_mul_left (n1_nonneg z) hw)
    (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le (R.le_of_ofQ_le
      (R.le_trans (R.ofQ_le (Q.le_refl 0)) (R.le_trans (R.ofQ_le (R.le_of_ofQ_le (R.le_trans (n1_nonneg w) hw))) (R.le_refl _)))))
      hz) (R.eqv_trans (R.mul_comm _ _) (RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b))
        fun _ => Q.eqv_refl' _)))))

/-! ### Differentiable complex-valued functions of a real variable -/

/-- **`F : R → C` with derivative `G` on `[−M, M]`**: both parts, with `F` bounded by `B` on `[−2M, 2M]`,
`G` on `[−M, M]`, and `F` respecting equality. -/
structure DerivB (F G : R → C) (M B : Nat) : Prop where
  dre : ∃ ω, R.HasDerivOnR (fun t => (F t).re) (fun t => (G t).re) M ω
  dim : ∃ ω, R.HasDerivOnR (fun t => (F t).im) (fun t => (G t).im) M ω
  bF : ∀ x, R.Le (R.abs x) (R.ofQ (qn (2 * M))) → R.Le (R.abs (F x).re) (R.ofQ (qn B)) ∧ R.Le (R.abs (F x).im) (R.ofQ (qn B))
  bG : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (G x).re) (R.ofQ (qn B)) ∧ R.Le (R.abs (G x).im) (R.ofQ (qn B))
  resp : ∀ {u v : R}, R.Eqv u v → Eqv (F u) (F v)

namespace DerivB

variable {F G H K : R → C} {M B : Nat}

theorem weaken (h : DerivB F G M B) {B' : Nat} (hB : B ≤ B') : DerivB F G M B' :=
  ⟨h.dre, h.dim, fun x hx => ⟨R.le_mq (h.bF x hx).1 hB, R.le_mq (h.bF x hx).2 hB⟩,
   fun x hx => ⟨R.le_mq (h.bG x hx).1 hB, R.le_mq (h.bG x hx).2 hB⟩, h.resp⟩

theorem congr (h : DerivB F G M B) {G' : R → C} (hG : ∀ t, Eqv (G t) (G' t)) : DerivB F G' M B :=
  ⟨let ⟨ω, d⟩ := h.dre; ⟨ω, R.HasDerivOnR.congr d fun t => (hG t).1⟩,
   let ⟨ω, d⟩ := h.dim; ⟨ω, R.HasDerivOnR.congr d fun t => (hG t).2⟩, h.bF,
   fun x hx => ⟨R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (hG x).1)) (h.bG x hx).1,
     R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (hG x).2)) (h.bG x hx).2⟩, h.resp⟩

theorem congrF (h : DerivB F G M B) {F' : R → C} (hF : ∀ t, Eqv (F t) (F' t)) : DerivB F' G M B :=
  ⟨let ⟨ω, d⟩ := h.dre; ⟨ω, R.HasDerivOnR.congrF d fun t => (hF t).1⟩,
   let ⟨ω, d⟩ := h.dim; ⟨ω, R.HasDerivOnR.congrF d fun t => (hF t).2⟩,
   fun x hx => ⟨R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (hF x).1)) (h.bF x hx).1,
     R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (hF x).2)) (h.bF x hx).2⟩, h.bG,
   fun e => eqv_trans (eqv_symm (hF _)) (eqv_trans (h.resp e) (hF _))⟩

theorem const (c : C) (M : Nat) {B : Nat} (hre : R.Le (R.abs c.re) (R.ofQ (qn B))) (him : R.Le (R.abs c.im) (R.ofQ (qn B))) :
    DerivB (fun _ => c) (fun _ => zero) M B :=
  ⟨⟨fun _ => 0, R.HasDerivOnR.const _ M _⟩, ⟨fun _ => 0, R.HasDerivOnR.const _ M _⟩, fun _ _ => ⟨hre, him⟩,
   fun _ _ => ⟨R.abs_zero_qn B, R.abs_zero_qn B⟩, fun _ => eqv_refl _⟩

/-- **Real functions.** -/
theorem ofR {f g : R → R} {ω : Nat → Nat} (hd : R.HasDerivOnR f g M ω)
    (bf : ∀ x, R.Le (R.abs x) (R.ofQ (qn (2 * M))) → R.Le (R.abs (f x)) (R.ofQ (qn B)))
    (bg : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (g x)) (R.ofQ (qn B)))
    (hr : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v)) :
    DerivB (fun t => C.ofR (f t)) (fun t => C.ofR (g t)) M B :=
  ⟨⟨ω, hd⟩, ⟨fun _ => 0, R.HasDerivOnR.const _ M _⟩, fun x hx => ⟨bf x hx, R.abs_zero_qn B⟩,
   fun x hx => ⟨bg x hx, R.abs_zero_qn B⟩, fun e => ofR_respects (hr e)⟩

/-- **Sums.** -/
theorem add {B1 B2 : Nat} (hF : DerivB F G M B1) (hH : DerivB H K M B2) :
    DerivB (fun t => F t + H t) (fun t => G t + K t) M (B1 + B2) :=
  ⟨let ⟨_, d1⟩ := hF.dre; let ⟨_, d2⟩ := hH.dre; ⟨_, R.HasDerivOnR.add d1 d2⟩,
   let ⟨_, d1⟩ := hF.dim; let ⟨_, d2⟩ := hH.dim; ⟨_, R.HasDerivOnR.add d1 d2⟩,
   fun x hx => ⟨R.abs_add_qn (hF.bF x hx).1 (hH.bF x hx).1, R.abs_add_qn (hF.bF x hx).2 (hH.bF x hx).2⟩,
   fun x hx => ⟨R.abs_add_qn (hF.bG x hx).1 (hH.bG x hx).1, R.abs_add_qn (hF.bG x hx).2 (hH.bG x hx).2⟩,
   fun e => add_respects (hF.resp e) (hH.resp e)⟩

theorem bF' (h : DerivB F G M B) (x : R) (hx : R.Le (R.abs x) (R.ofQ (qn M))) :
    R.Le (R.abs (F x).re) (R.ofQ (qn B)) ∧ R.Le (R.abs (F x).im) (R.ofQ (qn B)) :=
  h.bF x (R.le_mq hx (nle_two_mul M))

/-- **Products.** -/
theorem mul (hF : DerivB F G M B) (hH : DerivB H K M B) :
    DerivB (fun t => F t * H t) (fun t => G t * H t + F t * K t) M ((B * B + B * B) + (B * B + B * B)) := by
  obtain ⟨_, fr⟩ := hF.dre; obtain ⟨_, fi⟩ := hF.dim; obtain ⟨_, hr⟩ := hH.dre; obtain ⟨_, hi⟩ := hH.dim
  have m1 := R.HasDerivOnR.mul (B := B) fr hr (fun x h hx hh => (hF.bF _ (R.abs_add_mq hx hh)).1)
    (fun x hx => (hH.bF' x hx).1) (fun x hx => (hF.bG x hx).1) (fun x hx => (hH.bG x hx).1)
  have m2 := R.HasDerivOnR.mul (B := B) fi hi (fun x h hx hh => (hF.bF _ (R.abs_add_mq hx hh)).2)
    (fun x hx => (hH.bF' x hx).2) (fun x hx => (hF.bG x hx).2) (fun x hx => (hH.bG x hx).2)
  have m3 := R.HasDerivOnR.mul (B := B) fr hi (fun x h hx hh => (hF.bF _ (R.abs_add_mq hx hh)).1)
    (fun x hx => (hH.bF' x hx).2) (fun x hx => (hF.bG x hx).1) (fun x hx => (hH.bG x hx).2)
  have m4 := R.HasDerivOnR.mul (B := B) fi hr (fun x h hx hh => (hF.bF _ (R.abs_add_mq hx hh)).2)
    (fun x hx => (hH.bF' x hx).1) (fun x hx => (hF.bG x hx).2) (fun x hx => (hH.bG x hx).1)
  have hle : B * B + B * B ≤ (B * B + B * B) + (B * B + B * B) := Nat.le_add_right _ _
  refine ⟨⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add m1 (R.HasDerivOnR.neg m2)) fun t => ?_⟩,
    ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add m3 m4) fun t => ?_⟩, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩,
    fun e => mul_respects (hF.resp e) (hH.resp e)⟩
  · exact RE.eqv [(G t).re, (G t).im, (H t).re, (H t).im, (F t).re, (F t).im, (K t).re, (K t).im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.var 4) (.var 6))) (.neg (.add (.mul (.var 1) (.var 3)) (.mul (.var 5) (.var 7)))))
      (e2 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))
      fun v => by
        show Q.Eqv (v 0 * v 2 + v 4 * v 6 + -(v 1 * v 3 + v 5 * v 7)) (v 0 * v 2 + -(v 1 * v 3) + (v 4 * v 6 + -(v 5 * v 7)))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d
        generalize v 4 = e; generalize v 5 = f; generalize v 6 = g; generalize v 7 = k; pring
  · exact RE.eqv [(G t).re, (G t).im, (H t).re, (H t).im, (F t).re, (F t).im, (K t).re, (K t).im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 4) (.var 7))) (.add (.mul (.var 1) (.var 2)) (.mul (.var 5) (.var 6))))
      (e2 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))
      fun v => by
        show Q.Eqv (v 0 * v 3 + v 4 * v 7 + (v 1 * v 2 + v 5 * v 6)) (v 0 * v 3 + v 1 * v 2 + (v 4 * v 7 + v 5 * v 6))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d
        generalize v 4 = e; generalize v 5 = f; generalize v 6 = g; generalize v 7 = k; pring
  · exact R.le_mq (R.abs_add_qn (R.abs_mul_qn (hF.bF x hx).1 (hH.bF x hx).1) (R.abs_neg_le (R.abs_mul_qn (hF.bF x hx).2 (hH.bF x hx).2))) hle
  · exact R.le_mq (R.abs_add_qn (R.abs_mul_qn (hF.bF x hx).1 (hH.bF x hx).2) (R.abs_mul_qn (hF.bF x hx).2 (hH.bF x hx).1)) hle
  · exact R.abs_add_qn (R.abs_add_qn (R.abs_mul_qn (hF.bG x hx).1 (hH.bF' x hx).1) (R.abs_neg_le (R.abs_mul_qn (hF.bG x hx).2 (hH.bF' x hx).2)))
      (R.abs_add_qn (R.abs_mul_qn (hF.bF' x hx).1 (hH.bG x hx).1) (R.abs_neg_le (R.abs_mul_qn (hF.bF' x hx).2 (hH.bG x hx).2)))
  · exact R.abs_add_qn (R.abs_add_qn (R.abs_mul_qn (hF.bG x hx).1 (hH.bF' x hx).2) (R.abs_mul_qn (hF.bG x hx).2 (hH.bF' x hx).1))
      (R.abs_add_qn (R.abs_mul_qn (hF.bF' x hx).1 (hH.bG x hx).2) (R.abs_mul_qn (hF.bF' x hx).2 (hH.bG x hx).1))

/-- **The mean value inequality**, for both parts: `n1 G ≤ β` on `[−M, M]` bounds the change of each part. -/
theorem mvt (h : DerivB F G M B) (hM : 1 ≤ M) {β : Q} (hβ : Q.Le 0 β)
    (hG : ∀ z, R.Le (R.abs z) (R.ofQ (qn M)) → R.Le (n1 (G z)) (R.ofQ β)) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Le (R.abs ((F y).re + -(F x).re)) (R.ofQ β * R.abs (y + -x)) ∧
    R.Le (R.abs ((F y).im + -(F x).im)) (R.ofQ β * R.abs (y + -x)) :=
  ⟨let ⟨_, d⟩ := h.dre; R.mean_value_le d (fun e => (h.resp e).1) (fun z hz => R.le_trans (re_le_n1 _) (hG z hz)) hβ hM hx hy,
   let ⟨_, d⟩ := h.dim; R.mean_value_le d (fun e => (h.resp e).2) (fun z hz => R.le_trans (im_le_n1 _) (hG z hz)) hβ hM hx hy⟩

end DerivB

end C

end TDLean.PureReal

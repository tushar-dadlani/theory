/-
  TDLean.Constructive.CxRouche -- **Rouché's theorem** for rectangles, by a homotopy.

  If `|F − G| + 1/(c+1) ≤ |G|` on `∂r`, then `∮_{∂r} F'/F = ∮_{∂r} G'/G` (`Cx.rouche`): along
  `Hₛ = G + s(F − G)`, `|Hₛ| ≥ 1/(c+1)` on `∂r`, each `∮ Hₛ'/Hₛ` is `2πi` times an integer
  (`Cx.windI_int`), and consecutive steps `s = k/(J+1)` differ by less than `1` (`Cx.hom_step`), so the
  integers agree (`Cx.int_close`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindF
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rh1 (G F a b : Cx) : Eqv ((G + a * (F + -G)) + -(G + b * (F + -G))) ((a + -b) * (F + -G)) :=
  ⟨RE.eqv [G.re, G.im, a.re, a.im, F.re, F.im, b.re, b.im]
    (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 1))))))) (.neg (.add (.var 0) (.add (.mul (.var 6) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.var 7) (.add (.var 5) (.neg (.var 1))))))))))
    (e2 := (.add (.mul (.add (.var 2) (.neg (.var 6))) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.add (.var 3) (.neg (.var 7))) (.add (.var 5) (.neg (.var 1))))))) fun v => by qringc,
  RE.eqv [G.re, G.im, a.re, a.im, F.re, F.im, b.re, b.im]
    (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 1)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 0)))))) (.neg (.add (.var 1) (.add (.mul (.var 6) (.add (.var 5) (.neg (.var 1)))) (.mul (.var 7) (.add (.var 4) (.neg (.var 0)))))))))
    (e2 := (.add (.mul (.add (.var 2) (.neg (.var 6))) (.add (.var 5) (.neg (.var 1)))) (.mul (.add (.var 3) (.neg (.var 7))) (.add (.var 4) (.neg (.var 0)))))) fun v => by qringc⟩

theorem rh2 (P Q K L : Cx) : Eqv (P * K + -(Q * L)) ((P + -Q) * K + Q * (K + -L)) :=
  ⟨RE.eqv [P.re, P.im, K.re, K.im, Q.re, Q.im, L.re, L.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 3)))) (.add (.mul (.var 4) (.add (.var 2) (.neg (.var 6)))) (.neg (.mul (.var 5) (.add (.var 3) (.neg (.var 7)))))))) fun v => by qringc,
  RE.eqv [P.re, P.im, K.re, K.im, Q.re, Q.im, L.re, L.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 2))) (.add (.mul (.var 4) (.add (.var 3) (.neg (.var 7)))) (.mul (.var 5) (.add (.var 2) (.neg (.var 6))))))) fun v => by qringc⟩

theorem rh0 (G F : Cx) : Eqv (G + ofR (R.ofQ 0) * (F + -G)) G :=
  ⟨RE.eqv [G.re, G.im, F.re, F.im]
    (e1 := (.add (.var 0) (.add (.mul (.const 0) (.add (.var 2) (.neg (.var 0)))) (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 1))))))))
    (e2 := (.var 0)) fun v => by qringc,
  RE.eqv [G.re, G.im, F.re, F.im]
    (e1 := (.add (.var 1) (.add (.mul (.const 0) (.add (.var 3) (.neg (.var 1)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 0)))))))
    (e2 := (.var 1)) fun v => by qringc⟩

theorem rh1one (G F : Cx) : Eqv (G + ofR (R.ofQ 1) * (F + -G)) F :=
  ⟨RE.eqv [G.re, G.im, F.re, F.im]
    (e1 := (.add (.var 0) (.add (.mul (.const 1) (.add (.var 2) (.neg (.var 0)))) (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 1))))))))
    (e2 := (.var 2)) fun v => by qringc,
  RE.eqv [G.re, G.im, F.re, F.im]
    (e1 := (.add (.var 1) (.add (.mul (.const 1) (.add (.var 3) (.neg (.var 1)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 0)))))))
    (e2 := (.var 3)) fun v => by qringc⟩

theorem rhrev (A B : Cx) : Eqv A ((A + B) + -B) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.var 0) (.var 2)) (.neg (.var 2)))) fun v => by qringc,
  RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.var 1) (.var 3)) (.neg (.var 3)))) fun v => by qringc⟩

theorem mq_addR (a b : Nat) : R.Eqv (R.ofQ (mq a) + R.ofQ (mq b)) (R.ofQ (mq (a + b))) :=
  RE.eqv [] (e1 := .add (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a + b))) fun v => by qringc

theorem bd_sub {X Y : Cx} {BX BY : Nat} (hX : R.Le (norm X) (R.ofQ (mq BX))) (hY : R.Le (norm Y) (R.ofQ (mq BY))) :
    R.Le (norm (X + -Y)) (R.ofQ (mq (BX + BY))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hX (R.le_trans (R.le_of_eqv (norm_neg _)) hY)) (R.le_of_eqv (mq_addR _ _)))

theorem bd_hom {A a X : Cx} {BA BX : Nat} (hA : R.Le (norm A) (R.ofQ (mq BA))) (ha : R.Le (norm a) (R.ofQ (mq 1)))
    (hX : R.Le (norm X) (R.ofQ (mq BX))) : R.Le (norm (A + a * X)) (R.ofQ (mq (BA + BX))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hA (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 ha hX (R.ofQ_le (ofInt_nonneg 1)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.const (mq BX))) (e2 := .const (mq BX)) fun v => by qringc)))))
    (R.le_of_eqv (mq_addR _ _)))

/-- **The homotopy** `Hₛ = G + s(F − G)` for `|s| ≤ 1`. -/
def HoloR.hom {r : Rct} {F F' G G' : Cx → Cx} (hF : HoloR r F F') (hG : HoloR r G G') (s : Q)
    (hs : R.Le (norm (ofR (R.ofQ s))) (R.ofQ (mq 1))) :
    HoloR r (fun z => G z + ofR (R.ofQ s) * (F z + -G z)) (fun z => G' z + ofR (R.ofQ s) * (F' z + -G' z)) :=
  ⟨_, _, _, hG.B + (hF.B + hG.B), hG.B' + (hF.B' + hG.B'),
    addD hG.der (cmulD (addD hF.der (negD hG.der)) (ofR (R.ofQ s)) hs),
    ucs_add hG.uF (ucs_mul (ucs_const r.In (ofR (R.ofQ s))) (ucs_add hF.uF (ucs_neg hG.uF)) (fun _ _ => hs)
      (fun z hz => bd_sub (hF.bF z hz) (hG.bF z hz))),
    ucs_add hG.uF' (ucs_mul (ucs_const r.In (ofR (R.ofQ s))) (ucs_add hF.uF' (ucs_neg hG.uF')) (fun _ _ => hs)
      (fun z hz => bd_sub (hF.bF' z hz) (hG.bF' z hz))),
    fun z hz => bd_hom (hG.bF z hz) hs (bd_sub (hF.bF z hz) (hG.bF z hz)),
    fun z hz => bd_hom (hG.bF' z hz) hs (bd_sub (hF.bF' z hz) (hG.bF' z hz)),
    fun e => add_respects (hG.eF e) (mul_respects (eqv_refl _) (add_respects (hF.eF e) (neg_respects (hG.eF e)))),
    fun e => add_respects (hG.eF' e) (mul_respects (eqv_refl _) (add_respects (hF.eF' e) (neg_respects (hG.eF' e))))⟩

/-! ## Steps of the homotopy -/

section Hom
variable {r : Rct} {F F' G G' : Cx → Cx} (hF : HoloR r F F') (hG : HoloR r G G')

/-- The Lipschitz constant of the integrand in `s`. -/
abbrev hCst (m : Nat) : Nat :=
  (hF.B' + hG.B') * (2 * (hG.B + (hF.B + hG.B)) * (m * m)) +
    (hG.B' + (hF.B' + hG.B')) * (kL m (hG.B + (hF.B + hG.B)) * (hF.B + hG.B))

/-- **The integrand moves by `|s − t| · C`.** -/
theorem hom_pt {s t : Q} (hs : R.Le (norm (ofR (R.ofQ s))) (R.ofQ (mq 1))) (ht : R.Le (norm (ofR (R.ofQ t))) (R.ofQ (mq 1)))
    (m : Nat) {z : Cx} (hz : r.In z) :
    R.Le (norm (wF (fun z => G z + ofR (R.ofQ s) * (F z + -G z)) (fun z => G' z + ofR (R.ofQ s) * (F' z + -G' z)) m z +
        -wF (fun z => G z + ofR (R.ofQ t) * (F z + -G z)) (fun z => G' z + ofR (R.ofQ t) * (F' z + -G' z)) m z))
      (norm (ofR (R.ofQ s) + -ofR (R.ofQ t)) * R.ofQ (mq (hCst hF hG m))) := by
  have hS := (hF.hom hG s hs).bF z hz
  have hT := (hF.hom hG t ht).bF z hz
  have hT' := (hF.hom hG t ht).bF' z hz
  have hδ := norm_nonneg (ofR (R.ofQ s) + -ofR (R.ofQ t))
  have hX := bd_sub (hF.bF z hz) (hG.bF z hz)
  have hX' := bd_sub (hF.bF' z hz) (hG.bF' z hz)
  have n1 : R.Le (norm ((G' z + ofR (R.ofQ s) * (F' z + -G' z)) + -(G' z + ofR (R.ofQ t) * (F' z + -G' z))))
      (norm (ofR (R.ofQ s) + -ofR (R.ofQ t)) * R.ofQ (mq (hF.B' + hG.B'))) :=
    R.le_trans (R.le_of_eqv (norm_respects (rh1 _ _ _ _))) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' hδ hX'))
  have n2 : R.Le (norm ((G z + ofR (R.ofQ s) * (F z + -G z)) + -(G z + ofR (R.ofQ t) * (F z + -G z))))
      (norm (ofR (R.ofQ s) + -ofR (R.ofQ t)) * R.ofQ (mq (hF.B + hG.B))) :=
    R.le_trans (R.le_of_eqv (norm_respects (rh1 _ _ _ _))) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' hδ hX))
  have k1 := kern_bd_box (m := m) (pbox_of_norm hS)
  have k2 := kern_lip 0 0 m (pbox_of_norm hS) (pbox_of_norm hT)
  refine R.le_trans (R.le_of_eqv (norm_respects (rh2 _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_mul_le _ _) (rmul_le2 n1 k1 (R.mul_nonneg hδ (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hT' (R.le_trans k2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) n2))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm (ofR (R.ofQ s) + -ofR (R.ofQ t))]
    (e1 := .add (.mul (.mul (.var 0) (.const (mq (hF.B' + hG.B')))) (.const (mq (2 * (hG.B + (hF.B + hG.B)) * (m * m)))))
      (.mul (.const (mq (hG.B' + (hF.B' + hG.B')))) (.mul (.const (mq (kL m (hG.B + (hF.B + hG.B)))))
        (.mul (.var 0) (.const (mq (hF.B + hG.B)))))))
    (e2 := .mul (.var 0) (.const (mq (hCst hF hG m)))) fun v => by qringc

end Hom

/-! ## The chain -/

/-- `|∮ F₁ − ∮ F₂| ≤ 4e · (perimeter)` from a pointwise bound `e`. -/
theorem rint_sub_le {r : Rct} {F1 F2 : Cx → Cx} {ω1 ω2 : Nat → Nat} (h1 : UCS r.In F1 ω1) (h2 : UCS r.In F2 ω2)
    {M : Nat} (hM : r.Bd M) {e : Q} (he : Q.Le 0 e) (hd : ∀ z, r.In z → R.Le (norm (F1 z + -F2 z)) (R.ofQ e)) :
    R.Le (norm (rint F1 r h1 hM + -rint F2 r h2 hM)) (R.ofQ (mq 4 * e * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)))) := by
  have hN := ucs_neg h2
  have hS := ucs_add h1 hN
  have e1 := rint_add h1 hN hS hM
  have e2 := rint_neg h2 hN hM
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2)))) (rint_bound hS hM he hd)

theorem rou_small {r : Rct} {M C J : Nat} (hM : r.Bd M) (hJ : 16 * C * M ≤ J) :
    Q.Le (mq 4 * (invSucc J * mq C) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1))) 1 := by
  have hx : Q.Le (Q.abs (r.x2 - r.x1)) (mq M + mq M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.x2 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.x1))
  have hy : Q.Le (Q.abs (r.y2 - r.y1)) (mq M + mq M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.y2 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.y1))
  have hC : Q.Le 0 (mq 4 * (invSucc J * mq C)) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _))
  have hP : Q.Le 0 (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) :=
    Q.le_of_eqv_of_le (Q.zero_add_eqv 0) (Q.add_le_add (Q.abs_nonneg _) (Q.abs_nonneg _))
  have EQ : Q.Eqv (mq (16 * C * M) * invSucc J) (mq 4 * (invSucc J * mq C) * ((mq M + mq M) + (mq M + mq M))) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  exact Q.le_trans (Q.mul_le_mul hC (Q.le_refl _) hP (Q.add_le_add hx hy)) (Q.le_of_eqv_of_le EQ (wq_small hJ))

/-- The steps `s_k = k/(J+1)`. -/
abbrev sk (J k : Nat) : Q := mq k * invSucc J

theorem sk_le {J k : Nat} (hk : k ≤ J + 1) : R.Le (norm (ofR (R.ofQ (sk J k)))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (norm_ofR _)) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le
    (Q.mul_nonneg (ofInt_nonneg k) (invSucc_nonneg J))))) (R.ofQ_le (by
      unfold Q.Le sk mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega)))

theorem sk_step (J k : Nat) :
    R.Le (norm (ofR (R.ofQ (sk J (k + 1))) + -ofR (R.ofQ (sk J k)))) (R.ofQ (invSucc J)) := by
  have e : Eqv (ofR (R.ofQ (sk J (k + 1))) + -ofR (R.ofQ (sk J k))) (ofR (R.ofQ (invSucc J))) :=
    ⟨RE.eqv [] (e1 := .add (.const (sk J (k + 1))) (.neg (.const (sk J k)))) (e2 := .const (invSucc J)) fun v => by qringc,
     RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (R.le_of_eqv (norm_ofR _))
    (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg J)))))

/-- `|F − G| + δ ≤ |G|` on the four sides. -/
abbrev BdRou (r : Rct) (F G : Cx → Cx) (c : Nat) : Prop :=
  ∀ t : R, R.Le (norm (F (hp r.y1 r.x1 r.x2 t) + -G (hp r.y1 r.x1 r.x2 t)) + R.ofQ (invSucc c)) (norm (G (hp r.y1 r.x1 r.x2 t))) ∧
    R.Le (norm (F (hp r.y2 r.x1 r.x2 t) + -G (hp r.y2 r.x1 r.x2 t)) + R.ofQ (invSucc c)) (norm (G (hp r.y2 r.x1 r.x2 t))) ∧
    R.Le (norm (F (vp r.x1 r.y1 r.y2 t) + -G (vp r.x1 r.y1 r.y2 t)) + R.ofQ (invSucc c)) (norm (G (vp r.x1 r.y1 r.y2 t))) ∧
    R.Le (norm (F (vp r.x2 r.y1 r.y2 t) + -G (vp r.x2 r.y1 r.y2 t)) + R.ofQ (invSucc c)) (norm (G (vp r.x2 r.y1 r.y2 t)))

/-- Along the homotopy, `|Hₛ| ≥ |G| − |F − G| ≥ δ`. -/
theorem low_hom {Fx Gx : Cx} {c : Nat} {a : Cx} (ha : R.Le (norm a) (R.ofQ (mq 1)))
    (h : R.Le (norm (Fx + -Gx) + R.ofQ (invSucc c)) (norm Gx)) :
    R.Le (R.ofQ (invSucc c)) (norm (Gx + a * (Fx + -Gx))) := by
  have k1 : R.Le (norm (a * (Fx + -Gx))) (norm (Fx + -Gx)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg ha (norm_nonneg _)) (R.le_of_eqv (RE.eqv [norm (Fx + -Gx)]
      (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qringc)))
  have k2 : R.Le (norm Gx) (norm (Gx + a * (Fx + -Gx)) + norm (Fx + -Gx)) :=
    R.le_trans (R.le_of_eqv (norm_respects (rhrev Gx (a * (Fx + -Gx))))) (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (norm_neg _)) k1)))
  refine R.le_of_add_le_add_r (Y := norm (Fx + -Gx)) (R.le_trans (R.le_of_eqv (RE.eqv [norm (Fx + -Gx), R.ofQ (invSucc c)] (e1 := .add (.var 1) (.var 0))
    (e2 := .add (.var 0) (.var 1)) fun v => by qringc)) (R.le_trans h k2))

theorem hom_low {r : Rct} {F G : Cx → Cx} {c : Nat} (hR : BdRou r F G c) {s : Q}
    (hs : R.Le (norm (ofR (R.ofQ s))) (R.ofQ (mq 1))) : BdLowF r (fun z => G z + ofR (R.ofQ s) * (F z + -G z)) c :=
  fun t => ⟨low_hom hs (hR t).1, low_hom hs (hR t).2.1, low_hom hs (hR t).2.2.1, low_hom hs (hR t).2.2.2⟩

section Ch
variable {r : Rct} {F F' G G' : Cx → Cx} (hF : HoloR r F F') (hG : HoloR r G G') {c E' M J : Nat}
  (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M) (hR : BdRou r F G c)
  (hJ : 16 * hCst hF hG (E' + 1) * M ≤ J)
include hE hM1 hR hJ

/-- **Along the homotopy the winding number is constant.** -/
theorem rou_chain : ∀ k (hk : k ≤ J + 1), ∃ n : Int,
    Eqv (windI (hF.hom hG (sk J k) (sk_le hk)) (E' + 1) hM) (c2pi * ofR (R.ofQ (ofInt n))) ∧
    Eqv (windI (hF.hom hG (sk J 0) (sk_le (Nat.zero_le _))) (E' + 1) hM) (c2pi * ofR (R.ofQ (ofInt n)))
  | 0, hk => by
    obtain ⟨n, hn⟩ := windI_int (hF.hom hG (sk J 0) (sk_le hk)) hE hM hM1 (hom_low hR (sk_le hk))
    exact ⟨n, hn, hn⟩
  | k + 1, hk => by
    obtain ⟨n, hn, h0⟩ := rou_chain k (by omega)
    obtain ⟨n', hn'⟩ := windI_int (hF.hom hG (sk J (k + 1)) (sk_le hk)) hE hM hM1 (hom_low hR (sk_le hk))
    have hl := R.le_trans (rint_sub_le ((hF.hom hG (sk J (k + 1)) (sk_le hk)).ucs (E' + 1)).2
      ((hF.hom hG (sk J k) (sk_le (Nat.le_of_succ_le hk))).ucs (E' + 1)).2 hM
      (Q.mul_nonneg (invSucc_nonneg J) (ofInt_nonneg _)) fun z hz =>
        R.le_trans (hom_pt hF hG (sk_le hk) (sk_le (Nat.le_of_succ_le hk)) (E' + 1) hz)
          (R.le_trans (R.mul_le_mul_nonneg (sk_step J k) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
      (R.ofQ_le (rou_small hM hJ))
    have e := int_close (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm hn') (neg_respects (eqv_symm hn)))) hl)
    subst e
    exact ⟨n', hn', h0⟩

end Ch

/-- **Rouché's theorem**: if `|F − G| + 1/(c+1) ≤ |G|` on `∂r`, then `∮_{∂r} F'/F = ∮_{∂r} G'/G`. -/
theorem rouche {r : Rct} {F F' G G' : Cx → Cx} (hF : HoloR r F F') (hG : HoloR r G G') {c E' M : Nat}
    (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M) (hR : BdRou r F G c) :
    Eqv (windI hF (E' + 1) hM) (windI hG (E' + 1) hM) := by
  obtain ⟨n, hn, h0⟩ := rou_chain hF hG (J := 16 * hCst hF hG (E' + 1) * M) hE hM hM1 hR (Nat.le_refl _) _ (Nat.le_refl _)
  have one : Eqv (ofR (R.ofQ (sk (16 * hCst hF hG (E' + 1) * M) (16 * hCst hF hG (E' + 1) * M + 1)))) (ofR (R.ofQ 1)) :=
    ⟨R.ofQ_eqv (me_one _), R.eqv_refl _⟩
  have zero : Eqv (ofR (R.ofQ (sk (16 * hCst hF hG (E' + 1) * M) 0))) (ofR (R.ofQ 0)) :=
    ⟨R.ofQ_eqv (by unfold Q.Eqv sk mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)), R.eqv_refl _⟩
  have eF := rint_congr ((hF.hom hG _ (sk_le (Nat.le_refl _))).ucs (E' + 1)).2 (hF.ucs (E' + 1)).2 hM hM fun z _ =>
    mul_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects one (eqv_refl _))) (rh1one _ _))
      (kern_respects 0 0 _ (eqv_trans (add_respects (eqv_refl _) (mul_respects one (eqv_refl _))) (rh1one _ _)))
  have eG := rint_congr ((hF.hom hG _ (sk_le (Nat.zero_le _))).ucs (E' + 1)).2 (hG.ucs (E' + 1)).2 hM hM fun z _ =>
    mul_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects zero (eqv_refl _))) (rh0 _ _))
      (kern_respects 0 0 _ (eqv_trans (add_respects (eqv_refl _) (mul_respects zero (eqv_refl _))) (rh0 _ _)))
  exact eqv_trans (eqv_symm eF) (eqv_trans hn (eqv_trans (eqv_symm h0) eG))

end Cx

end TDLean.Constructive

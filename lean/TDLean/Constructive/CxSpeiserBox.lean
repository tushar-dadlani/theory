/-
  TDLean.Constructive.CxSpeiserBox -- **W773: the box lemma behind Speiser's theorem, for a general function.**

  If `Re F′/F ≤ −1/(a+1)` and `|F| ≥ 1/(c₀+1)` on the boundary of a rectangle, then `F′` and `F` have the same
  winding number around it: `∮ F″/F′ = ∮ F′/F`.

  * **`Cx.rouche_hom`**: Rouché's theorem for a homotopy. If `Hₛ = G + s(F − G)` stays `≥ 1/(c+1)` in norm on
    `∂r` for every rational `s ∈ [0, 1]`, then `∮ F′/F = ∮ G′/G`. (`Cx.rouche` is the case where the lower bound
    comes from `|F − G| + 1/(c+1) ≤ |G|`; the norm here is `|Re| + |Im|`, for which that special case does not
    cover a rotation by less than a right angle.)
  * `Cx.speiser_pt`: at a point with `|f| ≥ 1/(c₀+1)` and `Re u/f ≤ −1/(a+1)`, the segment from `f` to `−u` stays
    `≥ 1/(c+1)` in norm, `(2c₀+2)(a+1) ≤ c + 1`: `(f + s(−u − f))/f = (1 − s) − s·u/f` has real part
    `≥ 1/(a+1)`.
  * **`Cx.speiser_box`**: the winding numbers of `F′` and `F` around the rectangle agree.

  This is a statement about one rectangle and a general `F`. No instance for `ζ` is built here: on a box with
  right edge on the critical line the hypothesis fails at the zeros on that edge and is not known on the
  horizontal edges. Speiser's theorem is not proved, and nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRouche
import TDLean.Constructive.CxWindNonneg
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `α ≤ (1 − s) − s·x` for `0 ≤ s ≤ 1`, `α ≤ 1`, `x ≤ −α`. -/
theorem R.convex_low {s x α : R} (hs0 : R.Le (R.ofQ 0) s) (hs1 : R.Le s (R.ofQ 1)) (hα : R.Le α (R.ofQ 1))
    (hx : R.Le x (-α)) : R.Le α ((R.ofQ 1 + -s) + -(s * x)) := by
  have hB := R.mul_nonneg (R.sub_nonneg hs1) (R.sub_nonneg hα)
  have hA : R.Le (-(s * -α)) (-(s * x)) := R.neg_le_neg (R.mul_le_mul_left' hs0 hx)
  exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [α] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl α) hB))
    (R.le_trans (R.le_of_eqv (RE.eqv [s, α]
      (e1 := .add (.var 1) (.mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.neg (.var 1)))))
      (e2 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.mul (.var 0) (.neg (.var 1))))) fun v => by qringc))
      (R.add_le_add (R.le_refl _) hA))

namespace Cx

/-! ## Rouché's theorem for a homotopy -/

/-- `|G + s(F − G)| ≥ 1/(c+1)` on the four sides, for every rational `s ∈ [0, 1]`. -/
abbrev BdHom (r : Rct) (F G : Cx → Cx) (c : Nat) : Prop :=
  ∀ s : Q, Q.Le 0 s → Q.Le s 1 → BdLowF r (fun z => G z + ofR (R.ofQ s) * (F z + -G z)) c

theorem sk_nonneg (J k : Nat) : Q.Le 0 (sk J k) := Q.mul_nonneg (ofInt_nonneg k) (invSucc_nonneg J)

theorem sk_le_one {J k : Nat} (hk : k ≤ J + 1) : Q.Le (sk J k) 1 := by
  unfold Q.Le sk mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

section HCh
variable {r : Rct} {F F' G G' : Cx → Cx} (hF : HoloR r F F') (hG : HoloR r G G') {c E' M J : Nat}
  (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M) (hL : BdHom r F G c)
  (hJ : 16 * hCst hF hG (E' + 1) * M ≤ J)
include hE hM1 hL hJ

/-- **Along a homotopy bounded below the winding number is constant.** -/
theorem hom_chain : ∀ k (hk : k ≤ J + 1), ∃ n : Int,
    Eqv (windI (hF.hom hG (sk J k) (sk_le hk)) (E' + 1) hM) (c2pi * ofR (R.ofQ (ofInt n))) ∧
    Eqv (windI (hF.hom hG (sk J 0) (sk_le (Nat.zero_le _))) (E' + 1) hM) (c2pi * ofR (R.ofQ (ofInt n)))
  | 0, hk => by
    obtain ⟨n, hn⟩ := windI_int (hF.hom hG (sk J 0) (sk_le hk)) hE hM hM1 (hL _ (sk_nonneg J 0) (sk_le_one hk))
    exact ⟨n, hn, hn⟩
  | k + 1, hk => by
    obtain ⟨n, hn, h0⟩ := hom_chain k (by omega)
    obtain ⟨n', hn'⟩ := windI_int (hF.hom hG (sk J (k + 1)) (sk_le hk)) hE hM hM1
      (hL _ (sk_nonneg J (k + 1)) (sk_le_one hk))
    have hl := R.le_trans (rint_sub_le ((hF.hom hG (sk J (k + 1)) (sk_le hk)).ucs (E' + 1)).2
      ((hF.hom hG (sk J k) (sk_le (Nat.le_of_succ_le hk))).ucs (E' + 1)).2 hM
      (Q.mul_nonneg (invSucc_nonneg J) (ofInt_nonneg _)) fun z hz =>
        R.le_trans (hom_pt hF hG (sk_le hk) (sk_le (Nat.le_of_succ_le hk)) (E' + 1) hz)
          (R.le_trans (R.mul_le_mul_nonneg (sk_step J k) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
      (R.ofQ_le (rou_small hM hJ))
    have e := int_close (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm hn') (neg_respects (eqv_symm hn)))) hl)
    subst e
    exact ⟨n', hn', h0⟩

end HCh

/-- **Rouché's theorem for a homotopy**: if `|G + s(F − G)| ≥ 1/(c+1)` on `∂r` for every rational `s ∈ [0, 1]`,
  then `∮_{∂r} F'/F = ∮_{∂r} G'/G`. -/
theorem rouche_hom {r : Rct} {F F' G G' : Cx → Cx} (hF : HoloR r F F') (hG : HoloR r G G') {c E' M : Nat}
    (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M) (hL : BdHom r F G c) :
    Eqv (windI hF (E' + 1) hM) (windI hG (E' + 1) hM) := by
  obtain ⟨n, hn, h0⟩ := hom_chain hF hG (J := 16 * hCst hF hG (E' + 1) * M) hE hM hM1 hL (Nat.le_refl _) _ (Nat.le_refl _)
  have one : Eqv (ofR (R.ofQ (sk (16 * hCst hF hG (E' + 1) * M) (16 * hCst hF hG (E' + 1) * M + 1)))) (ofR (R.ofQ 1)) :=
    ⟨R.ofQ_eqv (me_one _), R.eqv_refl _⟩
  have zero : Eqv (ofR (R.ofQ (sk (16 * hCst hF hG (E' + 1) * M) 0))) (ofR (R.ofQ 0)) :=
    ⟨R.ofQ_eqv (by unfold Q.Eqv sk mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring), R.eqv_refl _⟩
  have eF := rint_congr ((hF.hom hG _ (sk_le (Nat.le_refl _))).ucs (E' + 1)).2 (hF.ucs (E' + 1)).2 hM hM fun z _ =>
    mul_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects one (eqv_refl _))) (rh1one _ _))
      (kern_respects 0 0 _ (eqv_trans (add_respects (eqv_refl _) (mul_respects one (eqv_refl _))) (rh1one _ _)))
  have eG := rint_congr ((hF.hom hG _ (sk_le (Nat.zero_le _))).ucs (E' + 1)).2 (hG.ucs (E' + 1)).2 hM hM fun z _ =>
    mul_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects zero (eqv_refl _))) (rh0 _ _))
      (kern_respects 0 0 _ (eqv_trans (add_respects (eqv_refl _) (mul_respects zero (eqv_refl _))) (rh0 _ _)))
  exact eqv_trans (eqv_symm eF) (eqv_trans hn (eqv_trans (eqv_symm h0) eG))

/-! ## The segment from `f` to `−u` -/

theorem sb_alg1 (f u I S : Cx) :
    Eqv ((f + S * (-ofR (R.ofQ 1) * u + -f)) * I) ((f * I + -(S * (f * I))) + -(S * (u * I))) :=
  CE.eqv [f, u, I, S]
    (e1 := .mul (.add (.var 0) (.mul (.var 3) (.add (.mul (.neg (.const 1)) (.var 1)) (.neg (.var 0))))) (.var 2))
    (e2 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 3) (.mul (.var 0) (.var 2)))))
      (.neg (.mul (.var 3) (.mul (.var 1) (.var 2)))))
    (fun v => by cering) (fun v => by cering)

theorem sb_alg2 (S X : Cx) :
    Eqv ((ofR (R.ofQ 1) + -(S * ofR (R.ofQ 1))) + -(S * X)) ((ofR (R.ofQ 1) + -S) + -(S * X)) :=
  CE.eqv [S, X]
    (e1 := .add (.add (.const 1) (.neg (.mul (.var 0) (.const 1)))) (.neg (.mul (.var 0) (.var 1))))
    (e2 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.mul (.var 0) (.var 1))))
    (fun v => by cering) (fun v => by cering)

/-- `Re ((1 − s) − s·q) = (1 − s) − s·Re q` for real `s`. -/
theorem sb_re (s : R) (q : Cx) :
    R.Eqv ((ofR (R.ofQ 1) + -ofR s) + -(ofR s * q)).re ((R.ofQ 1 + -s) + -(s * q.re)) :=
  RE.eqv [s, q.re, q.im]
    (e1 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
    (e2 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.mul (.var 0) (.var 1)))) fun v => by qringc

theorem sp_qc_le {c0 a c : Nat} (hc : (2 * c0 + 2) * (a + 1) ≤ c + 1) :
    Q.Le (invSucc c) (invSucc (2 * c0 + 1) * invSucc a) := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den]
  have h' : (((2 * c0 + 2) * (a + 1) : Nat) : Int) ≤ ((c + 1 : Nat) : Int) := Int.ofNat_le.2 hc
  push_cast at h' ⊢
  calc _ = ((2 : Int) * c0 + 2) * (a + 1) := by iring
    _ ≤ c + 1 := h'
    _ = _ := by iring

/-- **The segment from `f` to `−u` stays away from `0`** when `|f| ≥ 1/(c₀+1)` and `Re u/f ≤ −1/(a+1)`. -/
theorem speiser_pt {f u : Cx} {s : Q} (hs0 : Q.Le 0 s) (hs1 : Q.Le s 1) {c0 a c : Nat}
    (hc : (2 * c0 + 2) * (a + 1) ≤ c + 1) (hf : R.Le (R.ofQ (invSucc c0)) (norm f))
    (hq : R.Le (u * inv f ⟨c0, hf⟩).re (-R.ofQ (invSucc a))) :
    R.Le (R.ofQ (invSucc c)) (norm (f + ofR (R.ofQ s) * (-ofR (R.ofQ 1) * u + -f))) := by
  have e : Eqv ((f + ofR (R.ofQ s) * (-ofR (R.ofQ 1) * u + -f)) * inv f ⟨c0, hf⟩)
      ((ofR (R.ofQ 1) + -ofR (R.ofQ s)) + -(ofR (R.ofQ s) * (u * inv f ⟨c0, hf⟩))) :=
    eqv_trans (sb_alg1 _ _ _ _) (eqv_trans (add_respects (add_respects (mul_inv f _)
      (neg_respects (mul_respects (eqv_refl _) (mul_inv f _)))) (eqv_refl _)) (sb_alg2 _ _))
  have hre := R.le_trans (R.convex_low (R.ofQ_le hs0) (R.ofQ_le hs1) (R.ofQ_le (invSucc_le_one a)) hq)
    (R.le_of_eqv (R.eqv_symm (sb_re (R.ofQ s) (u * inv f ⟨c0, hf⟩))))
  have hn : R.Le (R.ofQ (invSucc a))
      (norm (f + ofR (R.ofQ s) * (-ofR (R.ofQ 1) * u + -f)) * R.ofQ (mq (2 * (c0 + 1)))) :=
    R.le_trans hre (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) (R.le_trans
      (R.le_of_eqv (norm_respects (eqv_symm e))) (R.le_trans (norm_mul_le _ _)
        (R.mul_le_mul_left' (norm_nonneg _) (inv_bdK ⟨c0, hf⟩ rfl))))))
  have h2 := R.mul_le_mul_ofQ (invSucc_nonneg (2 * c0 + 1)) hn
  exact R.le_trans (R.ofQ_le (sp_qc_le hc)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulW _ _))) (R.le_trans h2
    (R.le_of_eqv (RE.eqv [norm (f + ofR (R.ofQ s) * (-ofR (R.ofQ 1) * u + -f))]
      (e1 := .mul (.const (invSucc (2 * c0 + 1))) (.mul (.var 0) (.const (mq (2 * (c0 + 1)))))) (e2 := .var 0)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
        push_cast; iring))))

/-! ## The box lemma -/

/-- At `z`: `|F| ≥ 1/(c₀+1)` and `Re F′/F ≤ −1/(a+1)`. -/
abbrev SpPt (F F' : Cx → Cx) (c0 a : Nat) (z : Cx) : Prop :=
  ∃ hf : R.Le (R.ofQ (invSucc c0)) (norm (F z)), R.Le (F' z * inv (F z) ⟨c0, hf⟩).re (-R.ofQ (invSucc a))

/-- `|F| ≥ 1/(c₀+1)` and `Re F′/F ≤ −1/(a+1)` on the four sides. -/
abbrev BdSp (r : Rct) (F F' : Cx → Cx) (c0 a : Nat) : Prop :=
  ∀ t : R, SpPt F F' c0 a (hp r.y1 r.x1 r.x2 t) ∧ SpPt F F' c0 a (hp r.y2 r.x1 r.x2 t) ∧
    SpPt F F' c0 a (vp r.x1 r.y1 r.y2 t) ∧ SpPt F F' c0 a (vp r.x2 r.y1 r.y2 t)

theorem negone_le : R.Le (norm (-ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv norm_ofR_one)

/-- The homotopy from `F` to `−F′` is bounded below on the boundary. -/
theorem sp_hom {r : Rct} {F F' : Cx → Cx} {c0 a c : Nat} (hc : (2 * c0 + 2) * (a + 1) ≤ c + 1)
    (hS : BdSp r F F' c0 a) : BdHom r (fun z => -ofR (R.ofQ 1) * F' z) F c :=
  fun _ h0 h1 t =>
    ⟨(hS t).1.elim fun hf hq => speiser_pt h0 h1 hc hf hq,
     (hS t).2.1.elim fun hf hq => speiser_pt h0 h1 hc hf hq,
     (hS t).2.2.1.elim fun hf hq => speiser_pt h0 h1 hc hf hq,
     (hS t).2.2.2.elim fun hf hq => speiser_pt h0 h1 hc hf hq⟩

/-- **The box lemma behind Speiser's theorem**: if `|F| ≥ 1/(c₀+1)` and `Re F′/F ≤ −1/(a+1)` on `∂r`, then
  `∮_{∂r} F″/F′ = ∮_{∂r} F′/F`: the winding numbers of `F′` and of `F` around the rectangle agree. -/
theorem speiser_box {r : Rct} {F F' F'' : Cx → Cx} (hF : HoloR r F F') (hF' : HoloR r F' F'') {c0 a c E' M : Nat}
    (hc : (2 * c0 + 2) * (a + 1) ≤ c + 1) (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hS : BdSp r F F' c0 a) : Eqv (windI hF' (E' + 1) hM) (windI hF (E' + 1) hM) := by
  have hL := sp_hom (c := c) hc hS
  have e1 := rouche_hom (hF'.smul (-ofR (R.ofQ 1)) negone_le) hF hE hM hM1 hL
  have hlow : BdLowF r (fun z => -ofR (R.ofQ 1) * F' z) c := fun t =>
    ⟨R.le_trans (hL 1 (Q.le_of_lt (by decide)) (Q.le_refl _) t).1 (R.le_of_eqv (norm_respects (rh1one _ _))),
     R.le_trans (hL 1 (Q.le_of_lt (by decide)) (Q.le_refl _) t).2.1 (R.le_of_eqv (norm_respects (rh1one _ _))),
     R.le_trans (hL 1 (Q.le_of_lt (by decide)) (Q.le_refl _) t).2.2.1 (R.le_of_eqv (norm_respects (rh1one _ _))),
     R.le_trans (hL 1 (Q.le_of_lt (by decide)) (Q.le_refl _) t).2.2.2 (R.le_of_eqv (norm_respects (rh1one _ _)))⟩
  exact eqv_trans (eqv_symm (windI_smul hF' negone_le hE hM hlow)) e1

end Cx

end TDLean.Constructive


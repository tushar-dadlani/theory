/-
  TDLean.Constructive.CxRolleBox -- **W774: a Rolle box lemma, `N′ = N + 1`, for a general function.**

  Let `p` be a rational point inside a rectangle `r`. If on `∂r` the logarithmic derivative `F′/F` points, like
  `z − p` itself, to the right on the right edge, up on the top edge, to the left on the left edge and down on the
  bottom edge (`Re F′/F ≥ 1/(E₀+1)`, `Im F′/F ≥ 1/(E₀+1)`, `Re F′/F ≤ −1/(E₀+1)`, `Im F′/F ≤ −1/(E₀+1)`), and
  `|F| ≥ 1/(c₀+1)` there, then `∮ F″/F′ = 2πi + ∮ F′/F`: `F′` has exactly one more zero in `r` than `F`.

  * `Cx.HoloR.mul`: the product of two functions holomorphic on a rectangle, with the product rule.
  * `Cx.Fn1`, `Cx.fn_re`, `Cx.fn_nre`, `Cx.fn_im`, `Cx.fn_nim`: the four real functionals `±Re`, `±Im`, each
    bounded by the norm and affine along segments.
  * `Cx.seg_low`: if a functional `φ` is `≥ 1/(a+1)` at `A/f` and at `B/f` and `|f| ≥ 1/(c₀+1)`, the segment from
    `B` to `A` stays `≥ 1/(c+1)` in norm, `(2c₀+2)(a+1) ≤ c+1`.
  * `Cx.qd_hom`: the segment from `(z − p)F` to `F′` is bounded below on `∂r`.
  * **`Cx.rolle_box`**, by Rouché for a homotopy (`Cx.rouche_hom`), the product rule for winding numbers
    (`Cx.windI_mul`) and `∮ dz/(z − p) = 2πi` (`Cx.wind_lin_q`); **`Cx.rolle_box_count`**: `N′ = N + 1`.

  This is a statement about one rectangle and a general `F` with the sign conditions assumed on the whole
  boundary. No instance is built: for `ξ` the conditions are not verified on any rectangle here (they would need
  certified values of `ξ′/ξ` along four edges). Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpeiserBox
import TDLean.Constructive.CxWindLin
import TDLean.Constructive.CxArgMul
import TDLean.Constructive.CxWindIter
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `α ≤ (1 − s)·y + s·x` for `0 ≤ s ≤ 1`, `α ≤ x`, `α ≤ y`. -/
theorem R.convex_low2 {s x y α : R} (hs0 : R.Le (R.ofQ 0) s) (hs1 : R.Le s (R.ofQ 1)) (hx : R.Le α x)
    (hy : R.Le α y) : R.Le α ((R.ofQ 1 + -s) * y + s * x) := by
  have h1 := R.mul_nonneg (R.sub_nonneg hs1) (R.sub_nonneg hy)
  have h2 := R.mul_nonneg hs0 (R.sub_nonneg hx)
  exact R.le_trans (R.le_of_eqv (RE.eqv [α] (e1 := .var 0) (e2 := .add (.add (.var 0) (.const 0)) (.const 0))
      fun v => by qringc))
    (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl α) h1) h2)
      (R.le_of_eqv (RE.eqv [s, x, y, α]
        (e1 := .add (.add (.var 3) (.mul (.add (.const 1) (.neg (.var 0))) (.add (.var 2) (.neg (.var 3)))))
          (.mul (.var 0) (.add (.var 1) (.neg (.var 3)))))
        (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)) (.mul (.var 0) (.var 1))) fun v => by qringc)))

namespace Cx

/-! ## Products of holomorphic functions on a rectangle -/

theorem bd_pr {a' b a b' : Cx} {p q r s : Nat} (h1 : R.Le (norm a') (R.ofQ (mq p))) (h2 : R.Le (norm b) (R.ofQ (mq q)))
    (h3 : R.Le (norm a) (R.ofQ (mq r))) (h4 : R.Le (norm b') (R.ofQ (mq s))) :
    R.Le (norm (a' * b + a * b')) (R.ofQ (mq (p * q + r * s))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (nmul_mq h1 h2) (nmul_mq h3 h4)) (R.le_of_eqv (mq_addR _ _)))

/-- **The product `AB`** of two functions holomorphic on a rectangle, with `(AB)′ = A′B + AB′`. -/
def HoloR.mul {r : Rct} {A A' B B' : Cx → Cx} (hA : HoloR r A A') (hB : HoloR r B B') :
    HoloR r (fun z => A z * B z) (fun z => A' z * B z + A z * B' z) :=
  ⟨_, _, _, hA.B * hB.B, hA.B' * hB.B + hA.B * hB.B',
    mulD hA.der hB.der (fun z hz => hA.bF z hz) (fun z hz => hA.bF' z hz) (fun z hz => hB.bF z hz)
      (fun z hz => hB.bF' z hz),
    ucs_mul hA.uF hB.uF hA.bF hB.bF,
    ucs_add (ucs_mul hA.uF' hB.uF hA.bF' hB.bF) (ucs_mul hA.uF hB.uF' hA.bF hB.bF'),
    fun z hz => nmul_mq (hA.bF z hz) (hB.bF z hz),
    fun z hz => bd_pr (hA.bF' z hz) (hB.bF z hz) (hA.bF z hz) (hB.bF' z hz),
    fun e => mul_respects (hA.eF e) (hB.eF e),
    fun e => add_respects (mul_respects (hA.eF' e) (hB.eF e)) (mul_respects (hA.eF e) (hB.eF' e))⟩

/-! ## Real functionals: `±Re`, `±Im` -/

/-- A real functional on `Cx` bounded by the norm and affine along segments with a real parameter. -/
structure Fn1 (φ : Cx → R) : Prop where
  le : ∀ z, R.Le (φ z) (norm z)
  lin : ∀ (s : R) (X Y : Cx),
    R.Eqv (φ ((ofR (R.ofQ 1) + -ofR s) * X + ofR s * Y)) ((R.ofQ 1 + -s) * φ X + s * φ Y)
  resp : ∀ {a b : Cx}, Eqv a b → R.Eqv (φ a) (φ b)

theorem fn_re : Fn1 (fun q => q.re) where
  le := fun z => R.le_trans (R.le_abs_self' _) (abs_re_le z)
  lin := fun s X Y => RE.eqv [s, X.re, X.im, Y.re, Y.im]
    (e1 := .add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
        (.neg (.mul (.add (.const 0) (.neg (.const 0))) (.var 2))))
      (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))
    (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)) (.mul (.var 0) (.var 3))) fun v => by qringc
  resp := fun e => e.1

theorem fn_nre : Fn1 (fun q => -q.re) where
  le := fun z => R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (abs_re_le z)
  lin := fun s X Y => RE.eqv [s, X.re, X.im, Y.re, Y.im]
    (e1 := .neg (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
        (.neg (.mul (.add (.const 0) (.neg (.const 0))) (.var 2))))
      (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.const 0) (.var 4))))))
    (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.var 1))) (.mul (.var 0) (.neg (.var 3))))
    fun v => by qringc
  resp := fun e => R.neg_respects e.1

theorem fn_im : Fn1 (fun q => q.im) where
  le := fun z => R.le_trans (R.le_abs_self' _) (abs_im_le z)
  lin := fun s X Y => RE.eqv [s, X.re, X.im, Y.re, Y.im]
    (e1 := .add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 2))
        (.mul (.add (.const 0) (.neg (.const 0))) (.var 1)))
      (.add (.mul (.var 0) (.var 4)) (.mul (.const 0) (.var 3))))
    (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)) (.mul (.var 0) (.var 4))) fun v => by qringc
  resp := fun e => e.2

theorem fn_nim : Fn1 (fun q => -q.im) where
  le := fun z => R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (abs_im_le z)
  lin := fun s X Y => RE.eqv [s, X.re, X.im, Y.re, Y.im]
    (e1 := .neg (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 2))
        (.mul (.add (.const 0) (.neg (.const 0))) (.var 1)))
      (.add (.mul (.var 0) (.var 4)) (.mul (.const 0) (.var 3)))))
    (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.var 2))) (.mul (.var 0) (.neg (.var 4))))
    fun v => by qringc
  resp := fun e => R.neg_respects e.2

/-! ## A segment that stays away from `0` -/

theorem sg_alg (A B I S : Cx) :
    Eqv ((B + S * (A + -B)) * I) ((ofR (R.ofQ 1) + -S) * (B * I) + S * (A * I)) :=
  CE.eqv [A, B, I, S]
    (e1 := .mul (.add (.var 1) (.mul (.var 3) (.add (.var 0) (.neg (.var 1))))) (.var 2))
    (e2 := .add (.mul (.add (.const 1) (.neg (.var 3))) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 2))))
    (fun v => by cering) (fun v => by cering)

/-- `1/(a+1) ≤ x·2(c₀+1)` gives `1/(c+1) ≤ x`, `(2c₀+2)(a+1) ≤ c+1`. -/
theorem sg_end {x : R} {c0 a c : Nat} (hc : (2 * c0 + 2) * (a + 1) ≤ c + 1)
    (hn : R.Le (R.ofQ (invSucc a)) (x * R.ofQ (mq (2 * (c0 + 1))))) : R.Le (R.ofQ (invSucc c)) x :=
  R.le_trans (R.ofQ_le (sp_qc_le hc)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulW _ _)))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg (2 * c0 + 1)) hn)
      (R.le_of_eqv (RE.eqv [x]
        (e1 := .mul (.const (invSucc (2 * c0 + 1))) (.mul (.var 0) (.const (mq (2 * (c0 + 1)))))) (e2 := .var 0)
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
          push_cast; iring))))

/-- **The segment from `B` to `A` stays away from `0`** when a functional `φ` is `≥ 1/(a+1)` at `A/f` and at
  `B/f`, and `|f| ≥ 1/(c₀+1)`. -/
theorem seg_low {φ : Cx → R} (hφ : Fn1 φ) {f A B : Cx} {s : Q} (hs0 : Q.Le 0 s) (hs1 : Q.Le s 1) {c0 a c : Nat}
    (hc : (2 * c0 + 2) * (a + 1) ≤ c + 1) (hf : R.Le (R.ofQ (invSucc c0)) (norm f))
    (hA : R.Le (R.ofQ (invSucc a)) (φ (A * inv f ⟨c0, hf⟩)))
    (hB : R.Le (R.ofQ (invSucc a)) (φ (B * inv f ⟨c0, hf⟩))) :
    R.Le (R.ofQ (invSucc c)) (norm (B + ofR (R.ofQ s) * (A + -B))) := by
  have hre := R.le_trans (R.convex_low2 (R.ofQ_le hs0) (R.ofQ_le hs1) hA hB)
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (hφ.resp (sg_alg A B (inv f ⟨c0, hf⟩) (ofR (R.ofQ s))))
      (hφ.lin (R.ofQ s) _ _))))
  exact sg_end hc (R.le_trans hre (R.le_trans (hφ.le _) (R.le_trans (norm_mul_le _ _)
    (R.mul_le_mul_left' (norm_nonneg _) (inv_bdK ⟨c0, hf⟩ rfl)))))

/-! ## The box lemma -/

/-- At `z`: `|F| ≥ 1/(c₀+1)` and `φ(F′/F) ≥ 1/(a+1)`. -/
abbrev QdPt (φ : Cx → R) (F F' : Cx → Cx) (c0 a : Nat) (z : Cx) : Prop :=
  ∃ hf : R.Le (R.ofQ (invSucc c0)) (norm (F z)), R.Le (R.ofQ (invSucc a)) (φ (F' z * inv (F z) ⟨c0, hf⟩))

/-- `|F| ≥ 1/(c₀+1)` on `∂r`, and `F′/F` points down on the bottom side, up on the top side, to the left on the
  left side and to the right on the right side, each by at least `1/(a+1)`. -/
abbrev BdQd (r : Rct) (F F' : Cx → Cx) (c0 a : Nat) : Prop :=
  ∀ t : R, QdPt (fun q => -q.im) F F' c0 a (hp r.y1 r.x1 r.x2 t) ∧ QdPt (fun q => q.im) F F' c0 a (hp r.y2 r.x1 r.x2 t) ∧
    QdPt (fun q => -q.re) F F' c0 a (vp r.x1 r.y1 r.y2 t) ∧ QdPt (fun q => q.re) F F' c0 a (vp r.x2 r.y1 r.y2 t)

theorem qd_alg (w f I : Cx) (h : Eqv (f * I) (ofR (R.ofQ 1))) : Eqv (w * f * I) w :=
  eqv_trans (CE.eqv [w, f, I] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects (eqv_refl _) h) (CE.eqv [w] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)))

/-- At a boundary point where `φ(z − p) ≥ 1/(a+1)` and `φ(F′/F) ≥ 1/(a+1)`: the segment from `(z − p)F` to `F′`. -/
theorem qd_pt {φ : Cx → R} (hφ : Fn1 φ) {F F' : Cx → Cx} {p z : Cx} {s : Q} (hs0 : Q.Le 0 s) (hs1 : Q.Le s 1)
    {c0 a c : Nat} (hc : (2 * c0 + 2) * (a + 1) ≤ c + 1) (hz : R.Le (R.ofQ (invSucc a)) (φ (z + -p)))
    (h : QdPt φ F F' c0 a z) :
    R.Le (R.ofQ (invSucc c)) (norm ((z + -p) * F z + ofR (R.ofQ s) * (F' z + -((z + -p) * F z)))) :=
  h.elim fun hf hq => seg_low hφ hs0 hs1 hc hf hq
    (R.le_trans hz (R.le_of_eqv (hφ.resp (eqv_symm (qd_alg _ _ _ (mul_inv (F z) _))))))

theorem q_sub_low {u v e : Q} (h : Q.Le e (u + -v)) : R.Le (R.ofQ e) (R.ofQ u + -R.ofQ v) :=
  R.le_trans (R.ofQ_le h) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq v)) R.ofQ_add)))

theorem q_sub_lowN {u v e : Q} (h : Q.Le e (u + -v)) : R.Le (R.ofQ e) (-(R.ofQ v + -R.ofQ u)) :=
  R.le_trans (q_sub_low h) (R.le_of_eqv (RE.eqv [R.ofQ u, R.ofQ v] (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc))

section RB
variable {r : Rct} {M : Nat} (hM : r.Bd M) {px py : Q} {E0 : Nat}
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)

include hx1 hx2 hy1 hy2 in
/-- The homotopy from `(z − p)F` to `F′` is bounded below on the boundary. -/
theorem qd_hom {F F' : Cx → Cx} {c0 c : Nat} (hc : (2 * c0 + 2) * (E0 + 1) ≤ c + 1) (hS : BdQd r F F' c0 E0) :
    BdHom r F' (fun z => (z + -ctr px py) * F z) c :=
  fun _ h0 h1 t =>
    ⟨qd_pt fn_nim h0 h1 hc (q_sub_lowN (Q.sub_ge_of_lt_sub hy1)) (hS t).1,
     qd_pt fn_im h0 h1 hc (q_sub_low (Q.sub_ge_of_lt_add hy2)) (hS t).2.1,
     qd_pt fn_nre h0 h1 hc (q_sub_lowN (Q.sub_ge_of_lt_sub hx1)) (hS t).2.2.1,
     qd_pt fn_re h0 h1 hc (q_sub_low (Q.sub_ge_of_lt_add hx2)) (hS t).2.2.2⟩

include hx1 hx2 hy1 hy2 in
/-- **A Rolle box lemma**: if `|F| ≥ 1/(c₀+1)` on `∂r` and `F′/F` points outwards on the four sides in the sense
  of `Cx.BdQd` (margins `1/(E₀+1)`, as for the rational point `p` inside), then
  `∮_{∂r} F″/F′ = 2πi + ∮_{∂r} F′/F`. -/
theorem rolle_box {F F' F'' : Cx → Cx} (hF : HoloR r F F') (hF' : HoloR r F' F'') {c0 c : Nat}
    (hc : (2 * c0 + 2) * (E0 + 1) ≤ c + 1) (hM1 : 1 ≤ M) (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M))
    (hS : BdQd r F F' c0 E0) :
    Eqv (windI hF' (2 * (2 * c + 1) + 1 + 1) hM) (c2pi + windI hF (2 * (2 * c0 + 1) + 1 + 1) hM) := by
  have hL := qd_hom hx1 hx2 hy1 hy2 (c := c) hc hS
  have e1 := rouche_hom hF' ((linHolo hM (ctr_in hx1 hx2 hy1 hy2)).mul hF) (Nat.le_refl _) hM hM1 hL
  have lP : BdLowF r (fun z => (z + -ctr px py) * F z) c := fun t =>
    ⟨R.le_trans (hL 0 (Q.le_refl _) (Q.le_of_lt (by decide)) t).1 (R.le_of_eqv (norm_respects (rh0 _ _))),
     R.le_trans (hL 0 (Q.le_refl _) (Q.le_of_lt (by decide)) t).2.1 (R.le_of_eqv (norm_respects (rh0 _ _))),
     R.le_trans (hL 0 (Q.le_refl _) (Q.le_of_lt (by decide)) t).2.2.1 (R.le_of_eqv (norm_respects (rh0 _ _))),
     R.le_trans (hL 0 (Q.le_refl _) (Q.le_of_lt (by decide)) t).2.2.2 (R.le_of_eqv (norm_respects (rh0 _ _)))⟩
  have lF : BdLowF r F c0 := fun t =>
    ⟨(hS t).1.elim fun hf _ => hf, (hS t).2.1.elim fun hf _ => hf, (hS t).2.2.1.elim fun hf _ => hf,
     (hS t).2.2.2.elim fun hf _ => hf⟩
  have e2 := windI_mul ((linHolo hM (ctr_in hx1 hx2 hy1 hy2)).mul hF) (linHolo hM (ctr_in hx1 hx2 hy1 hy2)) hF hM
    (fun _ _ => eqv_refl _) (fun _ _ => eqv_refl _) (bd_low_p hx1 hx2 hy1 hy2) lF lP
  exact eqv_trans e1 (eqv_trans e2 (add_respects (wind_lin_q hM hx1 hx2 hy1 hy2 hM1 hpx hpy (Nat.le_refl _))
    (eqv_refl _)))

include hx1 hx2 hy1 hy2 in
/-- **`N′ = N + 1`**: under the hypotheses of `Cx.rolle_box`, if the winding number of `F` is `2πi·N` then that
  of `F′` is `2πi·(N + 1)`. -/
theorem rolle_box_count {F F' F'' : Cx → Cx} (hF : HoloR r F F') (hF' : HoloR r F' F'') {c0 c : Nat}
    (hc : (2 * c0 + 2) * (E0 + 1) ≤ c + 1) (hM1 : 1 ≤ M) (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M))
    (hS : BdQd r F F' c0 E0) {N : Nat}
    (hN : Eqv (windI hF (2 * (2 * c0 + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq N)))) :
    Eqv (windI hF' (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq (N + 1)))) :=
  eqv_trans (rolle_box hM hx1 hx2 hy1 hy2 hF hF' hc hM1 hpx hpy hS)
    (eqv_trans (add_respects (eqv_refl _) hN) (c2pi_succ N))

end RB

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxRectCIF -- **the Cauchy integral formula for rectangles**.

  For `F` with a derivative on a rectangle `r₀` (one modulus, bounded derivative), and a rational
  point `p` inside a rectangle `r ⊆ r₀`:
  **`∮_{∂r} F(z) · kern(z) dz = 2πi F(p)`** (`Cx.rect_cif`), where `kern = 1/(z − p)` on `∂r`.
  The rectangle is cut at `p ± ε`: the left and right columns and the top and bottom of the
  middle column avoid `p`, so their integrals vanish (`Cx.rect_cauchy`); on the square,
  `F = F(p) + (F − F(p))`, the winding number is `2πi` (`Cx.winding_square`) and the rest is
  `O(ε)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinding
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## General lemmas -/

theorem ucs_mul {D : Cx → Prop} {F G : Cx → Cx} {ω1 ω2 : Nat → Nat} {B1 B2 : Nat}
    (h1 : UCS D F ω1) (h2 : UCS D G ω2) (hB1 : ∀ z, D z → R.Le (norm (F z)) (R.ofQ (mq B1)))
    (hB2 : ∀ z, D z → R.Le (norm (G z)) (R.ofQ (mq B2))) :
    UCS D (fun z => F z * G z) (fun k => ω1 (B2 * (2 * k + 1 + 1)) + ω2 (B1 * (2 * k + 1 +
      1))) := by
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

/-- `‖kern z‖ ≤ m² ‖z − p‖`. -/
theorem kern_norm_le (px py : Q) (m : Nat) (z : Cx) :
    R.Le (norm (kern px py m z)) (norm (z + -ctr px py) * R.ofQ (mq (m * m))) := by
  change R.Le (R.abs ((z.re + -R.ofQ px) * wK px py m z) +
    R.abs (-((z.im + -R.ofQ py) * wK px py m z))) _
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _))
    (R.mul_le_mul_left' (R.abs_nonneg _) (wK_bd px py m z))) (R.le_trans (R.le_of_eqv
      (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _))) (R.mul_le_mul_left' (R.abs_nonneg _)
        (wK_bd px py m z)))) (R.le_of_eqv ?_)
  change R.Eqv _ ((R.abs (z.re + -R.ofQ px) + R.abs (z.im + -R.ofQ py)) * R.ofQ (mq (m * m)))
  exact RE.eqv [R.abs (z.re + -R.ofQ px), R.abs (z.im + -R.ofQ py)]
    (e1 := .add (.mul (.var 0) (.const (mq (m * m)))) (.mul (.var 1) (.const (mq (m * m)))))
    (e2 := .mul (.add (.var 0) (.var 1)) (.const (mq (m * m)))) fun v => by qring

/-- `∮` depends only on the boundary. -/
theorem rint_congr_bd {F G : Cx → Cx} {r : Rct} {ω1 ω2 : Nat → Nat} (hF : UCS r.In F ω1)
    (hG : UCS r.In G ω2) {M1 M2 : Nat} (hM1 : r.Bd M1) (hM2 : r.Bd M2)
    (eh : ∀ y t, (y = r.y1 ∨ y = r.y2) → Eqv (F (hp y r.x1 r.x2 t)) (G (hp y r.x1 r.x2 t)))
    (ev : ∀ x t, (x = r.x1 ∨ x = r.x2) → Eqv (F (vp x r.y1 r.y2 t)) (G (vp x r.y1 r.y2 t))) :
    Eqv (rint F r hF hM1) (rint G r hG hM2) :=
  add_respects (add_respects (add_respects
    (intI_congr _ _ _ _ _ _ fun t => eh _ t (Or.inl rfl))
    (intI_congr _ _ _ _ _ _ fun t => mul_respects (ev _ t (Or.inr rfl)) (eqv_refl _)))
    (neg_respects (intI_congr _ _ _ _ _ _ fun t => eh _ t (Or.inr rfl))))
    (neg_respects (intI_congr _ _ _ _ _ _ fun t => mul_respects (ev _ t (Or.inl rfl))
      (eqv_refl _)))

theorem cmul4_alg (c B V T L : Cx) :
    Eqv (c * B + c * V + -(c * T) + -(c * L)) (c * (B + V + -T + -L)) :=
  ⟨RE.eqv [c.re, c.im, B.re, B.im, V.re, V.im, T.re, T.im, L.re, L.im]
    (e1 := .add (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))
      (.neg (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))))
      (.neg (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9))))))
    (e2 := .add (.mul (.var 0) (.add (.add (.add (.var 2) (.var 4)) (.neg (.var 6)))
      (.neg (.var 8)))) (.neg (.mul (.var 1) (.add (.add (.add (.var 3) (.var 5))
        (.neg (.var 7))) (.neg (.var 9)))))) fun v => by qring,
   RE.eqv [c.re, c.im, B.re, B.im, V.re, V.im, T.re, T.im, L.re, L.im]
    (e1 := .add (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
      (.neg (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))))
      (.neg (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8)))))
    (e2 := .add (.mul (.var 0) (.add (.add (.add (.var 3) (.var 5)) (.neg (.var 7)))
      (.neg (.var 9)))) (.mul (.var 1) (.add (.add (.add (.var 2) (.var 4)) (.neg (.var 6)))
        (.neg (.var 8))))) fun v => by qring⟩

theorem uci_congr {f g : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω)
    (e : ∀ t, Eqv (f t) (g t)) : UCI g M ω :=
  fun k t t' a b hh => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (e t))
    (neg_respects (eqv_symm (e t'))))) (h k t t' a b hh)

/-- **`∮ c F = c ∮ F`.** -/
theorem rint_cmul (c : Cx) {F : Cx → Cx} {r : Rct} {ω ω' : Nat → Nat} (hF : UCS r.In F ω)
    (hcF : UCS r.In (fun z => c * F z) ω') {M : Nat} (hM : r.Bd M) :
    Eqv (rint (fun z => c * F z) r hcF hM) (c * rint F r hF hM) := by
  have hx := Q.le_of_lt r.hx
  have hy := Q.le_of_lt r.hy
  have uR := vp_uci hcF hx (Q.le_refl _) M
  have uL := vp_uci hcF (Q.le_refl _) hx M
  have uR' := uci_congr uR fun t => mul_assoc c (F (vp r.x2 r.y1 r.y2 t)) cI
  have uL' := uci_congr uL fun t => mul_assoc c (F (vp r.x1 r.y1 r.y2 t)) cI
  have eR := eqv_trans (intI_congr uR uR' hM.y1 hM.y2 hM.y1 hM.y2 fun t => mul_assoc _ _ _)
    (intI_cmul c (vp_uci hF hx (Q.le_refl _) M) uR' hM.y1 hM.y2)
  have eL := eqv_trans (intI_congr uL uL' hM.y1 hM.y2 hM.y1 hM.y2 fun t => mul_assoc _ _ _)
    (intI_cmul c (vp_uci hF (Q.le_refl _) hx M) uL' hM.y1 hM.y2)
  have eB := intI_cmul c (hp_uci hF (Q.le_refl _) hy M) (hp_uci hcF (Q.le_refl _) hy M) hM.x1 hM.x2
  have eT := intI_cmul c (hp_uci hF hy (Q.le_refl _) M) (hp_uci hcF hy (Q.le_refl _) M) hM.x1 hM.x2
  exact eqv_trans (add_respects (add_respects (add_respects eB eR) (neg_respects eT))
    (neg_respects eL)) (cmul4_alg _ _ _ _ _)

theorem hasDerivOnD_congr {D : Cx → Prop} {F F' G : (z : Cx) → D z → Cx} {ω : Nat → Nat}
    (hF : HasDerivOnD D F G ω) (e : ∀ z hz, Eqv (F z hz) (F' z hz)) : HasDerivOnD D F' G ω :=
  fun k z h hz hzh hh => R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (eqv_symm (e _ _)) (neg_respects (eqv_symm (e _ _)))) (eqv_refl _))) (hF k z h hz hzh hh)

/-! ## Points far from `p` -/

/-- `z` is at `ℓ^∞`-distance at least `1/(E+1)` from `p`. -/
abbrev Far (px py : Q) (E : Nat) (z : Cx) : Prop :=
  R.Le (R.ofQ (invSucc E)) (R.abs (z.re + -R.ofQ px)) ∨
    R.Le (R.ofQ (invSucc E)) (R.abs (z.im + -R.ofQ py))

theorem sq_ge {a : R} {e : Q} (he : Q.Le 0 e) (h : R.Le (R.ofQ e) (R.abs a)) :
    R.Le (R.ofQ (e * e)) (a * a) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (e * e)) (e2 := .mul (.const e) (.const e))
    fun _ => Q.eqv_refl _)) (R.le_trans (rmul_le2 h h (R.abs_nonneg a) (R.ofQ_le he))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv a a))
        (R.abs_of_nonneg (R.mul_self_nonneg a)))))

theorem sq_one (E : Nat) :
    Q.Eqv (invSucc 0) (mq ((E + 1) * (E + 1)) * (invSucc E * invSucc E)) := by
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem far_key {E E' : Nat} (hE : E ≤ E') {a b : R} (ha : R.Le (R.ofQ (invSucc E)) (R.abs a)) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((E' + 1) * (E' + 1))) * (a * a + b * b)) := by
  have h2 := sq_ge (invSucc_nonneg E') (R.le_trans (R.ofQ_le (invSucc_anti hE)) ha)
  have h3 : R.Le (a * a) (a * a + b * b) :=
    R.le_trans (R.le_of_eqv (RE.eqv [a * a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg b))
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (sq_one E')) (RE.eqv []
    (e1 := .const (mq ((E' + 1) * (E' + 1)) * (invSucc E' * invSucc E')))
    (e2 := .mul (.const (mq ((E' + 1) * (E' + 1)))) (.const (invSucc E' * invSucc E')))
    fun _ => Q.eqv_refl _))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans h2 h3))

theorem far_dsq {px py : Q} {E E' : Nat} (hE : E ≤ E') {z : Cx} (h : Far px py E z) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((E' + 1) * (E' + 1))) * dsq px py z) := by
  rcases h with h | h
  · exact far_key hE h
  · exact R.le_trans (far_key hE h) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (RE.eqv [z.re + -R.ofQ px, z.im + -R.ofQ py]
        (e1 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
        (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring)))

theorem far_norm {px py : Q} {E : Nat} {z : Cx} (h : Far px py E z) :
    R.Le (R.ofQ (invSucc E)) (norm (z + -ctr px py)) := by
  change R.Le _ (R.abs (z.re + -R.ofQ px) + R.abs (z.im + -R.ofQ py))
  rcases h with h | h
  · exact R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (z.re + -R.ofQ px)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))
  · exact R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (z.im + -R.ofQ py)]
      (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2))
      (R.add_le_add (R.abs_nonneg _) (R.le_refl _)))

/-- On far points, the two kernels agree. -/
theorem kern_far {px py : Q} {E E' : Nat} (hE : E ≤ E') {z : Cx} (h : Far px py E z) :
    Eqv (kern px py (E' + 1) z) (kern px py (E + 1) z) :=
  eqv_trans (kern_eq_inv (far_dsq hE h) ⟨E, far_norm h⟩)
    (eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl E) h) ⟨E, far_norm h⟩))

theorem ucs_const (D : Cx → Prop) (c : Cx) : UCS D (fun _ => c) (fun k => k) :=
  fun k _ _ _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero c)))
    (R.ofQ_le (invSucc_nonneg k))

theorem pbox_norm {px py : Q} {B : Nat} {z : Cx} (hz : PBox px py B z) :
    R.Le (norm (z + -ctr px py)) (R.ofQ (mq (2 * B))) :=
  R.le_trans (R.add_le_add hz.1 hz.2) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq B)) (.const (mq B))) (e2 := .const (mq (2 * B))) fun v => by qr2))

theorem kern_bd_box {px py : Q} {m B : Nat} {z : Cx} (hz : PBox px py B z) :
    R.Le (norm (kern px py m z)) (R.ofQ (mq (2 * B * (m * m)))) :=
  R.le_trans (kern_norm_le px py m z) (R.le_trans (R.mul_le_mul_nonneg (pbox_norm hz)
    (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (2 * B))) (.const (mq (m * m))))
      (e2 := .const (mq (2 * B * (m * m)))) fun v => by qr2)))

section
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {r0 : Rct} {ω : Nat → Nat}
  (hF : UCS r0.In F ω) {G : (z : Cx) → r0.In z → Cx} {ωd : Nat → Nat}
  (hD : HasDerivOnD r0.In (fun z _ => F z) G ωd) {BF BG : Nat}
  (hFB : ∀ z, r0.In z → R.Le (norm (F z)) (R.ofQ (mq BF)))
  (hGB : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq BG))) {M : Nat} (hM1 : 1 ≤ M)

include hFe hD hFB hGB hM1 in
/-- **Rectangles away from `p` contribute `0`.** -/
theorem far_zero {px py : Q} {E E' : Nat} (hE : E ≤ E') (q : Rct) (sub : ∀ z, q.In z → r0.In z)
    (hfar : ∀ z, q.In z → Far px py E z) {ωK : Nat → Nat}
    (hH : UCS q.In (fun z => F z * kern px py (E' + 1) z) ωK) (hMq : q.Bd M) :
    Eqv (rint (fun z => F z * kern px py (E' + 1) z) q hH hMq) (ofR (R.ofQ 0)) := by
  have hS := addD (D := q.In) (id_hasDerivOnD q.In) (const_hasDerivOnD q.In (-ctr px py))
  have hI := invD (F := fun z _ => z + -ctr px py) hS (fun _ _ => bd_add one_le_mq1 zero_le_mq0)
    (fun z hz => far_norm (hfar z hz))
  have hK := hasDerivOnD_congr hI (F' := fun z _ => kern px py (E' + 1) z) fun z hz =>
    eqv_symm (kern_eq_inv (far_dsq hE (hfar z hz)) ⟨E, far_norm (hfar z hz)⟩)
  have hFd := hasDerivOnD_mono (D' := q.In) (fun z hz => sub z hz) hD
  have hKb : ∀ z (hz : q.In z), R.Le (norm (kern px py (E' + 1) z)) (R.ofQ (mq (2 * (E + 1)))) :=
    fun z hz => R.le_of_eqv_of_le (norm_respects (kern_eq_inv (far_dsq hE (hfar z hz))
      ⟨E, far_norm (hfar z hz)⟩)) (inv_bdK ⟨E, far_norm (hfar z hz)⟩ rfl)
  have hM := mulD hFd hK (fun z hz => hFB z (sub z hz)) (fun z hz => hGB z (sub z hz)) hKb
    (fun z hz => bd_neg (bd_mul (bd_add one_le_mq1 zero_le_mq0)
      (bd_mul (inv_bdK ⟨E, far_norm (hfar z hz)⟩ rfl) (inv_bdK ⟨E, far_norm (hfar z hz)⟩ rfl))))
  exact rect_cauchy (F := fun z => F z * kern px py (E' + 1) z)
    (fun h => mul_respects (hFe h) (kern_respects _ _ _ h)) hH hM hM1 q (fun _ hz => hz) hMq

end

theorem split3_alg (a b k : Cx) : Eqv (a * k) (b * k + (a + -b) * k) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, k.re, k.im]
    (e1 := .add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
    (e2 := .add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))
      (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1)
        (.neg (.var 3))) (.var 5))))) fun v => by qring,
   RE.eqv [a.re, a.im, b.re, b.im, k.re, k.im]
    (e1 := .add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
    (e2 := .add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))
      (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1)
        (.neg (.var 3))) (.var 4)))) fun v => by qring⟩

theorem cancelc_alg (b c X : Cx) : Eqv ((b * c + X) + -(c * b)) X :=
  ⟨RE.eqv [b.re, b.im, c.re, c.im, X.re]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
      (.neg (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))))
    (e2 := .var 4) fun v => by qring,
   RE.eqv [b.re, b.im, c.re, c.im, X.im]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))
      (.neg (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))))
    (e2 := .var 4) fun v => by qring⟩

section
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {r0 : Rct} {ω : Nat → Nat}
  (hF : UCS r0.In F ω) {G : (z : Cx) → r0.In z → Cx} {ωd : Nat → Nat}
  (hD : HasDerivOnD r0.In (fun z _ => F z) G ωd) {BF BG : Nat}
  (hFB : ∀ z, r0.In z → R.Le (norm (F z)) (R.ofQ (mq BF)))
  (hGB : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq BG))) {M : Nat} (hM1 : 1 ≤ M)

include hFe hF hD hFB hGB hM1 in
/-- **The square estimate**: `‖∮_S F kern − 2πi F(p)‖ ≤ 16 (B' + 1) (|Δx| + |Δy|)`. -/
theorem square_est {px py : Q} {E C : Nat} (subS : ∀ z, (sqR px py E).In z → r0.In z)
    (hp0 : r0.In (ctr px py)) (hεd : Q.Le (invSucc E + invSucc E) (invSucc (ωd 0)))
    (hpx : Q.Le (Q.abs px) (mq C)) (hpy : Q.Le (Q.abs py) (mq C)) (hMS : (sqR px py E).Bd M)
    {ωK : Nat → Nat} (hH : UCS (sqR px py E).In (fun z => F z * kern px py (E + 1) z) ωK) :
    R.Le (norm (rint (fun z => F z * kern px py (E + 1) z) (sqR px py E) hH hMS +
        -(c2pi * F (ctr px py))))
      (R.ofQ (mq 4 * mq (4 * (BG + 1)) * (Q.abs ((sqR px py E).x2 - (sqR px py E).x1) +
        Q.abs ((sqR px py E).y2 - (sqR px py E).y1)))) := by
  have hK : UCS (sqR px py E).In (kern px py (E + 1)) _ :=
    (kern_ucs px py (E + 1) 1).mono fun _ hz => sq_box px py E hz
  have hKb : ∀ z, (sqR px py E).In z →
      R.Le (norm (kern px py (E + 1) z)) (R.ofQ (mq (2 * 1 * ((E + 1) * (E + 1))))) :=
    fun z hz => kern_bd_box (sq_box px py E hz)
  have hFS := hF.mono subS
  have hA := ucs_mul (ucs_const _ (F (ctr px py))) hK (fun _ _ => hFB _ hp0) hKb
  have hErr := ucs_mul (ucs_add hFS (ucs_neg (ucs_const _ (F (ctr px py))))) hK
    (fun z hz => bd_add (hFB z (subS z hz)) (bd_neg (hFB _ hp0))) hKb
  have hSum := ucs_add hA hErr
  have e1 := rint_congr hH hSum hMS hMS fun z _ => split3_alg (F z) (F (ctr px py))
    (kern px py (E + 1) z)
  have e2 := rint_add hA hErr hSum hMS
  have e3 := rint_cmul (F (ctr px py)) hK hA hMS
  have e4 := winding_square px py E hpx hpy hMS hM1
  have hE : ∀ z, (sqR px py E).In z → R.Le (norm ((F z + -F (ctr px py)) * kern px py (E + 1) z))
      (R.ofQ (mq (4 * (BG + 1)))) := by
    intro z hz
    have hn : R.Le (norm (z + -ctr px py)) (R.ofQ (invSucc E + invSucc E)) :=
      R.le_trans (R.add_le_add (abs_le_half_width hz.1.1 hz.1.2)
        (abs_le_half_width hz.2.1 hz.2.2)) (R.le_of_eqv R.ofQ_add)
    have d := hD 0 (ctr px py) (z + -ctr px py) hp0
      (Rct.In_respects (eqv_symm (cz_alg _ _)) (subS z hz)) (R.le_trans hn (R.ofQ_le hεd))
    have dl := diff_le_of_rem (hGB _ hp0) d
    have hFd : R.Le (norm (F z + -F (ctr px py)))
        (R.ofQ (mq (BG + 1)) * norm (z + -ctr px py)) :=
      R.le_of_eqv_of_le (norm_respects (add_respects (hFe (eqv_symm (cz_alg _ _)))
        (eqv_refl _))) dl
    have hKz := kern_norm_le px py (E + 1) z
    have hn0 := norm_nonneg (z + -ctr px py)
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hFd hKz
      (R.ofQ_mul_nonneg (ofInt_nonneg _) hn0) (norm_nonneg _)) ?_)
    refine R.le_trans (rmul_le2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hn)
      (R.mul_le_mul_nonneg hn (R.ofQ_le (ofInt_nonneg _)))
      (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.ofQ_le (add_nonneg (invSucc_nonneg _)
        (invSucc_nonneg _)))) (R.mul_nonneg hn0 (R.ofQ_le (ofInt_nonneg _)))) ?_
    exact R.le_of_eqv (RE.eqv []
      (e1 := .mul (.mul (.const (mq (BG + 1))) (.const (invSucc E + invSucc E)))
        (.mul (.const (invSucc E + invSucc E)) (.const (mq ((E + 1) * (E + 1))))))
      (e2 := .const (mq (4 * (BG + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))
  have b := rint_bound hErr hMS (ofInt_nonneg _) hE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_trans e1 (eqv_trans e2
    (add_respects (eqv_trans e3 (mul_respects (eqv_refl _) e4)) (eqv_refl _)))) (eqv_refl _))
    (cancelc_alg _ _ _))) b

end

theorem Q.add_neg_le {c a b : Q} (h : Q.Le b a) : Q.Le (c + -a) (c + -b) :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (c + -a))
    (e2 := .add (.const c) (.neg (.const a))) fun _ => Q.eqv_refl _)) (R.le_trans
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le h))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const c) (.neg (.const b))) (e2 := .const (c + -b)) fun _ => Q.eqv_refl _))))

theorem far_re_le {x : R} {c e : Q} (h : R.Le x (R.ofQ (c + -e))) :
    R.Le (R.ofQ e) (R.abs (x + -R.ofQ c)) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const e)
    (e2 := .add (.const c) (.neg (.const (c + -e)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h))
      (R.le_of_eqv (RE.eqv [x] (e1 := .add (.const c) (.neg (.var 0)))
        (e2 := .neg (.add (.var 0) (.neg (.const c)))) fun v => by qring))))
    (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))

theorem far_re_ge {x : R} {c e : Q} (h : R.Le (R.ofQ (c + e)) x) :
    R.Le (R.ofQ e) (R.abs (x + -R.ofQ c)) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const e)
    (e2 := .add (.const (c + e)) (.neg (.const c))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring)) (R.add_le_add h (R.le_refl _))) (R.le_abs_self' _)

theorem mid_sym (c e : Q) : Q.Eqv (Q.mid (c + -e) (c + e)) c := by
  unfold Q.mid Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

theorem ctr_in_sq (px py : Q) (E : Nat) : (sqR px py E).In (ctr px py) :=
  ⟨⟨R.ofQ_le (Q.le_of_le_of_eqv (Q.le_of_lt (Q.mid_gt (Q.sq_lt px E))) (mid_sym px _)),
    R.ofQ_le (Q.le_of_eqv_of_le (mid_sym px _) (Q.le_of_lt (Q.mid_lt (Q.sq_lt px E))))⟩,
   ⟨R.ofQ_le (Q.le_of_le_of_eqv (Q.le_of_lt (Q.mid_gt (Q.sq_lt py E))) (mid_sym py _)),
    R.ofQ_le (Q.le_of_eqv_of_le (mid_sym py _) (Q.le_of_lt (Q.mid_lt (Q.sq_lt py E))))⟩⟩

theorem eps_bd {E n K : Nat} (_hE : 2 * (K + 1) ≤ E + 1) (hn : n ≤ E) (BG : Nat) (px py : Q) :
    Q.Le (mq 4 * mq (4 * (BG + 1)) * ((px + invSucc E + -(px + -invSucc E)) +
      (py + invSucc E + -(py + -invSucc E)))) (ofInt ((64 * (BG + 1) : Nat) : Int) * invSucc n) :=
  Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
      invSucc, Int.natCast_mul]; first | iring | (push_cast; iring) :
      Q.Eqv (mq 4 * mq (4 * (BG + 1)) * ((px + invSucc E + -(px + -invSucc E)) +
        (py + invSucc E + -(py + -invSucc E)))) (ofInt ((64 * (BG + 1) : Nat) : Int) * invSucc E)))
    (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (invSucc_nonneg E) (invSucc_anti hn))

theorem eps_d {E K : Nat} (hE : 2 * (K + 1) ≤ E + 1) : Q.Le (invSucc E + invSucc E) (invSucc K) :=
  Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
      Int.natCast_mul]; first | iring | (push_cast; iring) :
      Q.Eqv (invSucc E + invSucc E) (ofInt ((2 : Nat) : Int) * invSucc E)))
    (ofInt_mul_invSucc_le hE)

section
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {r0 : Rct} {ω : Nat → Nat}
  (hF : UCS r0.In F ω) {G : (z : Cx) → r0.In z → Cx} {ωd : Nat → Nat}
  (hD : HasDerivOnD r0.In (fun z _ => F z) G ωd) {BF BG : Nat}
  (hFB : ∀ z, r0.In z → R.Le (norm (F z)) (R.ofQ (mq BF)))
  (hGB : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq BG))) {M : Nat} (hM1 : 1 ≤ M)

include hFe hF hD hFB hGB hM1 in
/-- **The Cauchy integral formula for rectangles**: for a rational point `p` inside `r`,
  `∮_{∂r} F(z) kern(z) dz = 2πi F(p)`, `kern = 1/(z − p)` on `∂r`. -/
theorem rect_cif {px py : Q} {C B E0 : Nat} (hpx : Q.Le (Q.abs px) (mq C))
    (hpy : Q.Le (Q.abs py) (mq C)) (r : Rct) (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M)
    (hbox : ∀ z, r.In z → PBox px py B z)
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {ωH : Nat → Nat} (hH : UCS r.In (fun z => F z * kern px py (E0 + 1) z) ωH) :
    Eqv (rint (fun z => F z * kern px py (E0 + 1) z) r hH hM) (c2pi * F (ctr px py)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 64 * (BG + 1)) fun n => ?_)
  obtain ⟨E, hE⟩ : ∃ E, E = E0 + 2 * ωd 0 + n + 2 := ⟨_, rfl⟩
  have hE0 : E0 ≤ E := by omega
  have hε := invSucc_anti hE0
  have c1 : Q.Lt r.x1 (px + -invSucc E) := Q.lt_of_lt_of_le hx1 (Q.add_neg_le hε)
  have c2 := Q.sq_lt px E
  have c3 : Q.Lt (px + invSucc E) r.x2 := Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) hε) hx2
  have d1 : Q.Lt r.y1 (py + -invSucc E) := Q.lt_of_lt_of_le hy1 (Q.add_neg_le hε)
  have d2 := Q.sq_lt py E
  have d3 : Q.Lt (py + invSucc E) r.y2 := Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) hε) hy2
  have bx1 := Q.abs_le_between hM.x1 hM.x2 (Q.le_of_lt c1) (Q.le_of_lt (Q.lt_trans c2 c3))
  have bx2 := Q.abs_le_between hM.x1 hM.x2 (Q.le_of_lt (Q.lt_trans c1 c2)) (Q.le_of_lt c3)
  have by1 := Q.abs_le_between hM.y1 hM.y2 (Q.le_of_lt d1) (Q.le_of_lt (Q.lt_trans d2 d3))
  have by2 := Q.abs_le_between hM.y1 hM.y2 (Q.le_of_lt (Q.lt_trans d1 d2)) (Q.le_of_lt d3)
  have hHe : ∀ {a b : Cx}, Eqv a b →
      Eqv (F a * kern px py (E + 1) a) (F b * kern px py (E + 1) b) :=
    fun h => mul_respects (hFe h) (kern_respects _ _ _ h)
  have hHr : UCS r.In (fun z => F z * kern px py (E + 1) z) _ :=
    ucs_mul (hF.mono sub) ((kern_ucs px py (E + 1) B).mono hbox) (fun z hz => hFB z (sub z hz))
      (fun z hz => kern_bd_box (hbox z hz))
  -- the boundary only sees the coarse kernel
  have e0 := rint_congr_bd hH hHr hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact mul_respects (eqv_refl _) (eqv_symm (kern_far hE0
          (Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1))))))
      · exact mul_respects (eqv_refl _) (eqv_symm (kern_far hE0
          (Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2)))))))
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact mul_respects (eqv_refl _) (eqv_symm (kern_far hE0
          (Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1))))))
      · exact mul_respects (eqv_refl _) (eqv_symm (kern_far hE0
          (Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2)))))))
  -- the cuts
  have g1 := glueV hHe hHr hM c1 (Q.lt_trans c2 c3) bx1
  have hR1 : UCS (r.right _ (Q.lt_trans c2 c3)).In (fun z => F z * kern px py (E + 1) z) _ :=
    hHr.mono fun _ hz => right_in (r := r) (h := Q.lt_trans c2 c3) (Q.le_of_lt c1) hz
  have g2 := glueV hHe hR1 ⟨bx1, hM.x2, hM.y1, hM.y2⟩ (r := r.right _ (Q.lt_trans c2 c3)) c2 c3 bx2
  have hRM : UCS ((r.right _ (Q.lt_trans c2 c3)).left _ c2).In
      (fun z => F z * kern px py (E + 1) z) _ :=
    hR1.mono fun _ hz => left_in (r := r.right _ (Q.lt_trans c2 c3)) (h := c2) (Q.le_of_lt c3) hz
  have g3 := glueH hHe hRM ⟨bx1, bx2, hM.y1, hM.y2⟩ (r := (r.right _ (Q.lt_trans c2 c3)).left _ c2)
    d1 (Q.lt_trans d2 d3) by1
  have hRM1 : UCS (((r.right _ (Q.lt_trans c2 c3)).left _ c2).up _ (Q.lt_trans d2 d3)).In
      (fun z => F z * kern px py (E + 1) z) _ :=
    hRM.mono fun _ hz => up_in (r := (r.right _ (Q.lt_trans c2 c3)).left _ c2) (h := Q.lt_trans d2
      d3) (Q.le_of_lt d1) hz
  have g4 := glueH hHe hRM1 ⟨bx1, bx2, by1, hM.y2⟩
    (r := ((r.right _ (Q.lt_trans c2 c3)).left _ c2).up _ (Q.lt_trans d2 d3)) d2 d3 by2
  -- the far pieces vanish
  have z1 := far_zero hFe hD hFB hGB hM1 (Nat.le_refl E) (r.left _ c1)
    (fun z hz => sub z (left_in (r := r) (h := c1) (Q.le_of_lt (Q.lt_trans c2 c3)) hz))
    (fun z hz => Or.inl (far_re_le hz.1.2))
    (hHr.mono fun _ hz => left_in (r := r) (h := c1) (Q.le_of_lt (Q.lt_trans c2 c3)) hz)
    ⟨hM.x1, bx1, hM.y1, hM.y2⟩
  have z2 := far_zero hFe hD hFB hGB hM1 (Nat.le_refl E) ((r.right _ (Q.lt_trans c2 c3)).right _ c3)
    (fun z hz => sub z (right_in (r := r) (h := Q.lt_trans c2 c3) (Q.le_of_lt c1)
      (right_in (r := r.right _ (Q.lt_trans c2 c3)) (h := c3) (Q.le_of_lt c2) hz)))
    (fun z hz => Or.inl (far_re_ge hz.1.1))
    (hR1.mono fun _ hz => right_in (r := r.right _ (Q.lt_trans c2 c3)) (h := c3) (Q.le_of_lt c2) hz)
    ⟨bx2, hM.x2, hM.y1, hM.y2⟩
  have z3 := far_zero hFe hD hFB hGB hM1 (Nat.le_refl E)
    (((r.right _ (Q.lt_trans c2 c3)).left _ c2).down _ d1)
    (fun z hz => sub z (right_in (r := r) (h := Q.lt_trans c2 c3) (Q.le_of_lt c1)
      (left_in (r := r.right _ (Q.lt_trans c2 c3)) (h := c2) (Q.le_of_lt c3) (down_in (r :=
        (r.right _ (Q.lt_trans c2 c3)).left _ c2) (h := d1) (Q.le_of_lt (Q.lt_trans d2 d3)) hz))))
    (fun z hz => Or.inr (far_re_le hz.2.2))
    (hRM.mono fun _ hz => down_in (r := (r.right _ (Q.lt_trans c2 c3)).left _ c2) (h := d1)
      (Q.le_of_lt (Q.lt_trans d2 d3)) hz)
    ⟨bx1, bx2, hM.y1, by1⟩
  have z4 := far_zero hFe hD hFB hGB hM1 (Nat.le_refl E)
    ((((r.right _ (Q.lt_trans c2 c3)).left _ c2).up _ (Q.lt_trans d2 d3)).up _ d3)
    (fun z hz => sub z (right_in (r := r) (h := Q.lt_trans c2 c3) (Q.le_of_lt c1)
      (left_in (r := r.right _ (Q.lt_trans c2 c3)) (h := c2) (Q.le_of_lt c3) (up_in (r := (r.right
        _ (Q.lt_trans c2 c3)).left _ c2) (h := Q.lt_trans d2 d3) (Q.le_of_lt d1)
        (up_in (r := ((r.right _ (Q.lt_trans c2 c3)).left _ c2).up _ (Q.lt_trans d2 d3)) (h := d3)
          (Q.le_of_lt d2) hz)))))
    (fun z hz => Or.inr (far_re_ge hz.2.1))
    (hRM1.mono fun _ hz => up_in (r := ((r.right _ (Q.lt_trans c2 c3)).left _ c2).up _ (Q.lt_trans
      d2 d3)) (h := d3) (Q.le_of_lt d2) hz)
    ⟨bx1, bx2, by2, hM.y2⟩
  -- the square
  have subS : ∀ z, (sqR px py E).In z → r0.In z := fun z hz =>
    sub z (right_in (r := r) (h := Q.lt_trans c2 c3) (Q.le_of_lt c1)
      (left_in (r := r.right _ (Q.lt_trans c2 c3)) (h := c2) (Q.le_of_lt c3) (up_in (r := (r.right
        _ (Q.lt_trans c2 c3)).left _ c2) (h := Q.lt_trans d2 d3) (Q.le_of_lt d1)
        (down_in (r := ((r.right _ (Q.lt_trans c2 c3)).left _ c2).up _ (Q.lt_trans d2 d3)) (h :=
          d2) (Q.le_of_lt d3) hz))))
  have sq := square_est hFe hF hD hFB hGB hM1 subS (subS _ (ctr_in_sq px py E))
    (eps_d (K := ωd 0) (by omega)) hpx hpy (M := M) ⟨bx1, bx2, by1, by2⟩
    (hRM1.mono fun _ hz => down_in (r := ((r.right _ (Q.lt_trans c2 c3)).left _ c2).up _
      (Q.lt_trans d2 d3)) (h := d2) (Q.le_of_lt d3) hz)
  have hM1' := eqv_trans (eqv_symm g4) (eqv_trans (add_respects (eqv_refl _) z4)
    (eqv_symm (add_zero' _)))
  have hM' := eqv_trans (eqv_symm g3) (eqv_trans (add_respects z3 hM1') (zero_add' _))
  have hR1' := eqv_trans (eqv_symm g2) (eqv_trans (add_respects hM' z2) (eqv_symm (add_zero' _)))
  have chain := eqv_trans (eqv_symm g1) (eqv_trans (add_respects z1 hR1') (zero_add' _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans e0 chain) (eqv_refl _)))
    (R.le_trans sq (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv []
      (e1 := .const (ofInt ((64 * (BG + 1) : Nat) : Int) * invSucc n))
      (e2 := .add (.const 0) (.const (ofInt ((64 * (BG + 1) : Nat) : Int) * invSucc n)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
          invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))))
  exact Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg 4) (ofInt_nonneg _)) (Q.le_refl _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Q.add_le_add (abs_side_le (Q.le_of_lt c2))
      (abs_side_le (Q.le_of_lt d2)))) (eps_bd (K := ωd 0) (by omega) (by omega) BG px py)

end

end Cx

end TDLean.Constructive

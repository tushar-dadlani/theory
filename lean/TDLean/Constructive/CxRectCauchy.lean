/-
  TDLean.Constructive.CxRectCauchy -- **Cauchy's theorem for rectangles** (Bishop's proof by
  quadrisection; no continuity of `F'` needed).

  Let `F` be uniformly continuous on a rectangle `r₀` and have a derivative there with one
  modulus `ω` (`Cx.HasDerivOnD`). For a sub-rectangle `r` of size `s = Δx + Δy`:
  * if `s ≤ 1/(ω k + 1)`: around the centre `c`, `F = F(c) + F'(c)(z − c) + E` with
    `‖E‖ ≤ s/(k+1)`; the affine part integrates to `0` (`Cx.rint_aff`), so
    `‖∮ F‖ ≤ 4 s²/(k+1)` (`Cx.base_bound`);
  * cutting into four quarters (`Cx.glueV`, `Cx.glueH`) keeps `4 s²/(k+1)`, since
    `4 (s/2)² = s²` (`Cx.quad_bound`);
  * as `k` is arbitrary, **`∮_{∂r} F = 0`** (`Cx.rect_cauchy`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRectInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Midpoints -/

/-- `(a + b)/2`. -/
def Q.mid (a b : Q) : Q := (a + b) * invSucc 1

theorem Q.mid_gt {a b : Q} (h : Q.Lt a b) : Q.Lt a (Q.mid a b) := by
  have h2 := Int.mul_lt_mul_of_pos_right h (den_pos_int a)
  unfold Q.mid; unfold Q.Lt at *
  simp only [add_num, add_den, mul_num, mul_den, invSucc, Int.natCast_mul] at *
  push_cast at *
  iring_nf at h2 ⊢
  omega

theorem Q.mid_lt {a b : Q} (h : Q.Lt a b) : Q.Lt (Q.mid a b) b := by
  have h2 := Int.mul_lt_mul_of_pos_right h (den_pos_int b)
  unfold Q.mid; unfold Q.Lt at *
  simp only [add_num, add_den, mul_num, mul_den, invSucc, Int.natCast_mul] at *
  push_cast at *
  iring_nf at h2 ⊢
  omega

theorem Q.abs_le_between {a b q : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (h1 : Q.Le a q) (h2 : Q.Le q b) : Q.Le (Q.abs q) (mq M) :=
  R.ofQ_le_reflect (R.abs_le_of_both (R.le_trans (R.ofQ_le h2) (R.le_trans (R.le_abs_self' _)
    (R.ofQ_le hb))) (R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_trans (R.le_abs_self' _)
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.ofQ_le ha)))))

namespace Cx

/-- The size `Δx + Δy` of a rectangle. -/
def Rct.sz (r : Rct) : Q := (r.x2 + -r.x1) + (r.y2 + -r.y1)

/-- The centre of a rectangle. -/
def Rct.ctr (r : Rct) : Cx := ⟨R.ofQ (Q.mid r.x1 r.x2), R.ofQ (Q.mid r.y1 r.y2)⟩

theorem Rct.In_respects {r : Rct} {a b : Cx} (h : Eqv a b) (ha : r.In a) : r.In b :=
  ⟨⟨R.le_trans ha.1.1 (R.le_of_eqv h.1), R.le_trans (R.le_of_eqv (R.eqv_symm h.1)) ha.1.2⟩,
    ⟨R.le_trans ha.2.1 (R.le_of_eqv h.2), R.le_trans (R.le_of_eqv (R.eqv_symm h.2)) ha.2.2⟩⟩

theorem Rct.ctr_in (r : Rct) : r.In r.ctr :=
  ⟨⟨R.ofQ_le (Q.le_of_lt (Q.mid_gt r.hx)), R.ofQ_le (Q.le_of_lt (Q.mid_lt r.hx))⟩,
    ⟨R.ofQ_le (Q.le_of_lt (Q.mid_gt r.hy)), R.ofQ_le (Q.le_of_lt (Q.mid_lt r.hy))⟩⟩

theorem abs_sub_mid {x m : R} {a b : Q} (hx1 : R.Le (R.ofQ a) x) (hx2 : R.Le x (R.ofQ b))
    (hm1 : R.Le (R.ofQ a) m) (hm2 : R.Le m (R.ofQ b)) : R.Le (R.abs (x + -m)) (R.ofQ (b + -a)) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add hx2 (R.neg_le_neg hm1)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const b) (.neg (.const a))) (e2 := .const (b + -a)) fun _ => Q.eqv_refl _)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x, m] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring)) (R.le_trans
        (R.add_le_add hm2 (R.neg_le_neg hx1)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const b) (.neg (.const a))) (e2 := .const (b + -a))
          fun _ => Q.eqv_refl _))))

/-- Points of a rectangle are within its size of the centre. -/
theorem norm_sub_ctr_le {r : Rct} {z : Cx} (hz : r.In z) :
    R.Le (norm (z + -r.ctr)) (R.ofQ r.sz) := by
  change R.Le (R.abs (z.re + -R.ofQ (Q.mid r.x1 r.x2)) + R.abs (z.im + -R.ofQ (Q.mid r.y1 r.y2)))
    _
  have c := r.ctr_in
  exact R.le_trans (R.add_le_add (abs_sub_mid hz.1.1 hz.1.2 c.1.1 c.1.2)
    (abs_sub_mid hz.2.1 hz.2.2 c.2.1 c.2.2)) (R.le_of_eqv R.ofQ_add)

theorem cz_alg (c z : Cx) : Eqv (c + (z + -c)) z :=
  ⟨RE.eqv [c.re, c.im, z.re, z.im]
    (e1 := (.add (.var 0) (.add (.var 2) (.neg (.var 0)))))
    (e2 := (.var 2))
    fun v => by qring,
  RE.eqv [c.re, c.im, z.re, z.im]
    (e1 := (.add (.var 1) (.add (.var 3) (.neg (.var 1)))))
    (e2 := (.var 3))
    fun v => by qring⟩

theorem spl_alg (A B C : Cx) : Eqv (A + -(B + C)) (A + -B + -C) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))))
    fun v => by qring⟩

theorem back_alg (a b : Cx) : Eqv a (b + (a + -b)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.var 0))
    (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
    fun v => by qring,
  RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.var 1))
    (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
    fun v => by qring⟩

theorem ucs_add {D : Cx → Prop} {F G : Cx → Cx} {ω1 ω2 : Nat → Nat} (hF : UCS D F ω1)
    (hG : UCS D G ω2) : UCS D (fun z => F z + G z) (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) :=
  fun k z w hz hw hzw => R.le_of_eqv_of_le (norm_respects (add2_alg _ _ _ _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (hF _ z w hz hw (R.le_trans hzw (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))
      (hG _ z w hz hw (R.le_trans hzw (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1)))
        (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k)) fun v => by
          simp only [RE.ev]; exact invSucc_double k))))

theorem ucs_neg {D : Cx → Prop} {F : Cx → Cx} {ω : Nat → Nat} (hF : UCS D F ω) :
    UCS D (fun z => -F z) ω :=
  fun k z w hz hw hzw => R.le_of_eqv_of_le (R.eqv_trans (norm_respects (neg2_alg' _ _))
    (norm_neg _)) (hF k z w hz hw hzw)

theorem ucs_aff (D : Cx → Prop) (α β c0 : Cx) :
    UCS D (aff α β c0) (fun k => cxM β * (k + 1)) :=
  fun k _ _ _ _ h => R.le_trans (aff_sub _ _ _ _ _) (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_nonneg _) h) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (cxM β))) (.const (invSucc (cxM β * (k + 1)))))
      (e2 := .const (ofInt ((cxM β : Nat) : Int) * invSucc (cxM β * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem sz_nonneg (r : Rct) : Q.Le 0 r.sz :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.add (.const r.x1) (.neg (.const r.x1))) (.add (.const r.y1) (.neg (.const r.y1))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring))
    (R.le_trans (R.add_le_add (R.add_le_add (R.ofQ_le (Q.le_of_lt r.hx)) (R.le_refl _))
      (R.add_le_add (R.ofQ_le (Q.le_of_lt r.hy)) (R.le_refl _))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const r.x2) (.neg (.const r.x1))) (.add (.const r.y2)
          (.neg (.const r.y1)))) (e2 := .const r.sz) fun _ => Q.eqv_refl _))))

theorem abs_side_le {a b : Q} (h : Q.Le a b) : Q.Le (Q.abs (b - a)) (b + -a) :=
  Q.le_of_eqv (Q.abs_of_nonneg (Q.sub_nonneg' h))

section
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {r0 : Rct} {ω : Nat → Nat}
  (hF : UCS r0.In F ω) {G : (z : Cx) → r0.In z → Cx} {ωd : Nat → Nat}
  (hD : HasDerivOnD r0.In (fun z _ => F z) G ωd) {M : Nat} (hM1 : 1 ≤ M)

include hFe hD hM1 in
/-- **The small-rectangle estimate**: `‖∮ F‖ ≤ 4 s²/(k+1)` for `s ≤ 1/(ω k + 1)`. -/
theorem base_bound {k : Nat} (r : Rct) (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M)
    (hs : Q.Le r.sz (invSucc (ωd k))) :
    R.Le (norm (rint F r (hF.mono sub) hM)) (R.ofQ (mq 4 * (invSucc k * r.sz) * r.sz)) := by
  have hc0 := sub _ r.ctr_in
  have hE : ∀ z, r.In z → R.Le (norm (F z + -aff (F r.ctr) (G r.ctr hc0) r.ctr z))
      (R.ofQ (invSucc k * r.sz)) := fun z hz => by
    have hn := norm_sub_ctr_le hz
    have d := hD k r.ctr (z + -r.ctr) hc0 (Rct.In_respects (eqv_symm (cz_alg _ _)) (sub z hz))
      (R.le_trans hn (R.ofQ_le hs))
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (hFe (eqv_symm (cz_alg _ _)))
      (eqv_refl _)) (spl_alg _ _ _))) (R.le_trans d (R.le_trans (R.mul_le_mul_ofQ
        (invSucc_nonneg _) hn) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc k))
          (.const r.sz)) (e2 := .const (invSucc k * r.sz)) fun _ => Q.eqv_refl _))))
  have hA := ucs_aff r.In (F r.ctr) (G r.ctr hc0) r.ctr
  have hEu := ucs_add (hF.mono sub) (ucs_neg hA)
  have hAE := ucs_add hA hEu
  have e1 := rint_congr (hF.mono sub) hAE hM hM fun z _ => back_alg (F z) (aff (F r.ctr)
    (G r.ctr hc0) r.ctr z)
  have e2 := rint_add hA hEu hAE hM
  have e3 := rint_aff (F r.ctr) (G r.ctr hc0) r.ctr hA hM hM1
  have b := rint_bound hEu hM (Q.mul_nonneg (invSucc_nonneg k) (sz_nonneg r)) hE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e1 (eqv_trans e2 (eqv_trans
    (add_respects e3 (eqv_refl _)) (zero_add' _))))) (R.le_trans b (R.ofQ_le ?_))
  exact Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg 4) (Q.mul_nonneg (invSucc_nonneg k)
    (sz_nonneg r))) (Q.le_refl _) (add_nonneg (Q.le_trans (Q.le_of_eqv (Q.eqv_refl 0))
      (abs_nonneg _)) (abs_nonneg _)) (Q.add_le_add (abs_side_le (Q.le_of_lt r.hx))
      (abs_side_le (Q.le_of_lt r.hy)))

end

theorem half_lo (a b : Q) : Q.Eqv (Q.mid a b + -a) ((b + -a) * invSucc 1) := by
  unfold Q.mid Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

theorem half_hi (a b : Q) : Q.Eqv (b + -Q.mid a b) ((b + -a) * invSucc 1) := by
  unfold Q.mid Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

theorem half_sum {u v X Y : Q} (hu : Q.Eqv u (X * invSucc 1)) (hv : Q.Eqv v (Y * invSucc 1)) :
    Q.Eqv (u + v) ((X + Y) * invSucc 1) :=
  Q.eqv_trans (Q.add_respects hu hv) (by
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, Int.natCast_mul]
    first | iring | (push_cast; iring))

theorem sz_half_step {s : Q} {n K : Nat} (hs : Q.Le s (mq (2 ^ (n + 1)) * invSucc K))
    (h0 : Q.Le 0 s) {s' : Q} (h' : Q.Eqv s' (s * invSucc 1)) : Q.Le s' (mq (2 ^ n) * invSucc K) :=
  Q.le_of_eqv_of_le (Q.eqv_symm h') (Q.le_of_le_of_eqv
    (Q.mul_le_mul h0 hs (invSucc_nonneg 1) (Q.le_refl _))
    (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
        first | iring | (push_cast; iring)))

theorem piece_bd {X : R} {k : Nat} {s s' : Q} (h' : Q.Eqv s' (s * invSucc 1))
    (b : R.Le X (R.ofQ (mq 4 * (invSucc k * s') * s'))) :
    R.Le X (R.ofQ (mq 4 * (invSucc k * (s * invSucc 1)) * (s * invSucc 1))) :=
  R.le_of_le_of_eqv b (R.ofQ_eqv (Q.mul_respects (Q.mul_respects (Q.eqv_refl _)
    (Q.mul_respects (Q.eqv_refl _) h')) h'))

section
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {r0 : Rct} {ω : Nat → Nat}
  (hF : UCS r0.In F ω) {G : (z : Cx) → r0.In z → Cx} {ωd : Nat → Nat}
  (hD : HasDerivOnD r0.In (fun z _ => F z) G ωd) {M : Nat} (hM1 : 1 ≤ M)

include hFe hD hM1 in
/-- **Quadrisection**: `‖∮ F‖ ≤ 4 s²/(k+1)` for `s ≤ 2ⁿ/(ω k + 1)`. -/
theorem quad_bound {k : Nat} (n : Nat) : ∀ (r : Rct) (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M),
    Q.Le r.sz (mq (2 ^ n) * invSucc (ωd k)) →
    R.Le (norm (rint F r (hF.mono sub) hM)) (R.ofQ (mq 4 * (invSucc k * r.sz) * r.sz)) := by
  induction n with
  | zero =>
    intro r sub hM hs
    exact base_bound hFe hF hD hM1 r sub hM (Q.le_of_le_of_eqv hs (one_mul' _))
  | succ n ih =>
    intro r sub hM hs
    have hx1 := Q.mid_gt r.hx
    have hx2 := Q.mid_lt r.hx
    have hy1 := Q.mid_gt r.hy
    have hy2 := Q.mid_lt r.hy
    have hmx : Q.Le (Q.abs (Q.mid r.x1 r.x2)) (mq M) :=
      Q.abs_le_between hM.x1 hM.x2 (Q.le_of_lt hx1) (Q.le_of_lt hx2)
    have hmy : Q.Le (Q.abs (Q.mid r.y1 r.y2)) (mq M) :=
      Q.abs_le_between hM.y1 hM.y2 (Q.le_of_lt hy1) (Q.le_of_lt hy2)
    have hF' : UCS r.In F ω := hF.mono sub
    have g1 := glueV hFe hF' hM hx1 hx2 hmx
    have g2 := glueH hFe (hF'.mono fun _ hz => left_in (h := hx1) (Q.le_of_lt hx2) hz)
      ⟨hM.x1, hmx, hM.y1, hM.y2⟩ (r := r.left _ hx1) hy1 hy2 hmy
    have g3 := glueH hFe (hF'.mono fun _ hz => right_in (h := hx2) (Q.le_of_lt hx1) hz)
      ⟨hmx, hM.x2, hM.y1, hM.y2⟩ (r := r.right _ hx2) hy1 hy2 hmy
    have h0 := sz_nonneg r
    have e1 : Q.Eqv ((r.left _ hx1).down _ hy1).sz (r.sz * invSucc 1) :=
      half_sum (half_lo r.x1 r.x2) (half_lo r.y1 r.y2)
    have e2 : Q.Eqv ((r.left _ hx1).up _ hy2).sz (r.sz * invSucc 1) :=
      half_sum (half_lo r.x1 r.x2) (half_hi r.y1 r.y2)
    have e3 : Q.Eqv ((r.right _ hx2).down _ hy1).sz (r.sz * invSucc 1) :=
      half_sum (half_hi r.x1 r.x2) (half_lo r.y1 r.y2)
    have e4 : Q.Eqv ((r.right _ hx2).up _ hy2).sz (r.sz * invSucc 1) :=
      half_sum (half_hi r.x1 r.x2) (half_hi r.y1 r.y2)
    have b1 := piece_bd e1 (ih ((r.left _ hx1).down _ hy1)
      (fun z hz => sub z (left_in (h := hx1) (Q.le_of_lt hx2)
        (down_in (r := r.left _ hx1) (h := hy1) (Q.le_of_lt hy2) hz)))
      ⟨hM.x1, hmx, hM.y1, hmy⟩ (sz_half_step hs h0 e1))
    have b2 := piece_bd e2 (ih ((r.left _ hx1).up _ hy2)
      (fun z hz => sub z (left_in (h := hx1) (Q.le_of_lt hx2)
        (up_in (r := r.left _ hx1) (h := hy2) (Q.le_of_lt hy1) hz)))
      ⟨hM.x1, hmx, hmy, hM.y2⟩ (sz_half_step hs h0 e2))
    have b3 := piece_bd e3 (ih ((r.right _ hx2).down _ hy1)
      (fun z hz => sub z (right_in (h := hx2) (Q.le_of_lt hx1)
        (down_in (r := r.right _ hx2) (h := hy1) (Q.le_of_lt hy2) hz)))
      ⟨hmx, hM.x2, hM.y1, hmy⟩ (sz_half_step hs h0 e3))
    have b4 := piece_bd e4 (ih ((r.right _ hx2).up _ hy2)
      (fun z hz => sub z (right_in (h := hx2) (Q.le_of_lt hx1)
        (up_in (r := r.right _ hx2) (h := hy2) (Q.le_of_lt hy1) hz)))
      ⟨hmx, hM.x2, hmy, hM.y2⟩ (sz_half_step hs h0 e4))
    refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans (add_respects g2 g3) g1)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
        (R.add_le_add b1 b2)) (R.le_trans (norm_add_le _ _) (R.add_le_add b3 b4))) ?_))
    generalize r.sz = S
    exact R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const (mq 4 * (invSucc k * (S * invSucc 1)) * (S * invSucc 1)))
        (.const (mq 4 * (invSucc k * (S * invSucc 1)) * (S * invSucc 1))))
        (.add (.const (mq 4 * (invSucc k * (S * invSucc 1)) * (S * invSucc 1)))
        (.const (mq 4 * (invSucc k * (S * invSucc 1)) * (S * invSucc 1)))))
      (e2 := .const (mq 4 * (invSucc k * S) * S)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
          ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))

theorem sz_le (r : Rct) {M : Nat} (hM : r.Bd M) : Q.Le r.sz (mq (4 * M)) := by
  have hn : ∀ q : Q, R.Le (-R.ofQ q) (R.ofQ (Q.abs q)) := fun q =>
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))
  have hp : ∀ q : Q, R.Le (R.ofQ q) (R.ofQ (Q.abs q)) := fun q => R.le_abs_self' _
  refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const r.sz) (e2 := .add (.add (.const r.x2) (.neg (.const r.x1)))
      (.add (.const r.y2) (.neg (.const r.y1)))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add (R.add_le_add (R.le_trans (hp _) (R.ofQ_le hM.x2))
      (R.le_trans (hn _) (R.ofQ_le hM.x1))) (R.add_le_add (R.le_trans (hp _) (R.ofQ_le hM.y2))
        (R.le_trans (hn _) (R.ofQ_le hM.y1)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.add (.const (mq M)) (.const (mq M))) (.add (.const (mq M)) (.const (mq M))))
          (e2 := .const (mq (4 * M))) fun v => by qr2))))

theorem pow_big (M K : Nat) : Q.Le (mq (4 * M)) (mq (2 ^ (4 * M * (K + 1))) * invSucc K) := by
  have h := Nat.lt_two_pow_self (n := 4 * M * (K + 1))
  have h' : ((4 * M * (K + 1) : Nat) : Int) ≤ ((2 ^ (4 * M * (K + 1)) : Nat) : Int) :=
    Int.ofNat_le.2 (Nat.le_of_lt h)
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
  push_cast at h' ⊢
  iring_nf at h' ⊢
  omega

theorem neg0_alg (A : Cx) : Eqv (A + -ofR (R.ofQ 0)) A :=
  eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (eqv_symm (add_zero' A))

include hFe hD hM1 in
/-- **Cauchy's theorem for rectangles**: `∮_{∂r} F = 0` for every rectangle `r` inside `r₀`. -/
theorem rect_cauchy (r : Rct) (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M) :
    Eqv (rint F r (hF.mono sub) hM) (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4 * (4 * M) * (4 * M)) fun k => ?_)
  have hs := Q.le_trans (sz_le r hM) (pow_big M (ωd k))
  have b := quad_bound hFe hF hD hM1 (4 * M * (ωd k + 1)) r sub hM hs
  have hB := sz_le r hM
  have h0 := sz_nonneg r
  have hq : Q.Le (mq 4 * (invSucc k * r.sz) * r.sz)
      (mq 4 * (invSucc k * mq (4 * M)) * mq (4 * M)) :=
    Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg 4) (Q.mul_nonneg (invSucc_nonneg k) h0))
      (Q.mul_le_mul (ofInt_nonneg 4) (Q.le_refl _) (Q.mul_nonneg (invSucc_nonneg k) h0)
        (Q.mul_le_mul (invSucc_nonneg k) (Q.le_refl _) h0 hB)) h0 hB
  refine R.le_of_eqv_of_le (norm_respects (neg0_alg _)) (R.le_trans b (R.le_trans (R.ofQ_le hq)
    (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 4 * (invSucc k * mq (4 * M)) * mq (4 * M)))
      (e2 := .add (.const 0) (.const (ofInt ((4 * (4 * M) * (4 * M) : Nat) : Int) * invSucc k)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))))

end

end Cx

end TDLean.Constructive

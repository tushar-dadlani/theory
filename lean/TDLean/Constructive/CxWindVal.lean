/-
  TDLean.Constructive.CxWindVal -- **the winding number of a rectangle around a point**: `1` inside,
  `0` outside.

  * rational centres: `∮_{∂r} dz/(z − q) = 2πi` for `q` inside with a margin (`Cx.wint_ctr_in`, from
    the Cauchy integral formula with `F = 1`) and `0` outside (`Cx.wint_ctr_out`);
  * integer multiples of `2πi` closer than `1` agree (`Cx.int_close`);
  * **real centres**: for `w` away from `∂r` (`Cx.BdFar`), a rational approximant of `w` decides inside /
    outside with a margin (the band near `∂r` contradicts `BdFar`); integrality and the Lipschitz bound in
    the centre then give **`∮_{∂r} dz/(z − w) = 2πik`, `k = 1` for `w` inside, `k = 0` outside**
    (`Cx.wpt`, a definition: `k` is computed).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindPt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ucs_congr' {D : Cx → Prop} {F G : Cx → Cx} {ω : Nat → Nat} (h : UCS D F ω) (e : ∀ z, Eqv (F z) (G z)) :
    UCS D G ω :=
  fun k z w hz hw hzw => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (e z)) (neg_respects (eqv_symm (e w)))))
    (h k z w hz hw hzw)

theorem pbox_shift {px py : Q} {B : Nat} {z : Cx} (h : PBox 0 0 B (z + -ctr px py)) : PBox px py B z :=
  ⟨R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.const px)))
      (e2 := .add (.add (.var 0) (.neg (.const px))) (.neg (.const 0))) fun v => by qringc))) h.1,
   R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const py)))
      (e2 := .add (.add (.var 0) (.neg (.const py))) (.neg (.const 0))) fun v => by qringc))) h.2⟩

theorem kern1_ucs {r : Rct} {px py : Q} {B : Nat} (m : Nat) (hb : ∀ z, r.In z → PBox 0 0 B (z + -ctr px py)) :
    UCS r.In (fun z => ofR (R.ofQ 1) * kern px py m z) (fun k => kL m B * (k + 1)) :=
  ucs_congr' (fun k z w hz hw h => kern_ucs px py m B k z w (pbox_shift (hb z hz)) (pbox_shift (hb w hw)) h)
    fun z => eqv_symm (one_mul_eqv' _)

/-- **Inside**: `∮_{∂r} dz/(z − q) = 2πi` for a rational `q` with margin `1/(E₀+1)`. -/
theorem wint_ctr_in {r : Rct} {px py : Q} {E0 B C M : Nat} (hpx : Q.Le (Q.abs px) (mq C))
    (hpy : Q.Le (Q.abs py) (mq C)) (hM : r.Bd M) (hM1 : 1 ≤ M) (hb : ∀ z, r.In z → PBox 0 0 B (z + -ctr px py))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) :
    Eqv (rint (wkn (ctr px py) (E0 + 1)) r (wkn_ucs _ _ hb) hM) c2pi := by
  have e := rect_cif (F := fun _ => ofR (R.ofQ 1)) (fun _ => eqv_refl _) (ucs_const r.In _) (const_hasDerivOnD r.In _)
    (fun _ _ => one_le_mq1) (fun _ _ => zero_le_mq0) hM1 hpx hpy r (fun _ h => h) hM (fun z hz => pbox_shift (hb z hz))
    hx1 hx2 hy1 hy2 (kern1_ucs (E0 + 1) hb)
  exact eqv_trans (rint_congr _ _ _ _ fun z _ => eqv_trans (wkn_ctr px py _ z) (eqv_symm (one_mul_eqv' _)))
    (eqv_trans e (mul_one_eqv _))

/-- **Outside**: `∮_{∂r} dz/(z − q) = 0` for a rational `q` far from all of `r`. -/
theorem wint_ctr_out {r : Rct} {px py : Q} {E E0 B M : Nat} (hE : E ≤ E0) (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hb : ∀ z, r.In z → PBox 0 0 B (z + -ctr px py)) (hfar : ∀ z, r.In z → Far px py E z) :
    Eqv (rint (wkn (ctr px py) (E0 + 1)) r (wkn_ucs _ _ hb) hM) (ofR (R.ofQ 0)) := by
  have e := far_zero (F := fun _ => ofR (R.ofQ 1)) (r0 := r) (fun _ => eqv_refl _) (const_hasDerivOnD r.In _)
    (fun _ _ => one_le_mq1) (fun _ _ => zero_le_mq0) hM1 hE r (fun _ h => h) hfar (kern1_ucs (E0 + 1) hb) hM
  exact eqv_trans (rint_congr _ _ _ _ fun z _ => eqv_trans (wkn_ctr px py _ z) (eqv_symm (one_mul_eqv' _))) e

/-! ## Rational helpers -/

/-- The rational clamp of `q` to `[lo, hi]`. -/
def Q.clampR (lo hi q : Q) : Q := if Q.Le q lo then lo else if Q.Le hi q then hi else q

theorem Q.sub_le_nn {q ρ : Q} (h : Q.Le 0 ρ) : Q.Le (q + -ρ) q :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (q + -ρ)) (e2 := .add (.const q) (.neg (.const ρ)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le h)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const q) (.neg (.const 0))) (e2 := .const q) fun v => by qringc))))

theorem Q.clampR_in {lo hi q : Q} (h : Q.Le lo hi) : Q.Le lo (Q.clampR lo hi q) ∧ Q.Le (Q.clampR lo hi q) hi := by
  unfold Q.clampR; split
  · exact ⟨Q.le_refl _, h⟩
  · split
    · exact ⟨h, Q.le_refl _⟩
    · rename_i h1 h2; exact ⟨Q.le_of_lt (Q.lt_of_not_le h1), Q.le_of_lt (Q.lt_of_not_le h2)⟩

theorem Q.clampR_near {lo hi q ρ : Q} (hρ : Q.Le 0 ρ) (h1 : Q.Le lo (q + ρ)) (h2 : Q.Le (q + -ρ) hi) :
    Q.Le (q + -ρ) (Q.clampR lo hi q) ∧ Q.Le (Q.clampR lo hi q) (q + ρ) := by
  unfold Q.clampR; split
  · rename_i h; exact ⟨Q.le_trans (Q.sub_le_nn hρ) h, h1⟩
  · split
    · rename_i _ h; exact ⟨h2, Q.le_trans h (Q.le_add_of_nonneg_right hρ)⟩
    · exact ⟨Q.sub_le_nn hρ, Q.le_add_of_nonneg_right hρ⟩

theorem Q.le_of_not_lt' {a b : Q} (h : ¬ Q.Lt b a) : Q.Le a b := Int.not_lt.1 h

theorem R.abs_ofQ_eqv (q : Q) : R.Eqv (R.abs (R.ofQ q)) (R.ofQ (Q.abs q)) :=
  RE.eqv [] (e1 := .abs (.const q)) (e2 := .const (Q.abs q)) fun _ => Q.eqv_refl _

theorem R.abs_neg_eqv (X : R) : R.Eqv (R.abs (-X)) (R.abs X) :=
  RE.eqv [X] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by simp only [RE.ev]; exact abs_neg _

theorem R.neg_le_abs (X : R) : R.Le (-X) (R.abs X) := R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv X))

/-- A real `x` within `ε` of `q`, and `e` within `ρ` of `q`: `|e − x| ≤ ρ + ε`. -/
theorem edge_close {x : R} {q e ρ ε : Q} (h1 : Q.Le (q + -ρ) e) (h2 : Q.Le e (q + ρ))
    (hx1 : R.Le (R.ofQ q + -R.ofQ ε) x) (hx2 : R.Le x (R.ofQ q + R.ofQ ε)) :
    R.Le (R.abs (R.ofQ e + -x)) (R.ofQ (ρ + ε)) :=
  R.abs_le_of_both
    (R.le_trans (R.add_le_add (R.ofQ_le h2) (R.neg_le_neg hx1)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (q + ρ)) (.neg (.add (.const q) (.neg (.const ε))))) (e2 := .const (ρ + ε)) fun v => by qringc)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.const e) (.neg (.var 0)))) (e2 := .add (.var 0) (.neg (.const e)))
      fun v => by qringc)) (R.le_trans (R.add_le_add hx2 (R.neg_le_neg (R.ofQ_le h1))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const q) (.const ε)) (.neg (.const (q + -ρ)))) (e2 := .const (ρ + ε)) fun v => by qringc))))

/-- A point within `e < 1/(E+1)` in both coordinates is not far. -/
theorem far_contra {u : Cx} {E : Nat} (hf : Far 0 0 E u) {e : Q} (hre : R.Le (R.abs u.re) (R.ofQ e))
    (him : R.Le (R.abs u.im) (R.ofQ e)) (he : Q.Lt e (invSucc E)) : False := by
  have k : ∀ a : R, R.Le (R.abs a) (R.ofQ e) → R.Le (R.ofQ (invSucc E)) (R.abs (a + -R.ofQ 0)) → False := fun a ha h =>
    Q.lt_irrefl _ (Q.lt_of_lt_of_le he (R.ofQ_le_reflect (R.le_trans h (R.le_trans (R.le_of_eqv (R.abs_respects
      (RE.eqv [a] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc))) ha))))
  rcases hf with h | h
  · exact k _ hre h
  · exact k _ him h

/-- `|2π d| ≥ 4` for a rational `|d| ≥ 1`. -/
theorem four_le_abs {x : R} {d : Q} (hx : R.Eqv x ((R.ofQ 2 * R.pi) * R.ofQ d)) (hd : Q.Le 1 d ∨ Q.Le 1 (-d)) :
    R.Le (R.ofQ 4) (R.abs x) := by
  have h4 : R.Le (R.ofQ 4) (R.ofQ 2 * R.pi) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 4)
    (e2 := .mul (.const 2) (.const 2)) fun v => by qr2)) (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)
  have h2p : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) h4
  have e41 : R.Eqv (R.ofQ 4) (R.ofQ 4 * R.ofQ 1) := RE.eqv [] (e1 := .const 4) (e2 := .mul (.const 4) (.const 1)) fun v => by qr2
  rcases hd with hd | hd
  · exact R.le_trans (R.le_of_eqv e41) (R.le_trans (rmul_le2 h4 (R.ofQ_le hd) h2p (R.ofQ_le (by unfold Q.Le; decide)))
      (R.le_trans (R.le_of_eqv (R.eqv_symm hx)) (R.le_abs_self' _)))
  · refine R.le_trans (R.le_of_eqv e41) (R.le_trans (rmul_le2 h4 (R.ofQ_le hd) h2p (R.ofQ_le (by unfold Q.Le; decide)))
      (R.le_trans (R.le_of_eqv ?_) (R.neg_le_abs _)))
    exact R.eqv_trans (RE.eqv [R.pi] (e1 := .mul (.mul (.const 2) (.var 0)) (.const (-d)))
      (e2 := .neg (.mul (.mul (.const 2) (.var 0)) (.const d))) fun v => by qringc) (R.neg_respects (R.eqv_symm hx))

/-- **Integer multiples of `2πi` closer than `1` are equal.** -/
theorem int_close {n k : Int} (h : R.Le (norm (c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt k)))))
    (R.ofQ 1)) : n = k := by
  match decEq n k with
  | isTrue e => exact e
  | isFalse hne =>
    exfalso
    have him : R.Eqv (c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt k)))).im
        ((R.ofQ 2 * R.pi) * R.ofQ (ofInt n + -ofInt k)) :=
      RE.eqv [R.pi] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.const (ofInt n))))
          (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.const (ofInt k))))))
        (e2 := .mul (.mul (.const 2) (.var 0)) (.const (ofInt n + -ofInt k))) fun v => by qringc
    have hd : Q.Le 1 (ofInt n + -ofInt k) ∨ Q.Le 1 (-(ofInt n + -ofInt k)) := by
      rcases Int.lt_or_gt_of_ne hne with hl | hl
      · right; unfold Q.Le ofInt; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; omega
      · left; unfold Q.Le ofInt; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; omega
    have h4 := four_le_abs him hd
    have hn : R.Le (R.abs (c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt k)))).im)
        (norm (c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt k))))) :=
      R.le_trans (R.le_of_eqv (RE.eqv [R.abs (c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt k)))).im]
        (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _))
    exact absurd (R.ofQ_le_reflect (R.le_trans h4 (R.le_trans hn h))) (by unfold Q.Le; decide)

/-- The Lipschitz constant is at most `1` once `N ≥ A`. -/
theorem wq_small {A N : Nat} (h : A ≤ N) : Q.Le (mq A * invSucc N) 1 := by
  have h' : (A : Int) ≤ (N : Int) := Int.ofNat_le.2 h
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-! ## Approximation lemmas -/

theorem near_abs {x : R} {q ε : Q} (h1 : R.Le (R.ofQ q + -R.ofQ ε) x) (h2 : R.Le x (R.ofQ q + R.ofQ ε)) :
    R.Le (R.abs (x + -R.ofQ q)) (R.ofQ ε) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const q) (.const ε)) (.neg (.const q))) (e2 := .const ε) fun v => by qringc)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const q)))) (e2 := .add (.const q) (.neg (.var 0)))
      fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const q) (.neg (.add (.const q) (.neg (.const ε))))) (e2 := .const ε) fun v => by qringc))))

theorem pbox_q {z w : Cx} {B : Nat} {qx qy ε : Q} (hz : PBox 0 0 B (z + -w))
    (hre : R.Le (R.abs (w.re + -R.ofQ qx)) (R.ofQ ε)) (him : R.Le (R.abs (w.im + -R.ofQ qy)) (R.ofQ ε))
    (hε : Q.Le ε 1) : PBox 0 0 (B + 1) (z + -ctr qx qy) :=
  ⟨R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.re, w.re] (e1 := .add (.add (.var 0) (.neg (.const qx))) (.neg (.const 0)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const 0))) (.add (.var 1) (.neg (.const qx)))) fun v => by qringc)))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hz.1 (R.le_trans hre (R.ofQ_le hε)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq B)) (.const 1)) (e2 := .const (mq (B + 1))) fun v => by qringc)))),
   R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.im, w.im] (e1 := .add (.add (.var 0) (.neg (.const qy))) (.neg (.const 0)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const 0))) (.add (.var 1) (.neg (.const qy)))) fun v => by qringc)))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hz.2 (R.le_trans him (R.ofQ_le hε)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq B)) (.const 1)) (e2 := .const (mq (B + 1))) fun v => by qringc))))⟩

theorem pbox_succ {u : Cx} {B : Nat} (h : PBox 0 0 B u) : PBox 0 0 (B + 1) u :=
  ⟨R.le_trans h.1 (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ B)))),
   R.le_trans h.2 (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ B))))⟩

theorem ctr_near {w : Cx} {qx qy ε : Q} (hre : R.Le (R.abs (w.re + -R.ofQ qx)) (R.ofQ ε))
    (him : R.Le (R.abs (w.im + -R.ofQ qy)) (R.ofQ ε)) : R.Le (norm (ctr qx qy + -w)) (R.ofQ (ε + ε)) := by
  change R.Le (R.abs (R.ofQ qx + -w.re) + R.abs (R.ofQ qy + -w.im)) _
  exact R.le_trans (R.add_le_add
    (R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .abs (.add (.const qx) (.neg (.var 0))))
      (e2 := .abs (.add (.var 0) (.neg (.const qx)))) fun _ => by simp only [RE.ev]; exact Q.abs_sub_comm' _ _)) hre)
    (R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .abs (.add (.const qy) (.neg (.var 0))))
      (e2 := .abs (.add (.var 0) (.neg (.const qy)))) fun _ => by simp only [RE.ev]; exact Q.abs_sub_comm' _ _)) him))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const ε) (.const ε)) (e2 := .const (ε + ε)) fun _ => Q.eqv_refl _))

theorem eps2_nonneg (N : Nat) : Q.Le 0 (invSucc N + invSucc N) :=
  Q.le_of_eqv_of_le (Q.zero_add_eqv 0) (Q.add_le_add (invSucc_nonneg _) (invSucc_nonneg _))

/-- The Lipschitz bound is at most `1`. -/
theorem lip_le_one {r : Rct} {M K N : Nat} (hM : r.Bd M) (hN : 32 * K * M ≤ N) :
    Q.Le (mq 4 * (mq K * (invSucc N + invSucc N)) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1))) 1 := by
  have hx : Q.Le (Q.abs (r.x2 - r.x1)) (mq M + mq M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.x2 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.x1))
  have hy : Q.Le (Q.abs (r.y2 - r.y1)) (mq M + mq M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.y2 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.y1))
  have hC : Q.Le 0 (mq 4 * (mq K * (invSucc N + invSucc N))) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (eps2_nonneg N))
  have hP : Q.Le 0 (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) :=
    Q.le_of_eqv_of_le (Q.zero_add_eqv 0) (Q.add_le_add (Q.abs_nonneg _) (Q.abs_nonneg _))
  have EQ : Q.Eqv (mq (32 * K * M) * invSucc N) (mq 4 * (mq K * (invSucc N + invSucc N)) * ((mq M + mq M) + (mq M + mq M))) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  exact Q.le_trans (Q.mul_le_mul hC (Q.le_refl _) hP (Q.add_le_add hx hy)) (Q.le_of_eqv_of_le EQ (wq_small hN))

theorem in_of {x : R} {q a b ρ ε : Q} (ha : Q.Lt a (q + -ρ)) (hb : Q.Lt (q + ρ) b) (hερ : Q.Le ε ρ)
    (h1 : R.Le (R.ofQ q + -R.ofQ ε) x) (h2 : R.Le x (R.ofQ q + R.ofQ ε)) : R.Le (R.ofQ a) x ∧ R.Le x (R.ofQ b) :=
  ⟨R.le_trans (R.ofQ_le (Q.le_of_lt ha)) (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hερ))) h1)),
   R.le_trans h2 (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le hερ)) (R.le_trans (R.le_of_eqv (RE.eqv []
     (e1 := .add (.const q) (.const ρ)) (e2 := .const (q + ρ)) fun _ => Q.eqv_refl _)) (R.ofQ_le (Q.le_of_lt hb))))⟩

theorem out_lo {x : R} {q a ρ ε : Q} (h : Q.Lt (q + ρ) a) (hερ : Q.Le ε ρ) (h2 : R.Le x (R.ofQ q + R.ofQ ε))
    (hin : R.Le (R.ofQ a) x) : False :=
  Q.lt_irrefl _ (Q.lt_of_lt_of_le h (R.ofQ_le_reflect (R.le_trans hin (R.le_trans h2 (R.le_trans
    (R.add_le_add (R.le_refl _) (R.ofQ_le hερ)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const q) (.const ρ))
      (e2 := .const (q + ρ)) fun _ => Q.eqv_refl _)))))))

theorem out_hi {x : R} {q b ρ ε : Q} (h : Q.Lt b (q + -ρ)) (hερ : Q.Le ε ρ) (h1 : R.Le (R.ofQ q + -R.ofQ ε) x)
    (hin : R.Le x (R.ofQ b)) : False :=
  Q.lt_irrefl _ (Q.lt_of_lt_of_le h (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans
    (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hερ))) (R.le_trans h1 hin)))))

theorem far_lo {x : R} {q a ρ : Q} (h : Q.Le (q + ρ) a) (hx : R.Le (R.ofQ a) x) :
    R.Le (R.ofQ ρ) (R.abs (x + -R.ofQ q)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ) (e2 := .add (.const (q + ρ)) (.neg (.const q))) fun v => by qringc))
    (R.le_trans (R.add_le_add (R.le_trans (R.ofQ_le h) hx) (R.le_refl _)) (R.le_abs_self' _))

theorem far_hi {x : R} {q a ρ : Q} (h : Q.Le a (q + -ρ)) (hx : R.Le x (R.ofQ a)) :
    R.Le (R.ofQ ρ) (R.abs (x + -R.ofQ q)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ) (e2 := .add (.const q) (.neg (.const (q + -ρ)))) fun v => by qringc))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans hx (R.ofQ_le h))))
      (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .add (.const q) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.const q))))
        fun v => by qringc)) (R.neg_le_abs _)))

/-- A vertical side near the approximant contradicts `BdFar`. -/
theorem edge_v {w : Cx} {E : Nat} {x lo hi qx qy ρ ε : Q} (hlh : Q.Le lo hi) (hρ : Q.Le 0 ρ)
    (hf : ∀ t, Far 0 0 E (vp x lo hi t + -w)) (h1 : Q.Le (qx + -ρ) x) (h2 : Q.Le x (qx + ρ))
    (k1 : Q.Le lo (qy + ρ)) (k2 : Q.Le (qy + -ρ) hi)
    (hx1 : R.Le (R.ofQ qx + -R.ofQ ε) w.re) (hx2 : R.Le w.re (R.ofQ qx + R.ofQ ε))
    (hy1 : R.Le (R.ofQ qy + -R.ofQ ε) w.im) (hy2 : R.Le w.im (R.ofQ qy + R.ofQ ε))
    (he : Q.Lt (ρ + ε) (invSucc E)) : False :=
  have cin := Q.clampR_in (q := qy) hlh
  have cn := Q.clampR_near hρ k1 k2
  far_contra (hf (R.ofQ (Q.clampR lo hi qy))) (edge_close h1 h2 hx1 hx2)
    (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (clamp_self cin.1 cin.2) (R.eqv_refl _))))
      (edge_close cn.1 cn.2 hy1 hy2)) he

/-- A horizontal side near the approximant contradicts `BdFar`. -/
theorem edge_h {w : Cx} {E : Nat} {y lo hi qx qy ρ ε : Q} (hlh : Q.Le lo hi) (hρ : Q.Le 0 ρ)
    (hf : ∀ t, Far 0 0 E (hp y lo hi t + -w)) (h1 : Q.Le (qy + -ρ) y) (h2 : Q.Le y (qy + ρ))
    (k1 : Q.Le lo (qx + ρ)) (k2 : Q.Le (qx + -ρ) hi)
    (hx1 : R.Le (R.ofQ qx + -R.ofQ ε) w.re) (hx2 : R.Le w.re (R.ofQ qx + R.ofQ ε))
    (hy1 : R.Le (R.ofQ qy + -R.ofQ ε) w.im) (hy2 : R.Le w.im (R.ofQ qy + R.ofQ ε))
    (he : Q.Lt (ρ + ε) (invSucc E)) : False :=
  have cin := Q.clampR_in (q := qx) hlh
  have cn := Q.clampR_near hρ k1 k2
  far_contra (hf (R.ofQ (Q.clampR lo hi qx)))
    (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (clamp_self cin.1 cin.2) (R.eqv_refl _))))
      (edge_close cn.1 cn.2 hx1 hx2)) (edge_close h1 h2 hy1 hy2) he

theorem ofR_mq1 : Eqv (ofR (R.ofQ (mq 1))) (ofR (R.ofQ 1)) :=
  ⟨R.ofQ_eqv (show Q.Eqv (mq 1) 1 by unfold Q.Eqv mq ofInt; decide), R.eqv_refl (R.ofQ 0)⟩

theorem ofR_mq0 : Eqv (ofR (R.ofQ (mq 0))) (ofR (R.ofQ 0)) :=
  ⟨R.ofQ_eqv (show Q.Eqv (mq 0) 0 by unfold Q.Eqv mq ofInt; decide), R.eqv_refl (R.ofQ 0)⟩

theorem c2pi_one : Eqv c2pi (c2pi * ofR (R.ofQ (mq 1))) :=
  eqv_symm (eqv_trans (mul_respects (eqv_refl c2pi) ofR_mq1) (mul_one_eqv c2pi))

theorem c2pi_zero : Eqv (ofR (R.ofQ 0)) (c2pi * ofR (R.ofQ (mq 0))) :=
  eqv_symm (eqv_trans (mul_respects (eqv_refl c2pi) ofR_mq0) (fc6 c2pi))

/-! ## The winding number around a real point -/

/-- The kernel index `E' = 4E + 3`; the margin `ρ = 1/(E'+1)`. -/
abbrev wE (E : Nat) : Nat := 2 * (2 * E + 1) + 1
/-- The approximation index. -/
def wNN (E B M : Nat) : Nat := 32 * kL (wE E + 1) (B + 1) * M + wE E

theorem wNN_ge (E B M : Nat) : wE E ≤ wNN E B M := by unfold wNN; exact Nat.le_add_left _ _
theorem wNN_lip (E B M : Nat) : 32 * kL (wE E + 1) (B + 1) * M ≤ wNN E B M := by unfold wNN; exact Nat.le_add_right _ _
theorem wE_ge (E : Nat) : E ≤ wE E := by show E ≤ 2 * (2 * E + 1) + 1; omega

theorem wbw {r : Rct} {w : Cx} {B : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) :
    ∀ z, r.In z → PBox 0 0 (B + 1) (z + -w) := fun z hz => pbox_succ (hb z hz)

theorem w_ερ (E B M : Nat) : Q.Le (invSucc (wNN E B M)) (invSucc (wE E)) := invSucc_anti (wNN_ge E B M)

theorem w_he (E B M : Nat) : Q.Lt (invSucc (wE E) + invSucc (wNN E B M)) (invSucc E) := by
  have h1 : Q.Le (invSucc (wE E) + invSucc (wNN E B M)) (invSucc (2 * E + 1)) :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) (w_ερ E B M))
      (Q.le_of_eqv_of_le (Q.eqv_symm (invSucc_double (2 * E + 1))) (Q.le_refl _))
  have h2 : Q.Lt (invSucc (2 * E + 1)) (invSucc E) := by
    unfold Q.Lt invSucc; simp only; push_cast; omega
  exact Q.lt_of_le_of_lt h1 h2

theorem wbq {r : Rct} {w : Cx} {E B : Nat} (M : Nat) (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) :
    ∀ z, r.In z → PBox 0 0 (B + 1) (z + -ctr (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M))) :=
  fun z hz => pbox_q (hb z hz) (near_abs (R.lower_seq _ _) (R.upper_seq _ _)) (near_abs (R.lower_seq _ _) (R.upper_seq _ _))
    (Q.le_trans (invSucc_anti (Nat.zero_le _)) (by unfold Q.Le invSucc; decide))

/-- Comparison with the rational centre: equal values `2πij`. -/
theorem wpt_close {r : Rct} {w : Cx} {E B M : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) (hM : r.Bd M)
    (hM1 : 1 ≤ M) (hfar : BdFar r E w) {j : Int}
    (hq : Eqv (rint (wkn (ctr (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M))) (wE E + 1)) r
      (wkn_ucs _ _ (wbq (E := E) M hb)) hM) (c2pi * ofR (R.ofQ (ofInt j)))) :
    Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (ofInt j))) := by
  obtain ⟨n, hn⟩ := wint_int (E := E) (E' := wE E) (wE_ge E) (wbw hb) hM hM1 hfar
  have hlip := wint_lip (m := wE E + 1) (wbw hb) (wbq (E := E) M hb) hM (eps2_nonneg (wNN E B M))
    (ctr_near (near_abs (R.lower_seq _ _) (R.upper_seq _ _)) (near_abs (R.lower_seq _ _) (R.upper_seq _ _)))
  have h1 := R.le_trans hlip (R.ofQ_le (lip_le_one (K := kL (wE E + 1) (B + 1)) hM (wNN_lip E B M)))
  have e := int_close (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm hn) (neg_respects (eqv_symm hq)))) h1)
  subst e; exact hn


theorem abs_between {a q b : Q} {M : Nat} (h1 : Q.Le a q) (h2 : Q.Le q b) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) : Q.Le (Q.abs q) (mq M) :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv q))) (R.abs_le_of_both
    (R.le_trans (R.ofQ_le h2) (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hb)))
    (R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_trans (R.neg_le_abs _) (R.abs_ofQ_le ha)))))

/-- The approximant is inside with margin `ρ`. -/
abbrev WIn (r : Rct) (qx qy ρ : Q) : Prop :=
  (Q.Lt r.x1 (qx + -ρ) ∧ Q.Lt (qx + ρ) r.x2) ∧ (Q.Lt r.y1 (qy + -ρ) ∧ Q.Lt (qy + ρ) r.y2)
/-- The approximant is outside with margin `ρ`. -/
abbrev WOut (r : Rct) (qx qy ρ : Q) : Prop :=
  Q.Lt (qx + ρ) r.x1 ∨ Q.Lt r.x2 (qx + -ρ) ∨ Q.Lt (qy + ρ) r.y1 ∨ Q.Lt r.y2 (qy + -ρ)

section Pt
variable {r : Rct} {w : Cx} {E B M : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) (hM : r.Bd M) (hM1 : 1 ≤ M)
  (hfar : BdFar r E w)
include hb hM1 hfar

theorem wpt_in (hI : WIn r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E))) :
    Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (mq 1))) ∧ r.In w := by
  have hρ0 := invSucc_nonneg (wE E)
  have hqx := abs_between (Q.le_of_lt (Q.lt_of_lt_of_le hI.1.1 (Q.sub_le_nn hρ0)))
    (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right hρ0) hI.1.2)) hM.x1 hM.x2
  have hqy := abs_between (Q.le_of_lt (Q.lt_of_lt_of_le hI.2.1 (Q.sub_le_nn hρ0)))
    (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right hρ0) hI.2.2)) hM.y1 hM.y2
  have hq := eqv_trans (wint_ctr_in (E0 := wE E) hqx hqy hM hM1 (wbq (E := E) M hb) hI.1.1 hI.1.2 hI.2.1 hI.2.2) c2pi_one
  exact ⟨wpt_close hb hM hM1 hfar (j := ((1 : Nat) : Int)) hq,
    in_of hI.1.1 hI.1.2 (w_ερ E B M) (R.lower_seq _ _) (R.upper_seq _ _),
    in_of hI.2.1 hI.2.2 (w_ερ E B M) (R.lower_seq _ _) (R.upper_seq _ _)⟩

theorem wpt_out (hO : WOut r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E))) :
    Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (mq 0))) ∧ ¬ r.In w := by
  have hfq : ∀ z, r.In z → Far (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (wE E) z := fun z hz => by
    rcases hO with h | h | h | h
    · exact Or.inl (far_lo (Q.le_of_lt h) hz.1.1)
    · exact Or.inl (far_hi (Q.le_of_lt h) hz.1.2)
    · exact Or.inr (far_lo (Q.le_of_lt h) hz.2.1)
    · exact Or.inr (far_hi (Q.le_of_lt h) hz.2.2)
  have hq := eqv_trans (wint_ctr_out (E := wE E) (E0 := wE E) (Nat.le_refl _) hM hM1 (wbq (E := E) M hb) hfq) c2pi_zero
  refine ⟨wpt_close hb hM hM1 hfar (j := ((0 : Nat) : Int)) hq, fun hin => ?_⟩
  rcases hO with h | h | h | h
  · exact out_lo h (w_ερ E B M) (R.upper_seq _ _) hin.1.1
  · exact out_hi h (w_ερ E B M) (R.lower_seq _ _) hin.1.2
  · exact out_lo h (w_ερ E B M) (R.upper_seq _ _) hin.2.1
  · exact out_hi h (w_ερ E B M) (R.lower_seq _ _) hin.2.2

omit hb hM1 in
theorem wpt_edge (hI : ¬ WIn r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E)))
    (hO : ¬ WOut r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E))) : False := by
  have hρ0 := invSucc_nonneg (wE E)
  have o1 : Q.Le r.x1 (w.re.seq (wNN E B M) + invSucc (wE E)) := Q.le_of_not_lt' fun h => hO (Or.inl h)
  have o2 : Q.Le (w.re.seq (wNN E B M) + -invSucc (wE E)) r.x2 := Q.le_of_not_lt' fun h => hO (Or.inr (Or.inl h))
  have o3 : Q.Le r.y1 (w.im.seq (wNN E B M) + invSucc (wE E)) :=
    Q.le_of_not_lt' fun h => hO (Or.inr (Or.inr (Or.inl h)))
  have o4 : Q.Le (w.im.seq (wNN E B M) + -invSucc (wE E)) r.y2 :=
    Q.le_of_not_lt' fun h => hO (Or.inr (Or.inr (Or.inr h)))
  have hx1 := R.lower_seq w.re (wNN E B M)
  have hx2 := R.upper_seq w.re (wNN E B M)
  have hy1 := R.lower_seq w.im (wNN E B M)
  have hy2 := R.upper_seq w.im (wNN E B M)
  match (inferInstance : Decidable (Q.Lt r.x1 (w.re.seq (wNN E B M) + -invSucc (wE E)))) with
  | isFalse a1 => exact (edge_v (Q.le_of_lt r.hy) hρ0 (fun t => (hfar t).2.2.1) (Q.le_of_not_lt' a1) o1 o3 o4
      hx1 hx2 hy1 hy2 (w_he E B M))
  | isTrue a1 =>
    match (inferInstance : Decidable (Q.Lt (w.re.seq (wNN E B M) + invSucc (wE E)) r.x2)) with
    | isFalse a2 => exact (edge_v (Q.le_of_lt r.hy) hρ0 (fun t => (hfar t).2.2.2) o2 (Q.le_of_not_lt' a2) o3 o4
        hx1 hx2 hy1 hy2 (w_he E B M))
    | isTrue a2 =>
      match (inferInstance : Decidable (Q.Lt r.y1 (w.im.seq (wNN E B M) + -invSucc (wE E)))) with
      | isFalse a3 => exact (edge_h (Q.le_of_lt r.hx) hρ0 (fun t => (hfar t).1) (Q.le_of_not_lt' a3) o3 o1 o2
          hx1 hx2 hy1 hy2 (w_he E B M))
      | isTrue a3 =>
        match (inferInstance : Decidable (Q.Lt (w.im.seq (wNN E B M) + invSucc (wE E)) r.y2)) with
        | isFalse a4 => exact (edge_h (Q.le_of_lt r.hx) hρ0 (fun t => (hfar t).2.1) o4 (Q.le_of_not_lt' a4) o1 o2
            hx1 hx2 hy1 hy2 (w_he E B M))
        | isTrue a4 => exact hI ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩

/-- **The winding number of `∂r` around `w`**: `k ∈ {0, 1}` with `∮_{∂r} dz/(z − w) = 2πik`, `k = 1`
  exactly when `w` is inside. -/
def wpt : {k : Nat // Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (mq k))) ∧
    (k = 0 ∨ k = 1) ∧ (k = 1 → r.In w) ∧ (k = 0 → ¬ r.In w)} :=
  match (inferInstance : Decidable (WIn r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E)))) with
  | isTrue hI => ⟨1, (wpt_in hb hM hM1 hfar hI).1, Or.inr rfl, fun _ => (wpt_in hb hM hM1 hfar hI).2, fun h => absurd h (by decide)⟩
  | isFalse hI =>
    match (inferInstance : Decidable (WOut r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E)))) with
    | isTrue hO => ⟨0, (wpt_out hb hM hM1 hfar hO).1, Or.inl rfl, fun h => absurd h (by decide), fun _ => (wpt_out hb hM hM1 hfar hO).2⟩
    | isFalse hO => False.elim (wpt_edge hfar hI hO)

end Pt

end Cx

end TDLean.Constructive

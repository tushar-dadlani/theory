/-
  TDLean.Constructive.CxRootSep -- **root separation**: a lower bound `|p| ≥ 1/(c+1)` on the boundary
  of a rectangle keeps every root of a monic polynomial away from it, so the winding number of `p`
  counts its roots inside (`Cx.poly_wind_lb`).

  * the roots lie in an explicit box, from the Cauchy bound (`Cx.root_box`);
  * `|p(x)| = |p(x) − p(w)| ≤ L‖x − w‖` on a ball holding `r` and the roots, so `‖x − w‖ ≥ 1/((c+1)(L+1))`
    on `∂r` (`Cx.root_sep`);
  * an `ℓ¹` lower bound gives an `ℓ^∞` one, deciding on a rational approximation (`Cx.far_of_norm`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRootBd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `|a| ≤ 1 + a²`. -/
theorem abs_le_sq (a : R) : R.Le (R.abs a) (R.ofQ 1 + a * a) := by
  have hs : R.Eqv (R.abs a * R.abs a) (a * a) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv a a)) (R.abs_of_nonneg (R.mul_self_nonneg a))
  have h0 := R.add_nn (R.abs_nonneg a) (R.mul_self_nonneg (R.abs a + -R.ofQ 1))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
    (R.le_trans (R.add_le_add (R.le_refl _) h0) (R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) (R.le_of_eqv hs))))
  exact RE.eqv [R.abs a] (e1 := .add (.var 0) (.add (.var 0) (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1))))))
    (e2 := .add (.const 1) (.mul (.var 0) (.var 0))) fun v => by qringc

theorem in_abs {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) :
    R.Le (R.abs z.re) (R.ofQ (mq M)) ∧ R.Le (R.abs z.im) (R.ofQ (mq M)) :=
  ⟨R.abs_le_of_both (R.le_trans hz.1.2 (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hM.x2)))
      (R.le_trans (R.neg_le_neg hz.1.1) (R.le_trans (R.neg_le_abs _) (R.abs_ofQ_le hM.x1))),
   R.abs_le_of_both (R.le_trans hz.2.2 (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hM.y2)))
      (R.le_trans (R.neg_le_neg hz.2.1) (R.le_trans (R.neg_le_abs _) (R.abs_ofQ_le hM.y1)))⟩

/-- The parts of a point with `|w|² ≤ T` are at most `1 + T`. -/
theorem parts_le {w : Cx} {T : R} (h : R.Le (normSq w) T) :
    R.Le (R.abs w.re) (R.ofQ 1 + T) ∧ R.Le (R.abs w.im) (R.ofQ 1 + T) :=
  ⟨R.le_trans (abs_le_sq _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [w.re * w.re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg w.im))) h)),
   R.le_trans (abs_le_sq _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [w.im * w.im]
      (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.mul_self_nonneg w.re) (R.le_refl _))) h))⟩

theorem le_bound_succ (T : R) : R.Le (R.ofQ 1 + T) (R.ofQ (mq (1 + R.bound T))) :=
  R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (mq (R.bound T)))) (e2 := .const (mq (1 + R.bound T)))
      fun v => by qringc))

/-- **The roots in a box** around every point of `r`. -/
theorem root_box {r : Rct} {M : Nat} (hM : r.Bd M) {w : Cx} {T : R} (hw : R.Le (normSq w) T) :
    ∀ z, r.In z → PBox 0 0 (M + (1 + R.bound T)) (z + -w) := by
  intro z hz
  have hp := parts_le hw
  have hz' := in_abs hM hz
  have k : ∀ a b : R, R.Le (R.abs a) (R.ofQ (mq M)) → R.Le (R.abs b) (R.ofQ 1 + T) →
      R.Le (R.abs ((a + -b) + -R.ofQ 0)) (R.ofQ (mq (M + (1 + R.bound T)))) := fun a b ha hb =>
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, b] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.const 0)))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qringc))) (R.le_trans (R.abs_add_le _ _)
        (R.le_trans (R.add_le_add ha (R.le_trans (R.le_of_eqv (R.abs_neg_eqv b)) (R.le_trans hb (le_bound_succ T))))
          (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq (1 + R.bound T))))
            (e2 := .const (mq (M + (1 + R.bound T)))) fun v => by qringc))))
  exact ⟨k _ _ hz'.1 hp.1, k _ _ hz'.2 hp.2⟩

/-- `‖w‖ ≤ 2(1 + B)` from the parts. -/
theorem norm_le_parts {w : Cx} {B : Nat} (h1 : R.Le (R.abs w.re) (R.ofQ (mq B))) (h2 : R.Le (R.abs w.im) (R.ofQ (mq B))) :
    R.Le (norm w) (R.ofQ (mq (2 * B))) :=
  R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq B)) (.const (mq B)))
    (e2 := .const (mq (2 * B))) fun v => by qringc))

theorem Q.add_assoc' (a b c : Q) : Q.Eqv ((a + b) + c) (a + (b + c)) := by
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- `(η/4 + η/8) + η/8 ≤ η/2`. -/
theorem q_478 (K : Nat) : Q.Le ((invSucc (2 * (2 * K + 1) + 1) + invSucc (2 * (2 * (2 * K + 1) + 1) + 1)) +
    invSucc (2 * (2 * (2 * K + 1) + 1) + 1)) (invSucc (2 * K + 1)) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (Q.add_assoc' _ _ _) (Q.eqv_trans
    (Q.add_respects (Q.eqv_refl _) (invSucc_double (2 * (2 * K + 1) + 1))) (invSucc_double (2 * K + 1)))))
    (Q.le_refl _)

/-- **`ℓ¹` to `ℓ^∞`**: `‖u‖ ≥ 1/(K+1)` gives `Far` at `1/(4K+4)`. -/
theorem far_of_norm {u : Cx} {K : Nat} (h : R.Le (R.ofQ (invSucc K)) (norm u)) : Far 0 0 (2 * (2 * K + 1) + 1) u := by
  change R.Le _ (R.abs u.re + R.abs u.im) at h
  have ea : R.Eqv (R.abs u.re) (R.abs (u.re + -R.ofQ 0)) :=
    R.abs_respects (RE.eqv [u.re] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc)
  have eb : R.Eqv (R.abs u.im) (R.abs (u.im + -R.ofQ 0)) :=
    R.abs_respects (RE.eqv [u.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc)
  have hlo := R.lower_seq (R.abs u.re) (2 * (2 * (2 * K + 1) + 1) + 1)
  have hhi := R.upper_seq (R.abs u.re) (2 * (2 * (2 * K + 1) + 1) + 1)
  match (inferInstance : Decidable (Q.Le (invSucc (2 * (2 * K + 1) + 1) + invSucc (2 * (2 * (2 * K + 1) + 1) + 1))
      ((R.abs u.re).seq (2 * (2 * (2 * K + 1) + 1) + 1)))) with
  | isTrue hq =>
    left
    refine R.le_trans ?_ (R.le_trans hlo (R.le_of_eqv ea))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * (2 * K + 1) + 1)))
      (e2 := .add (.const (invSucc (2 * (2 * K + 1) + 1) + invSucc (2 * (2 * (2 * K + 1) + 1) + 1)))
        (.neg (.const (invSucc (2 * (2 * (2 * K + 1) + 1) + 1))))) fun v => by qringc))
      (R.add_le_add (R.ofQ_le hq) (R.le_refl _))
  | isFalse hq =>
    right
    have hq' := Q.le_of_lt (Q.lt_of_not_le hq)
    have ha : R.Le (R.abs u.re) (R.ofQ (invSucc (2 * K + 1))) :=
      R.le_trans hhi (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const ((R.abs u.re).seq (2 * (2 * (2 * K + 1) + 1) + 1))) (.const (invSucc (2 * (2 * (2 * K + 1) + 1) + 1))))
        (e2 := .const ((R.abs u.re).seq (2 * (2 * (2 * K + 1) + 1) + 1) + invSucc (2 * (2 * (2 * K + 1) + 1) + 1)))
          fun _ => Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (Q.add_le_add hq' (Q.le_refl _)) (q_478 K))))
    have hb : R.Le (R.ofQ (invSucc (2 * K + 1))) (R.abs u.im) := by
      refine R.le_trans ?_ (R.le_trans (R.add_le_add h (R.neg_le_neg ha)) (R.le_of_eqv (RE.eqv [R.abs u.re, R.abs u.im]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc)))
      refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (invSucc_double K))
        (Q.le_refl _))) (R.le_refl _))
      exact RE.eqv [] (e1 := .const (invSucc (2 * K + 1)))
        (e2 := .add (.const (invSucc (2 * K + 1) + invSucc (2 * K + 1))) (.neg (.const (invSucc (2 * K + 1))))) fun v => by qringc
    exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (R.le_trans hb (R.le_of_eqv eb))


/-! ## Separation -/

/-- The box size of the roots. -/
abbrev sepB (p : List Cx) (m M : Nat) : Nat := M + (1 + R.bound (rbT p m))
/-- The radius of a ball holding `r` and the roots. -/
abbrev sepρ (p : List Cx) (m M : Nat) : Nat := 2 * M + 2 * (1 + R.bound (rbT p m))
/-- A bound for the Lipschitz constant on that ball. -/
abbrev sepL (p : List Cx) (m M : Nat) : Nat := R.bound (Lp p (R.ofQ (mq (sepρ p m M))))
/-- The separation index `K = (c+1)(L+1) − 1`. -/
abbrev sepK (p : List Cx) (m M c : Nat) : Nat := c * sepL p m M + c + sepL p m M
/-- The `ℓ^∞` index. -/
abbrev sepE (p : List Cx) (m M c : Nat) : Nat := 2 * (2 * sepK p m M c + 1) + 1

theorem invSucc_mul (c L : Nat) : Q.Eqv (invSucc (c * L + c + L)) (invSucc c * invSucc L) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

/-- **Root separation**: where `|p(x)| ≥ 1/(c+1)` for `x ∈ r`, every root has `‖x − w‖ ≥ 1/(K+1)`. -/
theorem root_sep {r : Rct} {M m c : Nat} (hM : r.Bd M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) {w : Cx} (hw : Eqv (peval p w) (ofR (R.ofQ 0))) {x : Cx}
    (hx : r.In x) (hlow : R.Le (R.ofQ (invSucc c)) (norm (peval p x))) :
    R.Le (R.ofQ (invSucc (sepK p m M c))) (norm (x + -w)) := by
  have hT := root_bound hlen hlead hw
  have hpw := parts_le hT
  have hρ0 : R.Le (R.ofQ 0) (R.ofQ (mq (sepρ p m M))) := R.ofQ_le (ofInt_nonneg _)
  have hwρ : R.Le (norm w) (R.ofQ (mq (sepρ p m M))) :=
    R.le_trans (norm_le_parts (R.le_trans hpw.1 (le_bound_succ _)) (R.le_trans hpw.2 (le_bound_succ _)))
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by show 2 * (1 + R.bound (rbT p m)) ≤ 2 * M + 2 * (1 + R.bound (rbT p m)); omega))))
  have hxa := in_abs hM hx
  have hxρ : R.Le (norm x) (R.ofQ (mq (sepρ p m M))) :=
    R.le_trans (norm_le_parts hxa.1 hxa.2) (R.ofQ_le (ofInt_le (Int.ofNat_le.2
      (by show 2 * M ≤ 2 * M + 2 * (1 + R.bound (rbT p m)); omega))))
  have hl := peval_lip hρ0 p x w hxρ hwρ
  have e0 : Eqv (peval p x + -peval p w) (peval p x) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects hw)) (wsub0 (peval p x))
  have hLB : R.Le (Lp p (R.ofQ (mq (sepρ p m M)))) (R.ofQ (mq (sepL p m M + 1))) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_le_bound _) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _)))))
  have h1 : R.Le (R.ofQ (invSucc c)) (norm (x + -w) * R.ofQ (mq (sepL p m M + 1))) :=
    R.le_trans hlow (R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e0))) (R.le_trans hl
      (R.le_trans (R.mul_le_mul_nonneg hLB (norm_nonneg _)) (R.le_of_eqv (R.mul_comm _ _)))))
  have h2 := R.mul_le_mul_nonneg h1 (R.ofQ_le (invSucc_nonneg (sepL p m M)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact R.eqv_trans (R.ofQ_eqv (invSucc_mul c (sepL p m M))) (RE.eqv []
      (e1 := .const (invSucc c * invSucc (sepL p m M))) (e2 := .mul (.const (invSucc c)) (.const (invSucc (sepL p m M))))
      fun _ => Q.eqv_refl _)
  · exact R.eqv_trans (RE.eqv [norm (x + -w)] (e1 := .mul (.mul (.var 0) (.const (mq (sepL p m M + 1)))) (.const (invSucc (sepL p m M))))
      (e2 := .mul (.var 0) (.const (mq (sepL p m M + 1) * invSucc (sepL p m M)))) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (me_one _))) (RE.eqv [norm (x + -w)]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))

/-- The boundary lower bound `|p| ≥ 1/(c+1)` on the four sides. -/
abbrev BdLow (r : Rct) (p : List Cx) (c : Nat) : Prop :=
  ∀ t : R, R.Le (R.ofQ (invSucc c)) (norm (peval p (hp r.y1 r.x1 r.x2 t))) ∧
    R.Le (R.ofQ (invSucc c)) (norm (peval p (hp r.y2 r.x1 r.x2 t))) ∧
    R.Le (R.ofQ (invSucc c)) (norm (peval p (vp r.x1 r.y1 r.y2 t))) ∧
    R.Le (R.ofQ (invSucc c)) (norm (peval p (vp r.x2 r.y1 r.y2 t)))

theorem lb_box {r : Rct} {M m : Nat} (hM : r.Bd M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) :
    ∀ w, w ∈ (pfactor (m + 1) p hlen hlead).1 → ∀ z, r.In z → PBox 0 0 (sepB p m M) (z + -w) :=
  fun _ hw => root_box hM (root_bound hlen hlead (pfactor_root hlen hlead hw))

theorem lb_far {r : Rct} {M m c : Nat} (hM : r.Bd M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) :
    ∀ w, w ∈ (pfactor (m + 1) p hlen hlead).1 → BdFar r (sepE p m M c) w := fun _ hw t =>
  have hr := pfactor_root hlen hlead hw
  have lx := Q.le_of_lt r.hx
  have ly := Q.le_of_lt r.hy
  ⟨far_of_norm (root_sep hM hlen hlead hr (hp_in r (Q.le_refl _) ly t) (hlow t).1),
   far_of_norm (root_sep hM hlen hlead hr (hp_in r ly (Q.le_refl _) t) (hlow t).2.1),
   far_of_norm (root_sep hM hlen hlead hr (vp_in r (Q.le_refl _) lx t) (hlow t).2.2.1),
   far_of_norm (root_sep hM hlen hlead hr (vp_in r lx (Q.le_refl _) t) (hlow t).2.2.2)⟩

/-- **The winding number of a polynomial from a boundary lower bound**: for a monic `p` of degree
  `m + 1` with `|p| ≥ 1/(c+1)` on `∂r`, the computed roots split into those inside and outside `r`, all
  away from `∂r`, and `∮_{∂r} Σⱼ dz/(z − zⱼ) = 2πi · #inside` with `p'/p` the integrand on `∂r`. -/
def poly_wind_lb {r : Rct} {M m c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) :
    {io : List Cx × List Cx //
      Eqv (rint (wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1)) r
        (wsum_ucs (wE (sepE p m M c) + 1) _ (fun w hw z hz => pbox_succ (lb_box hM hlen hlead w hw z hz))).2 hM)
        (c2pi * ofR (R.ofQ (mq io.1.length))) ∧
      (∀ w, w ∈ io.1 → r.In w ∧ Eqv (peval p w) (ofR (R.ofQ 0))) ∧
      (∀ w, w ∈ io.2 → ¬ r.In w ∧ Eqv (peval p w) (ofR (R.ofQ 0))) ∧ io.1.length + io.2.length = m + 1 ∧
      ∀ x, (∀ z, z ∈ (pfactor (m + 1) p hlen hlead).1 → Far 0 0 (sepE p m M c) (x + -z)) → ∀ ap : Apart0 (peval p x),
        Eqv (peval (pder p) x * inv (peval p x) ap) (wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1) x)} :=
  poly_wind hM hM1 hlen hlead (lb_box hM hlen hlead) (lb_far hM hlen hlead hlow)

end Cx

end TDLean.Constructive

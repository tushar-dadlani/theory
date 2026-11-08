/-
  TDLean.PureReal.CRouchePoly308 -- **H175: Rouché's theorem counting roots, with no axioms at all** (the parts of
  `TDLean.Constructive.CxRouchePoly` the height-308 chain uses): a polynomial on a rectangle as a holomorphic
  package (`C.polyHolo`), with the derivative remainder `|p(z+h) − p(z) − p'(z)h| ≤ D_p|h|²` of `CPoly`;
  `∮_{∂r} p'/p = 2πi · #{roots inside}` for a monic `p` bounded below on `∂r` (`C.poly_count`); and for monic `f`, `g`
  with `|f − g| + 1/(c+1) ≤ |g|` on `∂r`, `f` and `g` have the same number of roots inside (`C.rouche_count`).

  Guards: `TDLean/Audit/PureRealWave215.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRootSep308
import TDLean.PureReal.CRouche308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem rp_re2 (a x : Q) : Q.Eqv (a * (x * x)) ((a * x) * x) := by pring

/-- A Lipschitz bound gives uniform continuity. -/
theorem ucs_of_lip {D : C → Prop} {F : C → C} {L : Nat}
    (h : ∀ z w, D z → D w → R.Le (n1 (F z + -F w)) (R.ofQ (qn L) * n1 (z + -w))) : UCS D F (fun k => L * (k + 1)) :=
  fun k z w hz hw hzw => R.le_trans (h z w hz hw) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hzw)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn L)) (.const (invSucc (L * (k + 1)))))
      (e2 := .const (qn L * invSucc (L * (k + 1)))) fun _ => Q.eqv_refl' _))
      (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))

theorem in_ballR {r : Rct} {M : Nat} (hM : r.Bd M) {z : C} (hz : r.In z) : R.Le (n1 z) (R.ofQ (qn (2 * M))) :=
  norm_le_parts (in_abs hM hz).1 (in_abs hM hz).2

/-- The derivative remainder of a polynomial at accuracy `1/(k+1)`. -/
theorem poly_der_bd {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) (p : List C) {D : Nat} (hD : R.Le (Dc p ρ) (R.ofQ (qn D)))
    (k : Nat) (z h : C) (hz : R.Le (n1 z) ρ) (hzh : R.Le (n1 (z + h)) ρ)
    (hh : R.Le (n1 h) (R.ofQ (invSucc (D * (k + 1))))) :
    R.Le (n1 (peval p (z + h) + -peval p z + -(peval (pder p) z * h))) (R.ofQ (invSucc k) * n1 h) := by
  have hn := n1_nonneg h
  refine R.le_trans (peval_D hρ p z h hz hzh) (R.le_trans (R.mul_le_mul_right_r hD (R.mul_nonneg hn hn)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [n1 h] (e1 := .mul (.const (qn D)) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.mul (.const (qn D)) (.var 0)) (.var 0)) fun v => rp_re2 _ _)) (R.mul_le_mul_right_r ?_ hn)
  exact R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hh) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (qn D)) (.const (invSucc (D * (k + 1))))) (e2 := .const (qn D * invSucc (D * (k + 1))))
      fun _ => Q.eqv_refl' _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))

/-- **A polynomial on a rectangle** as `HoloR`. -/
def polyHolo (p : List C) {r : Rct} {M : Nat} (hM : r.Bd M) : HoloR r (peval p) (peval (pder p)) :=
  have hρ : R.Le (R.ofQ 0) (R.ofQ (qn (2 * M))) := R.ofQ_le (Q.ofNat_nonneg _)
  ⟨fun k => R.bound (Dc p (R.ofQ (qn (2 * M)))) * (k + 1), _, _,
    R.bound (pS p * R.pw (R.ofQ (qn (2 * M)) + R.ofQ 1) p.length),
    R.bound (pS (pder p) * R.pw (R.ofQ (qn (2 * M)) + R.ofQ 1) (pder p).length),
    fun k z h hz hzh hh => poly_der_bd hρ p (le_bound_mq _) k z h (in_ballR hM hz) (in_ballR hM hzh) hh,
    ucs_of_lip (L := R.bound (Lp p (R.ofQ (qn (2 * M))))) fun z w hz hw =>
      R.le_trans (peval_lip hρ p z w (in_ballR hM hz) (in_ballR hM hw)) (R.mul_le_mul_right_r (le_bound_mq _) (n1_nonneg _)),
    ucs_of_lip (L := R.bound (Lp (pder p) (R.ofQ (qn (2 * M))))) fun z w hz hw =>
      R.le_trans (peval_lip hρ (pder p) z w (in_ballR hM hz) (in_ballR hM hw))
        (R.mul_le_mul_right_r (le_bound_mq _) (n1_nonneg _)),
    fun z hz => R.le_trans (peval_bound hρ p z (in_ballR hM hz)) (le_bound_mq _),
    fun z hz => R.le_trans (peval_bound hρ (pder p) z (in_ballR hM hz)) (le_bound_mq _),
    fun e => peval_respects_arg p e, fun e => peval_respects_arg (pder p) e⟩

/-! ## Counting -/

/-- **`∮_{∂r} p'/p = 2πi · #{roots inside}`** for a monic `p` with `|p| ≥ 1/(c+1)` on `∂r`. -/
theorem poly_count {r : Rct} {M m c E' : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List C} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) (hE : 2 * (2 * c + 1) + 1 ≤ E') :
    Eqv (windI (polyHolo p hM) (E' + 1) hM)
      (c2pi * ofR (R.ofQ (qn (poly_wind_lb hM hM1 hlen hlead hlow).1.1.length))) := by
  have hs := (poly_wind_lb hM hM1 hlen hlead hlow).2
  have key : ∀ x (hx : R.Le (R.ofQ (invSucc c)) (n1 (peval p x))),
      (∀ z, z ∈ (pfactor (m + 1) p hlen hlead).1 → Far 0 0 (sepE p m M c) (x + -z)) →
      Eqv (wF (peval p) (peval (pder p)) (E' + 1) x) (wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1) x) :=
    fun x hx hf => eqv_trans (mul_respects (eqv_refl _) (kern0_inv hE hx)) (hs.2.2.2.2 x hf ⟨c, hx⟩)
  refine eqv_trans (rint_congr_bd ((polyHolo p hM).ucs (E' + 1)).2 _ hM hM ?_ ?_) hs.1
  · intro y t hy
    rcases hy with rfl | rfl
    · exact key _ (hlow t).1 fun z hz => (lb_far hM hlen hlead hlow z hz t).1
    · exact key _ (hlow t).2.1 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact key _ (hlow t).2.2.1 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.2.1
    · exact key _ (hlow t).2.2.2 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.2.2

theorem le_add_left' {X : R} (hX : R.Le (R.ofQ 0) X) (d : R) : R.Le d (X + d) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [d] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (by decide +kernel)))
    (R.add_le_add hX (R.le_refl _))

/-- The lower bounds for `g` and `f` from the Rouché hypothesis. -/
theorem rou_lowG {r : Rct} {f g : List C} {c : Nat} (hR : BdRou r (peval f) (peval g) c) : BdLow r g c :=
  fun t => ⟨R.le_trans (le_add_left' (n1_nonneg _) _) (hR t).1, R.le_trans (le_add_left' (n1_nonneg _) _) (hR t).2.1,
    R.le_trans (le_add_left' (n1_nonneg _) _) (hR t).2.2.1, R.le_trans (le_add_left' (n1_nonneg _) _) (hR t).2.2.2⟩

theorem rou_lowF {r : Rct} {f g : List C} {c : Nat} (hR : BdRou r (peval f) (peval g) c) : BdLow r f c :=
  fun t => ⟨R.le_trans (low_hom one_le_mq1 (hR t).1) (R.le_of_eqv (n1_respects (rh1one _ _))),
    R.le_trans (low_hom one_le_mq1 (hR t).2.1) (R.le_of_eqv (n1_respects (rh1one _ _))),
    R.le_trans (low_hom one_le_mq1 (hR t).2.2.1) (R.le_of_eqv (n1_respects (rh1one _ _))),
    R.le_trans (low_hom one_le_mq1 (hR t).2.2.2) (R.le_of_eqv (n1_respects (rh1one _ _)))⟩

/-- **Rouché's theorem, counting roots**: for monic `f`, `g` with `|f − g| + 1/(c+1) ≤ |g|` on `∂r`,
  `f` and `g` have the same number of roots inside `r`. -/
theorem rouche_count {r : Rct} {M c mf mg : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {f g : List C}
    (hf : f.length = mf + 2) (hfl : Eqv (pcoef f (mf + 1)) (ofR (R.ofQ 1)))
    (hg : g.length = mg + 2) (hgl : Eqv (pcoef g (mg + 1)) (ofR (R.ofQ 1)))
    (hR : BdRou r (peval f) (peval g) c) :
    (poly_wind_lb hM hM1 hf hfl (rou_lowF hR)).1.1.length = (poly_wind_lb hM hM1 hg hgl (rou_lowG hR)).1.1.length := by
  have hE : 2 * (2 * c + 1) + 1 ≤ 2 * (2 * c + 1) + 1 := Nat.le_refl _
  have eF := poly_count hM hM1 hf hfl (rou_lowF hR) hE
  have eG := poly_count hM hM1 hg hgl (rou_lowG hR) hE
  have eR := rouche (polyHolo f hM) (polyHolo g hM) hE hM hM1 hR
  have h0 : R.Le (n1 (c2pi * ofR (R.ofQ (qn (poly_wind_lb hM hM1 hf hfl (rou_lowF hR)).1.1.length)) +
      -(c2pi * ofR (R.ofQ (qn (poly_wind_lb hM hM1 hg hgl (rou_lowG hR)).1.1.length))))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (eqv_trans (eqv_symm eF) (eqv_trans eR eG))
      (eqv_refl _)) (sub_self_zero _)))) (R.ofQ_le (by decide +kernel))
  exact Z.ofNat_inj (int_close h0)

end C

end TDLean.PureReal

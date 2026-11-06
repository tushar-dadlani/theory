/-
  TDLean.PureReal.CRealPow -- **H28: `exp` on disks, derivatives along the reals, and the chain rule on sets, with no
  axioms at all** (the parts of `TDLean.Constructive.CxRealPow`, `CxIntHolo` and `CxTruncHolo` the RH chain uses).

  * `n1 (eᶻ) ≤ 2 e^{Re z}` (`C.norm_exp_le2`), `n1 (eᶻ) ≤ 2 e^B` on `n1 z ≤ B` (`C.norm_exp_ball`), and **`exp` has
    the derivative `exp`** on every bounded disk (`C.exp_hasDerivOnD`, from `C.cexp_hasDeriv`).
  * Sums, constant multiples and congruence for derivatives along the reals (`C.hasDerivR_add`, `C.hasDerivR_cmul`,
    `C.hasDerivR_congr`); the clamp to `[−2, 2]` fixes `|x| ≤ 2` (`C.clamp2_eqv`).
  * **The chain rule on a set** (`C.compD`), constant multiples (`C.cmulD`), so **`exp ∘ F` is holomorphic** where `F`
    is (`C.holo_exp`); the disk `C.Ball B`.

  Guards: `TDLean/Audit/PureRealWave66.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHoloCalc

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def exprem_algL : CE := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.var 0) (.var 2))))
def exprem_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.add (.ofQ 1) (.var 2)))))

theorem exprem_alg (P W h : C) : Eqv (((P * W) + (-P)) + (-((P * h)))) (P * (W + (-(((ofR (R.ofQ 1)) + h))))) := by
  have e : Eqv (exprem_algL.toC [P, W, h]) (exprem_algR.toC [P, W, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def cmulr_algL : CE := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
def cmulr_algR : CE := (.mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4)))))

theorem cmulr_alg (c A1 A0 g h : C) : Eqv (((c * A1) + (-((c * A0)))) + (-(((c * g) * h)))) (c * ((A1 + (-A0)) + (-((g * h))))) := by
  have e : Eqv (cmulr_algL.toC [c, A1, A0, g, h]) (cmulr_algR.toC [c, A1, A0, g, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem cmr_alg (c a b g h : C) : Eqv (c * a + -(c * b) + -((c * g) * h)) (c * (a + -b + -(g * h))) := cmulr_alg c a b g h

theorem ofR_respects' {a b : R} (h : R.Eqv a b) : Eqv (ofR a) (ofR b) := ⟨h, R.eqv_refl _⟩

/-- The disk `n1 s ≤ B`. -/
abbrev Ball (B : Nat) (s : C) : Prop := R.Le (n1 s) (R.ofQ (qn B))

/-- **`n1 (eᶻ) ≤ 2 e^{Re z}`.** -/
theorem norm_exp_le2 (z : C) : R.Le (n1 (cexp z)) (R.ofQ (qn 2) * R.exp z.re) :=
  R.le_of_eqv_of_le (n1_ofR_mul_eqv _ _) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg' (R.exp_nonneg _)) (R.eqv_refl _)))
    (R.le_trans (R.mul_le_mul_left (R.exp_nonneg _) (R.le_trans (n1_rot_le _) (R.ofQ_le (by decide)))) (R.le_of_eqv (R.mul_comm _ _))))

/-- `e^B` as a natural bound. -/
abbrev eB (B : Nat) : Nat := R.bound (R.exp (R.ofQ (qn B)))

theorem norm_exp_ball {B : Nat} {z : C} (hz : R.Le (n1 z) (R.ofQ (qn B))) : R.Le (n1 (cexp z)) (R.ofQ (qn (2 * eB B))) :=
  R.le_trans (norm_exp_le2 z) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2)) (R.le_trans
    (R.exp_le_exp (R.le_trans (R.le_abs_self' _) (R.le_trans (re_le_n1 z) hz))) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))))
    (R.le_of_eqv (qn_mul_eqv _ _)))

/-- The constant of the `exp` remainder on the disk of radius `B` (as in the constructive tower). -/
abbrev expC (B : Nat) : Nat := 2 * eB B * eB 1

/-- **`exp` has the derivative `exp`** on `n1 z ≤ B`. -/
theorem exp_hasDerivOnD (B : Nat) :
    HasDerivOnD (fun z => R.Le (n1 z) (R.ofQ (qn B))) (fun z _ => cexp z) (fun z _ => cexp z) (fun k => ωe (cxB (B + 1) * (k + 1))) :=
  fun k z h hz _ hh => cexp_hasDeriv (B + 1) k z h (R.le_mq hz (Nat.le_succ _))
    (R.le_trans hh (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 B)))))) hh

theorem clamp2_eqv {x : R} (h : R.Le (R.abs x) (R.ofQ (qn 2))) : R.Eqv (R.clampQ (-qn 2) (qn 2) x) x := by
  have hn : R.Le (-x) (R.ofQ (qn 2)) := R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) h)
  refine R.clampQ_eqv ?_ (R.le_trans (R.le_abs_self' x) h)
  exact R.le_of_le_of_eqv (R.neg_le_neg hn) (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by
    show Q.Eqv (-(-v 0)) (v 0)
    generalize v 0 = a; pring)

theorem hasDerivR_congr {G g g' : R → C} {ω : Nat → Nat} (h : HasDerivR G g ω) (e : ∀ t, Eqv (g t) (g' t)) : HasDerivR G g' ω :=
  fun k x hx' hx hh hs => R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_symm (e x))
    (eqv_refl _))))) (h k x hx' hx hh hs)

theorem hasDerivR_add {G1 G2 g1 g2 : R → C} {ω1 ω2 : Nat → Nat} (h1 : HasDerivR G1 g1 ω1) (h2 : HasDerivR G2 g2 ω2) :
    HasDerivR (fun t => G1 t + G2 t) (fun t => g1 t + g2 t) (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k x h hx hh hs
  have e1 := h1 (2 * k + 1) x h hx hh (R.le_trans hs (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have e2 := h2 (2 * k + 1) x h hx hh (R.le_trans hs (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  exact R.le_of_eqv_of_le (n1_respects (addr_alg _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv (two_err k _))))

theorem hasDerivR_cmul (c : C) {G g : R → C} {ω : Nat → Nat} (h : HasDerivR G g ω) :
    HasDerivR (fun t => c * G t) (fun t => c * g t) (fun k => ω (cxM c * (k + 1))) := by
  intro k x hx' hx hh hs
  have e := h (cxM c * (k + 1)) x hx' hx hh hs
  exact R.le_of_eqv_of_le (n1_respects (cmulr_alg _ _ _ _ _)) (R.le_trans (n1_mul_le_ofQ (n1_le_cxM c))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) e) (scale_err (R.abs_nonneg _))))

theorem R.inv_unique' {x a b : R} (ha : R.Eqv (x * a) (R.ofQ 1)) (hb : R.Eqv (x * b) (R.ofQ 1)) : R.Eqv a b :=
  R.eqv_trans (RE.eqv [a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 * 1)
      generalize v 0 = y; pring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl a) (R.eqv_symm hb)) (R.eqv_trans
      (RE.eqv [x, a, b] (e1 := .mul (.var 1) (.mul (.var 0) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by
        show Q.Eqv (v 1 * (v 0 * v 2)) (v 0 * v 1 * v 2)
        generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring)
      (R.eqv_trans (R.mul_respects ha (R.eqv_refl b)) (RE.eqv [b] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        show Q.Eqv (1 * v 0) (v 0)
        generalize v 0 = y; pring))))

/-! ### The chain rule on a set -/

section
variable {D : C → Prop}

/-- **The chain rule on a set**: `(F ∘ K)' = (F' ∘ K) · K'`, for `K` mapping `D` into `E`. -/
theorem compD {E : C → Prop} (hEe : ∀ {a b : C}, Eqv a b → E a → E b) {F G : C → C}
    {ωF : Nat → Nat} (hF : HasDerivOnD E (fun y _ => F y) (fun y _ => G y) ωF) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
    {K GK : (z : C) → D z → C} {ωK : Nat → Nat} (hK : HasDerivOnD D K GK ωK) (hKE : ∀ z hz, E (K z hz)) {B : Nat}
    (hGb : ∀ z hz, R.Le (n1 (G (K z hz))) (R.ofQ (qn B))) (hGK : ∀ z hz, R.Le (n1 (GK z hz)) (R.ofQ (qn B))) :
    HasDerivOnD D (fun z hz => F (K z hz)) (fun z hz => G (K z hz) * GK z hz)
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k z h hz hzh hs
  have hB := Q.ofNat_nonneg B
  have DK := hK _ z h hz hzh (n1_small_mono hs (Nat.le_add_right _ _))
  have hw := n1_small_mono hs (Nat.le_add_left ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) _)
  have hn := n1_nonneg h
  have hη1 := R.le_of_eqv_of_le (n1_respects (diff_eqv (K (z + h) hzh) (K z hz) (GK z hz) h))
    (R.le_trans (n1_add_le _ _) (R.add_le_add DK (n1_mul_le_ofQ (hGK z hz))))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + qn B) := Q.add_nonneg (Q.invSucc_nonneg _) hB
  have hη2 : R.Le (n1 (K (z + h) hzh + -K z hz))
      (R.ofQ ((invSucc (B * (2 * k + 1 + 1)) + qn B) * invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) := by
    refine R.le_trans (R.le_of_le_of_eqv hη1 ?_) (R.le_trans (R.mul_le_mul_left (R.ofQ_le cnn) hw) (R.le_of_eqv (R.ofQ_mulE _ _)))
    exact RE.eqv [n1 h] (e1 := .add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0)) (.mul (.const (qn B)) (.var 0)))
      (e2 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + qn B)) (.var 0)) fun v => by
        show Q.Eqv (invSucc (B * (2 * k + 1 + 1)) * v 0 + qn B * v 0) ((invSucc (B * (2 * k + 1 + 1)) + qn B) * v 0)
        generalize v 0 = x; generalize qn B = b; generalize invSucc (B * (2 * k + 1 + 1)) = i; pring
  have cη : Q.Le ((invSucc (B * (2 * k + 1 + 1)) + qn B) * invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))
      (invSucc (ωF ((B + 1) * (2 * k + 1 + 1)))) := by
    refine Q.le_trans (Q.mul_le_mul cnn (Q.add_le_add (Q.invSucc_le_one _) (Q.le_refl _)) (Q.invSucc_nonneg _) (Q.le_refl _)) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := B + 1) (Nat.le_succ _))
    generalize invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) = i; pring
  have hηs := R.le_trans hη2 (R.ofQ_le cη)
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) (K z hz) (K (z + h) hzh + -K z hz) (hKE z hz) (hEe (shift_eqv _ _) (hKE _ hzh)) hηs
  have e1 := add_respects (add_respects (hFe (shift_eqv (K (z + h) hzh) (K z hz))) (eqv_refl (-F (K z hz))))
    (eqv_refl (-((G (K z hz) * GK z hz) * h)))
  have P1 := R.le_trans DF (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hη1)
  have P2 := R.le_trans (n1_mul_le_ofQ (hGb z hz)) (R.mul_le_mul_left (R.ofQ_le hB) DK)
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e1 (chain_rem_eqv _ _ _ _ _ _ _))) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  generalize n1 h = n at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)))) (.add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0))
      (.mul (.const (qn B)) (.var 0)))) (.mul (.const (qn B)) (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0))))
    (e2 := .mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B) + qn B * invSucc (B * (2 * k + 1 + 1))))
      (.var 0)) fun v => by
      show Q.Eqv (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) * v 0 + qn B * v 0) +
          qn B * (invSucc (B * (2 * k + 1 + 1)) * v 0))
        ((invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B) + qn B * invSucc (B * (2 * k + 1 + 1))) * v 0)
      generalize v 0 = x; generalize qn B = b; generalize invSucc (B * (2 * k + 1 + 1)) = i1
      generalize invSucc ((B + 1) * (2 * k + 1 + 1)) = i2; pring)) (R.mul_le_mul_right_ofQ (comp_K_le B k) hn)

/-- **`exp ∘ F` is holomorphic** where `F` is. -/
theorem holo_exp {K : (z : C) → D z → C} (hK : HoloOn D K) : HoloOn D (fun z hz => cexp (K z hz)) := by
  obtain ⟨GK, ωK, BK, BK', hd, hb, hb'⟩ := hK
  exact ⟨_, _, 2 * eB BK, 2 * eB BK * (2 * eB BK + BK'),
    compD (E := fun y => R.Le (n1 y) (R.ofQ (qn BK))) (fun e ha => R.le_of_eqv_of_le (n1_respects (eqv_symm e)) ha)
      (exp_hasDerivOnD BK) (fun e => cexp_respects e) hd hb (B := 2 * eB BK + BK')
      (fun z hz => R.le_mq (norm_exp_ball (hb z hz)) (Nat.le_add_right _ _)) (fun z hz => R.le_mq (hb' z hz) (Nat.le_add_left _ _)),
    fun z hz => norm_exp_ball (hb z hz),
    fun z hz => bd_mul (norm_exp_ball (hb z hz)) (R.le_mq (hb' z hz) (Nat.le_add_left _ _))⟩

/-- **Constant multiples**: `(c F)' = c F'`. -/
theorem cmulD {F G : (z : C) → D z → C} {ω : Nat → Nat} (hF : HasDerivOnD D F G ω) (c : C) {K : Nat}
    (hc : R.Le (n1 c) (R.ofQ (qn K))) : HasDerivOnD D (fun z hz => c * F z hz) (fun z hz => c * G z hz) (fun k => ω (K * (k + 1))) :=
  fun _ z h hz hzh hh => R.le_of_eqv_of_le (n1_respects (cmr_alg _ _ _ _ _)) (R.le_trans (n1_mul_le_ofQ hc)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (hF _ z h hz hzh hh)) (scale_err (n1_nonneg h))))

/-- The derivative may be replaced by an equal one. -/
theorem hasDerivOnD_congrG {F G G' : (z : C) → D z → C} {ω : Nat → Nat} (hF : HasDerivOnD D F G ω)
    (e : ∀ z hz, Eqv (G z hz) (G' z hz)) : HasDerivOnD D F G' ω :=
  fun k z h hz hzh hh => R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_symm (e z hz))
    (eqv_refl h))))) (hF k z h hz hzh hh)

end

end C

end TDLean.PureReal

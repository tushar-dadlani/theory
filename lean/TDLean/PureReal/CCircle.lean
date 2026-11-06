/-
  TDLean.PureReal.CCircle -- **H13: circle integrals `∮ F(w) dw` and `∮ G' = 0`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxCircle` the RH chain uses).

  * **`e(t) = e^{2πit}`** (`C.ee`, through `C.cexp`), with `e(t) = rot(2πt)` (`C.ee_trig`), `e(0) = e(1) = 1`
    (`rot 2π = 1`), `n1 (e t) ≤ 2`, and its derivative `2πi e(t)` along the reals with an explicit modulus
    (`C.ee_hasDerivR`, from `exp' = exp`, `C.cexp_hasDeriv`, on `n1 z ≤ 8`).
  * **A chain rule along real paths** (`C.chainPath`): a complex derivative on a set `D` composed with a path in `D` that
    has a derivative along the reals.
  * The circle `γ(t) = z₀ + r e(t)`, `γ'(t) = r · 2πi e(t)` (`C.cpath`, `C.dpath`), `∮ F = ∫₀¹ F(γ) γ'` (`C.circ`).
  * **`∮ G' = 0`** (`C.circ_deriv_zero`): by the chain rule, the fundamental theorem of calculus, and `γ(1) = γ(0)`.

  Guards: `TDLean/Audit/PureRealWave51.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSeries

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### Identities -/

def chL : CE := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 2) (.var 3)) (.var 4)))
def chR : CE := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 5))))
  (.mul (.var 2) (.add (.var 5) (.neg (.mul (.var 3) (.var 4)))))

theorem ch_alg (A1 A0 g p H Dl : C) :
    Eqv (A1 + -A0 + -((g * p) * H)) ((A1 + -A0 + -(g * Dl)) + g * (Dl + -(p * H))) := by
  have e : Eqv (chL.toC [A1, A0, g, p, H, Dl]) (chR.toC [A1, A0, g, p, H, Dl]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pdpL : CE := .add (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.add (.var 0) (.mul (.var 1) (.var 3)))))
  (.neg (.mul (.mul (.var 1) (.mul (.var 4) (.var 3))) (.var 5)))
def pdpR : CE := .mul (.var 1) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.mul (.var 4) (.var 3)) (.var 5))))

theorem pd_path_alg (z0 r E1 E0 c H : C) :
    Eqv ((z0 + r * E1) + -(z0 + r * E0) + -((r * (c * E0)) * H)) (r * (E1 + -E0 + -((c * E0) * H))) := by
  have e : Eqv (pdpL.toC [z0, r, E1, E0, c, H]) (pdpR.toC [z0, r, E1, E0, c, H]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def uciL : CE := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))
def uciR : CE := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))

theorem uci_alg (F1 F0 D1 D0 : C) : Eqv (F1 * D1 + -(F0 * D0)) ((F1 + -F0) * D1 + F0 * (D1 + -D0)) := by
  have e : Eqv (uciL.toC [F1, F0, D1, D0]) (uciR.toC [F1, F0, D1, D0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def psubL : CE := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.add (.var 0) (.mul (.var 1) (.var 3))))
def psubR : CE := .mul (.var 1) (.add (.var 2) (.neg (.var 3)))

theorem psub_alg (z0 r E1 E0 : C) : Eqv ((z0 + r * E1) + -(z0 + r * E0)) (r * (E1 + -E0)) := by
  have e : Eqv (psubL.toC [z0, r, E1, E0]) (psubR.toC [z0, r, E1, E0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dsubL : CE := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 0) (.mul (.var 1) (.var 3))))
def dsubR : CE := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.var 3)))

theorem dsub_alg (r c E1 E0 : C) : Eqv (r * (c * E1) + -(r * (c * E0))) ((r * c) * (E1 + -E0)) := by
  have e : Eqv (dsubL.toC [r, c, E1, E0]) (dsubR.toC [r, c, E1, E0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def mrotL : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)
def mrotR : CE := .mul (.var 1) (.mul (.var 0) (.var 2))

theorem mrot_alg (a b c : C) : Eqv ((a * b) * c) (b * (a * c)) := by
  have e : Eqv (mrotL.toC [a, b, c]) (mrotR.toC [a, b, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def distrL : CE := .mul (.var 0) (.add (.var 1) (.var 2))
def distrR : CE := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))

theorem dist_alg (a b c : C) : Eqv (a * (b + c)) (a * b + a * c) := by
  have e : Eqv (distrL.toC [a, b, c]) (distrR.toC [a, b, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem sub_self_zero (A : C) : Eqv (A + -A) (ofR (R.ofQ 0)) := by
  have e : Eqv (subselfL.toC [A]) ((CE.ofQ 0).toC [A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem ofR_add_c (x h : R) : Eqv (ofR (x + h)) (ofR x + ofR h) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide⟩

/-- `|r| ≤ B` gives `n1 (ofR r) ≤ B`. -/
theorem n1_ofR_le {r : R} {Br : Nat} (hr : R.Le (R.abs r) (R.ofQ (qn Br))) : R.Le (n1 (ofR r)) (R.ofQ (qn Br)) :=
  R.le_of_eqv_of_le (n1_ofR r) hr

theorem small_mul {a : R} {S W : Nat} (ha : R.Le a (R.ofQ (invSucc (S * (W + 1))))) :
    R.Le (R.ofQ (qn S) * a) (R.ofQ (invSucc W)) :=
  R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg S)) ha)
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))

theorem qn_mul_eqv (a b : Nat) : R.Eqv (R.ofQ (qn a) * R.ofQ (qn b)) (R.ofQ (qn (a * b))) :=
  R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by pring))

/-! ### `e(t) = e^{2πit}` -/

/-- `2πi`. -/
def c2pi : C := ⟨R.ofQ 0, R.twoPi⟩

/-- **`e(t) = e^{2πit}`.** -/
def ee (t : R) : C := cexp (c2pi * ofR t)

theorem ee_respects {s t : R} (h : R.Eqv s t) : Eqv (ee s) (ee t) :=
  cexp_respects (mul_respects (eqv_refl _) (ofR_respects h))

/-- **`e(t) = rot(2πt)`.** -/
theorem ee_trig (t : R) : Eqv (ee t) (rot (R.twoPi * t)) := by
  have hre : R.Eqv (c2pi * ofR t).re (R.ofQ 0) :=
    RE.eqv [R.twoPi, t] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.const 0)))) (e2 := .const 0) fun v => by
      show Q.Eqv (0 * v 1 + -(v 0 * 0)) 0
      generalize v 0 = a; generalize v 1 = b; pring
  have him : R.Eqv (c2pi * ofR t).im (R.twoPi * t) :=
    RE.eqv [R.twoPi, t] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.var 1))
      fun v => by
        show Q.Eqv (0 * 0 + v 0 * v 1) (v 0 * v 1)
        generalize v 0 = a; generalize v 1 = b; pring
  exact eqv_trans (mul_respects (ofR_respects (R.eqv_trans (R.exp_respects hre) R.exp_zero)) (rot_respects him))
    (one_mul' _)

theorem rot_zero_one : Eqv (rot (R.ofQ 0)) (ofR (R.ofQ 1)) := ⟨R.cos_zero, R.sin_zero⟩

theorem ee_zero : Eqv (ee (R.ofQ 0)) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_trig _) (eqv_trans (rot_respects (RE.eqv [R.twoPi] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by
    show Q.Eqv (v 0 * 0) 0
    generalize v 0 = a; pring)) rot_zero_one)

theorem ee_one : Eqv (ee (R.ofQ 1)) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_trig _) (eqv_trans (rot_respects (RE.eqv [R.twoPi] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
    show Q.Eqv (v 0 * 1) (v 0)
    generalize v 0 = a; pring)) rot_twoPi)

theorem n1_ee_le (t : R) : R.Le (n1 (ee t)) (R.ofQ (qn 2)) :=
  R.le_of_eqv_of_le (n1_respects (ee_trig t)) (R.le_trans (n1_rot_le _) (R.ofQ_le (by decide)))

theorem abs_twoPi_le : R.Le (R.abs R.twoPi) (R.ofQ (qn 8)) := by
  have hz := PiT.z_in
  have hp : R.Le (R.abs R.pi) (R.ofQ (qn 2) + R.ofQ (qn 2)) := R.le_trans (R.abs_add_le _ _) (R.add_le_add hz hz)
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hp hp) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.const (qn 2)) (.const (qn 2))) (.add (.const (qn 2)) (.const (qn 2)))) (e2 := .const (qn 8))
    fun _ => show Q.Eqv (qn 2 + qn 2 + (qn 2 + qn 2)) (qn 8) by decide

theorem two_pi_nonneg : R.Le (R.ofQ 0) R.twoPi := by
  have hz := PiT.z_lo
  refine R.le_trans ?_ (R.add_le_add (R.add_le_add hz hz) (R.add_le_add hz hz))
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .const 0) fun _ => Q.eqv_refl' _)
    (R.le_trans (R.ofQ_le (show Q.Le 0 (qpiL2 + qpiL2 + (qpiL2 + qpiL2)) by decide)) (R.le_of_eqv (RE.eqv []
      (e1 := .const (qpiL2 + qpiL2 + (qpiL2 + qpiL2)))
      (e2 := .add (.add (.const qpiL2) (.const qpiL2)) (.add (.const qpiL2) (.const qpiL2))) fun _ => Q.eqv_refl' _)))

theorem n1_c2pi_le : R.Le (n1 c2pi) (R.ofQ (qn 8)) := by
  show R.Le (R.abs (R.ofQ 0) + R.abs R.twoPi) _
  exact R.le_trans (R.add_le_add (R.abs_ofQ_le (show Q.Le (Q.abs 0) 0 by decide)) abs_twoPi_le) (R.le_of_eqv (zero_add_r _))

theorem n1_c2pi_mul {t : R} : R.Le (n1 (c2pi * ofR t)) (R.ofQ (qn 8) * R.abs t) :=
  R.le_trans (n1_mul_le_ofQ n1_c2pi_le) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_ofR t)))

theorem n1_c2pi_le8 {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn 1))) : R.Le (n1 (c2pi * ofR t)) (R.ofQ (qn 8)) :=
  R.le_trans n1_c2pi_mul (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 8)) ht) (R.le_of_eqv (qn_mul_eqv 8 1)))

/-- The modulus of `e` along the reals. -/
def eeω (k : Nat) : Nat := 8 * (ωe (cxB 8 * (8 * (k + 1) + 1)) + 1)

/-- **`e'(t) = 2πi e(t)`** along the reals. -/
theorem ee_hasDerivR : HasDerivR ee (fun t => c2pi * ee t) eeω := by
  intro k x h hx hh hs
  have ha := R.abs_nonneg h
  have hH := n1_c2pi_mul (t := h)
  have hHs : R.Le (n1 (c2pi * ofR h)) (R.ofQ (invSucc (ωe (cxB 8 * (8 * (k + 1) + 1))))) :=
    R.le_trans hH (small_mul hs)
  have D := cexp_hasDeriv 8 (8 * (k + 1)) (c2pi * ofR x) (c2pi * ofR h) (n1_c2pi_le8 hx) (n1_c2pi_le8 hh) hHs
  have e : Eqv (ee (x + h) + -ee x + -((c2pi * ee x) * ofR h))
      (cexp (c2pi * ofR x + c2pi * ofR h) + -cexp (c2pi * ofR x) + -(cexp (c2pi * ofR x) * (c2pi * ofR h))) :=
    add_respects (add_respects (cexp_respects (eqv_trans (mul_respects (eqv_refl _) (ofR_add_c x h)) (dist_alg _ _ _)))
      (eqv_refl _)) (neg_respects (mrot_alg _ _ _))
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans D (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hH) ?_))
  generalize R.abs h = n at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n] (e1 := .mul (.const (invSucc (8 * (k + 1)))) (.mul (.const (qn 8)) (.var 0)))
    (e2 := .mul (.const (qn 8)) (.mul (.const (invSucc (8 * (k + 1)))) (.var 0))) fun v => by
      show Q.Eqv (invSucc (8 * (k + 1)) * (qn 8 * v 0)) (qn 8 * (invSucc (8 * (k + 1)) * v 0))
      generalize v 0 = y; generalize invSucc (8 * (k + 1)) = i; generalize qn 8 = b; pring)) (scale_err ha)

/-! ### A chain rule along real paths -/

/-- **The chain rule along a real path**: `(G ∘ γ)' = G'(γ) γ'`. -/
theorem chainPath {D : C → Prop} (hDe : ∀ {a b : C}, Eqv a b → D a → D b) {G G' : C → C}
    {γ γ' : R → C} {ωG ωγ : Nat → Nat} {BG Bγ : Nat}
    (hG : HasDerivOnD D (fun z _ => G z) (fun z _ => G' z) ωG)
    (hGe : ∀ {a b : C}, Eqv a b → Eqv (G a) (G b)) (hγ : HasDerivR γ γ' ωγ) (hmem : ∀ t, D (γ t))
    (hBγ : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (γ' t)) (R.ofQ (qn Bγ)))
    (hBG : ∀ t, R.Le (n1 (G' (γ t))) (R.ofQ (qn BG))) :
    HasDerivR (fun t => G (γ t)) (fun t => G' (γ t) * γ' t)
      (fun k => ωγ (BG * (2 * k + 1 + 1)) + (Bγ + 1) * (ωG ((Bγ + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k x h hx hh hs
  have ha := R.abs_nonneg h
  have hs1 := R.le_trans hs (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  have hs2 := R.le_trans hs (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  have Dγ := hγ _ x h hx hh hs1
  have hΔ : R.Le (n1 (γ (x + h) + -γ x)) (R.ofQ (qn (Bγ + 1)) * R.abs h) := by
    refine R.le_of_eqv_of_le (n1_respects (diff_eqv (γ (x + h)) (γ x) (γ' x) (ofR h)))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add Dγ (R.le_trans (n1_mul_le_ofQ (hBγ x hx))
        (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_ofR h))))) ?_))
    refine R.le_trans (R.add_le_add (R.mul_le_mul_right_ofQ (Q.invSucc_le_one _) ha) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [R.abs h] (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const (qn Bγ)) (.var 0)))
        (e2 := .mul (.const (qn (Bγ + 1))) (.var 0)) fun v => by
          show Q.Eqv (1 * v 0 + qn Bγ * v 0) (qn (Bγ + 1) * v 0)
          generalize v 0 = y; pring))
  have hΔs : R.Le (n1 (γ (x + h) + -γ x)) (R.ofQ (invSucc (ωG ((Bγ + 1) * (2 * k + 1 + 1))))) :=
    R.le_trans hΔ (small_mul hs2)
  have hsh := shift_eqv (γ (x + h)) (γ x)
  have hm : D (γ x + (γ (x + h) + -γ x)) := hDe hsh (hmem (x + h))
  have DG := hG _ (γ x) _ (hmem x) hm hΔs
  have P1 := R.le_trans DG (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hΔ)
  have P2 := R.le_trans (n1_mul_le_ofQ (hBG x)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) Dγ)
  have e1 : Eqv (G (γ (x + h)) + -G (γ x) + -((G' (γ x) * γ' x) * ofR h))
      (G (γ x + (γ (x + h) + -γ x)) + -G (γ x) + -((G' (γ x) * γ' x) * ofR h)) :=
    add_respects (add_respects (hGe hsh) (eqv_refl _)) (eqv_refl _)
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e1 (ch_alg _ _ _ _ _ _)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  generalize R.abs h = n at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.mul (.const (invSucc ((Bγ + 1) * (2 * k + 1 + 1)))) (.mul (.const (qn (Bγ + 1))) (.var 0)))
      (.mul (.const (qn BG)) (.mul (.const (invSucc (BG * (2 * k + 1 + 1)))) (.var 0))))
    (e2 := .mul (.const (qn (Bγ + 1) * invSucc ((Bγ + 1) * (2 * k + 1 + 1)) + qn BG * invSucc (BG * (2 * k + 1 + 1)))) (.var 0))
    fun v => by
      show Q.Eqv (invSucc ((Bγ + 1) * (2 * k + 1 + 1)) * (qn (Bγ + 1) * v 0) + qn BG * (invSucc (BG * (2 * k + 1 + 1)) * v 0))
        ((qn (Bγ + 1) * invSucc ((Bγ + 1) * (2 * k + 1 + 1)) + qn BG * invSucc (BG * (2 * k + 1 + 1))) * v 0)
      generalize v 0 = y; generalize invSucc ((Bγ + 1) * (2 * k + 1 + 1)) = i1; generalize invSucc (BG * (2 * k + 1 + 1)) = i2
      generalize qn (Bγ + 1) = b1; generalize qn BG = b2; pring))
    (R.mul_le_mul_right_ofQ (Q.le_trans (Q.add_le_add (Q.ofNat_mul_invSucc_le (Nat.le_succ _))
      (Q.ofNat_mul_invSucc_le (Nat.le_succ _))) (Q.le_of_eqv (Q.invSucc_double k))) ha)

/-! ### The circle -/

/-- `γ(t) = z₀ + r e(t)`. -/
def cpath (z0 : C) (r : R) (t : R) : C := z0 + ofR r * ee t

/-- `γ'(t) = r · 2πi e(t)`. -/
def dpath (r : R) (t : R) : C := ofR r * (c2pi * ee t)

theorem cpath_respects (z0 : C) (r : R) {s t : R} (h : R.Eqv s t) : Eqv (cpath z0 r s) (cpath z0 r t) :=
  add_respects (eqv_refl _) (mul_respects (eqv_refl _) (ee_respects h))

theorem cpath_hasDerivR (z0 : C) {r : R} {Br : Nat} (hr : R.Le (R.abs r) (R.ofQ (qn Br))) :
    HasDerivR (cpath z0 r) (dpath r) (fun k => eeω (Br * (k + 1))) := by
  intro k x h hx hh hs
  have D := ee_hasDerivR (Br * (k + 1)) x h hx hh hs
  exact R.le_of_eqv_of_le (n1_respects (pd_path_alg _ _ _ _ _ _)) (R.le_trans (n1_mul_le_ofQ (n1_ofR_le hr))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) D) (scale_err (R.abs_nonneg h))))

theorem n1_dpath_le {r : R} {Br : Nat} (hr : R.Le (R.abs r) (R.ofQ (qn Br))) (t : R) :
    R.Le (n1 (dpath r t)) (R.ofQ (qn (16 * Br))) :=
  R.le_trans (n1_mul_le_ofQ (n1_ofR_le hr)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (n1_mul_le_ofQ n1_c2pi_le) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_ee_le t))
      (R.le_of_eqv (qn_mul_eqv 8 2)))))
    (R.le_of_eqv (R.eqv_trans (qn_mul_eqv Br (8 * 2)) (R.ofQ_eqv (by pring)))))

/-- The integrand `F(γ(t)) γ'(t)`. -/
def circG (F : C → C) (z0 : C) (r : R) (t : R) : C := F (cpath z0 r t) * dpath r t

/-- **`∮ F = ∫₀¹ F(γ) γ'`.** -/
def circ (F : C → C) (z0 : C) (r : R) {ω : Nat → Nat} (hg : UC01 (circG F z0 r) ω) : C :=
  int01 (circG F z0 r) hg

/-- **`∮ G' = 0`** for `G` with a complex derivative on a set containing the circle. -/
theorem circ_deriv_zero {D : C → Prop} (hDe : ∀ {a b : C}, Eqv a b → D a → D b)
    {G G' : C → C} {ωG : Nat → Nat} {BG Br : Nat} {z0 : C} {r : R}
    (hG : HasDerivOnD D (fun z _ => G z) (fun z _ => G' z) ωG)
    (hGe : ∀ {a b : C}, Eqv a b → Eqv (G a) (G b)) (hr : R.Le (R.abs r) (R.ofQ (qn Br)))
    (hmem : ∀ t, D (cpath z0 r t)) (hBG : ∀ t, R.Le (n1 (G' (cpath z0 r t))) (R.ofQ (qn BG)))
    {ω : Nat → Nat} (hg : UC01 (circG G' z0 r) ω) : Eqv (circ G' z0 r hg) (ofR (R.ofQ 0)) := by
  have hc := chainPath hDe hG hGe (cpath_hasDerivR z0 hr) hmem (fun t _ => n1_dpath_le hr t) hBG
  refine eqv_trans (int01_ftc hg hc (fun h => hGe (cpath_respects z0 r h))) ?_
  exact eqv_trans (add_respects (hGe (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans ee_one (eqv_symm ee_zero))))) (eqv_refl _)) (sub_self_zero _)

def stbL : CE := .add (.var 1) (.add (.var 0) (.neg (.var 1)))

/-- `e` is Lipschitz at small scales: `n1 (e(s) − e(t)) ≤ 17 |s − t|`. -/
theorem ee_lip {s t : R} (ht : R.Le (R.abs t) (R.ofQ (qn 1))) (hst : R.Le (R.abs (s + -t)) (R.ofQ (invSucc (eeω 0)))) :
    R.Le (n1 (ee s + -ee t)) (R.ofQ (qn 17) * R.abs (s + -t)) := by
  have hh : R.Le (R.abs (s + -t)) (R.ofQ (qn 1)) := R.le_trans hst (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (by decide)))
  have D := ee_hasDerivR 0 t (s + -t) ht hh hst
  have he : Eqv (ee (t + (s + -t))) (ee s) := ee_respects (RE.eqv [s, t] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    (e2 := .var 0) fun v => by
      show Q.Eqv (v 1 + (v 0 + -v 1)) (v 0)
      generalize v 0 = a; generalize v 1 = b; pring)
  have hg : R.Le (n1 (c2pi * ee t)) (R.ofQ (qn 16)) :=
    R.le_trans (n1_mul_le_ofQ n1_c2pi_le) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_ee_le t))
      (R.le_of_eqv (qn_mul_eqv 8 2)))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm he) (eqv_refl _)))
    (R.le_of_eqv_of_le (n1_respects (diff_eqv _ _ (c2pi * ee t) (ofR (s + -t))))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add D (R.le_trans (n1_mul_le_ofQ hg)
        (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_ofR _))))) (R.le_of_eqv ?_))))
  exact RE.eqv [R.abs (s + -t)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (qn 16)) (.var 0)))
    (e2 := .mul (.const (qn 17)) (.var 0)) fun v => by
      show Q.Eqv (invSucc 0 * v 0 + qn 16 * v 0) (qn 17 * v 0)
      generalize v 0 = y; pring

end C

end TDLean.PureReal

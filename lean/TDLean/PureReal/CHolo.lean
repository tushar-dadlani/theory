/-
  TDLean.PureReal.CHolo -- **H8: complex derivatives and `exp' = exp` on `ℂ`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxDeriv` the RH chain uses).

  **`C.HasDerivOn F G M ω`** is Bishop's derivative with the modulus as data, in the norm `n1 = |re| + |im|`: for
  `n1 z, n1 h ≤ M` with `n1 h ≤ 1/(ω k + 1)`, `n1 (F(z + h) − F z − G z · h) ≤ n1 h/(k+1)`.
  * the rules for constants, the identity, sums and constant multiples (`C.HasDerivOn.const`, `.id`, `.add`,
    `.const_mul`, `.congr`);
  * **`exp h = 1 + h + o(h)`** (`C.cexp_small`), from the real derivatives of `exp`, `cos`, `sin` at `0` alone:
    with `h = a + ib`, `Re(eʰ − 1 − h) = (eᵃ − 1 − a) + eᵃ(cos b − 1)` and
    `Im(eʰ − 1 − h) = eᵃ(sin b − b) + (eᵃ − 1)b`;
  * **`exp' = exp`** on `n1 z ≤ M` (`C.cexp_hasDeriv`), from `exp(z + h) = exp z · exp h` (`C.cexp_add`).

  Guards: `TDLean/Audit/PureRealWave46.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.RectCauchy

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **Bishop's complex derivative, with the modulus as data.** -/
def HasDerivOn (F G : C → C) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (z h : C), R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 h) (R.ofQ (qn M)) →
    R.Le (n1 h) (R.ofQ (invSucc (ω k))) →
    R.Le (n1 (F (z + h) + -F z + -(G z * h))) (R.ofQ (invSucc k) * n1 h)

theorem n1_zero_eqv {E : C} (h : Eqv E (ofR (R.ofQ 0))) : R.Eqv (n1 E) (R.ofQ 0) :=
  R.eqv_trans (n1_respects h) (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 0))) (e2 := .const 0) fun _ =>
    show Q.Eqv (Q.abs 0 + Q.abs 0) 0 by decide)

theorem rem_zero_le {E h : C} (hE : Eqv E (ofR (R.ofQ 0))) (k : Nat) : R.Le (n1 E) (R.ofQ (invSucc k) * n1 h) :=
  R.le_of_eqv_of_le (n1_zero_eqv hE) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg k)) (n1_nonneg h))

theorem n1_small_mono {h : C} {w w' : Nat} (hs : R.Le (n1 h) (R.ofQ (invSucc w))) (hw : w' ≤ w) :
    R.Le (n1 h) (R.ofQ (invSucc w')) :=
  R.le_trans hs (R.ofQ_le (Q.invSucc_anti hw))

theorem HasDerivOn.congr {F G G' : C → C} {M : Nat} {ω : Nat → Nat} (hD : HasDerivOn F G M ω)
    (hG : ∀ z, Eqv (G z) (G' z)) : HasDerivOn F G' M ω := fun k z h hz hh hs =>
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_symm (hG z)) (eqv_refl _)))))
    (hD k z h hz hh hs)

def remConstL : CE := .add (.add (.var 0) (.neg (.var 0))) (.neg (.mul (.ofQ 0) (.var 1)))

/-- **A constant has derivative `0`.** -/
theorem HasDerivOn.const (c : C) (M : Nat) (ω : Nat → Nat) :
    HasDerivOn (fun _ => c) (fun _ => ofR (R.ofQ 0)) M ω := fun k _ h _ _ _ =>
  rem_zero_le (by
    have e : Eqv (remConstL.toC [c, h]) ((CE.ofQ 0).toC [c, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e) k

def remIdL : CE := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.ofQ 1) (.var 1)))

/-- **The identity has derivative `1`.** -/
theorem HasDerivOn.id (M : Nat) (ω : Nat → Nat) : HasDerivOn (fun z => z) (fun _ => ofR (R.ofQ 1)) M ω :=
  fun k z h _ _ _ => rem_zero_le (by
    have e : Eqv (remIdL.toC [z, h]) ((CE.ofQ 0).toC [z, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e) k

def remAddL : CE := .add (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3)))) (.neg (.mul (.add (.var 4) (.var 5)) (.var 6)))
def remAddR : CE := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.var 4) (.var 6))))
  (.add (.add (.var 1) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6))))

/-- The remainder of a sum is the sum of the remainders. -/
theorem rem_add (a b c d g1 g2 h : C) :
    Eqv (a + b + -(c + d) + -((g1 + g2) * h)) ((a + -c + -(g1 * h)) + (b + -d + -(g2 * h))) := by
  have e : Eqv (remAddL.toC [a, b, c, d, g1, g2, h]) (remAddR.toC [a, b, c, d, g1, g2, h]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **The sum rule.** -/
theorem HasDerivOn.add {F1 G1 F2 G2 : C → C} {M : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : HasDerivOn F1 G1 M ω1) (h2 : HasDerivOn F2 G2 M ω2) :
    HasDerivOn (fun z => F1 z + F2 z) (fun z => G1 z + G2 z) M (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k z h hz hh hs
  have D1 := h1 (2 * k + 1) z h hz hh (n1_small_mono hs (Nat.le_add_right _ _))
  have D2 := h2 (2 * k + 1) z h hz hh (n1_small_mono hs (Nat.le_add_left _ _))
  refine R.le_of_eqv_of_le (n1_respects (rem_add _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add D1 D2) (R.le_of_eqv ?_)))
  exact RE.eqv [n1 h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0)) (.mul (.const (invSucc (2 * k + 1))) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      show Q.Eqv (invSucc (2 * k + 1) * v 0 + invSucc (2 * k + 1) * v 0) (invSucc k * v 0)
      generalize v 0 = x; pring

def remCmulL : CE := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4)))
def remCmulR : CE := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4))))

/-- The remainder of `c F` is `c` times the remainder of `F`. -/
theorem rem_const_mul (c a b g h : C) : Eqv (c * a + -(c * b) + -((c * g) * h)) (c * (a + -b + -(g * h))) := by
  have e : Eqv (remCmulL.toC [c, a, b, g, h]) (remCmulR.toC [c, a, b, g, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `B · (r/(B(k+1)+1)) ≤ r/(k+1)` for `r ≥ 0`. -/
theorem scale_err {B k : Nat} {n : R} (hn : R.Le (R.ofQ 0) n) :
    R.Le (R.ofQ (qn B) * (R.ofQ (invSucc (B * (k + 1))) * n)) (R.ofQ (invSucc k) * n) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [n] (e1 := .mul (.const (qn B)) (.mul (.const (invSucc (B * (k + 1)))) (.var 0)))
    (e2 := .mul (.var 0) (.const (qn B * invSucc (B * (k + 1))))) fun v => by
      show Q.Eqv (qn B * (invSucc (B * (k + 1)) * v 0)) (v 0 * (qn B * invSucc (B * (k + 1))))
      generalize v 0 = x; generalize qn B = b; generalize invSucc (B * (k + 1)) = i; pring)) ?_
  exact R.le_trans (R.mul_le_mul_left hn (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))) (R.le_of_eqv (R.mul_comm _ _))

/-- **A constant multiple**: `(c F)' = c G`, for `n1 c ≤ B`, with the modulus `ω (B (k+1))`. -/
theorem HasDerivOn.const_mul {F G : C → C} {M B : Nat} {ω : Nat → Nat} (c : C)
    (hc : R.Le (n1 c) (R.ofQ (qn B))) (hD : HasDerivOn F G M ω) :
    HasDerivOn (fun z => c * F z) (fun z => c * G z) M (fun k => ω (B * (k + 1))) := by
  intro k z h hz hh hs
  have D := hD (B * (k + 1)) z h hz hh hs
  exact R.le_of_eqv_of_le (n1_respects (rem_const_mul _ _ _ _ _)) (R.le_trans (n1_mul_le_ofQ hc)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg B)) D) (scale_err (n1_nonneg h))))

/-! ### `exp h = 1 + h + o(h)` -/

/-- A real derivative at `0`, read with the values at `0`. -/
theorem at0 {F G : R → R} {ω : Nat → Nat} (hD : R.HasDerivOnR F G 1 ω) (hFe : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    {f0 g0 : Q} (hf0 : R.Eqv (F (R.ofQ 0)) (R.ofQ f0)) (hg0 : R.Eqv (G (R.ofQ 0)) (R.ofQ g0)) {k : Nat} {t : R}
    (ht1 : R.Le (R.abs t) (R.ofQ (qn 1))) (hts : R.Le (R.abs t) (R.ofQ (invSucc (ω k)))) :
    R.Le (R.abs (F t + -R.ofQ f0 + -(R.ofQ g0 * t))) (R.ofQ (invSucc k) * R.abs t) := by
  have d : R.Le (R.abs (F (R.ofQ 0 + t) + -F (R.ofQ 0) + -(G (R.ofQ 0) * t))) (R.ofQ (invSucc k) * R.abs t) :=
    hD k (R.ofQ 0) t (R.abs_ofQ_le (show Q.Le (Q.abs 0) (qn 1) by decide)) ht1 hts
  have e : R.Eqv (F t + -R.ofQ f0 + -(R.ofQ g0 * t)) (F (R.ofQ 0 + t) + -F (R.ofQ 0) + -(G (R.ofQ 0) * t)) :=
    R.add_respects (R.add_respects (hFe (R.eqv_symm (zero_add_r t))) (R.neg_respects (R.eqv_symm hf0)))
      (R.neg_respects (R.mul_respects (R.eqv_symm hg0) (R.eqv_refl _)))
  exact R.le_of_eqv_of_le (R.abs_respects e) d

/-- The modulus of `exp h = 1 + h + o(h)`. -/
def ωe (k : Nat) : Nat := dC 1 * dC 1 * (8 * k + 7 + 1) + dC 1 * (8 * k + 7 + 1) + (8 * k + 7)

theorem neg_zero_q : R.Eqv (-R.ofQ 0) (R.ofQ 0) := RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide

theorem cexp_re_alg (ea cb sb a b : R) :
    R.Eqv (ea * cb + -(R.ofQ 0 * sb) + -R.ofQ 1 + -a)
      ((ea + -R.ofQ 1 + -(R.ofQ 1 * a)) + ea * (cb + -R.ofQ 1 + -(R.ofQ 0 * b))) :=
  RE.eqv [ea, cb, sb, a, b]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (.neg (.const 1))) (.neg (.var 3)))
    (e2 := .add (.add (.add (.var 0) (.neg (.const 1))) (.neg (.mul (.const 1) (.var 3))))
      (.mul (.var 0) (.add (.add (.var 1) (.neg (.const 1))) (.neg (.mul (.const 0) (.var 4)))))) fun v => by
    show Q.Eqv (v 0 * v 1 + -(0 * v 2) + -1 + -v 3) ((v 0 + -1 + -(1 * v 3)) + v 0 * (v 1 + -1 + -(0 * v 4)))
    generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4; pring

theorem cexp_im_alg (ea cb sb a b : R) :
    R.Eqv (ea * sb + R.ofQ 0 * cb + -R.ofQ 0 + -b)
      (ea * (sb + -R.ofQ 0 + -(R.ofQ 1 * b)) + ((ea + -R.ofQ 1 + -(R.ofQ 1 * a)) + a) * b) :=
  RE.eqv [ea, cb, sb, a, b]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (.neg (.const 0))) (.neg (.var 4)))
    (e2 := .add (.mul (.var 0) (.add (.add (.var 2) (.neg (.const 0))) (.neg (.mul (.const 1) (.var 4)))))
      (.mul (.add (.add (.add (.var 0) (.neg (.const 1))) (.neg (.mul (.const 1) (.var 3)))) (.var 3)) (.var 4))) fun v => by
    show Q.Eqv (v 0 * v 2 + 0 * v 1 + -0 + -v 4)
      (v 0 * (v 2 + -0 + -(1 * v 4)) + ((v 0 + -1 + -(1 * v 3)) + v 3) * v 4)
    generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4; pring

/-- **`n1 (eʰ − 1 − h) ≤ n1 h/(k+1)`** for `n1 h ≤ 1/(ωe k + 1)`. -/
theorem cexp_small {k : Nat} {h : C} (hs : R.Le (n1 h) (R.ofQ (invSucc (ωe k)))) :
    R.Le (n1 (cexp h + -one + -h)) (R.ofQ (invSucc k) * n1 h) := by
  have ha := R.le_trans (re_le_n1 h) hs
  have hb := R.le_trans (im_le_n1 h) hs
  have one_le : ∀ w : Nat, R.Le (R.ofQ (invSucc w)) (R.ofQ (qn 1)) := fun w => R.ofQ_le (Q.le_trans (Q.invSucc_le_one w) (by decide))
  have ha1 := R.le_trans ha (one_le _)
  have hb1 := R.le_trans hb (one_le _)
  generalize hk' : 8 * k + 7 = k' at ha hb
  have hω : ωe k = dC 1 * dC 1 * (k' + 1) + dC 1 * (k' + 1) + k' := by unfold ωe; rw [hk']
  rw [hω] at ha hb
  have hae : R.Le (R.abs h.re) (R.ofQ (invSucc (dC 1 * dC 1 * (k' + 1)))) :=
    R.le_trans ha (R.ofQ_le (Q.invSucc_anti (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hbc : R.Le (R.abs h.im) (R.ofQ (invSucc (dC 1 * (k' + 1)))) :=
    R.le_trans hb (R.ofQ_le (Q.invSucc_anti (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))))
  have haε : R.Le (R.abs h.re) (R.ofQ (invSucc k')) := R.le_trans ha (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  -- the three real remainders
  have Ea := at0 (R.exp_hasDerivR 1) R.exp_respects R.exp_zero R.exp_zero ha1 hae
  have Ec := at0 (R.cos_hasDerivR 1) R.cos_respects R.cos_zero (R.eqv_trans (R.neg_respects R.sin_zero) neg_zero_q) hb1 hbc
  have Es := at0 (R.sin_hasDerivR 1) R.sin_respects R.sin_zero R.cos_zero hb1 hbc
  have e3 := exp_le3 ha1
  show R.Le (R.abs (R.exp h.re * R.cos h.im + -(R.ofQ 0 * R.sin h.im) + -R.ofQ 1 + -h.re) +
      R.abs (R.exp h.re * R.sin h.im + R.ofQ 0 * R.cos h.im + -R.ofQ 0 + -h.im)) _
  generalize R.exp h.re = ea at Ea e3
  generalize R.cos h.im = cb at Ec
  generalize R.sin h.im = sb at Es
  have hre := R.le_of_eqv_of_le (R.abs_respects (cexp_re_alg ea cb sb h.re h.im)) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add Ea (R.le_trans (R.abs_mul_le_of (by decide) e3) (R.mul_le_mul_left (R.ofQ_le (by decide)) Ec))))
  subst hk'
  generalize hε : invSucc (8 * k + 7) = ε at Ea Ec Es haε hre
  have hε0 : Q.Le 0 ε := hε ▸ Q.invSucc_nonneg _
  have hRa : R.Le (R.abs ((ea + -R.ofQ 1 + -(R.ofQ 1 * h.re)) + h.re)) (R.ofQ (ε + ε)) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans Ea (R.le_trans (R.mul_le_mul_left
      (R.ofQ_le hε0) ha1) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv
        (show Q.Eqv (ε * qn 1) ε by generalize ε = e; pring)))))) haε) (R.le_of_eqv R.ofQ_add))
  have him := R.le_of_eqv_of_le (R.abs_respects (cexp_im_alg ea cb sb h.re h.im)) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (R.le_trans (R.abs_mul_le_of (by decide) e3) (R.mul_le_mul_left (R.ofQ_le (by decide)) Es))
      (R.abs_mul_le_of (Q.add_nonneg hε0 hε0) hRa)))
  refine R.le_trans (R.add_le_add hre him) ?_
  have key : ∀ X Y : Q, Q.Le (ε * Q.abs X + 3 * (ε * Q.abs Y) + (3 * (ε * Q.abs Y) + (ε + ε) * Q.abs Y))
      (invSucc k * (Q.abs X + Q.abs Y)) := fun X Y => by
    have e8 : Q.Eqv (ε * Q.abs X + 3 * (ε * Q.abs Y) + (3 * (ε * Q.abs Y) + (ε + ε) * Q.abs Y))
        (ε * Q.abs X + invSucc k * Q.abs Y) := by
      rw [← hε]; generalize Q.abs X = x; generalize Q.abs Y = y; pring
    have hle : Q.Le ε (invSucc k) := hε ▸ Q.invSucc_anti (Nat.le_trans (Nat.le_mul_of_pos_left k (by decide)) (Nat.le_add_right _ _))
    refine Q.le_of_eqv_of_le (Q.eqv_symm' e8) (Q.le_trans (Q.add_le_add (Q.mul_le_mul hε0 hle (Q.abs_nonneg X) (Q.le_refl _))
      (Q.le_refl _)) (Q.le_of_eqv ?_))
    generalize Q.abs X = x; generalize Q.abs Y = y; generalize invSucc k = i; pring
  exact RE.le [h.re, h.im]
    (e1 := .add (.add (.mul (.const ε) (.abs (.var 0))) (.mul (.const 3) (.mul (.const ε) (.abs (.var 1)))))
      (.add (.mul (.const 3) (.mul (.const ε) (.abs (.var 1)))) (.mul (.const (ε + ε)) (.abs (.var 1)))))
    (e2 := .mul (.const (invSucc k)) (.add (.abs (.var 0)) (.abs (.var 1)))) fun v => key (v 0) (v 1)

/-! ### `exp' = exp` -/

/-- The bound of `n1 (exp z)` on `n1 z ≤ M`. -/
def cxB (M : Nat) : Nat := Cbd (M + 2) * 2

theorem n1_cexp_le {M : Nat} {z : C} (hz : R.Le (n1 z) (R.ofQ (qn M))) : R.Le (n1 (cexp z)) (R.ofQ (qn (cxB M))) :=
  R.le_trans (n1_mul_le_of (R.le_of_eqv_of_le (n1_ofR _) (R.exp_bounded M z.re (R.le_trans (re_le_n1 z) hz)))
    (n1_rot_le z.im)) (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (qn (Cbd (M + 2)) * 2) (qn (Cbd (M + 2) * 2)) by
      generalize Cbd (M + 2) = c; pring)))

def expRemL : CE := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.var 0) (.var 2)))
def expRemR : CE := .mul (.var 0) (.add (.add (.var 1) (.neg (.ofQ 1))) (.neg (.var 2)))

theorem exp_rem_alg (P W h : C) : Eqv (P * W + -P + -(P * h)) (P * (W + -one + -h)) := by
  have e : Eqv (expRemL.toC [P, W, h]) (expRemR.toC [P, W, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **`exp' = exp`** on `n1 z ≤ M`, with the modulus `ωe (B(k+1))`. -/
theorem cexp_hasDeriv (M : Nat) : HasDerivOn cexp cexp M (fun k => ωe (cxB M * (k + 1))) := by
  intro k z h hz _ hs
  have E := cexp_small hs
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (add_respects (cexp_add z h) (eqv_refl _)) (eqv_refl _))
    (exp_rem_alg _ _ _))) (R.le_trans (n1_mul_le_ofQ (n1_cexp_le hz)) (R.le_trans
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) E) (scale_err (n1_nonneg h))))

/-! ### The product and chain rules -/

theorem R.mul_le_mul_right_ofQ {p q : Q} (h : Q.Le p q) {n : R} (hn : R.Le (R.ofQ 0) n) :
    R.Le (R.ofQ p * n) (R.ofQ q * n) :=
  R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hn (R.ofQ_le h)) (R.mul_comm _ _))

def prodL : CE := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
  (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 2) (.var 5))) (.var 6)))
def prodR : CE := .add (.add (.mul (.var 0) (.add (.add (.var 1) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6)))))
  (.mul (.var 3) (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.var 4) (.var 6))))))
  (.mul (.var 5) (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)))

theorem prod_rem_eqv (a b c d g1 g2 h : C) :
    Eqv (a * b + -(c * d) + -((g1 * d + c * g2) * h))
      (a * (b + -d + -(g2 * h)) + d * (a + -c + -(g1 * h)) + g2 * ((a + -c) * h)) := by
  have e : Eqv (prodL.toC [a, b, c, d, g1, g2, h]) (prodR.toC [a, b, c, d, g1, g2, h]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def diffR : CE := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3))

theorem diff_eqv (a c g h : C) : Eqv (a + -c) ((a + -c + -(g * h)) + g * h) := by
  have e : Eqv ((CE.add (.var 0) (.neg (.var 1))).toC [a, c, g, h]) (diffR.toC [a, c, g, h]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def chainL : CE := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 2) (.var 5)) (.var 6)))
def chainR : CE := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.add (.var 3) (.neg (.var 4))))))
  (.mul (.var 2) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6)))))

theorem chain_rem_eqv (fe fk gy kzh kz gkz h : C) :
    Eqv (fe + -fk + -((gy * gkz) * h)) ((fe + -fk + -(gy * (kzh + -kz))) + gy * ((kzh + -kz) + -(gkz * h))) := by
  have e : Eqv (chainL.toC [fe, fk, gy, kzh, kz, gkz, h]) (chainR.toC [fe, fk, gy, kzh, kz, gkz, h]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem shift_eqv (kzh kz : C) : Eqv kzh (kz + (kzh + -kz)) := back_alg kzh kz

theorem mul_comm' (x y : C) : Eqv (x * y) (y * x) := mul_comm x y

/-- **The product rule**: `(F₁ F₂)' = G₁ F₂ + F₁ G₂`, for `F₁` (on `z + h`), `F₂`, `G₁`, `G₂` bounded by `B`. -/
theorem HasDerivOn.mul {F1 G1 F2 G2 : C → C} {M B : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : HasDerivOn F1 G1 M ω1) (h2 : HasDerivOn F2 G2 M ω2)
    (hF1 : ∀ z h, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 h) (R.ofQ (qn M)) → R.Le (n1 (F1 (z + h))) (R.ofQ (qn B)))
    (hF2 : ∀ z, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 (F2 z)) (R.ofQ (qn B)))
    (hG1 : ∀ z, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 (G1 z)) (R.ofQ (qn B)))
    (hG2 : ∀ z, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 (G2 z)) (R.ofQ (qn B))) :
    HasDerivOn (fun z => F1 z * F2 z) (fun z => G1 z * F2 z + F1 z * G2 z) M
      (fun k => ω1 (B * (2 * (2 * k + 1) + 1 + 1)) + ω2 (B * (2 * (2 * k + 1) + 1 + 1)) + B * (B + 1) * (2 * k + 1 + 1)) := by
  intro k z h hz hh hs
  have D1 := h1 _ z h hz hh (n1_small_mono hs (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have D2 := h2 _ z h hz hh (n1_small_mono hs (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
  have hw := n1_small_mono hs (Nat.le_add_left (B * (B + 1) * (2 * k + 1 + 1)) _)
  have hn := n1_nonneg h
  have hB := R.ofQ_le (Q.ofNat_nonneg B)
  have P1 := R.le_trans (n1_mul_le_ofQ (hF1 z h hz hh)) (R.mul_le_mul_left hB D2)
  have P2 := R.le_trans (n1_mul_le_ofQ (hF2 z hz)) (R.mul_le_mul_left hB D1)
  have Q1 := R.le_of_eqv_of_le (n1_respects (diff_eqv (F1 (z + h)) (F1 z) (G1 z) h))
    (R.le_trans (n1_add_le _ _) (R.add_le_add D1 (n1_mul_le_ofQ (hG1 z hz))))
  have Q2 := R.le_of_eqv_of_le (n1_respects (mul_comm' _ h))
    (R.le_trans (n1_mul_le_ofQ hw) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) Q1))
  have P3 := R.le_trans (n1_mul_le_ofQ (hG2 z hz)) (R.mul_le_mul_left hB Q2)
  refine R.le_of_eqv_of_le (n1_respects (prod_rem_eqv _ _ _ _ _ _ _))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (n1_add_le _ _) (R.le_refl _))
      (R.le_trans (R.add_le_add (R.add_le_add P1 P2) P3) ?_)))
  generalize n1 h = n at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.add (.mul (.const (qn B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.var 0)))
      (.mul (.const (qn B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.var 0))))
      (.mul (.const (qn B)) (.mul (.const (invSucc (B * (B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.var 0)) (.mul (.const (qn B)) (.var 0))))))
    (e2 := .mul (.const ((qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) +
      qn B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + qn B)))) (.var 0)) fun v => by
      show Q.Eqv (qn B * (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) * v 0) + qn B * (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) * v 0) +
          qn B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) * v 0 + qn B * v 0)))
        (((qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) +
          qn B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + qn B))) * v 0)
      generalize v 0 = x; generalize qn B = b; generalize invSucc (B * (2 * (2 * k + 1) + 1 + 1)) = i1
      generalize invSucc (B * (B + 1) * (2 * k + 1 + 1)) = i2; pring)) (R.mul_le_mul_right_ofQ (prod_K_le B k) hn)

/-- The chain rule's error constant. -/
theorem comp_K_le (B k : Nat) :
    Q.Le (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B) + qn B * invSucc (B * (2 * k + 1 + 1)))
      (invSucc k) := by
  have a1 : Q.Le (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B)) (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.le_refl _) (Q.add_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _))
      (Q.add_le_add (Q.invSucc_le_one _) (Q.le_refl _))) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := B + 1) (p := (B + 1) * (2 * k + 1 + 1)) (m := 2 * k + 1)
      (Nat.le_succ _))
    generalize invSucc ((B + 1) * (2 * k + 1 + 1)) = i; pring
  have a2 : Q.Le (qn B * invSucc (B * (2 * k + 1 + 1))) (invSucc (2 * k + 1)) := Q.ofNat_mul_invSucc_le (Nat.le_succ _)
  exact Q.le_trans (Q.add_le_add a1 a2) (Q.le_of_eqv (Q.invSucc_double k))

/-- **The chain rule**: `(F ∘ K)' = (G ∘ K) · G_K`, for `F` respecting equality, `K` mapping `n1 z ≤ M` into
`n1 w ≤ M_F`, and `G`, `G_K` bounded by `B`. -/
theorem HasDerivOn.comp {F G K GK : C → C} {M MF B : Nat} {ωF ωK : Nat → Nat}
    (hF : HasDerivOn F G MF ωF) (hK : HasDerivOn K GK M ωK) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
    (hKb : ∀ z, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 (K z)) (R.ofQ (qn MF)))
    (hGb : ∀ y, R.Le (n1 y) (R.ofQ (qn MF)) → R.Le (n1 (G y)) (R.ofQ (qn B)))
    (hGK : ∀ z, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 (GK z)) (R.ofQ (qn B))) (hMF : 1 ≤ MF) :
    HasDerivOn (fun z => F (K z)) (fun z => G (K z) * GK z) M
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k z h hz hh hs
  have hB := Q.ofNat_nonneg B
  have DK := hK _ z h hz hh (n1_small_mono hs (Nat.le_add_right _ _))
  have hw := n1_small_mono hs (Nat.le_add_left ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) _)
  have hn := n1_nonneg h
  have hη1 := R.le_of_eqv_of_le (n1_respects (diff_eqv (K (z + h)) (K z) (GK z) h))
    (R.le_trans (n1_add_le _ _) (R.add_le_add DK (n1_mul_le_ofQ (hGK z hz))))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + qn B) := Q.add_nonneg (Q.invSucc_nonneg _) hB
  have hη2 : R.Le (n1 (K (z + h) + -K z))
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
  have hηM := R.le_trans hηs (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (Q.ofZ_le (Z.ofNat_le hMF))))
  have hy := hKb z hz
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) (K z) (K (z + h) + -K z) hy hηM hηs
  have e1 := add_respects (add_respects (hFe (shift_eqv (K (z + h)) (K z))) (eqv_refl (-F (K z))))
    (eqv_refl (-((G (K z) * GK z) * h)))
  have P1 := R.le_trans DF (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hη1)
  have P2 := R.le_trans (n1_mul_le_ofQ (hGb _ hy)) (R.mul_le_mul_left (R.ofQ_le hB) DK)
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e1 (chain_rem_eqv _ _ _ _ _ _ _)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  generalize n1 h = n at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0)) (.mul (.const (qn B)) (.var 0))))
      (.mul (.const (qn B)) (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0))))
    (e2 := .mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B) +
      qn B * invSucc (B * (2 * k + 1 + 1)))) (.var 0)) fun v => by
      show Q.Eqv (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) * v 0 + qn B * v 0) +
          qn B * (invSucc (B * (2 * k + 1 + 1)) * v 0))
        ((invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B) + qn B * invSucc (B * (2 * k + 1 + 1))) * v 0)
      generalize v 0 = x; generalize qn B = b; generalize invSucc (B * (2 * k + 1 + 1)) = i1
      generalize invSucc ((B + 1) * (2 * k + 1 + 1)) = i2; pring)) (R.mul_le_mul_right_ofQ (comp_K_le B k) hn)

/-! ### `exp (c z)` -/

theorem n1_ofR_one : R.Eqv (n1 (ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.eqv_trans (n1_ofR _) (RE.eqv [] (e1 := .abs (.const 1)) (e2 := .const 1) fun _ => show Q.Eqv (Q.abs 1) 1 by decide)

/-- **`(exp (c z))' = exp (c z) · c`** on `n1 z ≤ M`, for `n1 c ≤ B_c` (the chain rule). -/
theorem exp_mul_hasDeriv {M Bc : Nat} (c : C) (hc : R.Le (n1 c) (R.ofQ (qn Bc))) :
    ∃ ω, HasDerivOn (fun z => cexp (c * z)) (fun z => cexp (c * z) * (c * ofR (R.ofQ 1))) M ω := by
  have hK := HasDerivOn.const_mul (M := M) c hc (HasDerivOn.id M (fun _ => 0))
  have hKb : ∀ z, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 (c * z)) (R.ofQ (qn (Bc * M + 1))) :=
    fun z hz => R.le_trans (n1_mul_le_ofQ hc) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hz)
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn Bc * qn M) (qn (Bc * M)) by pring))))
        (R.le_mq (R.le_refl _) (Nat.le_succ _))))
  exact ⟨_, HasDerivOn.comp (B := cxB (Bc * M + 1) + Bc) (cexp_hasDeriv (Bc * M + 1)) hK cexp_respects hKb
    (fun y hy => R.le_mq (n1_cexp_le hy) (Nat.le_add_right _ _))
    (fun _ _ => R.le_mq (R.le_trans (n1_mul_le_ofQ hc) (R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_of_eqv n1_ofR_one)) (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn Bc * 1) (qn Bc) by pring)))))
      (Nat.le_add_left _ _)) (Nat.le_add_left 1 _)⟩

end C

end TDLean.PureReal

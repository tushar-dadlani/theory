/-
  TDLean.PureReal.CThetaInt308 -- **H342: an upper bound for `∫ Θ` in Turing's criterion, with no axioms at all** (the parts of `TDLean.Constructive.CxThetaInt` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave442.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaBridge308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

set_option maxRecDepth 20000

theorem band_l : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => nomatch h

theorem band_r : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | true, false, h => nomatch h
  | false, _, h => nomatch h

theorem q_num_pos {x : Q} (h : Q.Lt 0 x) : Z.Lt 0 x.num :=
  Z.lt_of_le_of_lt (Z.le_of_eqv (show Z.Eqv 0 (0 * x.den) by generalize x.den = d; pring))
    (Z.lt_of_lt_of_le h (Z.le_of_eqv (show Z.Eqv (x.num * 1) x.num by generalize x.num = n; pring)))

theorem q_inv_mul (a : Q) (h : Z.Lt 0 a.num) : Q.Eqv (Q.inv a h * a) 1 := by
  show Z.Eqv ((a.den * a.num) * 1) (1 * (a.num * a.den))
  generalize a.den = d; generalize a.num = n; pring

theorem q_inv_nonneg (a : Q) (h : Z.Lt 0 a.num) : Q.Le 0 (Q.inv a h) := by
  show Z.Le (0 * a.num) (a.den * 1)
  exact Z.le_respects (show Z.Eqv 0 (0 * a.num) by generalize a.num = n; pring)
    (show Z.Eqv a.den (a.den * 1) by generalize a.den = d; pring) (Z.le_of_lt a.pos)

/-- **`arctan` is monotone** (from `TDLean.Constructive.LogAgree`). -/
theorem R.arctan_mono {x y : R} (h : R.Le x y) : R.Le (R.arctan x) (R.arctan y) := by
  have hM1 : 1 ≤ R.bound x + R.bound y + 1 := Nat.le_add_left 1 _
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv hM1
  have hx : R.Le (R.abs x) (R.ofQ (qn (R.bound x + R.bound y + 1))) :=
    R.le_trans (R.abs_le_bound1 x) (R.ofQ_le (diq_le_of (Nat.succ_le_succ (Nat.le_add_right _ _))))
  have hy : R.Le (R.abs y) (R.ofQ (qn (R.bound x + R.bound y + 1))) :=
    R.le_trans (R.abs_le_bound1 y) (R.ofQ_le (diq_le_of (Nat.succ_le_succ (Nat.le_add_left _ _))))
  have c := R.mean_value_cmp (F := R.arctan) (F' := R.atanF) (G := R.arctan) (G' := R.atanF)
    hA hA (fun h => R.arctan_respects h) (fun h => R.arctan_respects h)
    (fun t _ _ => R.le_of_eqv (R.abs_of_nonneg' (R.atanF_nonneg t))) hM1 hx hy h
  exact R.ge_of_sub_nonneg' (R.le_trans (R.abs_nonneg _) c)

/-- A rational lower bound of `log π`: `log π = 1.14472…`. -/
abbrev lpiL : Q := Q.frac 11447 9999

theorem lpiL_le : R.Le (R.ofQ lpiL) R.lpi := lpi_lo (K := kE lpiL) (by decide +kernel) (by decide +kernel)

/-- **The piece constant** `C = qL/2 − p·log π − p − π/8 + ¼ + ρ + π/2` (rational brackets). -/
abbrev thC (p q L : Q) : Q :=
  q * L * C.qhalf + -(p * lpiL) + -p + (invSucc 3 + -C.qhalf) * qpiL + invSucc 3 + rhoBd 48 + qpiU

/-- The rational conditions of a piece `[p, q]` with `log(1/16 + q²) ≤ L`. -/
def thPc (p q L : Q) : Bool :=
  decide (Q.Le (qn 49) p) && decide (Q.Le p q) && expOK L (kE L) &&
  decide (Q.Le (invSucc 15 + invSucc 3 * ((qn 2 * q) * (qn 2 * q))) (expLo L (kE L)))

theorem v_mono {s S : Q} (h0 : Q.Le 0 s) (h : Q.Le s S) :
    Q.Le (invSucc 15 + invSucc 3 * (s * s)) (invSucc 15 + invSucc 3 * (S * S)) := by
  have hS : Q.Le 0 S := Q.le_trans h0 h
  have h2 : Q.Le (s * s) (S * S) := Q.mul_le_mul h0 h h0 h
  exact Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_left' (Q.invSucc_nonneg 3) h2)

theorem cthi_re1 (v0 : Q) :
    Q.Eqv ((invSucc 3 + -C.qhalf) * (v0)) (-((invSucc 3) * (v0))) := by pring

theorem cthi_re2  :
    Q.Eqv (-((invSucc 3) * (qpiL))) ((invSucc 3 + -C.qhalf) * (qpiL)) := by pring

theorem cthi_re3 (v0 : Q) :
    Q.Eqv (-((invSucc 3 + -C.qhalf) * (v0))) ((invSucc 3) * (v0)) := by pring

theorem cthi_re4 (q L p : Q) :
    Q.Eqv (((((((((invSucc 1) * (qn 2 * q)) * ((C.qhalf) * (L))) + (-(((invSucc 1) * (qn 2 * p)) * (lpiL)))) + (-((invSucc 1) * (qn 2 * p)))) + ((invSucc 3 + -C.qhalf) * (qpiL))) + (invSucc 3)) + (rhoBd 48)) + (qpiU)) (thC p q L) := by
  unfold thC; generalize rhoBd 48 = ρ; generalize lpiL = a; generalize qpiL = b; generalize qpiU = c; pring

theorem theta_up_pt {p q L : Q} (hc : thPc p q L = true) {r : Q} (hr1 : Q.Le p r) (hr2 : Q.Le r q) :
    R.Le (thetaRS (R.ofQ (qn 2 * r)) + R.piHalf) (R.ofQ (thC p q L)) := by
  have c49 : Q.Le (qn 49) p := of_decide_eq_true (band_l (band_l (band_l hc)))
  have cpq : Q.Le p q := of_decide_eq_true (band_r (band_l (band_l hc)))
  have cK := band_r (band_l hc)
  have cL := of_decide_eq_true (band_r hc)
  have hr0 : Q.Le 0 r := Q.le_trans (Q.le_trans (by decide) c49) hr1
  have hp0 : Q.Le 0 p := Q.le_trans (by decide) c49
  have hs0 : Q.Le 0 (qn 2 * r) := Q.mul_nonneg (by decide) hr0
  have hr' : Q.Lt 0 r := Q.lt_of_lt_of_le (by decide) (Q.le_trans c49 hr1)
  have e24 : Q.Eqv (qn 2 * (qn 2 * r)) (qn 4 * r) := by generalize r = x; pring
  have hs98 : Q.Le (qn 98) (qn 2 * r) := Q.le_of_eqv_of_le (by decide : Q.Eqv (qn 2 * qn 49) (qn 98))
    (Q.mul_le_mul_left' (by decide) (Q.le_trans c49 hr1))
  have h14r : Q.Le 1 (qn 4 * r) := Q.le_trans (by decide : Q.Le 1 (qn 2 * qn 98))
    (Q.le_trans (Q.mul_le_mul_left' (by decide) hs98) (Q.le_of_eqv e24))
  have h4r : Q.Lt 0 (qn 4 * r) := Q.lt_of_lt_of_le (by decide : Q.Lt 0 1) h14r
  let u : Q := Q.inv (qn 4 * r) (q_num_pos h4r)
  have hu : Q.Eqv (qn 2 * (qn 2 * r) * u) 1 :=
    Q.eqv_trans' (Q.mul_respects e24 (Q.eqv_refl' _)) (Q.eqv_trans' (Q.mul_comm _ _) (q_inv_mul _ _))
  have ht : Q.Le (invSucc 0) (qn 2 * (qn 2 * r)) := Q.le_trans (by decide : Q.Le (invSucc 0) (qn 2 * qn 98))
    (Q.mul_le_mul_left' (by decide) hs98)
  have hv1 : Q.Le (invSucc 0) (invSucc 15 + invSucc 3 * ((qn 2 * r) * (qn 2 * r))) :=
    Q.le_trans (by decide : Q.Le (invSucc 0) (invSucc 15 + invSucc 3 * (qn 98 * qn 98))) (v_mono (by decide) hs98)
  have hY : Q.Le (qn (48 + 1)) (invSucc 1 * (qn 2 * r)) :=
    Q.le_of_le_of_eqv (Q.le_trans c49 hr1) (show Q.Eqv r (invSucc 1 * (qn 2 * r)) by generalize r = x; pring)
  have hrho := thetaRS_rho_bd hu ht (Q.eqv_refl' _) hv1 hY
  have hθ := R.le_trans (R.le_abs_self' _) hrho
  -- the five terms of `θ₀`
  have hlogU : R.Le (R.log _ (R.posBound_of_ge 0 (R.ofQ_le hv1))) (R.ofQ L) :=
    log_hi (R.posBound_of_ge 0 (R.ofQ_le hv1)) cK (R.ofQ_le (v_mono hs0 (Q.mul_le_mul_left' (by decide) hr2))) cL
  have hlog0 : R.Le (R.ofQ 0) (R.log _ (R.posBound_of_ge 0 (R.ofQ_le hv1))) :=
    log_lo (R.posBound_of_ge 0 (R.ofQ_le hv1)) (K := kE 0) (by decide +kernel) (by decide +kernel : Q.Le (expHi 0 (kE 0)) 2)
      (R.ofQ_le (Q.le_trans (by decide : Q.Le 2 (invSucc 15 + invSucc 3 * (qn 98 * qn 98))) (v_mono (by decide) hs98)))
  have hsq : R.Le (R.ofQ (qn 2 * r)) (R.ofQ (qn 2 * q)) := R.ofQ_le (Q.mul_le_mul_left' (by decide) hr2)
  have hsp : R.Le (R.ofQ (qn 2 * p)) (R.ofQ (qn 2 * r)) := R.ofQ_le (Q.mul_le_mul_left' (by decide) hr1)
  have h12 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (Q.invSucc_nonneg 1)
  have hqh : R.Le (R.ofQ 0) (R.ofQ C.qhalf) := R.ofQ_le (Q.invSucc_nonneg 1)
  have tA : R.Le (R.ofQ (invSucc 1) * R.ofQ (qn 2 * r) * (R.ofQ C.qhalf * R.log _ (R.posBound_of_ge 0 (R.ofQ_le hv1))))
      (R.ofQ (invSucc 1) * R.ofQ (qn 2 * q) * (R.ofQ C.qhalf * R.ofQ L)) :=
    rmul_le2 (R.mul_le_mul_left h12 hsq) (R.mul_le_mul_left hqh hlogU)
      (R.mul_nonneg h12 (R.le_trans (R.ofQ_le hs0) hsq)) (R.mul_nonneg hqh hlog0)
  have tB : R.Le (-(R.ofQ (invSucc 1) * R.ofQ (qn 2 * r) * R.lpi)) (-(R.ofQ (invSucc 1) * R.ofQ (qn 2 * p) * R.ofQ lpiL)) :=
    R.neg_le_neg (rmul_le2 (R.mul_le_mul_left h12 hsp) lpiL_le
      (R.mul_nonneg h12 (R.le_trans (R.ofQ_le (Q.mul_nonneg (by decide : Q.Le 0 (qn 2)) hp0)) hsp)) (R.ofQ_le (by decide : Q.Le 0 lpiL)))
  have tC : R.Le (-(R.ofQ (invSucc 1) * R.ofQ (qn 2 * r))) (-(R.ofQ (invSucc 1) * R.ofQ (qn 2 * p))) :=
    R.neg_le_neg (R.mul_le_mul_left h12 hsp)
  have tD : R.Le (R.ofQ (invSucc 3 + -C.qhalf) * R.piHalf) (R.ofQ (invSucc 3 + -C.qhalf) * R.ofQ qpiL) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .mul (.const (invSucc 3 + -C.qhalf)) (.var 0))
      (e2 := .neg (.mul (.const (invSucc 3)) (.var 0))) fun v => cthi_re1 (v 0))) (R.le_trans (R.neg_le_neg
        (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 3)) piHalf_ge_cert)) (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.mul (.const (invSucc 3)) (.const qpiL))) (e2 := .mul (.const (invSucc 3 + -C.qhalf)) (.const qpiL))
        fun v => cthi_re2 )))
  have hu1 : Q.Le u 1 :=
    Q.le_trans (Q.le_of_eqv (show Q.Eqv u (u * 1) by generalize u = x; pring))
      (Q.le_trans (Q.mul_le_mul_left' (q_inv_nonneg _ _) h14r) (Q.le_of_eqv (q_inv_mul _ _)))
  have tE : R.Le (-(R.ofQ (invSucc 3 + -C.qhalf) * R.arctan (R.ofQ u))) (R.ofQ (invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.arctan (R.ofQ u)] (e1 := .neg (.mul (.const (invSucc 3 + -C.qhalf)) (.var 0)))
      (e2 := .mul (.const (invSucc 3)) (.var 0)) fun v => cthi_re3 (v 0))) ?_
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 3)) (R.le_trans (R.arctan_mono (R.ofQ_le hu1)) R.arctan_one_le)) ?_
    exact R.le_of_eqv (RE.eqvQ [] (e1 := .mul (.const (invSucc 3)) (.const 1)) (e2 := .const (invSucc 3)) (by decide +kernel))
  have h0 : R.Le (theta0 (qn 2 * r) (invSucc 15 + invSucc 3 * ((qn 2 * r) * (qn 2 * r))) (R.posBound_of_ge 0 (R.ofQ_le hv1)) u)
      (R.ofQ (invSucc 1) * R.ofQ (qn 2 * q) * (R.ofQ C.qhalf * R.ofQ L) + -(R.ofQ (invSucc 1) * R.ofQ (qn 2 * p) * R.ofQ lpiL) +
        -(R.ofQ (invSucc 1) * R.ofQ (qn 2 * p)) + R.ofQ (invSucc 3 + -C.qhalf) * R.ofQ qpiL + R.ofQ (invSucc 3)) := by
    unfold theta0
    exact R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add tA tB) tC) tD) tE
  have hθ' : R.Le (thetaRS (R.ofQ (qn 2 * r))) (theta0 (qn 2 * r) (invSucc 15 + invSucc 3 * ((qn 2 * r) * (qn 2 * r))) (R.posBound_of_ge 0 (R.ofQ_le hv1)) u + R.ofQ (rhoBd 48)) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [thetaRS (R.ofQ (qn 2 * r)), theta0 (qn 2 * r) (invSucc 15 + invSucc 3 * ((qn 2 * r) * (qn 2 * r))) (R.posBound_of_ge 0 (R.ofQ_le hv1)) u] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel))) (R.add_le_add (R.le_refl _) hθ)
  refine R.le_trans (R.add_le_add (R.le_trans hθ' (R.add_le_add h0 (R.le_refl _))) piHalf_le_cert) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.add (.add (.add (.add (.mul (.mul (.const (invSucc 1)) (.const (qn 2 * q))) (.mul (.const C.qhalf) (.const L)))
      (.neg (.mul (.mul (.const (invSucc 1)) (.const (qn 2 * p))) (.const lpiL)))) (.neg (.mul (.const (invSucc 1)) (.const (qn 2 * p)))))
      (.mul (.const (invSucc 3 + -C.qhalf)) (.const qpiL))) (.const (invSucc 3))) (.const (rhoBd 48))) (.const qpiU))
    (e2 := .const (thC p q L)) fun v => cthi_re4 q L p

/-! ## One-sided quadrature over a checked list of pieces -/

/-- The pieces `(q, L)` from `p` on: increasing, inside `[−M, M]`, each with `thPc`. -/
def thChk (M : Nat) : Q → List (Q × Q) → Bool
  | _, [] => true
  | p, (q, L) :: rest => decide (Q.Lt p q) && decide (Q.Le (Q.abs q) (qn M)) && thPc p q L && thChk M q rest

/-- `Σ Cⱼ (qⱼ − qⱼ₋₁)`. -/
def thSum : Q → List (Q × Q) → Q
  | _, [] => 0
  | p, (q, L) :: rest => thC p q L * (q - p) + thSum q rest

/-- The last breakpoint. -/
def thEnd : Q → List (Q × Q) → Q
  | p, [] => p
  | _, (q, _) :: rest => thEnd q rest

theorem thEnd_abs {M : Nat} : ∀ (L : List (Q × Q)) (p : Q), thChk M p L = true → Q.Le (Q.abs p) (qn M) →
    Q.Le (Q.abs (thEnd p L)) (qn M)
  | [], _, _, hp => hp
  | (q, L) :: rest, p, h, _ => by
    exact thEnd_abs rest q (band_r h) (of_decide_eq_true (band_r (band_l (band_l h))))

theorem thEnd_ge {M : Nat} : ∀ (L : List (Q × Q)) (p : Q), thChk M p L = true → Q.Le p (thEnd p L)
  | [], _, _ => Q.le_refl _
  | (q, L) :: rest, p, h => by
    exact Q.le_trans (C.Q.le_of_lt' (of_decide_eq_true (band_l (band_l (band_l h))))) (thEnd_ge rest q (band_r h))

/-- **`∫ₚ^{q_last} f ≤ Σ Cⱼ Δⱼ`** when `f ≤ θ(2·) + π/2` at the rationals of the range. -/
theorem R.integral_th {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q}
    (hpt : ∀ r : Q, Q.Le a r → Q.Le r b → R.Le (f (R.ofQ r)) (thetaRS (R.ofQ (qn 2 * r)) + R.piHalf)) :
    ∀ (x : Q × Q) (L : List (Q × Q)) (p : Q) (h : thChk M p (x :: L) = true) (ha : Q.Le a p)
      (hb : Q.Le (thEnd p (x :: L)) b) (hp : Q.Le (Q.abs p) (qn M)),
      R.Le (R.integral hf hp (thEnd_abs (x :: L) p h hp)) (R.ofQ (thSum p (x :: L)))
  | (q, L), [], p, h, ha, hb, hp => by
    have hlt : Q.Lt p q := of_decide_eq_true (band_l (band_l (band_l h)))
    have hqM : Q.Le (Q.abs q) (qn M) := of_decide_eq_true (band_r (band_l (band_l h)))
    have hpc : thPc p q L = true := band_r (band_l h)
    have hpq : Q.Le p q := C.Q.le_of_lt' hlt
    have b := R.integral_le_on hf hpq (fun r h1 h2 => R.le_trans (hpt r (Q.le_trans ha h1) (Q.le_trans h2 hb))
      (theta_up_pt hpc h1 h2)) hp hqM
    refine R.le_trans b (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv (thC p q L * (q - p)) (thC p q L * (q - p) + 0)
    generalize thC p q L * (q - p) = x; pring
  | (q, L), y :: rest, p, h, ha, hb, hp => by
    have hlt : Q.Lt p q := of_decide_eq_true (band_l (band_l (band_l h)))
    have hqM : Q.Le (Q.abs q) (qn M) := of_decide_eq_true (band_r (band_l (band_l h)))
    have hpc : thPc p q L = true := band_r (band_l h)
    have hpq : Q.Le p q := C.Q.le_of_lt' hlt
    have ht : thChk M q (y :: rest) = true := band_r h
    have i1 := R.integral_th hf hfe hpt y rest q ht (Q.le_trans ha hpq) hb hqM
    have hqe : Q.Le q (thEnd q (y :: rest)) := thEnd_ge (y :: rest) q ht
    have b := R.integral_le_on hf hpq (fun r h1 h2 => R.le_trans (hpt r (Q.le_trans ha h1) (Q.le_trans h2 (Q.le_trans hqe hb)))
      (theta_up_pt hpc h1 h2)) hp hqM
    have hgt : Q.Lt q (thEnd q (y :: rest)) := by
      obtain ⟨q', L'⟩ := y
      exact Q.lt_of_lt_of_le (of_decide_eq_true (band_l (band_l (band_l ht)))) (thEnd_ge rest q' (band_r ht))
    have sp := R.integral_add hf (fun h => hfe _ _ h) hp hqM (thEnd_abs (y :: rest) q ht hqM) hlt hgt
    exact R.le_trans (R.le_of_eqv sp) (R.le_trans (R.add_le_add b i1) (R.le_of_eqv R.ofQ_add))

/-! ## The integral of `Θ` in Turing's criterion -/

/-- **`∫_{y₁}^{y₂} Θ ≤ Σ Cⱼ Δⱼ`** on the critical line `Re w = ¼`, from a checked list of pieces. -/
theorem theta_int_up {r : Rct} {M : Nat} (hM : r.Bd M) {k e : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1)
    (hk : Q.Le (invSucc k) r.y1) (he : Q.Le (invSucc e) r.y1) (hZ : Q.Le (qn Z0) r.y1) (hx : Q.Eqv r.x1 (invSucc 3))
    (x : Q × Q) (L : List (Q × Q)) (h : thChk M r.y1 (x :: L) = true) (hend : thEnd r.y1 (x :: L) = r.y2) :
    R.Le (R.integral (lftTheta_uc hM h6 hk he hZ M) hM.y1 hM.y2) (R.ofQ (thSum r.y1 (x :: L))) := by
  have hfe : ∀ s t, R.Eqv s t → R.Eqv (lftTheta hM h6 hk he hZ s) (lftTheta hM h6 hk he hZ t) :=
    fun s t e => lftTheta_resp hM h6 hk he hZ e
  have hpt : ∀ q : Q, Q.Le r.y1 q → Q.Le q r.y2 →
      R.Le (lftTheta hM h6 hk he hZ (R.ofQ q)) (thetaRS (R.ofQ (qn 2 * q)) + R.piHalf) := fun q h1 h2 =>
    R.le_of_eqv (R.eqv_trans (theta_bridge hM h6 hk he hZ hx (R.ofQ q)) (R.add_respects
      (phE_resp (R.eqv_trans (R.mul_respects (R.eqv_refl _) (clamp_self h1 h2)) (R.ofQ_mulE _ _))).2 (R.eqv_refl _)))
  have b := R.integral_th (lftTheta_uc hM h6 hk he hZ M) hfe hpt x L r.y1 h (Q.le_refl _) (by rw [hend]; exact Q.le_refl _) hM.y1
  have hs := R.integral_spec (lftTheta_uc hM h6 hk he hZ M) hM.y1 (thEnd_abs (x :: L) r.y1 h hM.y1)
  generalize R.integral (lftTheta_uc hM h6 hk he hZ M) hM.y1 (thEnd_abs (x :: L) r.y1 h hM.y1) = I at b hs
  rw [hend] at hs
  have e : R.Eqv (R.integral (lftTheta_uc hM h6 hk he hZ M) hM.y1 hM.y2) I :=
    R.integral_unique (R.integral_spec _ _ _) hs
  exact R.le_trans (R.le_of_eqv e) b

end C

end TDLean.PureReal

/-
  TDLean.Constructive.CxThetaInt -- **an upper bound for `∫ Θ` in Turing's criterion** (W696).

  The criterion carries `∫_{y₁}^{y₂} Θ` twice, `Θ(t) = θ(2t) + π/2` on the critical line (`theta_bridge`, W641), and
  only an upper bound is needed. At rational `s = 2r ≥ 98`, `θ(s) = θ₀(s) + Im ρ` with `|Im ρ| ≤ rhoBd 48`
  (`thetaRS_rho_bd`), and on a piece `r ∈ [p, q]` each term of
  `θ₀(s) = (s/4) log(1/16 + s²/4) − (s/2) log π − s/2 − π/8 + ¼ arctan(1/(2s))` is bounded at an endpoint: the first by
  `q·L/2` with a certified `log(1/16 + q²) ≤ L` (`log_hi`), the linear ones at `p`, and `arctan ≤ arctan 1 ≤ 1`
  (`theta_up_pt`, constant `thC p q L`). The pieces are one Boolean check over a list (`thChk`, `pcUp_of_chk`), and the
  one-sided quadrature `∫ ≤ Σ Cⱼ Δⱼ` (`R.integral_up`) gives `theta_int_up`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringFarN
import TDLean.Constructive.CxThetaBridge
import TDLean.Constructive.CxPiCert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-- `qringc` with the rational constants `invSucc`, `qhalf` unfolded. -/
macro "qrq" : tactic =>
  `(tactic| first
    | (simp only [RE.ev]; unfold Q.Eqv; decide)
    | (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); (try unfold qhalf); simp only [add_num, add_den, neg_num,
        neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring))

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- A rational lower bound of `log π`: `log π = 1.14472…`. -/
abbrev lpiL : Q := ⟨11447, 10000, by decide⟩

theorem lpiL_le : R.Le (R.ofQ lpiL) R.lpi := lpi_lo (K := kE lpiL) (by decide +kernel) (by decide +kernel)

/-- **The piece constant** `C = qL/2 − p·log π − p − π/8 + ¼ + ρ + π/2` (rational brackets). -/
abbrev thC (p q L : Q) : Q :=
  q * L * qhalf + -(p * lpiL) + -p + (invSucc 3 + -qhalf) * qpiL + invSucc 3 + rhoBd 48 + qpiU

/-- The rational conditions of a piece `[p, q]` with `log(1/16 + q²) ≤ L`. -/
def thPc (p q L : Q) : Bool :=
  decide (Q.Le (mq 49) p) && decide (Q.Le p q) && expOK L (kE L) &&
  decide (Q.Le (invSucc 15 + invSucc 3 * ((mq 2 * q) * (mq 2 * q))) (expLo L (kE L)))

theorem v_mono {s S : Q} (h0 : Q.Le 0 s) (h : Q.Le s S) :
    Q.Le (invSucc 15 + invSucc 3 * (s * s)) (invSucc 15 + invSucc 3 * (S * S)) := by
  have hS : Q.Le 0 S := Q.le_trans h0 h
  have h2 : Q.Le (s * s) (S * S) := Q.mul_le_mul h0 h h0 h
  exact Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_left' (invSucc_nonneg 3) h2)

theorem theta_up_pt {p q L : Q} (hc : thPc p q L = true) {r : Q} (hr1 : Q.Le p r) (hr2 : Q.Le r q) :
    R.Le (thetaRS (R.ofQ (mq 2 * r)) + R.piHalf) (R.ofQ (thC p q L)) := by
  simp only [thPc, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c49, cpq⟩, cK⟩, cL⟩ := hc
  have hr0 : Q.Le 0 r := Q.le_trans (Q.le_trans (by decide) c49) hr1
  have hp0 : Q.Le 0 p := Q.le_trans (by decide) c49
  have hs0 : Q.Le 0 (mq 2 * r) := Q.mul_nonneg (by decide) hr0
  -- the data of `thetaRS_rho_bd` at `s = 2r`, `u = 1/(4r)`
  have hr' : Q.Lt 0 r := Q.lt_of_lt_of_le (by decide) (Q.le_trans c49 hr1)
  have hn : 0 < r.num := by
    have := hr'; unfold Q.Lt at this
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at this; omega
  have hn' : 0 < 4 * r.num.toNat := by omega
  let u : Q := ⟨(r.den : Int), 4 * r.num.toNat, hn'⟩
  have hu : Q.Eqv (mq 2 * (mq 2 * r) * u) 1 := by
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, u, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    have : ((r.num.toNat : Nat) : Int) = r.num := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; iring
  have hs98 : Q.Le (mq 98) (mq 2 * r) := Q.le_of_eqv_of_le (by unfold Q.Eqv mq ofInt; decide : Q.Eqv (mq 2 * mq 49) (mq 98))
    (Q.mul_le_mul_left' (by decide) (Q.le_trans c49 hr1))
  have ht : Q.Le (invSucc 0) (mq 2 * (mq 2 * r)) := Q.le_trans (by decide : Q.Le (invSucc 0) (mq 2 * mq 98))
    (Q.mul_le_mul_left' (by decide) hs98)
  have hv1 : Q.Le (invSucc 0) (invSucc 15 + invSucc 3 * ((mq 2 * r) * (mq 2 * r))) :=
    Q.le_trans (by decide : Q.Le (invSucc 0) (invSucc 15 + invSucc 3 * (mq 98 * mq 98))) (v_mono (by decide) hs98)
  have hY : Q.Le (mq (48 + 1)) (invSucc 1 * (mq 2 * r)) :=
    Q.le_of_le_of_eqv (Q.le_trans c49 hr1) (by unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)
  have hrho := thetaRS_rho_bd hu ht (Q.eqv_refl _) hv1 hY
  have hθ := R.le_trans (R.le_abs_self' _) hrho
  -- the five terms of `θ₀`
  have hlogU : R.Le (R.log _ (R.posBound_of_ge 0 (R.ofQ_le hv1))) (R.ofQ L) :=
    log_hi (R.posBound_of_ge 0 (R.ofQ_le hv1)) cK (R.ofQ_le (v_mono hs0 (Q.mul_le_mul_left' (by decide) hr2))) cL
  have hlog0 : R.Le (R.ofQ 0) (R.log _ (R.posBound_of_ge 0 (R.ofQ_le hv1))) :=
    log_lo (R.posBound_of_ge 0 (R.ofQ_le hv1)) (K := kE 0) (by decide +kernel) (by decide +kernel : Q.Le (expHi 0 (kE 0)) 2)
      (R.ofQ_le (Q.le_trans (by decide : Q.Le 2 (invSucc 15 + invSucc 3 * (mq 98 * mq 98))) (v_mono (by decide) hs98)))
  have hsq : R.Le (R.ofQ (mq 2 * r)) (R.ofQ (mq 2 * q)) := R.ofQ_le (Q.mul_le_mul_left' (by decide) hr2)
  have hsp : R.Le (R.ofQ (mq 2 * p)) (R.ofQ (mq 2 * r)) := R.ofQ_le (Q.mul_le_mul_left' (by decide) hr1)
  have h12 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have hqh : R.Le (R.ofQ 0) (R.ofQ qhalf) := R.ofQ_le (by unfold Q.Le qhalf; decide)
  have tA : R.Le (R.ofQ (invSucc 1) * R.ofQ (mq 2 * r) * (R.ofQ qhalf * R.log _ (R.posBound_of_ge 0 (R.ofQ_le hv1))))
      (R.ofQ (invSucc 1) * R.ofQ (mq 2 * q) * (R.ofQ qhalf * R.ofQ L)) :=
    rmul_le2 (R.mul_le_mul_left' h12 hsq) (R.mul_le_mul_left' hqh hlogU)
      (R.mul_nonneg h12 (R.le_trans (R.ofQ_le hs0) hsq)) (R.mul_nonneg hqh hlog0)
  have tB : R.Le (-(R.ofQ (invSucc 1) * R.ofQ (mq 2 * r) * R.lpi)) (-(R.ofQ (invSucc 1) * R.ofQ (mq 2 * p) * R.ofQ lpiL)) :=
    R.neg_le_neg (rmul_le2 (R.mul_le_mul_left' h12 hsp) lpiL_le
      (R.mul_nonneg h12 (R.le_trans (R.ofQ_le (Q.mul_nonneg (by decide : Q.Le 0 (mq 2)) hp0)) hsp)) (R.ofQ_le (by decide : Q.Le 0 lpiL)))
  have tC : R.Le (-(R.ofQ (invSucc 1) * R.ofQ (mq 2 * r))) (-(R.ofQ (invSucc 1) * R.ofQ (mq 2 * p))) :=
    R.neg_le_neg (R.mul_le_mul_left' h12 hsp)
  have tD : R.Le (R.ofQ (invSucc 3 + -qhalf) * R.piHalf) (R.ofQ (invSucc 3 + -qhalf) * R.ofQ qpiL) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .mul (.const (invSucc 3 + -qhalf)) (.var 0))
      (e2 := .neg (.mul (.const (invSucc 3)) (.var 0))) fun v => by qrq)) (R.le_trans (R.neg_le_neg
        (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) piHalf_ge_cert)) (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.mul (.const (invSucc 3)) (.const qpiL))) (e2 := .mul (.const (invSucc 3 + -qhalf)) (.const qpiL))
        fun v => by qrq)))
  have hu1 : Q.Le u 1 := by
    unfold Q.Le; simp only [u, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    have h98 := hs98; unfold Q.Le mq ofInt at h98; simp only [mul_num, mul_den] at h98
    have : ((r.num.toNat : Nat) : Int) = r.num := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; push_cast at h98; omega
  have tE : R.Le (-(R.ofQ (invSucc 3 + -qhalf) * R.arctan (R.ofQ u))) (R.ofQ (invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.arctan (R.ofQ u)] (e1 := .neg (.mul (.const (invSucc 3 + -qhalf)) (.var 0)))
      (e2 := .mul (.const (invSucc 3)) (.var 0)) fun v => by qrq)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) (R.le_trans (R.arctan_mono (R.ofQ_le hu1)) R.arctan_one_le)) ?_
    exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const 1)) (e2 := .const (invSucc 3)) fun v => by qrq)
  have h0 : R.Le (theta0 (mq 2 * r) (invSucc 15 + invSucc 3 * ((mq 2 * r) * (mq 2 * r))) (R.posBound_of_ge 0 (R.ofQ_le hv1)) u)
      (R.ofQ (invSucc 1) * R.ofQ (mq 2 * q) * (R.ofQ qhalf * R.ofQ L) + -(R.ofQ (invSucc 1) * R.ofQ (mq 2 * p) * R.ofQ lpiL) +
        -(R.ofQ (invSucc 1) * R.ofQ (mq 2 * p)) + R.ofQ (invSucc 3 + -qhalf) * R.ofQ qpiL + R.ofQ (invSucc 3)) := by
    unfold theta0
    exact R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add tA tB) tC) tD) tE
  have hθ' : R.Le (thetaRS (R.ofQ (mq 2 * r))) (theta0 (mq 2 * r) (invSucc 15 + invSucc 3 * ((mq 2 * r) * (mq 2 * r))) (R.posBound_of_ge 0 (R.ofQ_le hv1)) u + R.ofQ (rhoBd 48)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [thetaRS (R.ofQ (mq 2 * r)), theta0 (mq 2 * r) (invSucc 15 + invSucc 3 * ((mq 2 * r) * (mq 2 * r))) (R.posBound_of_ge 0 (R.ofQ_le hv1)) u] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (R.add_le_add (R.le_refl _) hθ)
  refine R.le_trans (R.add_le_add (R.le_trans hθ' (R.add_le_add h0 (R.le_refl _))) piHalf_le_cert) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.add (.add (.add (.add (.mul (.mul (.const (invSucc 1)) (.const (mq 2 * q))) (.mul (.const qhalf) (.const L)))
      (.neg (.mul (.mul (.const (invSucc 1)) (.const (mq 2 * p))) (.const lpiL)))) (.neg (.mul (.const (invSucc 1)) (.const (mq 2 * p)))))
      (.mul (.const (invSucc 3 + -qhalf)) (.const qpiL))) (.const (invSucc 3))) (.const (rhoBd 48))) (.const qpiU))
    (e2 := .const (thC p q L)) fun v => by
      simp only [RE.ev, thC]; generalize rhoBd 48 = ρ; generalize lpiL = lp; generalize qpiL = pl; generalize qpiU = pu
      unfold Q.Eqv invSucc qhalf mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

/-! ## One-sided quadrature over a checked list of pieces -/

/-- The pieces `(q, L)` from `p` on: increasing, inside `[−M, M]`, each with `thPc`. -/
def thChk (M : Nat) : Q → List (Q × Q) → Bool
  | _, [] => true
  | p, (q, L) :: rest => decide (Q.Lt p q) && decide (Q.Le (Q.abs q) (mq M)) && thPc p q L && thChk M q rest

/-- `Σ Cⱼ (qⱼ − qⱼ₋₁)`. -/
def thSum : Q → List (Q × Q) → Q
  | _, [] => 0
  | p, (q, L) :: rest => thC p q L * (q - p) + thSum q rest

/-- The last breakpoint. -/
def thEnd : Q → List (Q × Q) → Q
  | p, [] => p
  | _, (q, _) :: rest => thEnd q rest

theorem thEnd_abs {M : Nat} : ∀ (L : List (Q × Q)) (p : Q), thChk M p L = true → Q.Le (Q.abs p) (mq M) →
    Q.Le (Q.abs (thEnd p L)) (mq M)
  | [], _, _, hp => hp
  | (q, L) :: rest, p, h, _ => by
    simp only [thChk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact thEnd_abs rest q h.2 h.1.1.2

theorem thEnd_ge {M : Nat} : ∀ (L : List (Q × Q)) (p : Q), thChk M p L = true → Q.Le p (thEnd p L)
  | [], _, _ => Q.le_refl _
  | (q, L) :: rest, p, h => by
    simp only [thChk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Q.le_trans (Q.le_of_lt h.1.1.1) (thEnd_ge rest q h.2)

/-- **`∫ₚ^{q_last} f ≤ Σ Cⱼ Δⱼ`** when `f ≤ θ(2·) + π/2` at the rationals of the range. -/
theorem R.integral_th {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q}
    (hpt : ∀ r : Q, Q.Le a r → Q.Le r b → R.Le (f (R.ofQ r)) (thetaRS (R.ofQ (mq 2 * r)) + R.piHalf)) :
    ∀ (x : Q × Q) (L : List (Q × Q)) (p : Q) (h : thChk M p (x :: L) = true) (ha : Q.Le a p)
      (hb : Q.Le (thEnd p (x :: L)) b) (hp : Q.Le (Q.abs p) (mq M)),
      R.Le (R.integral hf hp (thEnd_abs (x :: L) p h hp)) (R.ofQ (thSum p (x :: L)))
  | (q, L), [], p, h, ha, hb, hp => by
    have h' := h
    simp only [thChk, Bool.and_eq_true, decide_eq_true_eq] at h'
    have hpq : Q.Le p q := Q.le_of_lt h'.1.1.1
    have b := R.integral_le_on hf hpq (fun r h1 h2 => R.le_trans (hpt r (Q.le_trans ha h1) (Q.le_trans h2 hb))
      (theta_up_pt h'.1.2 h1 h2)) hp h'.1.1.2
    refine R.le_trans b (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv (thC p q L * (q - p)) (thC p q L * (q - p) + 0)
    unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  | (q, L), y :: rest, p, h, ha, hb, hp => by
    have h' := h
    simp only [thChk, Bool.and_eq_true, decide_eq_true_eq] at h'
    have hpq : Q.Le p q := Q.le_of_lt h'.1.1.1
    have ht : thChk M q (y :: rest) = true := by
      simp only [thChk, Bool.and_eq_true, decide_eq_true_eq]; exact h'.2
    have i1 := R.integral_th hf hfe hpt y rest q ht (Q.le_trans ha hpq) hb h'.1.1.2
    have hqe : Q.Le q (thEnd q (y :: rest)) := thEnd_ge (y :: rest) q ht
    have b := R.integral_le_on hf hpq (fun r h1 h2 => R.le_trans (hpt r (Q.le_trans ha h1) (Q.le_trans h2 (Q.le_trans hqe hb)))
      (theta_up_pt h'.1.2 h1 h2)) hp h'.1.1.2
    have hgt : Q.Lt q (thEnd q (y :: rest)) := by
      obtain ⟨q', L'⟩ := y
      have h2 := ht
      simp only [thChk, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact Q.lt_of_lt_of_le h2.1.1.1 (thEnd_ge rest q' h2.2)
    have sp := R.integral_add hf hfe hp h'.1.1.2 (thEnd_abs (y :: rest) q ht h'.1.1.2) h'.1.1.1 hgt
    exact R.le_trans (R.le_of_eqv sp) (R.le_trans (R.add_le_add b i1) (R.le_of_eqv R.ofQ_add))

/-! ## The integral of `Θ` in Turing's criterion -/

/-- **`∫_{y₁}^{y₂} Θ ≤ Σ Cⱼ Δⱼ`** on the critical line `Re w = ¼`, from a checked list of pieces. -/
theorem theta_int_up {r : Rct} {M : Nat} (hM : r.Bd M) {k e : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1)
    (hk : Q.Le (invSucc k) r.y1) (he : Q.Le (invSucc e) r.y1) (hZ : Q.Le (mq Z0) r.y1) (hx : Q.Eqv r.x1 (invSucc 3))
    (x : Q × Q) (L : List (Q × Q)) (h : thChk M r.y1 (x :: L) = true) (hend : thEnd r.y1 (x :: L) = r.y2) :
    R.Le (R.integral (lftTheta_uc hM h6 hk he hZ M) hM.y1 hM.y2) (R.ofQ (thSum r.y1 (x :: L))) := by
  have hfe : ∀ s t, R.Eqv s t → R.Eqv (lftTheta hM h6 hk he hZ s) (lftTheta hM h6 hk he hZ t) :=
    fun s t e => lftTheta_resp hM h6 hk he hZ e
  have hpt : ∀ q : Q, Q.Le r.y1 q → Q.Le q r.y2 →
      R.Le (lftTheta hM h6 hk he hZ (R.ofQ q)) (thetaRS (R.ofQ (mq 2 * q)) + R.piHalf) := fun q h1 h2 =>
    R.le_of_eqv (R.eqv_trans (theta_bridge hM h6 hk he hZ hx (R.ofQ q)) (R.add_respects
      (phE_resp (R.eqv_trans (R.mul_respects (R.eqv_refl _) (clamp_self h1 h2)) (ofQ_mulE _ _))).2 (R.eqv_refl _)))
  have b := R.integral_th (lftTheta_uc hM h6 hk he hZ M) hfe hpt x L r.y1 h (Q.le_refl _) (by rw [hend]; exact Q.le_refl _) hM.y1
  have hs := R.integral_spec (lftTheta_uc hM h6 hk he hZ M) hM.y1 (thEnd_abs (x :: L) r.y1 h hM.y1)
  generalize R.integral (lftTheta_uc hM h6 hk he hZ M) hM.y1 (thEnd_abs (x :: L) r.y1 h hM.y1) = I at b hs
  rw [hend] at hs
  have e : R.Eqv (R.integral (lftTheta_uc hM h6 hk he hZ M) hM.y1 hM.y2) I :=
    R.integral_unique (R.integral_spec _ _ _) hs
  exact R.le_trans (R.le_of_eqv e) b

end Cx

end TDLean.Constructive

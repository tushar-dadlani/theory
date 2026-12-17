/-
  TDLean.Constructive.CxWinThetaA -- **W1163: the Landau sum for `F = C·e^{δu} − Q(u)`** (move 18 / Θ link, step 1).

  Exponent-shifted form of T2/T4 of move 16 (CxQShiftT, CxQShiftO). `δ = θ − 1/2` rational, `0 ≤ δ ≤ 1`.
  * `Cx.tw_shift`: `uᵏe^{−(c−δ)u} = e^{δu}·uᵏe^{−cu}`;
  * `Cx.twtF δ C k u = C·uᵏe^{−(3−δ)u} − Q(u)uᵏe^{−3u}` (= `(Ce^{δu} − Q(u))uᵏe^{−3u}`) and **`Cx.twt_mom`**:
    its half-line integral is `C·μ_k(3−δ) − a_k`;
  * `Cx.twoF δ C c u = C·e^{−(c−δ)u} − Q(u)e^{−cu}` (= `(Ce^{δu} − Q(u))e^{−cu}`), with data;
  * `Cx.twg_geo`: `(σ−δ)·Σ_{k≤n} tm(3−σ,k)μ_k(3−δ) + (3−δ)·tm(3−σ,n+1)μ_{n+1}(3−δ) = 1` (in `Cx`, no inverse);
  * **`Cx.twl_landau`**: if `qSh u ≤ C·e^{δu}` on `u ≥ 0` (`C ≥ 0`), then for rational `δ ≤ σ ≤ 3` and every `N`,
    `(σ−δ)·Re ∫₀^{N+1}(Ce^{δu} − Q(u))e^{−σu} du ≤ C + M` (`M` from `|a_k| ≤ M·k!/3^{k+1}`).

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftO
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The shift -/

/-- **`uᵏe^{−(c−δ)u} = e^{δu}·uᵏe^{−cu}`.** -/
theorem tw_shift (c : Cx) (δ : Q) (k : Nat) (u : R) :
    Eqv (qmF (c + -ofR (R.ofQ δ)) k u) (ofR (R.exp (R.ofQ δ * u)) * qmF c k u) := by
  show Eqv (ofR (R.pw u k) * exp ((-(c + -ofR (R.ofQ δ))) * ofR u + (-(ofR (R.ofQ 0))) * exp (ofR u)))
    (ofR (R.exp (R.ofQ δ * u)) * (ofR (R.pw u k) * exp ((-c) * ofR u + (-(ofR (R.ofQ 0))) * exp (ofR u))))
  have e1 : Eqv ((-(c + -ofR (R.ofQ δ))) * ofR u + (-(ofR (R.ofQ 0))) * exp (ofR u))
      (ofR (R.ofQ δ) * ofR u + ((-c) * ofR u + (-(ofR (R.ofQ 0))) * exp (ofR u))) :=
    CE.eqv [c, ofR (R.ofQ δ), ofR u, exp (ofR u)]
      (e1 := .add (.mul (.neg (.add (.var 0) (.neg (.var 1)))) (.var 2)) (.mul (.neg (.const 0)) (.var 3)))
      (e2 := .add (.mul (.var 1) (.var 2)) (.add (.mul (.neg (.var 0)) (.var 2)) (.mul (.neg (.const 0)) (.var 3))))
      (fun v => by cering) (fun v => by cering)
  have e2 : Eqv (exp (ofR (R.ofQ δ) * ofR u)) (ofR (R.exp (R.ofQ δ * u))) :=
    eqv_trans (exp_respects (eqv_symm (ofR_mul' _ _))) (exp_ofR _)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects e1) (exp_add _ _))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects e2 (eqv_refl _))) ?_
  exact CE.eqv [ofR (R.pw u k), ofR (R.exp (R.ofQ δ * u)), exp ((-c) * ofR u + (-(ofR (R.ofQ 0))) * exp (ofR u))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- `c_δ = 3 − δ` (real). -/
abbrev twc (δ : Q) : Cx := ofR (R.ofQ 3 + -R.ofQ δ)

theorem twc_eq (δ : Q) : Eqv (twc δ) (ofR (R.ofQ 3) + -ofR (R.ofQ δ)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by
    simp only [RE.ev]; decide⟩

theorem twc_two {δ : Q} (hδ : Q.Le δ 1) : R.Le (R.ofQ 2) (twc δ).re := by
  show R.Le (R.ofQ 2) (R.ofQ 3 + -R.ofQ δ)
  refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [] (e1 := .const (3 + -δ)) (e2 := .add (.const 3) (.neg (.const δ)))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
  refine R.ofQ_le ?_
  unfold Q.Le at *; simp only [add_num, add_den, neg_num, neg_den, show (3 : Q).num = 3 from rfl,
    show (3 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at *; push_cast at *; omega

theorem twc_shift (δ : Q) (k : Nat) (u : R) :
    Eqv (qmF (twc δ) k u) (ofR (R.exp (R.ofQ δ * u)) * qmF (ofR (R.ofQ 3)) k u) := by
  have e : ∀ c c' : Cx, Eqv c c' → Eqv (qmF c k u) (qmF c' k u) := fun c c' e =>
    mul_respects (eqv_refl _) (exp_respects (add_respects (mul_respects (neg_respects e) (eqv_refl _)) (eqv_refl _)))
  exact eqv_trans (e _ _ (twc_eq δ)) (tw_shift _ δ k u)

/-! ## The moments -/

/-- **`(C·e^{δu} − Q(u))·uᵏe^{−3u}`**, written `C·uᵏe^{−(3−δ)u} + (−1)·Q(u)uᵏe^{−3u}`. -/
abbrev twtF (δ : Q) (C : R) (k : Nat) (u : R) : Cx :=
  ofR C * qmF (twc δ) k u + ofR (R.ofQ (-1)) * qmQ k u

def twt_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (δ : Q) (C : R) (k : Nat) :
    (ω : Nat → Nat → Nat) ×' LocUC (twtF δ C k) ω :=
  ⟨_, locuc_add (locuc_cmul (ofR C) (qj_locuc (-twc δ) (R.ofQ 0) k)) (locuc_cmul (ofR (R.ofQ (-1))) (qmQ_locuc hG k))⟩

theorem twt_dec {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {δ : Q} (hδ : Q.Le δ 1) (C : R) (k : Nat) :
    RDecay (twtF δ C k) (cxM (ofR C) * (12 * fact k) + cxM (ofR (R.ofQ (-1))) * (16 * K * (fact k * 2) * 6)) :=
  rdecay_add (rdecay_cmul' (ofR C) (qm_rdecay (twc_two hδ) k)) (rdecay_cmul' (ofR (R.ofQ (-1))) (qmQ_rdecay hG k))

/-- **`∫₀^∞ (Ce^{δu} − Q(u))uᵏe^{−3u} du = C·μ_k(3−δ) − a_k`.** -/
theorem twt_mom {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {δ : Q} (hδ : Q.Le δ 1) (C : R) (k : Nat) :
    Eqv (HInt (twtF δ C k) (twt_loc hG δ C k).2 (twt_dec hG hδ C k))
      (ofR C * qmu (twc δ) (twc_two hδ) k + ofR (R.ofQ (-1)) * qak hG k) := by
  have hU1 := locuc_cmul (ofR C) (qj_locuc (-twc δ) (R.ofQ 0) k)
  have hD1 := rdecay_cmul' (ofR C) (qm_rdecay (twc_two hδ) k)
  have hU2 := locuc_cmul (ofR (R.ofQ (-1))) (qmQ_locuc hG k)
  have hD2 := rdecay_cmul' (ofR (R.ofQ (-1))) (qmQ_rdecay hG k)
  have s := HInt_add hU1 hD1 hU2 hD2 (twt_loc hG δ C k).2 (twt_dec hG hδ C k)
  have c1 := HInt_cmul (ofR C) (qj_locuc (-twc δ) (R.ofQ 0) k) (qm_rdecay (twc_two hδ) k) hU1 hD1
  have c2 := HInt_cmul (ofR (R.ofQ (-1))) (qmQ_locuc hG k) (qmQ_rdecay hG k) hU2 hD2
  exact eqv_trans s (add_respects c1 (eqv_trans c2 (mul_respects (eqv_refl _) (qa_fub hG k))))

theorem tw_cmulR (C : R) (E : R) (m : Cx) : Eqv (ofR C * (ofR E * m)) (ofR (C * E) * m) :=
  eqv_trans (CE.eqv [ofR C, ofR E, m] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering))
    (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _))

/-- Pointwise: `twtF δ C k u = qtF (C e^{δu}) k u`. -/
theorem twt_pt (δ : Q) (C : R) (k : Nat) (u : R) :
    Eqv (twtF δ C k u) (qtF (C * R.exp (R.ofQ δ * u)) k u) :=
  add_respects (eqv_trans (mul_respects (eqv_refl _) (twc_shift δ k u)) (tw_cmulR _ _ _)) (eqv_refl _)

/-! ## The Laplace integrand -/

/-- **`(C·e^{δu} − Q(u))·e^{−cu}`**, written `C·e^{−(c−δ)u} + (−1)·Q(u)e^{−cu}`. -/
abbrev twoF (δ : Q) (C : R) (c : Cx) (u : R) : Cx :=
  ofR C * qmF (c + -ofR (R.ofQ δ)) 0 u + ofR (R.ofQ (-1)) * (gWArith (qAdm u) * qmF c 0 u)

def two_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (δ : Q) (C : R) (c : Cx) :
    (ω : Nat → Nat → Nat) ×' LocUC (twoF δ C c) ω :=
  ⟨_, locuc_add (locuc_cmul (ofR C) (qj_locuc (-(c + -ofR (R.ofQ δ))) (R.ofQ 0) 0)) (locuc_cmul (ofR (R.ofQ (-1)))
    (li_locuc_mul (B1 := fun A => 16 * K * spEB A) (B2 := fun A => A ^ 0 * cxB (eMF (-c) (-(ofR (R.ofQ 0))) A))
      (qsQ_locuc' hG) (qj_locuc (-c) (R.ofQ 0) 0) (fun A u hu => qm_Q_bd hG A u hu) (fun A u hu => qo_F_bd c A u hu)))⟩

/-- Pointwise: `twoF δ C c u = qoF (C e^{δu}) c u`. -/
theorem two_pt (δ : Q) (C : R) (c : Cx) (u : R) :
    Eqv (twoF δ C c u) (qoF (C * R.exp (R.ofQ δ * u)) c u) :=
  add_respects (eqv_trans (mul_respects (eqv_refl _) (tw_shift c δ 0 u)) (tw_cmulR _ _ _)) (eqv_refl _)

/-! ## The geometric identity for `Σ tm(3−σ,k)·μ_k(3−δ)` -/

/-- `x_k = tm(a,k)·μ_k(3−δ)`. -/
abbrev twx {δ : Q} (hδ : Q.Le δ 1) (a : Q) (k : Nat) : Cx := ofR (R.ofQ (tm a k)) * qmu (twc δ) (twc_two hδ) k

theorem twx_rec {δ : Q} (hδ : Q.Le δ 1) (a : Q) (k : Nat) :
    Eqv (twc δ * twx hδ a (k + 1)) (ofR (R.ofQ a) * twx hδ a k) := by
  have r := qm_rec (twc_two hδ) k
  have eq : Q.Eqv (tm a (k + 1) * mq (k + 1)) (a * tm a k) := by
    show Q.Eqv ((tm a k * a * invSucc k) * mq (k + 1)) (a * tm a k)
    generalize tm a k = T; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  have e1 : Eqv (twc δ * twx hδ a (k + 1)) (ofR (R.ofQ (tm a (k + 1))) * (twc δ * qmu (twc δ) (twc_two hδ) (k + 1))) :=
    CE.eqv [twc δ, ofR (R.ofQ (tm a (k + 1))), qmu (twc δ) (twc_two hδ) (k + 1)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e1 (eqv_trans (mul_respects (eqv_refl _) r) ?_)
  have e2 : Eqv (ofR (R.ofQ (tm a (k + 1))) * ofR (R.ofQ (mq (k + 1)))) (ofR (R.ofQ a) * ofR (R.ofQ (tm a k))) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (eqv_trans (ofR_respects' (R.eqv_trans (ofQ_mulE _ _)
      (R.eqv_trans (R.ofQ_eqv eq) (R.eqv_symm (ofQ_mulE _ _))))) (ofR_mul' _ _))
  refine eqv_trans (CE.eqv [ofR (R.ofQ (tm a (k + 1))), ofR (R.ofQ (mq (k + 1))), qmu (twc δ) (twc_two hδ) k]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects e2 (eqv_refl _)) ?_
  exact CE.eqv [ofR (R.ofQ a), ofR (R.ofQ (tm a k)), qmu (twc δ) (twc_two hδ) k]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem twg_alg (s a c X Y Z : Cx) (hc : Eqv c (s + a)) (h : Eqv (s * X + c * Y) (ofR (R.ofQ 1)))
    (hY : Eqv (c * Z) (a * Y)) : Eqv (s * (X + Y) + c * Z) (ofR (R.ofQ 1)) := by
  refine eqv_trans (add_respects (eqv_refl _) hY) (eqv_trans ?_ h)
  refine eqv_trans ?_ (add_respects (eqv_refl _) (mul_respects (eqv_symm hc) (eqv_refl _)))
  exact CE.eqv [s, a, X, Y] (e1 := .add (.mul (.var 0) (.add (.var 2) (.var 3))) (.mul (.var 1) (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.add (.var 0) (.var 1)) (.var 3))) (fun v => by cering) (fun v => by cering)

theorem twc_split (δ σ : Q) : Eqv (twc δ) (ofR (R.ofQ (σ + -δ)) + ofR (R.ofQ (mq 3 + -σ))) :=
  ⟨RE.eqv [] (e1 := .add (.const 3) (.neg (.const δ))) (e2 := .add (.const (σ + -δ)) (.const (mq 3 + -σ))) fun v => by
      simp only [RE.ev]; generalize σ = s; generalize δ = d; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      push_cast; iring,
    RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide⟩

/-- **`(σ−δ)·Σ_{k≤n} x_k + (3−δ)·x_{n+1} = 1`**, `x_k = tm(3−σ,k)·μ_k(3−δ)`. -/
theorem twg_geo {δ : Q} (hδ : Q.Le δ 1) (σ : Q) : ∀ n,
    Eqv (ofR (R.ofQ (σ + -δ)) * dsum (twx hδ (mq 3 + -σ)) n + twc δ * twx hδ (mq 3 + -σ) (n + 1)) (ofR (R.ofQ 1))
  | 0 => by
    show Eqv (ofR (R.ofQ (σ + -δ)) * twx hδ (mq 3 + -σ) 0 + twc δ * twx hδ (mq 3 + -σ) (0 + 1)) (ofR (R.ofQ 1))
    refine eqv_trans (add_respects (eqv_refl _) (twx_rec hδ _ 0)) ?_
    have hz := qm_zero (twc_two hδ)
    have e0 : Eqv (twx hδ (mq 3 + -σ) 0) (qmu (twc δ) (twc_two hδ) 0) :=
      CE.eqv [qmu (twc δ) (twc_two hδ) 0] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        (fun v => by cering) (fun v => by cering)
    refine eqv_trans ?_ hz
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) e0) (mul_respects (eqv_refl _) e0)) ?_
    refine eqv_trans ?_ (mul_respects (eqv_symm (twc_split δ σ)) (eqv_refl _))
    exact CE.eqv [ofR (R.ofQ (σ + -δ)), ofR (R.ofQ (mq 3 + -σ)), qmu (twc δ) (twc_two hδ) 0]
      (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (e2 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (fun v => by cering) (fun v => by cering)
  | n + 1 => twg_alg _ _ _ _ _ _ (twc_split δ σ) (twg_geo hδ σ n) (twx_rec hδ _ (n + 1))

/-- `μ_k(3−δ)` is real-nonneg in the sense `Re ≥ 0`. -/
theorem twmu_re {δ : Q} (hδ : Q.Le δ 1) (k : Nat) : R.Le (R.ofQ 0) (qmu (twc δ) (twc_two hδ) k).re := by
  have hpos : ∀ u, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) (qmF (twc δ) k u).re := fun u hu =>
    R.le_trans (R.mul_nonneg (R.pw_nonneg hu k) (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_symm (qo_mF_real _ k u).1))
  have h := qt_hint_ge (qj_locuc (-twc δ) (R.ofQ 0) k) (qm_rdecay (twc_two hδ) k) hpos 0
  exact R.le_trans (intI_re_nonneg ((qj_locuc (-twc δ) (R.ofQ 0) k) (0 + 1)) (by omega) (zero_abs_le (0 + 1))
    (mq_abs_le (0 + 1)) (ofInt_nonneg _) fun y hy0 _ => hpos y hy0) h

theorem tw_re_ofR (r : R) (X : Cx) : R.Eqv (ofR r * X).re (r * X.re) :=
  RE.eqv [r, X.re, X.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

theorem twx_re {δ : Q} (hδ : Q.Le δ 1) {a : Q} (ha : Q.Le 0 a) (k : Nat) : R.Le (R.ofQ 0) (twx hδ a k).re :=
  R.le_trans (R.mul_nonneg (R.ofQ_le (qo_tm_nonneg ha k)) (twmu_re hδ k)) (R.le_of_eqv (R.eqv_symm (tw_re_ofR _ _)))

/-- **`(σ−δ)·Re Σ_{k≤n} x_k ≤ 1`.** -/
theorem twS_le {δ : Q} (hδ : Q.Le δ 1) (hδ0 : Q.Le 0 δ) {σ : Q} (hσ3 : Q.Le σ (mq 3)) (n : Nat) :
    R.Le (R.ofQ (σ + -δ) * (dsum (twx hδ (mq 3 + -σ)) n).re) (R.ofQ 1) := by
  have ha : Q.Le 0 (mq 3 + -σ) := by
    unfold Q.Le mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den] at *; push_cast at *
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
  have e := (twg_geo hδ σ n).1
  have hc0 : R.Le (R.ofQ 0) (R.ofQ 3 + -R.ofQ δ) := R.le_trans (R.ofQ_le (by decide)) (twc_two hδ)
  have h2 : R.Le (R.ofQ 0) (twc δ * twx hδ (mq 3 + -σ) (n + 1)).re :=
    R.le_trans (R.mul_nonneg hc0 (twx_re hδ ha (n + 1))) (R.le_of_eqv (R.eqv_symm (tw_re_ofR _ _)))
  have e' : R.Eqv ((ofR (R.ofQ (σ + -δ)) * dsum (twx hδ (mq 3 + -σ)) n).re + (twc δ * twx hδ (mq 3 + -σ) (n + 1)).re)
      (R.ofQ 1) := e
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (tw_re_ofR _ _))) (R.le_trans (R.le_of_eqv (RE.eqv
    [(ofR (R.ofQ (σ + -δ)) * dsum (twx hδ (mq 3 + -σ)) n).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) h2) (R.le_of_eqv e')))

/-! ## One term -/

theorem twl_F_nonneg {δ : Q} {C : R} (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ δ * u))) {u : R}
    (hu : R.Le (R.ofQ 0) u) : R.Le (R.ofQ 0) (C * R.exp (R.ofQ δ * u) + -qSh u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [qSh u] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
    (R.add_le_add (hC u hu) (R.le_refl _))

theorem twt_pos {δ : Q} {C : R} (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ δ * u))) (k : Nat) (u : R)
    (hu : R.Le (R.ofQ 0) u) : R.Le (R.ofQ 0) (twtF δ C k u).re :=
  R.le_trans (R.mul_nonneg (twl_F_nonneg hC hu) (R.mul_nonneg (R.pw_nonneg hu k) (R.exp_nonneg _)))
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (twt_pt δ C k u).1 (qo_re_tF _ k u))))

/-- **`Re ∫₀^{N+1} tm_k·(Ce^{δu} − Q)uᵏe^{−3u} ≤ C·Re x_k + M·tm_k·μ_k(3)`.** -/
theorem twl_term {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {M : Nat}
    (hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))) {δ : Q} (hδ : Q.Le δ 1) {C : R}
    (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ δ * u))) {t : Q} (ht : Q.Le 0 t) (k N : Nat) :
    R.Le (intI (fun u => ofR (R.ofQ t) * twtF δ C k u) ((locuc_cmul (ofR (R.ofQ t)) (twt_loc hG δ C k).2) (N + 1))
      (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re
      (C * (ofR (R.ofQ t) * qmu (twc δ) (twc_two hδ) k).re + R.ofQ (mq M) * R.ofQ (t * qzB k)) := by
  have ic := intI_cmul (ofR (R.ofQ t)) ((twt_loc hG δ C k).2 (N + 1))
    ((locuc_cmul (ofR (R.ofQ t)) (twt_loc hG δ C k).2) (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have hh := qt_hint_ge (twt_loc hG δ C k).2 (twt_dec hG hδ C k) (twt_pos hC k) N
  have hm := twt_mom hG hδ C k
  generalize qmu (twc δ) (twc_two hδ) k = μ at hm ⊢
  have hre : R.Eqv (HInt (twtF δ C k) (twt_loc hG δ C k).2 (twt_dec hG hδ C k)).re (C * μ.re + -(qak hG k).re) := by
    refine R.eqv_trans hm.1 ?_
    show R.Eqv (C * μ.re + -(R.ofQ 0 * μ.im) + (R.ofQ (-1) * (qak hG k).re + -(R.ofQ 0 * (qak hG k).im))) _
    exact RE.eqv [C, μ.re, μ.im, (qak hG k).re, (qak hG k).im]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
        (.add (.mul (.const (-1)) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 3))) fun v => by qrc
  have hak : R.Le (-(qak hG k).re) (R.ofQ (mq M * qzB k)) :=
    R.le_trans (R.neg_le_abs _) (R.le_trans (abs_re_le _) (hM k))
  have hH : R.Le (HInt (twtF δ C k) (twt_loc hG δ C k).2 (twt_dec hG hδ C k)).re (C * μ.re + R.ofQ (mq M * qzB k)) :=
    R.le_trans (R.le_of_eqv hre) (R.add_le_add (R.le_refl _) hak)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans ic.1 (qo_re_cmul t _))) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le ht) (R.le_trans hh hH)) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (qo_re_cmul t μ))) (R.eqv_refl _))
  exact RE.eqv [C, μ.re] (e1 := .mul (.const t) (.add (.mul (.var 0) (.var 1)) (.const (mq M * qzB k))))
    (e2 := .add (.mul (.var 0) (.mul (.const t) (.var 1))) (.mul (.const (mq M)) (.const (t * qzB k)))) fun v => by qrc

theorem twl_sum {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {M : Nat}
    (hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))) {δ : Q} (hδ : Q.Le δ 1) {C : R}
    (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ δ * u))) {a : Q} (ha : Q.Le 0 a) (N : Nat) : ∀ n,
    R.Le (dsum (fun k => intI (fun u => ofR (R.ofQ (tm a k)) * twtF δ C k u)
      ((locuc_cmul (ofR (R.ofQ (tm a k))) (twt_loc hG δ C k).2) (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))) n).re
      (C * (dsum (twx hδ a) n).re + R.ofQ (mq M) * R.ofQ (qoS a n))
  | 0 => twl_term hG hM hδ hC (qo_tm_nonneg ha 0) 0 N
  | n + 1 => by
    refine R.le_trans (R.add_le_add (twl_sum hG hM hδ hC ha N n) (twl_term hG hM hδ hC (qo_tm_nonneg ha (n + 1)) (n + 1) N))
      (R.le_of_eqv ?_)
    show R.Eqv _ (C * ((dsum (twx hδ a) n).re + (twx hδ a (n + 1)).re) +
      R.ofQ (mq M) * R.ofQ (qoS a n + tm a (n + 1) * qzB (n + 1)))
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) R.ofQ_add))
    exact RE.eqv [C, (dsum (twx hδ a) n).re, (twx hδ a (n + 1)).re, R.ofQ (qoS a n), R.ofQ (tm a (n + 1) * qzB (n + 1))]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.const (mq M)) (.var 3)))
        (.add (.mul (.var 0) (.var 2)) (.mul (.const (mq M)) (.var 4))))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.var 2))) (.mul (.const (mq M)) (.add (.var 3) (.var 4))))
      fun v => by qrc

/-! ## The Landau sum -/

theorem twl_F_le {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ 1) {C : R}
    (hC0 : R.Le (R.ofQ 0) C) {U : Nat} {u : R} (hu0 : R.Le (R.ofQ 0) u) (huU : R.Le u (R.ofQ (mq U))) :
    R.Le (C * R.exp (R.ofQ δ * u) + -qSh u) (R.ofQ (mq (R.bound C * spEB U + 16 * K * spEB U))) := by
  have hau : R.Le (R.abs u) (R.ofQ (mq U)) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg hu0)) huU
  have hq : R.Le (-qSh u) (R.ofQ (mq (16 * K * spEB U))) :=
    R.le_trans (R.neg_le_abs _) (R.le_trans (abs_re_le _) (qm_Q_bd hG U u hau))
  have hdu : R.Le (R.ofQ δ * u) (R.ofQ (mq U)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hδ1) hu0) (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qrc)) huU)
  have he := sp_exp_le hdu
  have hCe : R.Le (C * R.exp (R.ofQ δ * u)) (R.ofQ (mq (R.bound C)) * R.ofQ (mq (spEB U))) :=
    rmul_le2 (R.le_trans (R.le_abs_self' _) (R.abs_le_bound C)) he (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  exact R.le_trans (R.add_le_add hCe hq) (R.le_of_eqv (R.eqv_trans (R.add_respects (ofQ_mulE _ _) (R.eqv_refl _))
    (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)))))

theorem tw_sub_eq (σ δ : Q) : R.Eqv (R.ofQ (σ + -δ)) (R.ofQ σ + -R.ofQ δ) :=
  RE.eqv [] (e1 := .const (σ + -δ)) (e2 := .add (.const σ) (.neg (.const δ))) fun v => by
    simp only [RE.ev]; exact Q.eqv_refl _

theorem tw_sub_le {σ δ : Q} (hδ0 : Q.Le 0 δ) : R.Le (R.ofQ (σ + -δ)) (R.ofQ σ) :=
  R.le_trans (R.le_of_eqv (tw_sub_eq σ δ)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hδ0)))
    (R.le_of_eqv (RE.eqv [R.ofQ σ] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)))

theorem tw_sub_nonneg {σ δ : Q} (h : Q.Le δ σ) : R.Le (R.ofQ 0) (R.ofQ (σ + -δ)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ δ] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.ofQ_le h) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (tw_sub_eq σ δ))))

theorem twqoS_nonneg {a : Q} (ha : Q.Le 0 a) : ∀ n, Q.Le 0 (qoS a n)
  | 0 => Q.mul_nonneg (qo_tm_nonneg ha 0) (qzB_nonneg 0)
  | n + 1 => Q.add_nonneg (twqoS_nonneg ha n) (Q.mul_nonneg (qo_tm_nonneg ha (n + 1)) (qzB_nonneg (n + 1)))

/-- **The Landau sum with an exponential majorant**: if `qSh u ≤ C·e^{δu}` on `u ≥ 0` then
  `(σ−δ) · Re ∫₀^{N+1} (Ce^{δu} − Q(u))e^{−σu} du ≤ C + M` for rational `δ ≤ σ ≤ 3`. -/
theorem twl_landau {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {M : Nat}
    (hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))) {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ 1) {C : R}
    (hC0 : R.Le (R.ofQ 0) C) (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ δ * u)))
    {σ : Q} (hσδ : Q.Le δ σ) (hσ3 : Q.Le σ (mq 3)) (N : Nat) :
    R.Le (R.ofQ (σ + -δ) * (intI (twoF δ C (ofR (R.ofQ σ))) ((two_loc hG δ C (ofR (R.ofQ σ))).2 (N + 1))
      (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re) (C + R.ofQ (mq M)) := by
  have hσ0 : Q.Le 0 σ := Q.le_trans hδ0 hσδ
  have ha : Q.Le 0 (mq 3 + -σ) := by
    unfold Q.Le mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den] at *; push_cast at *
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
  have hsdσ : R.Le (R.ofQ (σ + -δ)) (R.ofQ σ) := tw_sub_le hδ0
  have hsd3 : R.Le (R.ofQ (σ + -δ)) (R.ofQ (mq 3)) := R.le_trans hsdσ (R.ofQ_le hσ3)
  have hsR : R.Le (R.ofQ 0) (R.ofQ (σ + -δ)) := tw_sub_nonneg hσδ
  refine R.le_of_le_add_small (c := 1) fun j => ?_
  have hU1 : 1 ≤ 3 * (N + 1) := by omega
  have hBN : ∀ u, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (N + 1))) →
      R.Le (C * R.exp (R.ofQ δ * u) + -qSh u) (R.ofQ (mq (R.bound C * spEB (N + 1) + 16 * K * spEB (N + 1)))) :=
    fun u h0 h1 => twl_F_le hG hδ0 hδ1 hC0 h0 h1
  generalize R.bound C * spEB (N + 1) + 16 * K * spEB (N + 1) = BN at hBN
  generalize hCb : Cbd (3 * (N + 1) + 2) = Cb
  have hP : ∃ P, P = 3 * (N + 1) * BN * Cb := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ := hP
  have htm : Q.Le (tm (mq (3 * (N + 1))) (2 * (3 * (N + 1)) + Abd (3 * (N + 1)) * (P * (j + 1) + 1) + 1))
      (invSucc (P * (j + 1))) := by
    have h := tm_small (M := 3 * (N + 1)) (j := P * (j + 1)) (d := Abd (3 * (N + 1)) * (P * (j + 1) + 1) + 1)
      (Nat.le_succ _)
    rwa [show 2 * (3 * (N + 1)) + (Abd (3 * (N + 1)) * (P * (j + 1) + 1) + 1) =
      2 * (3 * (N + 1)) + Abd (3 * (N + 1)) * (P * (j + 1) + 1) + 1 by omega] at h
  generalize 2 * (3 * (N + 1)) + Abd (3 * (N + 1)) * (P * (j + 1) + 1) = n at htm
  generalize hT : tm (mq (3 * (N + 1))) (n + 1) = T at htm
  have hT0 : Q.Le 0 T := hT ▸ tm_nonneg _ _
  have hE0 : R.Le (R.ofQ 0) (R.ofQ (mq BN) * (R.ofQ (ofInt (Cb : Int)) * R.ofQ T)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le hT0))
  generalize hE : R.ofQ (mq BN) * (R.ofQ (ofInt (Cb : Int)) * R.ofQ T) = E at hE0
  have hFk : ∀ k, UCI (fun u => ofR (R.ofQ (tm (mq 3 + -σ) k)) * twtF δ C k u) (N + 1) _ :=
    fun k => (locuc_cmul (ofR (R.ofQ (tm (mq 3 + -σ) k))) (twt_loc hG δ C k).2) (N + 1)
  have hS := uci_dsum hFk n
  have hc := uciC (ofR E) (N + 1)
  have hq := (two_loc hG δ C (ofR (R.ofQ σ))).2 (N + 1)
  have h1 := uci_add hS hc
  have h2 := uci_neg hq
  have h12 := uci_add h1 h2
  have hpos := intI_re_nonneg h12 (by omega) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) (ofInt_nonneg _)
    (fun y hy0 hyU => by
      have p := qo_pt (C * R.exp (R.ofQ δ * y)) hσ0 hσ3 hy0 hyU (twl_F_nonneg hC hy0) (hBN y hy0 hyU) hU1 n
      rw [hCb, hT, hE] at p
      have eo : R.Eqv (twoF δ C (ofR (R.ofQ σ)) y).re (qoF (C * R.exp (R.ofQ δ * y)) (ofR (R.ofQ σ)) y).re :=
        (two_pt δ C _ y).1
      have es : R.Eqv (dsum (fun k => ofR (R.ofQ (tm (mq 3 + -σ) k)) * twtF δ C k y) n).re
          (dsum (fun k => ofR (R.ofQ (tm (mq 3 + -σ) k)) * qtF (C * R.exp (R.ofQ δ * y)) k y) n).re :=
        (dsum_respects (fun k => mul_respects (eqv_refl _) (twt_pt δ C k y)) n).1
      show R.Le (R.ofQ 0) ((dsum (fun k => ofR (R.ofQ (tm (mq 3 + -σ) k)) * twtF δ C k y) n).re + E +
        -(twoF δ C (ofR (R.ofQ σ)) y).re)
      refine R.le_trans (R.le_of_eqv (RE.eqv [(qoF (C * R.exp (R.ofQ δ * y)) (ofR (R.ofQ σ)) y).re] (e1 := .const 0)
        (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add p (R.le_refl _))
          (R.le_of_eqv ?_))
      refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.eqv_symm es) (R.eqv_refl _)) (R.neg_respects (R.eqv_symm eo)))
      exact RE.eqv [(dsum (fun k => ofR (R.ofQ (tm (mq 3 + -σ) k)) * qtF (C * R.exp (R.ofQ δ * y)) k y) n).re, E,
            (qoF (C * R.exp (R.ofQ δ * y)) (ofR (R.ofQ σ)) y).re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
            (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by qrc)
  have eI := intI_add h1 h2 h12 (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have eA := intI_add hS hc h1 (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have eN := intI_neg hq h2 (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have eD := intI_dsum hFk (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) n
  have eC := intI_const (ofR E) (show 1 ≤ N + 1 by omega) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have hsum := twl_sum hG hM hδ1 hC ha N n
  have hS1 := twS_le hδ1 hδ0 hσ3 n
  have hS2 := qoS_le hσ3 n
  generalize hXs : (dsum (twx hδ1 (mq 3 + -σ)) n).re = Xs at hsum hS1
  have hI : R.Le (intI (twoF δ C (ofR (R.ofQ σ))) hq (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re
      (C * Xs + R.ofQ (mq M) * R.ofQ (qoS (mq 3 + -σ) n) + E * R.ofQ (mq (N + 1))) := by
    have e := (eqv_trans eI (add_respects (eqv_trans eA (add_respects eD eC)) eN)).1
    have hp := R.le_trans hpos (R.le_of_eqv e)
    have hc' : R.Eqv (ofR E * ofR (R.ofQ (mq (N + 1)) + -R.ofQ 0)).re (E * R.ofQ (mq (N + 1))) :=
      RE.eqv [E] (e1 := .add (.mul (.var 0) (.add (.const (mq (N + 1))) (.neg (.const 0)))) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .mul (.var 0) (.const (mq (N + 1)))) fun v => by qrc
    have hp' : R.Le (R.ofQ 0) ((dsum (fun k => intI (fun u => ofR (R.ofQ (tm (mq 3 + -σ) k)) * twtF δ C k u) (hFk k)
        (zero_abs_le (N + 1)) (mq_abs_le (N + 1))) n).re + E * R.ofQ (mq (N + 1)) +
        -(intI (twoF δ C (ofR (R.ofQ σ))) hq (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re) :=
      R.le_trans hp (R.le_of_eqv (R.add_respects (R.add_respects (R.eqv_refl _) hc') (R.eqv_refl _)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [(intI (twoF δ C (ofR (R.ofQ σ))) hq (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) hp')
        (R.le_trans (R.le_of_eqv (RE.eqv [(intI (twoF δ C (ofR (R.ofQ σ))) hq (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re,
          (dsum (fun k => intI (fun u => ofR (R.ofQ (tm (mq 3 + -σ) k)) * twtF δ C k u) (hFk k)
            (zero_abs_le (N + 1)) (mq_abs_le (N + 1))) n).re, E * R.ofQ (mq (N + 1))]
          (e1 := .add (.var 0) (.add (.add (.var 1) (.var 2)) (.neg (.var 0)))) (e2 := .add (.var 1) (.var 2))
          fun v => by qrc)) (R.add_le_add hsum (R.le_refl _))))
  -- multiply by `σ − δ`
  have hEU : R.Le (R.ofQ (σ + -δ) * (E * R.ofQ (mq (N + 1)))) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc j)) := by
    rw [← hE]
    refine R.le_trans (R.mul_le_mul_nonneg hsd3 (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le hT0))) (R.ofQ_le (ofInt_nonneg _)))) (R.le_trans
      (R.le_of_eqv ?_) (qo_small (P := P) htm))
    rw [hP]
    exact RE.eqv [] (e1 := .mul (.const (mq 3)) (.mul (.mul (.const (mq BN)) (.mul (.const (ofInt (Cb : Int))) (.const T)))
        (.const (mq (N + 1))))) (e2 := .mul (.const (mq (3 * (N + 1) * BN * Cb))) (.const T)) fun v => by
      simp only [RE.ev]; generalize T = x; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  have hQS : R.Le (R.ofQ (σ + -δ) * R.ofQ (qoS (mq 3 + -σ) n)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_nonneg hsdσ (R.ofQ_le (twqoS_nonneg ha n))) hS2
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (mq M)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.mul_le_mul_left' hsR hI) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (σ + -δ), C, Xs,
    R.ofQ (mq M), R.ofQ (qoS (mq 3 + -σ) n), E * R.ofQ (mq (N + 1))]
    (e1 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.var 5)))
    (e2 := .add (.add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 4))))
      (.mul (.var 0) (.var 5))) fun v => by qrc))
    (R.add_le_add (R.add_le_add (R.le_trans (R.mul_le_mul_left' hC0 hS1) (R.le_of_eqv (RE.eqv [C]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc)))
      (R.le_trans (R.mul_le_mul_left' hM0 hQS) (R.le_of_eqv (RE.eqv [R.ofQ (mq M)]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc)))) hEU))

end Cx

end TDLean.Constructive

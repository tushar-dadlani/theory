/-
  TDLean.Constructive.CxEllLinkV -- **C3-4, the analytic link, part 7: `D` vanishes at the rational
  points of the open period square** (step C5, Fejér), choice-free.

  Fix rationals `0 < q, y < 1` and put `H(u) = G_0(u + q + iy)` (`1`-periodic, continuous, bounded).
  * the Fourier coefficients of `H` are row integrals: `H(u)e(ju)e(−lu) = κ·G_{l−j}(u + q + iy)` with the
    constant `κ = e^{2πi(l−j)(q+iy)}` (`Cx.lnk_coef_pt`), so by the shift invariance over a period
    (`Cx.per_shift`) and C5 (`Cx.lnkA_zero`) **all of them vanish** (`Cx.lnk_coef_zero`);
  * Fejér uniqueness (`Cx.fejer_unique`) gives `H(0) = 0`, i.e. `G_0(q + iy) = 0`, and since
    `e^{−πiz}` is invertible, **`D(q + iy) = 0`** (`Cx.lnkD_zero_rat`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLinkK
import TDLean.Constructive.CxEllFejU
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Uniform continuity and bounds on rows -/

/-- The row integrand is uniformly continuous on `[−M, M]`. -/
theorem lnkRw_uciM (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) (hy : Q.Le (Q.abs y) (mq 1)) (M : Nat) :
    ∃ ω, UCI (lnkRw n k y h) M ω := by
  obtain ⟨ω, hω⟩ := lnkDM_uc (lnkPEnt (-(2 * n + 1))) k (M + 1)
  refine ⟨ω, fun j u v hu hv huv => ?_⟩
  have hu' : LAB k (M + 1) (rpt y u) := ⟨la_row h u, lnk_ab_le hu (lnk_absq1 hy)⟩
  have hv' : LAB k (M + 1) (rpt y v) := ⟨la_row h v, lnk_ab_le hv (lnk_absq1 hy)⟩
  refine hω j _ _ hu' hv' (R.le_trans (R.le_of_eqv ?_) huv)
  show R.Eqv (R.abs (u + -v) + R.abs (R.ofQ y + -R.ofQ y)) (R.abs (u + -v))
  exact R.eqv_trans (R.add_respects (R.eqv_refl _) (abs_self_sub y))
    (RE.eqv [R.abs (u + -v)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrell)

theorem lnk_abs_shift {x : R} {q : Q} (hx : R.Le (R.abs x) (R.ofQ (mq 2))) (hq : Q.Le (Q.abs q) (mq 1)) :
    R.Le (R.abs (x + R.ofQ q)) (R.ofQ (mq 3)) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx (R.ofQ_le hq)) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; decide)))))

theorem lnk_shift_sub (x y : R) (q : Q) : R.Eqv (R.abs ((x + R.ofQ q) + -(y + R.ofQ q))) (R.abs (x + -y)) :=
  R.abs_respects (RE.eqv [x, y, R.ofQ q] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrell)

/-- A shift by `|q| ≤ 1` keeps uniform continuity, from `[−3, 3]` to `[−2, 2]`. -/
theorem uci_shift {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 3 ω) {q : Q} (hq : Q.Le (Q.abs q) (mq 1)) :
    UCI (fun x => g (x + R.ofQ q)) 2 ω := fun k x y hx hy hxy =>
  hg k _ _ (lnk_abs_shift hx hq) (lnk_abs_shift hy hq) (R.le_of_eqv_of_le (lnk_shift_sub x y q) hxy)

theorem uci_12 {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 2 ω) : UC01 g ω := fun k x y hx hy hxy =>
  hg k x y (R.le_trans hx (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
    (R.le_trans hy (R.ofQ_le (by unfold Q.Le mq ofInt; decide))) hxy

theorem lnk_cms_alg (c x y : Cx) : Eqv (c * x + -(c * y)) (c * (x + -y)) :=
  CE.eqv [c, x, y] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem lnk_uci_cmul (c : Cx) {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) :
    UCI (fun t => c * f t) M (fun k => ω (cxM c * (k + 1))) :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (norm_respects (lnk_cms_alg c (f x) (f y)))
    (R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf _ x y hx hy hxy))
      (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (cxM c))) (.const (invSucc (cxM c * (k + 1)))))
        (e2 := .const (ofInt ((cxM c : Nat) : Int) * invSucc (cxM c * (k + 1))))
        fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))))

/-- **`D` is bounded on `LAB k B`.** -/
theorem lnkD_bdLAB (k B : Nat) : ∃ C : Nat, ∀ z (hz : LAB k B z), R.Le (norm (lnkD k z hz.1)) (R.ofQ (mq C)) := by
  apply Exists.intro
  intro z hz
  exact bd_add (bd_mul (lnkTEnt.bF B z hz.2) (bd_add (zH_bdB k hz.2 hz.1) (bd_neg (bd_mul sh3_pi_le hz.2))))
    (bd_neg (bd_mul sh3_pi_le (lnkTdEnt.bF B z hz.2)))

/-! ## The Fourier coefficients of `u ↦ G_0(u + q + iy)` -/

theorem lnk_c2pi : Eqv c2pi (ofZ 2 * (cI * ofR R.pi)) := by
  refine ⟨?_, ?_⟩
  · show R.Eqv (R.ofQ 0) (R.ofQ (ofInt 2) * (R.ofQ 0 * R.pi + -(R.ofQ 1 * R.ofQ 0)) + -(R.ofQ 0 * (R.ofQ 0 * R.ofQ 0 + R.ofQ 1 * R.pi)))
    exact RE.eqv [R.pi] (e1 := .const 0) (e2 := .add (.mul (.const (ofInt 2)) (.add (.mul (.const 0) (.var 0))
      (.neg (.mul (.const 1) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.const 0) (.const 0))
        (.mul (.const 1) (.var 0)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, ofInt,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring
  · show R.Eqv (R.ofQ 2 * R.pi) (R.ofQ (ofInt 2) * (R.ofQ 0 * R.ofQ 0 + R.ofQ 1 * R.pi) + R.ofQ 0 * (R.ofQ 0 * R.pi + -(R.ofQ 1 * R.ofQ 0)))
    exact RE.eqv [R.pi] (e1 := .mul (.const 2) (.var 0)) (e2 := .add (.mul (.const (ofInt 2)) (.add (.mul (.const 0)
      (.const 0)) (.mul (.const 1) (.var 0)))) (.mul (.const 0) (.add (.mul (.const 0) (.var 0))
        (.neg (.mul (.const 1) (.const 0)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, ofInt,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring

theorem lnk_ofR_neg (x : R) : Eqv (ofR (-x)) (-ofR x) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrell⟩

theorem lnk_ofZ_2m (j l : Nat) : Eqv (ofZ (2 * ((l : Int) - (j : Int)))) (ofZ 2 * (ofZ (l : Int) + -ofZ (j : Int))) := by
  refine eqv_trans (ofZ_mul _ _) (mul_respects (eqv_refl _) ?_)
  rw [show (l : Int) - (j : Int) = (l : Int) + -(j : Int) by iring]
  exact eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (eqv_refl _) (ofZ_negE _))

/-- `e^{2πi(l−j)u}·e(ju)e(−lu) = 1`. -/
theorem lnk_phi_one (j l : Nat) (u : R) :
    Eqv (lnkPh (2 * ((l : Int) - (j : Int))) (ofR u) * phiJL j l u) (ofR (R.ofQ 1)) := by
  show Eqv (exp (ofZ (2 * ((l : Int) - (j : Int))) * (cI * (ofR R.pi * ofR u))) *
    (exp (c2pi * ofR (R.ofQ (mq j) * u)) * exp (c2pi * ofR (-(R.ofQ (mq l) * u))))) _
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (exp_add _ _))) (eqv_trans (eqv_symm (exp_add _ _))
    (eqv_trans (exp_respects ?_) exp_zero))
  have eJ : Eqv (ofR (R.ofQ (mq j) * u)) (ofZ (j : Int) * ofR u) := ofR_mul' _ _
  have eL : Eqv (ofR (-(R.ofQ (mq l) * u))) (-(ofZ (l : Int) * ofR u)) :=
    eqv_trans (lnk_ofR_neg _) (neg_respects (ofR_mul' _ _))
  refine eqv_trans (add_respects (mul_respects (lnk_ofZ_2m j l) (eqv_refl _)) (add_respects
    (mul_respects lnk_c2pi eJ) (mul_respects lnk_c2pi eL))) ?_
  exact CE.eqv [ofZ 2, ofZ (l : Int), ofZ (j : Int), ofR R.pi, ofR u]
    (e1 := .add (.mul (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.mul .ci (.mul (.var 3) (.var 4))))
      (.add (.mul (.mul (.var 0) (.mul .ci (.var 3))) (.mul (.var 2) (.var 4)))
        (.mul (.mul (.var 0) (.mul .ci (.var 3))) (.neg (.mul (.var 1) (.var 4))))))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

theorem lnk_rpt_split (y q : Q) (u : R) : Eqv (rpt y (u + R.ofQ q)) (ofR u + rpt y (R.ofQ q)) :=
  ⟨R.eqv_refl _, RE.eqv [R.ofQ y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrell⟩

theorem lnkPh_add (m : Int) (a b : Cx) : Eqv (lnkPh m (a + b)) (lnkPh m a * lnkPh m b) :=
  eqv_trans (exp_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (CE.eqv [ofR R.pi, a, b] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)))))
    (ellPh_add _ _ _)

theorem lnk_coef_alg (D P1 Pu Pw Φ : Cx) (h : Eqv (Pu * Φ) (ofR (R.ofQ 1))) :
    Eqv ((D * (P1 * (Pu * Pw))) * Φ) (Pw * (D * P1)) := by
  refine eqv_trans (CE.eqv [D, P1, Pu, Pw, Φ] (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.var 4))
    (e2 := .mul (.mul (.var 3) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 4))) (fun v => by cering)
    (fun v => by cering)) ?_
  exact eqv_trans (mul_respects (eqv_refl _) h) (CE.eqv [Pw * (D * P1)] (e1 := .mul (.var 0) (.const 1))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering))

/-- **The coefficient integrand**: `G_0(u+q+iy)e(ju)e(−lu) = κ·G_{l−j}(u+q+iy)`. -/
theorem lnk_coef_pt {k : Nat} {y : Q} (h : StripOK k y y) (q : Q) (j l : Nat) (u : R) :
    Eqv (lnkRw 0 k y h (u + R.ofQ q) * phiJL j l u)
      (lnkPh (2 * ((l : Int) - (j : Int))) (rpt y (R.ofQ q)) * lnkRw ((l : Int) - (j : Int)) k y h (u + R.ofQ q)) := by
  have hidx : -(2 * (0 : Int) + 1) = -(2 * ((l : Int) - (j : Int)) + 1) + 2 * ((l : Int) - (j : Int)) := by iring
  have e1 : Eqv (lnkPh (-(2 * (0 : Int) + 1)) (rpt y (u + R.ofQ q)))
      (lnkPh (-(2 * ((l : Int) - (j : Int)) + 1)) (rpt y (u + R.ofQ q)) *
        (lnkPh (2 * ((l : Int) - (j : Int))) (ofR u) * lnkPh (2 * ((l : Int) - (j : Int))) (rpt y (R.ofQ q)))) := by
    rw [hidx]
    exact eqv_trans (ellPh_addI _ _ _) (mul_respects (eqv_refl _) (eqv_trans (exp_respects (mul_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (lnk_rpt_split y q u))))) (lnkPh_add _ _ _)))
  show Eqv ((lnkD k _ _ * lnkPh (-(2 * (0 : Int) + 1)) (rpt y (u + R.ofQ q))) * phiJL j l u) _
  exact eqv_trans (mul_respects (mul_respects (eqv_refl _) e1) (eqv_refl _)) (lnk_coef_alg _ _ _ _ _ (lnk_phi_one j l u))

theorem lnk_q_abs1 {q : Q} (h0 : Q.Lt 0 q) (h1 : Q.Lt q 1) : Q.Le (Q.abs q) (mq 1) := lnk_q_abs01 h0 h1

/-- **All Fourier coefficients of `u ↦ G_0(u + q + iy)` vanish.** -/
theorem lnk_coef_zero {k : Nat} {y : Q} (h : StripOK k y y) (hy0 : Q.Lt 0 y) (hy1 : Q.Lt y 1) {q : Q}
    (hq0 : Q.Lt 0 q) (hq1 : Q.Lt q 1) (j l : Nat) {ω : Nat → Nat}
    (hc : UC01 (fun u => lnkRw 0 k y h (u + R.ofQ q) * phiJL j l u) ω) :
    Eqv (int01 _ hc) (ofR (R.ofQ 0)) := by
  have hy := lnk_q_abs01 hy0 hy1
  obtain ⟨ω3, g3⟩ := lnkRw_uciM ((l : Int) - (j : Int)) h hy 3
  obtain ⟨ω2, g2⟩ := lnkRw_uciM ((l : Int) - (j : Int)) h hy 2
  have hsh := uci_shift g3 (lnk_q_abs1 hq0 hq1)
  have hk := lnk_uci_cmul (lnkPh (2 * ((l : Int) - (j : Int))) (rpt y (R.ofQ q))) hsh
  have e1 : Eqv (intI _ (hc : UCI _ 1 ω) q_abs0 q_abs1) (intI _ hk per_qa0 per_qa1) :=
    intI_congr _ hk _ _ _ _ fun u => lnk_coef_pt h q j l u
  have e2 := intI_cmul (lnkPh (2 * ((l : Int) - (j : Int))) (rpt y (R.ofQ q))) hsh hk per_qa0 per_qa1
  have e3 := per_shift g2 (fun _ _ e => lnkRw_respects _ h e) (lnkRw_per _ h) hq0 hq1 hsh
  have e4 := lnkA_zero ((l : Int) - (j : Int)) h hy0 hy1 g2
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans (mul_respects (eqv_refl _) (eqv_trans e3 e4)) (mul_zero_eqv _)))

theorem lnk_ph_inv (z : Cx) : Eqv (lnkPh (-(2 * (0 : Int) + 1)) z * lnkPh 1 z) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (ellPh_addI (-1) 1 _)) (eqv_trans (ellPh0 _) ofZ_one)

theorem lnk_abs_t2 {t : R} {q : Q} (ht : R.Le (R.abs t) (R.ofQ (mq 1))) (hq : Q.Le (Q.abs q) (mq 1)) :
    R.Le (R.abs (t + R.ofQ q)) (R.ofQ (mq 2)) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ht (R.ofQ_le hq)) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; decide)))))

/-- **C5: `D(q + iy) = 0` for rationals `0 < q, y < 1`.** -/
theorem lnkD_zero_rat {k : Nat} {q y : Q} (hq0 : Q.Lt 0 q) (hq1 : Q.Lt q 1) (hy0 : Q.Lt 0 y) (hy1 : Q.Lt y 1)
    (hz : LA k ⟨R.ofQ q, R.ofQ y⟩) : Eqv (lnkD k ⟨R.ofQ q, R.ofQ y⟩ hz) (ofR (R.ofQ 0)) := by
  have hs : StripOK y.den y y := strip_pos (lnk_q_den hy0) (lnk_q_den2 hy1)
  have hy := lnk_q_abs01 hy0 hy1
  have hq := lnk_q_abs1 hq0 hq1
  obtain ⟨ω3, g3⟩ := lnkRw_uciM 0 hs hy 3
  have hH := uci_12 (uci_shift g3 hq)
  obtain ⟨CD, hCD⟩ := lnkD_bdLAB y.den (2 + 1)
  have hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (lnkRw 0 y.den y hs (t + R.ofQ q))) (R.ofQ (mq (CD * (lnkPEnt (-(2 * 0 + 1))).B (2 + 1)))) :=
    fun t ht => bd_mul (hCD _ ⟨la_row hs _, lnk_ab_le (lnk_abs_t2 ht hq) (lnk_absq1 hy)⟩)
      ((lnkPEnt (-(2 * 0 + 1))).bF (2 + 1) _ (lnk_ab_le (lnk_abs_t2 ht hq) (lnk_absq1 hy)))
  have hper : Eqv (lnkRw 0 y.den y hs (R.ofQ 1 + R.ofQ q)) (lnkRw 0 y.den y hs (R.ofQ 0 + R.ofQ q)) :=
    eqv_trans (lnkRw_respects 0 hs (RE.eqv [R.ofQ q] (e1 := .add (.const 1) (.var 0))
      (e2 := .add (.add (.const 0) (.var 0)) (.const 1)) fun v => by qrell)) (lnkRw_per 0 hs _)
  have F := fejer_unique hH hB (fun j l _ hc => lnk_coef_zero hs hy0 hy1 hq0 hq1 j l hc) hper
  have eG : Eqv (lnkG 0 k ⟨R.ofQ q, R.ofQ y⟩ hz) (ofR (R.ofQ 0)) :=
    eqv_trans (lnkG_congr 0 (show Eqv (⟨R.ofQ q, R.ofQ y⟩ : Cx) (rpt y (R.ofQ 0 + R.ofQ q)) from
      ⟨RE.eqv [R.ofQ q] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrell, R.eqv_refl _⟩) _ _) F
  refine eqv_trans (CE.eqv [lnkD k ⟨R.ofQ q, R.ofQ y⟩ hz] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (lnk_ph_inv ⟨R.ofQ q, R.ofQ y⟩))) ?_
  refine eqv_trans (CE.eqv [lnkD k ⟨R.ofQ q, R.ofQ y⟩ hz, lnkPh (-(2 * (0 : Int) + 1)) ⟨R.ofQ q, R.ofQ y⟩,
    lnkPh 1 ⟨R.ofQ q, R.ofQ y⟩] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (mul_respects eG (eqv_refl _)) (zero_mul_eqv _)

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxHardyPB -- **G7f (Hardy): the positivity bound**.

  `σ Re Δ′ⁿΛ ≥ 2δ·W_min·L₁ − 2T·W_T·B − (lengths)·W_max·L₂`: the weighted integral of `σΞ` is dominated by the window
  around `t₀` where `σΞ ≥ c`, against `[−T, T]` (small weight) and the grid region `T ≤ |t| ≤ T₀` (`σΞ ≥ −η`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyBX

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **Five pieces, real parts**: `Re ∫_{p₁}^{p₆} f ≥ Σ lᵢ|pᵢ₊₁ − pᵢ|` from `lᵢ ≤ Re f` on `[pᵢ, pᵢ₊₁]` and `Re f ≤ C`. -/
theorem re5_ge {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y)) (hM : 1 ≤ M)
    {p1 p2 p3 p4 p5 p6 : Q} (h1 : Q.Le (Q.abs p1) (mq M)) (h2 : Q.Le (Q.abs p2) (mq M)) (h3 : Q.Le (Q.abs p3) (mq M))
    (h4 : Q.Le (Q.abs p4) (mq M)) (h5 : Q.Le (Q.abs p5) (mq M)) (h6 : Q.Le (Q.abs p6) (mq M))
    (l12 : Q.Lt p1 p2) (l23 : Q.Lt p2 p3) (l34 : Q.Lt p3 p4) (l45 : Q.Lt p4 p5) (l56 : Q.Lt p5 p6) {C : R}
    (hup : ∀ y, R.Le (R.ofQ p1) y → R.Le y (R.ofQ p6) → R.Le (f y).re C) {c1 c2 c3 c4 c5 : R}
    (b1 : ∀ y, R.Le (R.ofQ p1) y → R.Le y (R.ofQ p2) → R.Le c1 (f y).re)
    (b2 : ∀ y, R.Le (R.ofQ p2) y → R.Le y (R.ofQ p3) → R.Le c2 (f y).re)
    (b3 : ∀ y, R.Le (R.ofQ p3) y → R.Le y (R.ofQ p4) → R.Le c3 (f y).re)
    (b4 : ∀ y, R.Le (R.ofQ p4) y → R.Le y (R.ofQ p5) → R.Le c4 (f y).re)
    (b5 : ∀ y, R.Le (R.ofQ p5) y → R.Le y (R.ofQ p6) → R.Le c5 (f y).re) :
    R.Le (c1 * R.ofQ (Q.abs (p2 - p1)) + (c2 * R.ofQ (Q.abs (p3 - p2)) + (c3 * R.ofQ (Q.abs (p4 - p3)) +
      (c4 * R.ofQ (Q.abs (p5 - p4)) + c5 * R.ofQ (Q.abs (p6 - p5)))))) (intI f h h1 h6).re := by
  have le := fun {a b : Q} (hab : Q.Lt a b) => R.ofQ_le (Q.le_of_lt hab)
  have s1 := intI_split h hfe h1 h2 h6 l12 (Q.lt_trans l23 (Q.lt_trans l34 (Q.lt_trans l45 l56)))
  have s2 := intI_split h hfe h2 h3 h6 l23 (Q.lt_trans l34 (Q.lt_trans l45 l56))
  have s3 := intI_split h hfe h3 h4 h6 l34 (Q.lt_trans l45 l56)
  have s4 := intI_split h hfe h4 h5 h6 l45 l56
  have i1 := intI_re_ge h hM h1 h2 (Q.le_of_lt l12) b1 fun y a b => hup y a
    (R.le_trans b (le (Q.lt_trans l23 (Q.lt_trans l34 (Q.lt_trans l45 l56)))))
  have i2 := intI_re_ge h hM h2 h3 (Q.le_of_lt l23) b2 fun y a b => hup y (R.le_trans (le l12) a)
    (R.le_trans b (le (Q.lt_trans l34 (Q.lt_trans l45 l56))))
  have i3 := intI_re_ge h hM h3 h4 (Q.le_of_lt l34) b3 fun y a b => hup y (R.le_trans (le (Q.lt_trans l12 l23)) a)
    (R.le_trans b (le (Q.lt_trans l45 l56)))
  have i4 := intI_re_ge h hM h4 h5 (Q.le_of_lt l45) b4 fun y a b => hup y (R.le_trans (le (Q.lt_trans l12 (Q.lt_trans l23 l34))) a)
    (R.le_trans b (le l56))
  have i5 := intI_re_ge h hM h5 h6 (Q.le_of_lt l56) b5 fun y a b => hup y
    (R.le_trans (le (Q.lt_trans l12 (Q.lt_trans l23 (Q.lt_trans l34 l45)))) a) b
  have e := eqv_trans s1 (add_respects (eqv_refl _) (eqv_trans s2 (add_respects (eqv_refl _) (eqv_trans s3 (add_respects (eqv_refl _) s4)))))
  exact R.le_of_le_of_eqv (R.add_le_add i1 (R.add_le_add i2 (R.add_le_add i3 (R.add_le_add i4 i5)))) (R.eqv_symm e.1)

theorem prod_lo_nonpos {w x W L : R} (hw0 : R.Le (R.ofQ 0) w) (hwW : R.Le w W) (hx : R.Le L x) (hL : R.Le L (R.ofQ 0)) :
    R.Le (W * L) (w * x) := by
  have k : R.Le (W * L) (w * L) := by
    have d := R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [w] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by
      simp only [RE.ev]; qeq)) (R.add_le_add hwW (R.le_refl (-w)))) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide)) (R.neg_le_neg hL))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (W * L)) d) (R.le_of_eqv ?_))
    · exact RE.eqv [W, L] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.const 0)) fun v => by
        simp only [RE.ev]; qeq
    · exact RE.eqv [W, L, w] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.add (.var 0) (.neg (.var 2))) (.neg (.var 1))))
        (e2 := .mul (.var 2) (.var 1)) fun v => by simp only [RE.ev]; qeq
  exact R.le_trans k (R.mul_le_mul_left' hw0 hx)

theorem prod_abs {w x Wb Xb : R} (hw : R.Le (R.abs w) Wb) (hx : R.Le (R.abs x) Xb) : R.Le (R.abs (w * x)) (Wb * Xb) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 hw hx (R.le_trans (R.abs_nonneg _) hw) (R.abs_nonneg _))

theorem abs_sig_le {σ : Q} (hσ : Q.Le (Q.abs σ) 1) {x B : R} (hx : R.Le (R.abs x) B) : R.Le (R.abs (R.ofQ σ * x)) B :=
  R.le_trans (prod_abs (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hσ)) hx) (R.le_of_eqv (RE.eqv [B]
    (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq))

theorem tau_eqv {T0 M : Nat} (hTM : T0 ≤ M) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq T0))) : R.Eqv (clM T0 (clM M t)) t := by
  have c := clM_fix (R.le_trans ht (R.ofQ_le (rHk_q2' hTM)))
  exact R.eqv_trans (clM_fix (R.le_of_eqv_of_le (R.abs_respects c) ht)) c

theorem re_sig (σ : Q) {X B : Cx} {w : R} (hX : Eqv X (ofR w * B)) :
    R.Eqv (ofR (R.ofQ σ) * X).re (w * (R.ofQ σ * B.re)) :=
  R.eqv_trans (re_ofR_mul _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans hX.1 (re_ofR_mul _ _)))
    (RE.eqv [R.ofQ σ, w, B.re] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      fun v => by qring))

section PB
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

/-- The `t`-integrand of `Δ′ⁿΛ` (the one of `dltL`). -/
abbrev WtF (E U T0 M : Nat) (hTM : T0 + (U + 1) ≤ M) (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M))
    (hd : Q.Le (Q.abs (mq (U + 1))) (mq M)) {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) (h α : Q) (n : Nat)
    (t : R) : Cx :=
  (gEa (R.ofQ (invSucc E)) (clM T0 (clM M t)) * intI (Kf A hy0 hcos U 0 (clM T0 (clM M t)))
    (uci_slice hK0 (R.le_trans (clM_abs T0 _) (R.ofQ_le (rHk_q2' (show T0 ≤ M by omega))))) hc hd) *
    (pow (lamTh h (clM T0 (clM M t))) n * wJ α h (clM T0 (clM M t)) 0)

theorem gEa_resp (a : R) {x y : R} (e : R.Eqv x y) : Eqv (gEa a x) (gEa a y) :=
  exp_respects (neg_respects (mul_respects (eqv_refl _) (mul_respects (ptE _ e) (ptE _ e))))

theorem phH_resp1 {t t' : R} (e : R.Eqv t t') (x : R) : Eqv (phH t x) (phH t' x) :=
  exp_respects (mul_respects (⟨R.eqv_refl _, R.mul_respects (R.eqv_refl _) e⟩ : Eqv (cHt t) (cHt t')) (eqv_refl _))

theorem lamTh_resp (h : Q) {t t' : R} (e : R.Eqv t t') : Eqv (lamTh h t) (lamTh h t') :=
  add_respects (add_respects (mul_respects (eqv_refl _) (exp_respects (ofR_respE (R.mul_respects (R.eqv_refl _) e))))
    (mul_respects (eqv_refl _) (exp_respects (ofR_respE (R.neg_respects (R.mul_respects (R.eqv_refl _) e)))))) (eqv_refl _)

theorem WtF_resp (E U T0 M : Nat) (hTM : T0 + (U + 1) ≤ M) (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M))
    (hd : Q.Le (Q.abs (mq (U + 1))) (mq M)) {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) (h α : Q) (n : Nat)
    (x y : R) (e0 : R.Eqv x y) :
    Eqv (WtF A hy0 hcos E U T0 M hTM hc hd hK0 h α n x) (WtF A hy0 hcos E U T0 M hTM hc hd hK0 h α n y) := by
  have e : R.Eqv (clM T0 (clM M x)) (clM T0 (clM M y)) := R.clampQ_respects _ _ (R.clampQ_respects _ _ e0)
  refine mul_respects (mul_respects (gEa_resp _ e) (intI_congr _ _ hc hd hc hd fun s => mul_respects (eqv_refl _) (phH_resp1 e _)))
    (mul_respects (pow_respects (lamTh_resp h e) n) (exp_respects (ofR_respE (R.mul_respects (R.eqv_refl _) e))))

theorem re_Wt (E U T0 M : Nat) (hTM : T0 + (U + 1) ≤ M) (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M))
    (hd : Q.Le (Q.abs (mq (U + 1))) (mq M)) {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) (h α : Q) (n : Nat)
    (σ : Q) (t : R) :
    R.Eqv (ofR (R.ofQ σ) * WtF A hy0 hcos E U T0 M hTM hc hd hK0 h α n t).re
      (wHR (R.ofQ (invSucc E)) h α n (clM T0 (clM M t)) * (R.ofQ σ * (intI (Kf A hy0 hcos U 0 (clM T0 (clM M t)))
        (uci_slice hK0 (R.le_trans (clM_abs T0 _) (R.ofQ_le (rHk_q2' (show T0 ≤ M by omega))))) hc hd).re)) := by
  exact re_sig σ (wt_ofR (R.ofQ (invSucc E)) h α n (clM T0 (clM M t)) _)

include hy0 hcos in
/-- **The positivity bound**: the five-region lower bound for `σ Re ∫_{−T₀}^{T₀} w(t)·Bot(t) dt`. -/
theorem pos_bd (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    (hy10 : Q.Le 0 y1) {E U T0 M : Nat} (hTM : T0 + (U + 1) ≤ M) (hUA : U + 1 ≤ A')
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) (h α : Q) (n : Nat) {σ : Q} (hσ : Q.Le (Q.abs σ) 1)
    {ωW : Nat → Nat} (hW : UCI (fun t => ofR (R.ofQ σ) * WtF A hy0 hcos E U T0 M hTM hc hd hK0 h α n t) M ωW)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    {T : Nat} {a1 b1 : Q} (h2 : Q.Le (Q.abs (-(mq T))) (mq M)) (h3 : Q.Le (Q.abs (mq T)) (mq M))
    (ha1 : Q.Le (Q.abs a1) (mq M)) (hb1 : Q.Le (Q.abs b1) (mq M))
    (l12 : Q.Lt (-(mq T0)) (-(mq T))) (l23 : Q.Lt (-(mq T)) (mq T)) (l34 : Q.Lt (mq T) a1) (l45 : Q.Lt a1 b1)
    (l56 : Q.Lt b1 (mq T0))
    {c : Q} (hc0 : Q.Le 0 c) {qX : Nat}
    (hXQ : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le (R.ofQ (invSucc 3) + τ * τ) (R.ofQ (mq (qX + 1))))
    (hwin : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le (R.ofQ c) (R.ofQ σ * RXi τ))
    {η : R} (hη : R.Le (R.ofQ 0) η)
    (hgrid : ∀ τ, R.Le (R.ofQ (mq T)) τ → R.Le τ (R.ofQ (mq T0)) → R.Le (-η) (R.ofQ σ * RXi τ))
    {Wmin WT Wmax : R} (hWmin0 : R.Le (R.ofQ 0) Wmin)
    (hWlo : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le Wmin (wHR (R.ofQ (invSucc E)) h α n τ))
    (hWT : ∀ τ, R.Le (R.abs τ) (R.ofQ (mq T)) → R.Le (R.abs (wHR (R.ofQ (invSucc E)) h α n τ)) WT)
    (hWmax : ∀ τ, R.Le (R.abs τ) (R.ofQ (mq T0)) → R.Le (R.abs (wHR (R.ofQ (invSucc E)) h α n τ)) Wmax)
    (hWpos : ∀ τ, R.Le (R.ofQ (mq T)) (R.abs τ) → R.Le (R.abs τ) (R.ofQ (mq T0)) →
      R.Le (R.ofQ 0) (wHR (R.ofQ (invSucc E)) h α n τ))
    (hL1 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (R.ofQ c * R.ofQ (invSucc qX)) + -e8 U)) :
    R.Le ((Wmax * (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (-(mq T) - -(mq T0))) +
      ((-(WT * ((bHI + bHI) + e8 U))) * R.ofQ (Q.abs (mq T - -(mq T))) +
      ((Wmax * (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (a1 - mq T)) +
      ((Wmin * (R.ofQ (mq 2) * (R.ofQ c * R.ofQ (invSucc qX)) + -e8 U)) * R.ofQ (Q.abs (b1 - a1)) +
      (Wmax * (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (mq T0 - b1)))))) (intI _ hW ha hb).re := by
  have hM : 1 ≤ M := by omega
  have hTM' : T0 ≤ M := by omega
  have hUM : U + 1 ≤ M := by omega
  have le := fun {a b : Q} (hab : Q.Lt a b) => R.ofQ_le (Q.le_of_lt hab)
  have hLn : R.Le (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U) (R.ofQ 0) := by
    refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (mq 2)) (.neg (.mul (.const (mq 4))
      (.var 0)))) (e2 := .neg (.mul (.const (mq 8)) (.var 0))) fun v => by simp only [RE.ev]; qeq)) (R.neg_le_neg
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hη))) (R.neg_le_neg (e8_nonneg U))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.neg (.const 0)) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide
  -- the pointwise picture at `t` with `|t| ≤ T₀`
  have absT0 : ∀ y : R, R.Le (R.ofQ (-(mq T0))) y → R.Le y (R.ofQ (mq T0)) → R.Le (R.abs y) (R.ofQ (mq T0)) :=
    fun y a b => R.abs_le_of_both b (neg_ofQ_le a)
  have slice : ∀ y : R, R.Le (R.abs (clM T0 (clM M y))) (R.ofQ (mq M)) := fun y =>
    R.le_trans (clM_abs T0 _) (R.ofQ_le (rHk_q2' hTM'))
  have sB : ∀ y : R, R.Le (R.abs (R.ofQ σ * (intI (Kf A hy0 hcos U 0 (clM T0 (clM M y))) (uci_slice hK0 (slice y)) hc hd).re))
      ((bHI + bHI) + e8 U) := fun y =>
    abs_sig_le hσ (bot_abs A hy0 hcos hy hm hA hUA hy1 hy10 _ hUM (uci_slice hK0 (slice y)) hc hd)
  have reG := fun y => re_Wt A hy0 hcos E U T0 M hTM hc hd hK0 h α n σ y
  -- the grid-region bound, used on three pieces
  have grid : ∀ y : R, R.Le (R.ofQ (-(mq T0))) y → R.Le y (R.ofQ (mq T0)) →
      R.Le (R.ofQ (mq T)) (R.abs (clM T0 (clM M y))) →
      R.Le (-η) (R.ofQ σ * RXi (clM T0 (clM M y))) →
      R.Le (Wmax * (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U))
        (ofR (R.ofQ σ) * WtF A hy0 hcos E U T0 M hTM hc hd hK0 h α n y).re := fun y a b hT hx => by
    have hτ : R.Le (R.abs (clM T0 (clM M y))) (R.ofQ (mq T0)) := clM_abs T0 _
    have w0 := hWpos _ hT hτ
    have wW := R.le_trans (R.le_abs_self' _) (hWmax _ hτ)
    have bn := bot_neg A hy0 hcos hy hm hA hUA hy1 hy10 _ hUM (uci_slice hK0 (slice y)) hc hd hσ hη hx
    exact R.le_of_le_of_eqv (prod_lo_nonpos w0 wW bn hLn) (R.eqv_symm (reG y))
  refine re5_ge hW (fun x y e => mul_respects (eqv_refl _) (WtF_resp A hy0 hcos E U T0 M hTM hc hd hK0 h α n x y e)) hM
    ha h2 h3 ha1 hb1 hb l12 l23 l34 l45 l56 (C := Wmax * ((bHI + bHI) + e8 U)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro y a b
    have hτ : R.Le (R.abs (clM T0 (clM M y))) (R.ofQ (mq T0)) := clM_abs T0 _
    exact R.le_of_eqv_of_le (reG y) (R.le_trans (R.le_abs_self' _) (prod_abs (hWmax _ hτ) (sB y)))
  · intro y a b
    have eτ := tau_eqv hTM' (absT0 y a (R.le_trans b (le (Q.lt_trans l23 (Q.lt_trans l34 (Q.lt_trans l45 l56))))))
    have hτb : R.Le (clM T0 (clM M y)) (R.ofQ (-(mq T))) := R.le_of_eqv_of_le eτ b
    refine grid y a (R.le_trans b (le (Q.lt_trans l23 (Q.lt_trans l34 (Q.lt_trans l45 l56)))))
      (R.le_trans (le_neg_ofQ hτb) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))) ?_
    have hτa : R.Le (R.ofQ (-(mq T0))) (clM T0 (clM M y)) := R.le_of_le_of_eqv a (R.eqv_symm eτ)
    exact R.le_of_le_of_eqv (hgrid _ (le_neg_ofQ hτb) (neg_ofQ_le hτa))
      (R.mul_respects (R.eqv_refl _) (RXi_even _))
  · intro y a b
    have eτ := tau_eqv hTM' (absT0 y (R.le_trans (le l12) a) (R.le_trans b (le (Q.lt_trans l34 (Q.lt_trans l45 l56)))))
    have hτ : R.Le (R.abs (clM T0 (clM M y))) (R.ofQ (mq T)) :=
      R.le_of_eqv_of_le (R.abs_respects eτ) (R.abs_le_of_both b (neg_ofQ_le a))
    exact R.le_of_le_of_eqv (R.le_trans (R.neg_le_neg (prod_abs (hWT _ hτ) (sB y))) (Cx.fb_negabs_le _)) (R.eqv_symm (reG y))
  · intro y a b
    have eτ := tau_eqv hTM' (absT0 y (R.le_trans (le (Q.lt_trans l12 l23)) a) (R.le_trans b (le (Q.lt_trans l45 l56))))
    have hτa : R.Le (R.ofQ (mq T)) (clM T0 (clM M y)) := R.le_of_le_of_eqv a (R.eqv_symm eτ)
    have hτb : R.Le (clM T0 (clM M y)) (R.ofQ (mq T0)) := R.le_trans (R.le_of_eqv_of_le eτ b) (le (Q.lt_trans l45 l56))
    exact grid y (R.le_trans (le (Q.lt_trans l12 l23)) a) (R.le_trans b (le (Q.lt_trans l45 l56)))
      (R.le_trans hτa (R.le_abs_self' _)) (hgrid _ hτa hτb)
  · intro y a b
    have eτ := tau_eqv hTM' (absT0 y (R.le_trans (le (Q.lt_trans l12 (Q.lt_trans l23 l34))) a) (R.le_trans b (le l56)))
    have hτa : R.Le (R.ofQ a1) (clM T0 (clM M y)) := R.le_of_le_of_eqv a (R.eqv_symm eτ)
    have hτb : R.Le (clM T0 (clM M y)) (R.ofQ b1) := R.le_of_eqv_of_le eτ b
    have bw := bot_win A hy0 hcos hy hm hA hUA hy1 hy10 _ hUM (uci_slice hK0 (slice y)) hc hd hσ hc0 (hXQ _ hτa hτb)
      (hwin _ hτa hτb)
    have wl := hWlo _ hτa hτb
    exact R.le_of_le_of_eqv (rmul_le2 wl bw (R.le_trans hWmin0 wl) hL1) (R.eqv_symm (reG y))
  · intro y a b
    have eτ := tau_eqv hTM' (absT0 y (R.le_trans (le (Q.lt_trans l12 (Q.lt_trans l23 (Q.lt_trans l34 l45)))) a) b)
    have hτa : R.Le (R.ofQ (mq T)) (clM T0 (clM M y)) :=
      R.le_trans (le (Q.lt_trans l34 l45)) (R.le_of_le_of_eqv a (R.eqv_symm eτ))
    have hτb : R.Le (clM T0 (clM M y)) (R.ofQ (mq T0)) := R.le_of_eqv_of_le eτ b
    exact grid y (R.le_trans (le (Q.lt_trans l12 (Q.lt_trans l23 (Q.lt_trans l34 l45)))) a) b
      (R.le_trans hτa (R.le_abs_self' _)) (hgrid _ hτa hτb)

end PB

end Cx

end TDLean.Constructive

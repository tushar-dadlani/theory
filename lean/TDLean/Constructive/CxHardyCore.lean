/-
  TDLean.Constructive.CxHardyCore -- **G7i (Hardy): the core inequality**.

  `P ≤ |Δ′ⁿ⁺¹Λ| ≤ |Δ′ⁿ⁺¹Γ| + 2ⁿ⁺¹·err ≤ T_side + 2ⁿ⁺¹·err`: the positivity bound of `pos_bd` (with the explicit weight bounds of
  W468) is at most the transform bound of `trans_bd` (with the Gaussian bounds of W464) plus the contour error.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyFam

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The positivity bound. -/
abbrev Pbd (E N U T qX : Nat) (h α a1 b1 c : Q) (n : Nat) (η : R) : R :=
  ((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) *
        R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ (mq (N + 1)))) *
        (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (-(mq T) - -(mq (N + 1)))) +
    ((-((R.pw (R.ofQ (h * h) * (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7))) (n + 1) *
        R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ (mq T))) * ((bHI + bHI) + e8 U))) * R.ofQ (Q.abs (mq T - -(mq T))) +
    (((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) *
        R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ (mq (N + 1)))) *
        (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (a1 - mq T)) +
    ((((R.exp (-(R.ofQ (invSucc E) * (R.ofQ b1 * R.ofQ b1))) *
        R.pw (R.ofQ (invSucc 7) * ((R.ofQ h * R.ofQ a1) * (R.ofQ h * R.ofQ a1))) (n + 1)) *
        R.exp (R.ofQ (bJ α h 0) * R.ofQ a1)) *
        (R.ofQ (mq 2) * (R.ofQ c * R.ofQ (invSucc qX)) + -e8 U)) * R.ofQ (Q.abs (b1 - a1)) +
    ((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) *
        R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ (mq (N + 1)))) *
        (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (mq (N + 1) - b1)))))

/-- The transform bound plus the contour error. -/
abbrev Tbd (A C0 E N U K Bβ : Nat) (ξ y1 : Q) (n : Nat) : R :=
  (R.ofQ (mq 36) * ((R.exp (-R.ofQ (cXi E ξ)) * cE E + gw8 E N) * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A C0)))) +
      (R.ofQ (mq 4) * R.ofQ ξ) * ((cE E + gw8 E N) * (R.ofQ (mq (2 ^ (n + 1))) * nearBd K))) +
    R.ofQ (mq (2 ^ (n + 1))) * errL A C0 Bβ (N + 1) U y1

theorem le_gap_false {x y : R} {k : Nat} (h : R.Le x y) (g : R.Le (y + R.ofQ (invSucc k)) x) : False := by
  have g' := R.le_trans g h
  have z : R.Le (R.ofQ (invSucc k)) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .const (invSucc k)) (e2 := .add (.add (.var 0) (.const (invSucc k))) (.neg (.var 0)))
      fun v => by simp only [RE.ev]; qeq)) (R.le_trans (R.add_le_add g' (R.le_refl (-y))) (R.le_of_eqv (RE.eqv [y]
        (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; qeq)))
  have q := R.ofQ_le_reflect z
  unfold Q.Le invSucc at q; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at q; omega

section Core
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

include hy in
/-- **The upper bound**: `|∫ w·Bot| ≤ 36·G_f 2ⁿ⁺¹K + 4ξ·G_a 2ⁿ⁺¹·nearB + 2ⁿ⁺¹·err`. -/
theorem upper_bd {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    {E N U L M : Nat} (hEN : E ≤ N) (hTM : (N + 1) + (U + 1) ≤ M) (hUA : U + 1 ≤ A') (hUL : U + 1 = 1 + 4 * (L + 1))
    (ha : Q.Le (Q.abs (-(mq (N + 1)))) (mq M)) (hb : Q.Le (Q.abs (mq (N + 1))) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {α h : Q} (n : Nat) {Bβ Yb : Nat}
    {K Nn : Nat} (hK : 79 ≤ K) (hN : 3 * (K + 1) ≤ Nn) {p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc Nn))) {ξ : Q} (hξ0 : Q.Lt 0 ξ) (hξ1 : Q.Lt ξ (mq 1))
    (hξ : Q.Le (mq E1 * ξ) (invSucc 1 * (invSucc K * invSucc K)))
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j)) (mq Bβ) ∧ Q.Lt 0 (bJ α h j + bJ α h j) ∧ Q.Le (bJ α h j + bJ α h j) y1 ∧
        Q.Le (bJ α h j + bJ α h j) (mq Yb) ∧ Q.Le (bJ α h j + bJ α h j + invSucc K) p ∧
          Q.Le p (bJ α h j + bJ α h j + mq 3 * invSucc 1 * invSucc K))
    {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) {ωW : Nat → Nat}
    (hWL : UCI (WtF A hy0 hcos E U (N + 1) M hTM hc hd hK0 h α (n + 1)) M ωW) :
    R.Le (norm (intI _ hWL ha hb))
      ((R.ofQ (mq 36) * ((R.exp (-R.ofQ (cXi E ξ)) * cE E + gw8 E N) * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A C0)))) +
        (R.ofQ (mq 4) * R.ofQ ξ) * ((cE E + gw8 E N) * (R.ofQ (mq (2 ^ (n + 1))) * nearBd K))) +
        R.ofQ (mq (2 ^ (n + 1))) * errL A C0 Bβ (N + 1) U y1) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy10' : Q.Le y1 y0 := Q.le_trans (Q.le_add_of_nonneg_right h4) hy1
  have hU : U + 1 ≤ A := by omega
  have hUM : U + 1 ≤ M := by omega
  -- every clamped member is in range
  have famc : ∀ j : Int, Q.Le (Q.abs (bJc α h n j)) (mq Bβ) ∧ Q.Le 0 (bJc α h n j + bJc α h n j) ∧
      Q.Le (bJc α h n j + bJc α h n j) y0 := fun j => by
    obtain ⟨j', a, b, e⟩ := bJc_in α h n j
    obtain ⟨f1, f2, f3, _⟩ := hfam j' a b
    rw [e]; exact ⟨f1, Q.le_of_lt f2, Q.le_trans f3 hy10'⟩
  obtain ⟨ωL, hFLu⟩ := uc2_FL_u A hy0 hcos hy E (Bβ := Bβ) hU hTM
  obtain ⟨ωR, hFRu⟩ := uc2_FR_u A hy0 hcos hy E hU hTM
  have hFL : ∀ j : Int, UC2 (FLs A hy0 hcos E (bJc α h n j) U (N + 1)) M ωL := fun j => hFLu _ (famc j).1
  have hFR : ∀ j : Int, UC2 (FRs A hy0 hcos E (bJc α h n j) U (N + 1)) M ωR := fun j => hFRu _ (famc j).2.1 (famc j).2.2
  obtain ⟨ωG, hGP⟩ := uc2_GP E hTM
  obtain ⟨ωR', hWR⟩ := RtF_uci A hy0 hcos (n := n) hFR ha hb hGP
  have eL := dltL_c A hy0 hcos hy hU hTM hFL ha hb hc hd hK0 hWL
  have eR := dltR_c A hy0 hcos hFR ha hb hc hd hGP hWR
  have lam := dlt_lam_c A hy0 hcos hy hm hA hUA hU hy1 hTM n (fun j a b => let f := hfam j a b; ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1⟩)
    ha hb hc hd hFL hFR
  have hξ0' : Q.Le 0 ξ := Q.le_of_lt hξ0
  have tb := trans_bd A hy0 hcos hy hm hA hy1 hUL hUM hUA ha hb hc hd hGP n hWR hK hN hp hξ0 hξ1 hξ
    (fun j a b => let f := hfam j a b; ⟨Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_of_lt f.2.1))) f.2.2.1, f.2.2.2.2⟩)
    (R.add_nonneg' (cE_nonneg E) (gw8_nonneg E N)) (R.add_nonneg' (R.mul_nonneg (R.exp_nonneg _) (cE_nonneg E)) (gw8_nonneg E N))
    (fun s => Gs_all hEN ha hb hGP s) (fun s hs hsU => Gs_far hEN hUM ha hb hGP hξ0' hs hsU)
  -- `|Λ| ≤ |Γ| + |Λ − Γ|`
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm eL)) (R.le_trans (R.le_trans (tri_norm _ _) (R.le_of_eqv (RE.eqv
    [norm (dltN (cHf h) (n + 1) (fun j => intI (PhiF (hFL j) hc hd) (PhiF_uci (hFL j) hc hd) ha hb) 0 +
      -dltN (cHf h) (n + 1) (fun j => intI (PsiF (hFR j) ha hb) (PsiF_uci (hFR j) ha hb) hc hd) 0),
     norm (dltN (cHf h) (n + 1) (fun j => intI (PsiF (hFR j) ha hb) (PsiF_uci (hFR j) ha hb) hc hd) 0)]
    (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring))) ?_)
  exact R.add_le_add (R.le_of_eqv_of_le (norm_respects eR) tb) lam

include hy0 hcos in
/-- **The lower bound**: the explicit positivity bound is at most `|∫ w·Bot|`. -/
theorem lower_bd (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    (hy10 : Q.Le 0 y1) {E N U M : Nat} (hTM : (N + 1) + (U + 1) ≤ M) (hUA : U + 1 ≤ A')
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) {h α : Q} (h0 : Q.Le 0 h) (hβ0 : Q.Le 0 (bJ α h 0)) (n : Nat)
    {ωW : Nat → Nat} (hWL : UCI (WtF A hy0 hcos E U (N + 1) M hTM hc hd hK0 h α (n + 1)) M ωW)
    (ha : Q.Le (Q.abs (-(mq (N + 1)))) (mq M)) (hb : Q.Le (Q.abs (mq (N + 1))) (mq M)) {σ : Q} (hσ : Q.Le (Q.abs σ) 1)
    {T : Nat} {a1 b1 : Q} (h2 : Q.Le (Q.abs (-(mq T))) (mq M)) (h3 : Q.Le (Q.abs (mq T)) (mq M))
    (ha1 : Q.Le (Q.abs a1) (mq M)) (hb1 : Q.Le (Q.abs b1) (mq M)) (ha10 : Q.Le 0 a1)
    (l12 : Q.Lt (-(mq (N + 1))) (-(mq T))) (l23 : Q.Lt (-(mq T)) (mq T)) (l34 : Q.Lt (mq T) a1) (l45 : Q.Lt a1 b1)
    (l56 : Q.Lt b1 (mq (N + 1))) (hT1 : Q.Le (h * mq T) (mq 1)) (hh2 : Q.Le (invSucc 1 * h) (mq 1))
    {c : Q} (hc0 : Q.Le 0 c) {qX : Nat}
    (hXQ : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le (R.ofQ (invSucc 3) + τ * τ) (R.ofQ (mq (qX + 1))))
    (hwin : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le (R.ofQ c) (R.ofQ σ * RXi τ))
    {η : R} (hη : R.Le (R.ofQ 0) η)
    (hgrid : ∀ τ, R.Le (R.ofQ (mq T)) τ → R.Le τ (R.ofQ (mq (N + 1))) → R.Le (-η) (R.ofQ σ * RXi τ))
    (hL1 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (R.ofQ c * R.ofQ (invSucc qX)) + -e8 U)) :
    R.Le (((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) *
          R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ (mq (N + 1)))) *
          (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (-(mq T) - -(mq (N + 1)))) +
      ((-((R.pw (R.ofQ (h * h) * (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7))) (n + 1) *
          R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ (mq T))) * ((bHI + bHI) + e8 U))) * R.ofQ (Q.abs (mq T - -(mq T))) +
      (((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) *
          R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ (mq (N + 1)))) *
          (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (a1 - mq T)) +
      ((((R.exp (-(R.ofQ (invSucc E) * (R.ofQ b1 * R.ofQ b1))) *
          R.pw (R.ofQ (invSucc 7) * ((R.ofQ h * R.ofQ a1) * (R.ofQ h * R.ofQ a1))) (n + 1)) *
          R.exp (R.ofQ (bJ α h 0) * R.ofQ a1)) *
          (R.ofQ (mq 2) * (R.ofQ c * R.ofQ (invSucc qX)) + -e8 U)) * R.ofQ (Q.abs (b1 - a1)) +
      ((R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) *
          R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ (mq (N + 1)))) *
          (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U)) * R.ofQ (Q.abs (mq (N + 1) - b1))))))
      (norm (intI _ hWL ha hb)) := by
  have hea : R.Le (R.ofQ 0) (R.ofQ (invSucc E)) := R.ofQ_le (invSucc_nonneg _)
  have hWσ := uci_cmul (ofR (R.ofQ σ)) hWL
  have W0 : R.Le (R.ofQ 0) ((R.exp (-(R.ofQ (invSucc E) * (R.ofQ b1 * R.ofQ b1))) *
      R.pw (R.ofQ (invSucc 7) * ((R.ofQ h * R.ofQ a1) * (R.ofQ h * R.ofQ a1))) (n + 1)) * R.exp (R.ofQ (bJ α h 0) * R.ofQ a1)) :=
    R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _) (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg _)) _))
      (R.exp_nonneg _)
  have pb := pos_bd A hy0 hcos hy hm hA hy1 hy10 hTM hUA hc hd hK0 h α (n + 1) hσ hWσ ha hb h2 h3 ha1 hb1 l12 l23 l34 l45 l56
    hc0 hXQ hwin hη hgrid W0 (fun τ a b => wHR_min h0 α hβ0 (n + 1) ha10 a b hea)
    (fun τ hτ => wHR_small hea h0 α (n + 1) hτ hT1 hh2) (fun τ hτ => wHR_max hea h0 α (n + 1) hτ)
    (fun τ _ _ => wHR_nonneg h α (n + 1) τ) hL1
  refine R.le_trans pb ?_
  have e := (intI_cmul (ofR (R.ofQ σ)) hWL hWσ ha hb).1
  refine R.le_of_eqv_of_le e (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) ?_))
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _))
    (R.ofQ_le hσ)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [norm (intI _ hWL ha hb)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq

include hy0 hcos hy in
/-- **The core inequality** `P ≤ T_side + 2ⁿ⁺¹·err`. -/
theorem hardy_core {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (hy10 : Q.Le 0 y1)
    {E N U L M : Nat} (hEN : E ≤ N) (hTM : (N + 1) + (U + 1) ≤ M) (hUA : U + 1 ≤ A') (hUL : U + 1 = 1 + 4 * (L + 1))
    (ha : Q.Le (Q.abs (-(mq (N + 1)))) (mq M)) (hb : Q.Le (Q.abs (mq (N + 1))) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {α h : Q} (h0 : Q.Le 0 h) (hβ0 : Q.Le 0 (bJ α h 0)) (n : Nat) {Bβ Yb : Nat}
    {K Nn : Nat} (hK : 79 ≤ K) (hN : 3 * (K + 1) ≤ Nn) {p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc Nn))) {ξ : Q} (hξ0 : Q.Lt 0 ξ) (hξ1 : Q.Lt ξ (mq 1))
    (hξ : Q.Le (mq E1 * ξ) (invSucc 1 * (invSucc K * invSucc K)))
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j)) (mq Bβ) ∧ Q.Lt 0 (bJ α h j + bJ α h j) ∧ Q.Le (bJ α h j + bJ α h j) y1 ∧
        Q.Le (bJ α h j + bJ α h j) (mq Yb) ∧ Q.Le (bJ α h j + bJ α h j + invSucc K) p ∧
          Q.Le p (bJ α h j + bJ α h j + mq 3 * invSucc 1 * invSucc K))
    {σ : Q} (hσ : Q.Le (Q.abs σ) 1)
    {T : Nat} {a1 b1 : Q} (h2 : Q.Le (Q.abs (-(mq T))) (mq M)) (h3 : Q.Le (Q.abs (mq T)) (mq M))
    (ha1 : Q.Le (Q.abs a1) (mq M)) (hb1 : Q.Le (Q.abs b1) (mq M)) (ha10 : Q.Le 0 a1)
    (l12 : Q.Lt (-(mq (N + 1))) (-(mq T))) (l23 : Q.Lt (-(mq T)) (mq T)) (l34 : Q.Lt (mq T) a1) (l45 : Q.Lt a1 b1)
    (l56 : Q.Lt b1 (mq (N + 1))) (hT1 : Q.Le (h * mq T) (mq 1)) (hh2 : Q.Le (invSucc 1 * h) (mq 1))
    {c : Q} (hc0 : Q.Le 0 c) {qX : Nat}
    (hXQ : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le (R.ofQ (invSucc 3) + τ * τ) (R.ofQ (mq (qX + 1))))
    (hwin : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le (R.ofQ c) (R.ofQ σ * RXi τ))
    {η : R} (hη : R.Le (R.ofQ 0) η)
    (hgrid : ∀ τ, R.Le (R.ofQ (mq T)) τ → R.Le τ (R.ofQ (mq (N + 1))) → R.Le (-η) (R.ofQ σ * RXi τ))
    (hL1 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (R.ofQ c * R.ofQ (invSucc qX)) + -e8 U)) :
    R.Le (Pbd E N U T qX h α a1 b1 c n η) (Tbd A C0 E N U K Bβ ξ y1 n) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy10' : Q.Le y1 y0 := Q.le_trans (Q.le_add_of_nonneg_right h4) hy1
  have hU : U + 1 ≤ A := by omega
  have famc : ∀ j : Int, Q.Le (Q.abs (bJc α h n j)) (mq Bβ) := fun j => by
    obtain ⟨j', a, b, e⟩ := bJc_in α h n j
    rw [e]; exact (hfam j' a b).1
  obtain ⟨ωL, hFLu⟩ := uc2_FL_u A hy0 hcos hy E (Bβ := Bβ) hU hTM
  obtain ⟨ω0, hK0⟩ := uc2_Kf_u A hy0 hcos hy hU (show U + 1 ≤ M by omega)
  have hK00 := hK0 0 (Q.le_refl 0) hy0
  obtain ⟨ωW, hWL⟩ := WtF_uci A hy0 hcos hy (h := h) (α := α) (n := n) hU hTM (fun j => hFLu _ (famc j)) hc hd hK00
  exact R.le_trans (lower_bd A hy0 hcos hy hm hA hy1 hy10 hTM hUA hc hd hK00 h0 hβ0 n hWL ha hb hσ h2 h3 ha1 hb1 ha10
    l12 l23 l34 l45 l56 hT1 hh2 hc0 hXQ hwin hη hgrid hL1)
    (upper_bd A hy0 hcos hy hm hA hy1 hEN hTM hUA hUL ha hb hc hd n hK hN hp hξ0 hξ1 hξ hfam hK00 hWL)

end Core

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxCauchyCore -- **`∮ (F(w) − F(z))/(w − z) dw = 0`** for `‖z − z₀‖ ≤ r/2`.

  Proof by telescoping `φ(τ) = ∫₀¹ A_τ` over the rational grid `τᵢ = i/(N+1)`, with no
  differentiation under the integral sign:

  * `φ(0) = 0` (`Cx.phi_zero`), and `φ(1) = ∮ (F(w) − F(z))/(w − z) dw`;
  * one step: `φ(τᵢ₊₁) − φ(τᵢ) − δ ∫ B_{τᵢ}` is the integral of
    `(F(P + δW) − F(P) − F'(P) δW)/W · γ'`, at most `2 · δ/(K+1) · C` (`Cx.A_step`);
  * `∫ B_τ = 0` on the grid: at `τ = 0` it is `F'(z) ∮ 1 dw` (`Cx.B_zero0`), and for `τ = i/(N+1)`,
    `i ≥ 1`, it is `(N+1)/i · ∮ H'` with `H(w) = F(z + τ(w − z))` (`Cx.B_zero_pos`) — `τ` is a
    positive rational, so dividing by it is harmless;
  * summing `N+1` steps gives `‖φ(1)‖ ≤ 2C/(K+1)` for every `K` (`Cx.cauchy_core`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCauchy
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ofR_mul_mul (x y : R) (X : Cx) : Eqv (ofR (x * y) * X) (ofR x * (ofR y * X)) :=
  ⟨RE.eqv [x, y, X.re, X.im]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))
      (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 3)) (.mul (.const 0) (.var 2))))))
    fun v => by qr2,
   RE.eqv [x, y, X.re, X.im]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.const 0) (.var 2)))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.const 0) (.var 2))))
      (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
    fun v => by qr2⟩

theorem ofR_cancel {a b : Q} (h : Q.Eqv (a * b) 1) (X : Cx) :
    Eqv (ofR (R.ofQ a) * (ofR (R.ofQ b) * X)) X :=
  eqv_trans (eqv_symm (ofR_mul_mul _ _ _)) (eqv_trans (mul_respects (ofR_respects (R.eqv_trans
    (RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl _)
    (R.ofQ_eqv h))) (eqv_refl _)) (one_mul_eqv X))

/-! ## The grid -/

theorem tau_abs (i N : Nat) (h : i ≤ N + 1) :
    R.Le (R.abs (R.ofQ (mq i * invSucc N))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))
    (R.ofQ_le (by unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega))

theorem tau_succ (i N : Nat) :
    R.Eqv (R.ofQ (mq (i + 1) * invSucc N)) (R.ofQ (mq i * invSucc N) + R.ofQ (invSucc N)) :=
  RE.eqv [] (e1 := .const (mq (i + 1) * invSucc N))
    (e2 := .add (.const (mq i * invSucc N)) (.const (invSucc N))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem tau_zero (N : Nat) : R.Eqv (R.ofQ (mq 0 * invSucc N)) (R.ofQ 0) :=
  RE.eqv [] (e1 := .const (mq 0 * invSucc N)) (e2 := .const 0) fun v => by qr2

theorem tau_one (N : Nat) : R.Eqv (R.ofQ (mq (N + 1) * invSucc N)) (R.ofQ 1) :=
  RE.eqv [] (e1 := .const (mq (N + 1) * invSucc N)) (e2 := .const 1) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
      Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
    iring

/-! ## `φ(0) = 0` and `φ(1) = ∮ (F(w) − F(z))/(w − z) dw` -/

theorem A_zero_pt (F : Cx → Cx) (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (z0 : Cx)
    (m : Nat) (z : Cx) (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {τ : R}
    (hτ : R.Eqv τ (R.ofQ 0)) (t : R) : Eqv (Aint F z0 m z hz τ t) (ofR (R.ofQ 0)) := by
  unfold Aint
  have hP : Eqv (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) z :=
    eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (ofR_respects hτ) (eqv_refl _))
      (zero_mul_eqv _))) (eqv_symm (add_zero' z))
  exact eqv_trans (mul_respects (mul_respects (eqv_trans (add_respects (hFe hP) (eqv_refl _))
    (sub_self_zero _)) (eqv_refl _)) (eqv_refl _)) (eqv_trans (mul_respects (zero_mul_eqv _)
      (eqv_refl _)) (zero_mul_eqv _))

theorem phi_zero (F : Cx → Cx) (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (z0 : Cx)
    (m : Nat) (z : Cx) (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {τ : R}
    (hτ : R.Eqv τ (R.ofQ 0)) {ω : Nat → Nat} (hg : UC01 (Aint F z0 m z hz τ) ω) :
    Eqv (int01 _ hg) (ofR (R.ofQ 0)) :=
  eqv_trans (int01_congr hg (uc_const _) (A_zero_pt F hFe z0 m z hz hτ)) (int01_const _ _)

theorem A_one_pt (F : Cx → Cx) (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (z0 : Cx)
    (m : Nat) (z : Cx) (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {τ : R}
    (hτ : R.Eqv τ (R.ofQ 1)) (t : R) :
    Eqv (Aint F z0 m z hz τ t) (((F (cpath z0 (R.ofQ (rho m)) t) + -F z) * civ z0 m z hz t) *
      dpath (R.ofQ (rho m)) t) := by
  unfold Aint
  have hP : Eqv (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) (cpath z0 (R.ofQ (rho m)) t) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects (ofR_respects hτ) (eqv_refl _)))
      (zc_alg _ _)
  exact mul_respects (mul_respects (add_respects (hFe hP) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)

/-! ## `∫ B_τ = 0` on the grid -/

theorem B_zero0 {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F' : Cx → Cx} {BF' : Nat} (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) {τ : R}
    (hτ : R.Eqv τ (R.ofQ 0)) {ω : Nat → Nat} (hg : UC01 (Bint F' z0 m z τ) ω) :
    Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  have h1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv norm_ofR_one) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
  have hc : UC01 (circG (fun _ => ofR (R.ofQ 1)) z0 (R.ofQ (rho m))) _ :=
    uc_mul (uc_const _) (uc_of_lip (lip_dpath m)) (fun _ _ => h1)
      (fun t _ => norm_dpath_le (abs_rho_le m) t)
  have hz1 := circ_one_zero (D := DS z0 m) (DS_respects z0 m) (abs_rho_le m) (circ_mem z0 m) hc
  have hcB : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (circG (fun _ => ofR (R.ofQ 1)) z0 (R.ofQ (rho m)) t))
        (R.ofQ (mq (1 * (16 * 1)))) :=
    fun t _ => R.le_trans (norm_mul_le_of h1) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (norm_dpath_le (abs_rho_le m) t)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 1)) (.const (mq (16 * 1)))) (e2 := .const (mq (1 * (16 * 1))))
        fun v => by qr2)))
  have hcm := uc_mul (uc_const (F' z)) hc (fun _ _ => hBF' z (DS_sub z0 m (z_mem hz))) hcB
  have pw : ∀ t, Eqv (Bint F' z0 m z τ t)
      (F' z * circG (fun _ => ofR (R.ofQ 1)) z0 (R.ofQ (rho m)) t) := fun t =>
    mul_respects (hF'e (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects
      (ofR_respects hτ) (eqv_refl _)) (zero_mul_eqv _))) (eqv_symm (add_zero' z))))
      (eqv_symm (one_mul_eqv _))
  exact eqv_trans (int01_congr hg hcm pw) (eqv_trans (int01_cmul (F' z) hc hcm)
    (eqv_trans (mul_respects (eqv_refl _) hz1) (mul_zero_eqv _)))

theorem segw_mem {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) {w : Cx} (hw : DS z0 m w) :
    DB z0 m (z + ofR τ * (w + -z)) := by
  have hW : R.Le (norm (w + -z)) (R.ofQ (mq 3 * rho m + invSucc (2 * m + 1))) :=
    R.le_of_eqv_of_le (norm_respects (wz2_alg _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add hw (R.le_of_eqv_of_le (norm_neg _) hz)) (R.le_of_eqv R.ofQ_add)))
  have hτW : R.Le (norm (ofR τ * (w + -z))) (R.ofQ (mq 3 * rho m + invSucc (2 * m + 1))) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg hτ (norm_nonneg _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 1)) hW) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 1)) (.const (mq 3 * rho m + invSucc (2 * m + 1))))
        (e2 := .const (mq 3 * rho m + invSucc (2 * m + 1))) fun v => by qr2))))
  refine R.le_of_eqv_of_le (norm_respects (segz_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hz hτW) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv ?_)))))
  unfold Q.Eqv rho; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

/-- `H(w) = F(z + τ(w − z))` has derivative `τ F'(z + τ(w − z))` on `‖w − z₀‖ ≤ 3ρ`. -/
theorem H_hasDeriv {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : Cx → Cx} {ωF : Nat → Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {τ : R}
    (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) :
    HasDerivOnD (DS z0 m) (fun w _ => F (z + ofR τ * (w + -z)))
      (fun w _ => ofR τ * F' (z + ofR τ * (w + -z))) ωF := by
  intro k w h hw hwh hh
  have ht : R.Le (norm (ofR τ * h)) (norm h) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg hτ (norm_nonneg _))
      (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0)
        fun v => by qr2)))
  have hP' := segh_alg z (ofR τ) w h
  have rem := hF k _ (ofR τ * h) (segw_mem hz hτ hw) (DB_respects z0 m hP' (segw_mem hz hτ hwh))
    (R.le_trans ht hh)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe hP') (eqv_refl _))
    (neg_respects (tfh_alg _ _ _)))) (R.le_trans rem (R.mul_le_mul_ofQ (invSucc_nonneg _) ht))

theorem hBH {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F' : Cx → Cx} {BF' : Nat}
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) {τ : R}
    (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) (t : R) :
    R.Le (norm (ofR τ * F' (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z))))
      (R.ofQ (mq (1 * BF'))) :=
  R.le_trans (norm_mul_le_of (norm_ofR_le hτ)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (hBF' _ (DS_sub z0 m (seg_mem hz hτ t)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.const (mq BF'))) (e2 := .const (mq (1 * BF')))
      fun v => by qr2)))

/-- `H'(γ(t)) γ'(t)` for `H(w) = F(z + τ(w − z))`. -/
abbrev Hint (F' : Cx → Cx) (z : Cx) (τ : R) : Cx → Cx :=
  fun w => ofR τ * F' (z + ofR τ * (w + -z))

theorem ucH_ex {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : Cx → Cx} {ωF : Nat → Nat}
    {BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) {τ : R}
    (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) :
    ∃ ω, UC01 (circG (Hint F' z τ) z0 (R.ofQ (rho m))) ω := by
  have hτn := norm_ofR_le hτ
  have ucF' := deriv_uc (DS := DS z0 m) (Mδ := m) (DB_respects z0 m) hF hBF' hFe
    (fun _ h => DS_sub z0 m h) (fun _ n h hn => DS_shift z0 m n h hn)
  exact ⟨_, uc_mul (uc_mul (uc_const (ofR τ)) (uc_comp ucF' (lip_seg z0 z m hτ) (seg_mem hz hτ))
    (fun _ _ => hτn) (fun t _ => hBF' _ (DS_sub z0 m (seg_mem hz hτ t)))) (uc_of_lip (lip_dpath m))
    (fun t _ => hBH hz hBF' hτ t) (fun t _ => norm_dpath_le (abs_rho_le m) t)⟩

theorem circH_zero {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : Cx → Cx} {ωF : Nat → Nat}
    {BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) {τ : R}
    (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) {ω : Nat → Nat}
    (hg : UC01 (circG (Hint F' z τ) z0 (R.ofQ (rho m))) ω) :
    Eqv (circ _ z0 (R.ofQ (rho m)) hg) (ofR (R.ofQ 0)) :=
  circ_deriv_zero (D := DS z0 m) (DS_respects z0 m) (H_hasDeriv hz hF hFe hτ)
    (fun h => hFe (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects h
      (eqv_refl _))))) (abs_rho_le m) (circ_mem z0 m) (fun t => hBH hz hBF' hτ t) hg

theorem circH_eq {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F' : Cx → Cx} {BF' : Nat}
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) {τ : R}
    (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) {ω ω' : Nat → Nat}
    (hg : UC01 (Bint F' z0 m z τ) ω) (hg' : UC01 (circG (Hint F' z τ) z0 (R.ofQ (rho m))) ω') :
    Eqv (circ _ z0 (R.ofQ (rho m)) hg') (ofR τ * int01 _ hg) := by
  have hB2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (Bint F' z0 m z τ t)) (R.ofQ (mq (BF' * 16))) :=
    fun t _ => R.le_trans (norm_mul_le_of (hBF' _ (DS_sub z0 m (seg_mem hz hτ t))))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_dpath_le (abs_rho_le m) t))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq BF')) (.const (mq (16 * 1))))
          (e2 := .const (mq (BF' * 16))) fun v => by qr2)))
  have hcm := uc_mul (uc_const (ofR τ)) hg (fun _ _ => norm_ofR_le hτ) hB2
  exact eqv_trans (int01_congr hg' hcm (fun t => mul_assoc _ _ _)) (int01_cmul _ hg hcm)

theorem B_zero_pos {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : Cx → Cx} {ωF : Nat → Nat}
    {BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) (j N : Nat) (hj : j + 1 ≤ N + 1)
    {ω : Nat → Nat} (hg : UC01 (Bint F' z0 m z (R.ofQ (mq (j + 1) * invSucc N))) ω) :
    Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  have hτ := tau_abs (j + 1) N hj
  obtain ⟨ω', hg'⟩ := ucH_ex hz hF hFe hBF' hτ
  have e2 : Q.Eqv ((mq (N + 1) * invSucc j) * (mq (j + 1) * invSucc N)) 1 := by
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  exact eqv_trans (eqv_symm (ofR_cancel e2 _)) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_trans (eqv_symm (circH_eq hz hBF' hτ hg hg')) (circH_zero hz hF hFe hBF' hτ hg')))
    (mul_zero_eqv _))

/-! ## One step -/

/-- The step constant `1/(K+1) · 3/(N+1) · 2(2m+2) · 16`. -/
abbrev cstep (m N K : Nat) : Q := invSucc K * (mq 3 * invSucc N) * mq (2 * (2 * m + 1 + 1)) * mq 16

theorem normW3 {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    (t : R) : R.Le (norm (cpath z0 (R.ofQ (rho m)) t + -z)) (R.ofQ (mq 3)) :=
  R.le_trans (normW hz t) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.mul_le_mul (ofInt_nonneg 2)
    (Q.le_refl _) (invSucc_nonneg m) (invSucc_le_one m)) (invSucc_le_one _))
    (by unfold Q.Le mq ofInt; decide)))

/-- **One step, pointwise**: `A_{τ+δ} − A_τ − δ B_τ = (F(P + δW) − F(P) − F'(P) δW)/W · γ'`. -/
theorem E_pt {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F F' : Cx → Cx} {ωF : Nat → Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {N K : Nat} (hN : 3 * (ωF K + 1) ≤ N + 1)
    {τ τ' : R} (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) (hτ1 : R.Le (R.abs τ') (R.ofQ (mq 1)))
    (hτ' : R.Eqv τ' (τ + R.ofQ (invSucc N))) (t : R) :
    R.Le (norm (Aint F z0 m z hz τ' t + -Aint F z0 m z hz τ t +
      -(ofR (R.ofQ (invSucc N)) * Bint F' z0 m z τ t))) (R.ofQ (cstep m N K)) := by
  have hP' : Eqv (z + ofR τ' * (cpath z0 (R.ofQ (rho m)) t + -z))
      ((z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) +
        ofR (R.ofQ (invSucc N)) * (cpath z0 (R.ofQ (rho m)) t + -z)) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_trans (ofR_respects hτ')
      (ofR_add _ _)) (eqv_refl _))) (segd_alg _ _ _ _)
  have hδn : R.Le (norm (ofR (R.ofQ (invSucc N)))) (R.ofQ (invSucc N)) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg N))))
  have hdW : R.Le (norm (ofR (R.ofQ (invSucc N)) * (cpath z0 (R.ofQ (rho m)) t + -z)))
      (R.ofQ (mq 3 * invSucc N)) :=
    R.le_trans (norm_mul_le_of hδn) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
      (normW3 hz t)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc N)) (.const (mq 3)))
        (e2 := .const (mq 3 * invSucc N)) fun v => by qr2)))
  have hdWs := R.le_trans hdW (R.ofQ_le (ofInt_mul_invSucc_le (S := 3) hN))
  have rem := hF K _ _ (DS_sub z0 m (seg_mem hz hτ t))
    (DB_respects z0 m hP' (DS_sub z0 m (seg_mem hz hτ1 t))) hdWs
  have hX := R.le_trans rem (R.mul_le_mul_ofQ (invSucc_nonneg _) hdW)
  have hX' : R.Le (norm (F (z + ofR τ' * (cpath z0 (R.ofQ (rho m)) t + -z)) +
      -F (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) +
      -(F' (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) *
        (ofR (R.ofQ (invSucc N)) * (cpath z0 (R.ofQ (rho m)) t + -z)))))
      (R.ofQ (invSucc K * (mq 3 * invSucc N))) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe hP') (eqv_refl _))
      (eqv_refl _))) (R.le_trans hX (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc K)) (.const (mq 3 * invSucc N)))
        (e2 := .const (invSucc K * (mq 3 * invSucc N))) fun _ => Q.eqv_refl _)))
  have hiv : R.Le (norm (civ z0 m z hz t)) (R.ofQ (mq (2 * (2 * m + 1 + 1)))) := norm_inv_le _ _
  have hW1 := mul_inv (cpath z0 (R.ofQ (rho m)) t + -z) ⟨2 * m + 1, circ_apart hz t⟩
  have h0 : R.Le (norm (((ofR (R.ofQ (invSucc N)) * F' (z + ofR τ *
      (cpath z0 (R.ofQ (rho m)) t + -z))) * dpath (R.ofQ (rho m)) t) *
      ((cpath z0 (R.ofQ (rho m)) t + -z) * civ z0 m z hz t + -ofR (R.ofQ 1)))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects
      hW1 (eqv_refl _)) (sub_self_zero _))) (mul_zero_eqv _)))
  unfold Aint Bint
  refine R.le_of_eqv_of_le (norm_respects (step_alg _ _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le_of (R.le_trans (norm_mul_le_of hX')
      (R.mul_le_mul_ofQ (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (ofInt_nonneg _)
        (invSucc_nonneg _))) hiv))) (R.mul_le_mul_ofQ (Q.mul_nonneg (Q.mul_nonneg
          (invSucc_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (ofInt_nonneg _))
          (norm_dpath_le (abs_rho_le m) t))) h0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.mul (.const (invSucc K * (mq 3 * invSucc N)))
    (.const (mq (2 * (2 * m + 1 + 1))))) (.const (mq (16 * 1)))) (.const 0))
    (e2 := .const (cstep m N K)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv cstep; simp only [add_num, add_den, mul_num, mul_den, mq,
        ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **One step**: `‖φ(τ+δ) − φ(τ) − δ ∫ B_τ‖ ≤ 2 · cstep`. -/
theorem A_step {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F F' : Cx → Cx} {ωF : Nat → Nat} {BF' : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) {N K : Nat}
    (hN : 3 * (ωF K + 1) ≤ N + 1) {τ τ' : R} (hτ : R.Le (R.abs τ) (R.ofQ (mq 1)))
    (hτ1 : R.Le (R.abs τ') (R.ofQ (mq 1))) (hτ' : R.Eqv τ' (τ + R.ofQ (invSucc N)))
    {ωA ωB : Nat → Nat} (hA' : UC01 (Aint F z0 m z hz τ') ωA) (hA : UC01 (Aint F z0 m z hz τ) ωA)
    (hB : UC01 (Bint F' z0 m z τ) ωB) :
    R.Le (norm (int01 _ hA' + -int01 _ hA + -(ofR (R.ofQ (invSucc N)) * int01 _ hB)))
      (R.ofQ (cstep m N K + cstep m N K)) := by
  have hδn : R.Le (norm (ofR (R.ofQ (invSucc N)))) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le
      (invSucc_nonneg N))))) (R.ofQ_le (Q.le_trans (invSucc_le_one N)
        (by unfold Q.Le mq ofInt; decide)))
  have hB2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (Bint F' z0 m z τ t)) (R.ofQ (mq (BF' * 16))) :=
    fun t _ => R.le_trans (norm_mul_le_of (hBF' _ (DS_sub z0 m (seg_mem hz hτ t))))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_dpath_le (abs_rho_le m) t))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq BF')) (.const (mq (16 * 1))))
          (e2 := .const (mq (BF' * 16))) fun v => by qr2)))
  have hdB := uc_mul (uc_const (ofR (R.ofQ (invSucc N)))) hB (fun _ _ => hδn) hB2
  have hAA := uc_add hA' (uc_neg hA)
  have hE := uc_add hAA (uc_neg hdB)
  have e : Eqv (int01 _ hE)
      (int01 _ hA' + -int01 _ hA + -(ofR (R.ofQ (invSucc N)) * int01 _ hB)) :=
    eqv_trans (int01_add hAA (uc_neg hdB) hE) (add_respects (eqv_trans (int01_add hA' (uc_neg hA)
      hAA) (add_respects (eqv_refl _) (int01_neg hA (uc_neg hA)))) (eqv_trans
        (int01_neg hdB (uc_neg hdB)) (neg_respects (int01_cmul _ hB hdB))))
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (int01_bound_q hE ?_ fun t _ =>
    E_pt hz hF hFe hN hτ hτ1 hτ' t)
  unfold cstep
  exact Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (ofInt_nonneg _)
    (invSucc_nonneg _))) (ofInt_nonneg _)) (ofInt_nonneg _)

/-! ## Telescoping -/

theorem telescope_le (v : Nat → Cx) {c : R} : ∀ n, (∀ i, i < n → R.Le (norm (v (i + 1) + -v i)) c) →
    R.Le (norm (v n + -v 0)) (R.ofQ (mq n) * c)
  | 0, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.le_of_eqv (RE.eqv [c]
      (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qr2))
  | n + 1, h => R.le_of_eqv_of_le (norm_respects (sub_split_eqv _ (v n) _)) (R.le_trans
      (norm_add_le _ _) (R.le_trans (R.add_le_add (h n (Nat.lt_succ_self n))
        (telescope_le v n fun i hi => h i (by omega))) (R.le_of_eqv (RE.eqv [c]
          (e1 := .add (.var 0) (.mul (.const (mq n)) (.var 0)))
          (e2 := .mul (.const (mq (n + 1))) (.var 0)) fun v => by qr2))))

theorem Aint_congr (F : Cx → Cx) (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (z0 : Cx)
    (m : Nat) (z : Cx) (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {τ τ' : R}
    (h : R.Eqv τ τ') (t : R) : Eqv (Aint F z0 m z hz τ t) (Aint F z0 m z hz τ' t) :=
  mul_respects (mul_respects (add_respects (hFe (add_respects (eqv_refl _) (mul_respects
    (ofR_respects h) (eqv_refl _)))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)

theorem Bint_congr (F' : Cx → Cx) (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b)) (z0 : Cx)
    (m : Nat) (z : Cx) {τ τ' : R} (h : R.Eqv τ τ') (t : R) :
    Eqv (Bint F' z0 m z τ t) (Bint F' z0 m z τ' t) :=
  mul_respects (hF'e (add_respects (eqv_refl _) (mul_respects (ofR_respects h) (eqv_refl _))))
    (eqv_refl _)

/-! ## The core of the Cauchy integral formula -/

theorem grid_abs (N i : Nat) :
    R.Le (R.abs (R.ofQ (mq (Nat.min i (N + 1)) * invSucc N))) (R.ofQ (mq 1)) :=
  tau_abs _ N (Nat.min_le_right _ _)

theorem grid_eq {N i j : Nat} (h : Nat.min i (N + 1) = j) :
    R.Eqv (R.ofQ (mq (Nat.min i (N + 1)) * invSucc N)) (R.ofQ (mq j * invSucc N)) := by
  rw [h]; exact R.eqv_refl _

/-- **The core of the Cauchy integral formula**: `∮ (F(w) − F(z))/(w − z) dw = 0` for
  `‖z − z₀‖ ≤ r/2`, `r = 1/(m+1)`, and `F` with a uniform complex derivative on `‖w − z₀‖ ≤ 4r`. -/
theorem cauchy_core {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : Cx → Cx} {ωF : Nat → Nat}
    {BF BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) {ω : Nat → Nat}
    (hg : UC01 (fun t => ((F (cpath z0 (R.ofQ (rho m)) t) + -F z) * civ z0 m z hz t) *
      dpath (R.ofQ (rho m)) t) ω) :
    Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  obtain ⟨ωA, hA⟩ := ucA_ex hz hF hFe hBF hBF'
  obtain ⟨ωB, hB⟩ := ucB_ex hz hF hFe hBF'
  refine eqv_zero_of_norm (R.le_of_le_add_small (c := 1) fun k => ?_)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (3 * (2 * (2 * m + 1 + 1)) * 16) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 3 * (ωF K + 1) := ⟨_, rfl⟩
  have hN' : 3 * (ωF K + 1) ≤ N + 1 := by omega
  let v : Nat → Cx := fun i =>
    int01 (Aint F z0 m z hz (R.ofQ (mq (Nat.min i (N + 1)) * invSucc N))) (hA _ (grid_abs N i))
  have hstep : ∀ i, i < N + 1 → R.Le (norm (v (i + 1) + -v i))
      (R.ofQ (cstep m N K + cstep m N K)) := by
    intro i hi
    have h1 := tau_abs (i + 1) N (by omega)
    have h0 := tau_abs i N (by omega)
    have hv1 : Eqv (v (i + 1)) (int01 _ (hA _ h1)) :=
      int01_congr _ _ (Aint_congr F hFe z0 m z hz (grid_eq (Nat.min_eq_left (by omega))))
    have hv0 : Eqv (v i) (int01 _ (hA _ h0)) :=
      int01_congr _ _ (Aint_congr F hFe z0 m z hz (grid_eq (Nat.min_eq_left (by omega))))
    have hBz : Eqv (int01 _ (hB _ h0)) (ofR (R.ofQ 0)) := by
      cases i with
      | zero => exact B_zero0 hz hF'e hBF' (tau_zero N) _
      | succ j => exact B_zero_pos hz hF hFe hBF' j N (by omega) _
    have st := A_step hz hF hFe hBF' hN' h0 h1 (tau_succ i N) (hA _ h1) (hA _ h0) (hB _ h0)
    refine R.le_of_eqv_of_le (norm_respects (add_respects hv1 (neg_respects hv0)))
      (R.le_of_eqv_of_le (norm_respects ?_) st)
    exact eqv_trans (add_zero' _) (add_respects (eqv_refl _) (eqv_symm (eqv_trans (neg_respects
      (eqv_trans (mul_respects (eqv_refl _) hBz) (mul_zero_eqv _))) neg_zero_eqv)))
  have tel := telescope_le v (N + 1) hstep
  have hv0 : Eqv (v 0) (ofR (R.ofQ 0)) :=
    phi_zero F hFe z0 m z hz (R.eqv_trans (grid_eq (Nat.min_eq_left (Nat.zero_le _)))
      (tau_zero N)) _
  have hvN : Eqv (v (N + 1)) (int01 _ hg) :=
    int01_congr _ _ (fun t => A_one_pt F hFe z0 m z hz (R.eqv_trans (grid_eq
      (Nat.min_eq_left (Nat.le_refl _))) (tau_one N)) t)
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans (add_respects hvN (neg_respects
    hv0)) (eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (eqv_symm (add_zero' _))))))
    (R.le_trans tel (R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq (N + 1)))
      (.const (cstep m N K + cstep m N K))) (e2 := .const (mq (N + 1) *
        (cstep m N K + cstep m N K))) fun _ => Q.eqv_refl _) (R.le_trans (R.ofQ_le ?_)
          (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k))
            (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k)))
            fun v => by qr2)))))
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 2 * (3 * (2 * (2 * m + 1 + 1)) *
    16)) (p := K) (m := k) (by rw [hK]; omega))
  unfold Q.Eqv cstep; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive

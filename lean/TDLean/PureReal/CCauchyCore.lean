/-
  TDLean.PureReal.CCauchyCore -- **H18: the core of the Cauchy integral formula, with no axioms at all** (the parts of
  `TDLean.Constructive.CxCauchyCore` the RH chain uses).

  For `n1 (z − z₀) ≤ r/2`, `r = 1/(m+1)`, and `F` with a uniform complex derivative on `n1 (w − z₀) ≤ 4r`:
  **`∮ (F(w) − F(z))/(w − z) dw = 0`** (`C.cauchy_core`), along `φ(τ) = ∫₀¹ A_τ` on the grid `τᵢ = i/(N+1)`:
  * `φ(0) = 0` (`C.phi_zero`) and `φ(1)` is the integral in question (`C.A_one_pt`);
  * one step: `n1 (φ(τ+δ) − φ(τ) − δ ∫ B_τ) ≤ 2·cstep` (`C.E_pt`, `C.A_step`), and **`∫ B_τ = 0`** at `τ = 0`
    (`C.B_zero0`, by `∮ 1 dw = 0`) and at the grid points `τ > 0` (`C.B_zero_pos`: with `H(w) = F(z + τ(w − z))`,
    `H' = τ F'(z + τ(w − z))` (`C.H_hasDeriv`), `∮ H' = 0` (`C.circH_zero`) and `∮ H' = τ ∫ B_τ` (`C.circH_eq`));
  * telescoping (`C.telescope_le`) over `N + 1` steps, with `C.gmin` for `Nat.min` (whose core lemmas carry
    `propext`).

  Guards: `TDLean/Audit/PureRealWave56.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCauchy

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def ofRmmL : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)
def ofRmmR : CE := .mul (.var 0) (.mul (.var 1) (.var 2))

theorem ofR_mul_mul (x y : R) (X : C) : Eqv (ofR (x * y) * X) (ofR x * (ofR y * X)) := by
  have e : Eqv (ofR (x * y) * X) ((ofR x * ofR y) * X) := mul_respects (eqv_symm (ofR_mul x y)) (eqv_refl _)
  have e' : Eqv (ofRmmL.toC [ofR x, ofR y, X]) (ofRmmR.toC [ofR x, ofR y, X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact eqv_trans e e'

theorem ofR_cancel {a b : Q} (h : Q.Eqv (a * b) 1) (X : C) : Eqv (ofR (R.ofQ a) * (ofR (R.ofQ b) * X)) X :=
  eqv_trans (eqv_symm (ofR_mul_mul _ _ _)) (eqv_trans (mul_respects (ofR_respects (R.eqv_trans (R.ofQ_mulE _ _)
    (R.ofQ_eqv h))) (eqv_refl _)) (one_mul' X))

/-! ### The grid -/

theorem tau_abs (i N : Nat) (h : i ≤ N + 1) : R.Le (R.abs (R.ofQ (qn i * invSucc N))) (R.ofQ (qn 1)) := by
  refine R.abs_ofQ_le (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))))
    (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.ofZ_le (Z.ofNat_le h)) (Q.invSucc_nonneg _) (Q.le_refl _)) (Q.le_of_eqv ?_)))
  pring

theorem tau_succ (i N : Nat) : R.Eqv (R.ofQ (qn (i + 1) * invSucc N)) (R.ofQ (qn i * invSucc N) + R.ofQ (invSucc N)) :=
  R.eqv_trans (R.ofQ_eqv (by pring)) (R.eqv_symm R.ofQ_add)

theorem tau_zero (N : Nat) : R.Eqv (R.ofQ (qn 0 * invSucc N)) (R.ofQ 0) := R.ofQ_eqv (by pring)

theorem tau_one (N : Nat) : R.Eqv (R.ofQ (qn (N + 1) * invSucc N)) (R.ofQ 1) := R.ofQ_eqv (by pring)

/-- `min i n`, by a match on the decidable order (the core `Nat.min_le_right` depends on `propext`). -/
def gmin (i n : Nat) : Nat :=
  match Nat.decLe i n with
  | isTrue _ => i
  | isFalse _ => n

theorem gmin_le (i n : Nat) : gmin i n ≤ n := by
  unfold gmin
  cases Nat.decLe i n with
  | isTrue h => exact h
  | isFalse _ => exact Nat.le_refl n

theorem gmin_eq_left {i n : Nat} (h : i ≤ n) : gmin i n = i := by
  unfold gmin
  cases Nat.decLe i n with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem grid_abs (N i : Nat) : R.Le (R.abs (R.ofQ (qn (gmin i (N + 1)) * invSucc N))) (R.ofQ (qn 1)) :=
  tau_abs _ N (gmin_le _ _)

theorem grid_eq {N i j : Nat} (h : gmin i (N + 1) = j) :
    R.Eqv (R.ofQ (qn (gmin i (N + 1)) * invSucc N)) (R.ofQ (qn j * invSucc N)) := by
  rw [h]; exact R.eqv_refl _

/-! ### `∫ B_τ = 0` on the grid -/

def zmL : CE := .mul (.ofQ 0) (.var 0)

theorem zero_mul_c (X : C) : Eqv (ofR (R.ofQ 0) * X) (ofR (R.ofQ 0)) := by
  have e : Eqv (zmL.toC [X]) ((CE.ofQ 0).toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def mzL : CE := .mul (.var 0) (.ofQ 0)

theorem mul_zero_c (X : C) : Eqv (X * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  have e : Eqv (mzL.toC [X]) ((CE.ofQ 0).toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def azL : CE := .add (.var 0) (.ofQ 0)

theorem add_zero_c (X : C) : Eqv (X + ofR (R.ofQ 0)) X := by
  have e : Eqv (azL.toC [X]) ((CE.var 0).toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem n1_one_le : R.Le (n1 (ofR (R.ofQ 1))) (R.ofQ (qn 1)) := R.le_trans (R.le_of_eqv n1_ofR_one) (R.ofQ_le (by decide))

theorem B_zero0 {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F' : C → C} {BF' : Nat} (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
    (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF'))) {τ : R}
    (hτ : R.Eqv τ (R.ofQ 0)) {ω : Nat → Nat} (hg : UC01 (Bint F' z0 m z τ) ω) : Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  have hc : UC01 (circG (fun _ => ofR (R.ofQ 1)) z0 (R.ofQ (rho m))) _ :=
    uc_mul (uc_const _) (uc_of_lip (lip_dpath m)) (fun _ _ => n1_one_le) (fun t _ => n1_dpath_le (abs_rho_le m) t)
  have hz1 := circ_one_zero (D := DS z0 m) (DS_respects z0 m) (abs_rho_le m) (circ_mem z0 m) hc
  have hcB : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) →
      R.Le (n1 (circG (fun _ => ofR (R.ofQ 1)) z0 (R.ofQ (rho m)) t)) (R.ofQ (qn (1 * (16 * 1)))) :=
    fun t _ => R.le_trans (n1_mul_le_ofQ n1_one_le) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (n1_dpath_le (abs_rho_le m) t)) (R.le_of_eqv (qn_mul_eqv _ _)))
  have hcm := uc_mul (uc_const (F' z)) hc (fun _ _ => hBF' z (DS_sub z0 m (z_mem hz))) hcB
  have pw : ∀ t, Eqv (Bint F' z0 m z τ t) (F' z * circG (fun _ => ofR (R.ofQ 1)) z0 (R.ofQ (rho m)) t) := fun t =>
    mul_respects (hF'e (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (ofR_respects hτ) (eqv_refl _))
      (zero_mul_c _))) (add_zero_c z))) (eqv_symm (one_mul' _))
  exact eqv_trans (int01_congr hg hcm pw) (eqv_trans (int01_cmul (F' z) hc hcm)
    (eqv_trans (mul_respects (eqv_refl _) hz1) (mul_zero_c _)))

theorem segw_mem {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) {w : C} (hw : DS z0 m w) : DB z0 m (z + ofR τ * (w + -z)) := by
  have hW : R.Le (n1 (w + -z)) (R.ofQ (qn 3 * rho m + invSucc (2 * m + 1))) :=
    R.le_of_eqv_of_le (n1_respects (wz2_alg _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add hw (R.le_of_eqv_of_le (n1_neg _) hz)) (R.le_of_eqv R.ofQ_add)))
  have hτW : R.Le (n1 (ofR τ * (w + -z))) (R.ofQ (qn 3 * rho m + invSucc (2 * m + 1))) :=
    R.le_trans (n1_mul_le_ofQ (n1_ofR_le hτ)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 1)) hW)
      (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by generalize qn 3 * rho m + invSucc (2 * m + 1) = a; pring)))))
  refine R.le_of_eqv_of_le (n1_respects (segz_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hz hτW) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv ?_)))))
  show Q.Eqv (invSucc (2 * m + 1) + (qn 3 * invSucc m + invSucc (2 * m + 1))) (qn 4 * invSucc m)
  pring

theorem n1_ofR_mul_le1 {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) (h : C) : R.Le (n1 (ofR τ * h)) (n1 h) :=
  R.le_trans (n1_mul_le_ofQ (n1_ofR_le hτ)) (R.le_of_eqv (RE.eqv [n1 h] (e1 := .mul (.const (qn 1)) (.var 0)) (e2 := .var 0)
    fun v => by
      show Q.Eqv (qn 1 * v 0) (v 0)
      generalize v 0 = a; pring))

/-- `H(w) = F(z + τ(w − z))` has derivative `τ F'(z + τ(w − z))` on `n1 (w − z₀) ≤ 3ρ`. -/
theorem H_hasDeriv {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : C → C}
    {ωF : Nat → Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) :
    HasDerivOnD (DS z0 m) (fun w _ => F (z + ofR τ * (w + -z))) (fun w _ => ofR τ * F' (z + ofR τ * (w + -z))) ωF := by
  intro k w h hw hwh hh
  have ht := n1_ofR_mul_le1 hτ h
  have hP' := segh_alg z (ofR τ) w h
  have rem := hF k _ (ofR τ * h) (segw_mem hz hτ hw) (DB_respects z0 m hP' (segw_mem hz hτ hwh)) (R.le_trans ht hh)
  exact R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hFe hP') (eqv_refl _)) (neg_respects (tfh_alg _ _ _))))
    (R.le_trans rem (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) ht))

theorem hBH {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F' : C → C} {BF' : Nat}
    (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF'))) {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) (t : R) :
    R.Le (n1 (ofR τ * F' (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)))) (R.ofQ (qn (1 * BF'))) :=
  R.le_trans (n1_mul_le_ofQ (n1_ofR_le hτ)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (hBF' _ (DS_sub z0 m (seg_mem hz hτ t)))) (R.le_of_eqv (qn_mul_eqv _ _)))

/-- `H'` for `H(w) = F(z + τ(w − z))`. -/
abbrev Hint (F' : C → C) (z : C) (τ : R) : C → C := fun w => ofR τ * F' (z + ofR τ * (w + -z))

theorem ucH_ex {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : C → C}
    {ωF : Nat → Nat} {BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
    {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) : ∃ ω, UC01 (circG (Hint F' z τ) z0 (R.ofQ (rho m))) ω := by
  have hτn := n1_ofR_le hτ
  have ucF' := deriv_uc (DS := DS z0 m) (Mδ := m) (DB_respects z0 m) hF hBF' hFe
    (fun _ h => DS_sub z0 m h) (fun _ n h hn => DS_shift z0 m n h hn)
  exact ⟨_, uc_mul (uc_mul (uc_const (ofR τ)) (uc_comp ucF' (lip_seg z0 z m hτ) (seg_mem hz hτ))
    (fun _ _ => hτn) (fun t _ => hBF' _ (DS_sub z0 m (seg_mem hz hτ t)))) (uc_of_lip (lip_dpath m))
    (fun t _ => hBH hz hBF' hτ t) (fun t _ => n1_dpath_le (abs_rho_le m) t)⟩

theorem circH_zero {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : C → C}
    {ωF : Nat → Nat} {BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
    {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) {ω : Nat → Nat} (hg : UC01 (circG (Hint F' z τ) z0 (R.ofQ (rho m))) ω) :
    Eqv (circ _ z0 (R.ofQ (rho m)) hg) (ofR (R.ofQ 0)) :=
  circ_deriv_zero (D := DS z0 m) (DS_respects z0 m) (H_hasDeriv hz hF hFe hτ)
    (fun h => hFe (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))))
    (abs_rho_le m) (circ_mem z0 m) (fun t => hBH hz hBF' hτ t) hg

theorem circH_eq {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F' : C → C} {BF' : Nat}
    (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF'))) {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1)))
    {ω ω' : Nat → Nat} (hg : UC01 (Bint F' z0 m z τ) ω) (hg' : UC01 (circG (Hint F' z τ) z0 (R.ofQ (rho m))) ω') :
    Eqv (circ _ z0 (R.ofQ (rho m)) hg') (ofR τ * int01 _ hg) := by
  have hB2 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (Bint F' z0 m z τ t)) (R.ofQ (qn (BF' * (16 * 1)))) :=
    fun t _ => R.le_trans (n1_mul_le_ofQ (hBF' _ (DS_sub z0 m (seg_mem hz hτ t))))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_dpath_le (abs_rho_le m) t)) (R.le_of_eqv (qn_mul_eqv _ _)))
  have hcm := uc_mul (uc_const (ofR τ)) hg (fun _ _ => n1_ofR_le hτ) hB2
  exact eqv_trans (int01_congr hg' hcm (fun t => mul_assoc _ _ _)) (int01_cmul _ hg hcm)

theorem B_zero_pos {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : C → C}
    {ωF : Nat → Nat} {BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
    (j N : Nat) (hj : j + 1 ≤ N + 1) {ω : Nat → Nat} (hg : UC01 (Bint F' z0 m z (R.ofQ (qn (j + 1) * invSucc N))) ω) :
    Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  have hτ := tau_abs (j + 1) N hj
  obtain ⟨ω', hg'⟩ := ucH_ex hz hF hFe hBF' hτ
  have e2 : Q.Eqv ((qn (N + 1) * invSucc j) * (qn (j + 1) * invSucc N)) 1 := by pring
  exact eqv_trans (eqv_symm (ofR_cancel e2 _)) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_trans (eqv_symm (circH_eq hz hBF' hτ hg hg')) (circH_zero hz hF hFe hBF' hτ hg'))) (mul_zero_c _))

theorem normW3 {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (n1 (cpath z0 (R.ofQ (rho m)) t + -z)) (R.ofQ (qn 3)) :=
  R.le_trans (normW hz t) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.mul_le_mul (Q.ofNat_nonneg 2)
    (Q.le_refl _) (Q.invSucc_nonneg m) (Q.invSucc_le_one m)) (Q.invSucc_le_one _)) (by decide)))

/-! ### Telescoping -/

theorem telescope_le (v : Nat → C) {c : R} : ∀ n, (∀ i, i < n → R.Le (n1 (v (i + 1) + -v i)) c) →
    R.Le (n1 (v n + -v 0)) (R.ofQ (qn n) * c)
  | 0, _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.le_of_eqv (RE.eqv [c]
      (e1 := .const 0) (e2 := .mul (.const (qn 0)) (.var 0)) fun v => by
        show Q.Eqv 0 (qn 0 * v 0)
        generalize v 0 = a; pring))
  | n + 1, h => R.le_of_eqv_of_le (n1_respects (sub_split_eqv _ (v n) _)) (R.le_trans
      (n1_add_le _ _) (R.le_trans (R.add_le_add (h n (Nat.lt_succ_self n))
        (telescope_le v n fun i hi => h i (Nat.lt_succ_of_lt hi))) (R.le_of_eqv (RE.eqv [c]
          (e1 := .add (.var 0) (.mul (.const (qn n)) (.var 0))) (e2 := .mul (.const (qn (n + 1))) (.var 0)) fun v => by
            show Q.Eqv (v 0 + qn n * v 0) (qn (n + 1) * v 0)
            generalize v 0 = a; pring))))

theorem Bint_congr (F' : C → C) (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b)) (z0 : C) (m : Nat) (z : C)
    {τ τ' : R} (h : R.Eqv τ τ') (t : R) : Eqv (Bint F' z0 m z τ t) (Bint F' z0 m z τ' t) :=
  mul_respects (hF'e (add_respects (eqv_refl _) (mul_respects (ofR_respects h) (eqv_refl _)))) (eqv_refl _)

/-! ### `φ(0) = 0` and `φ(1) = ∮ (F(w) − F(z))/(w − z) dw` -/

theorem A_zero_pt (F : C → C) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (z0 : C)
    (m : Nat) (z : C) (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {τ : R}
    (hτ : R.Eqv τ (R.ofQ 0)) (t : R) : Eqv (Aint F z0 m z hz τ t) (ofR (R.ofQ 0)) := by
  unfold Aint
  have hP : Eqv (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) z :=
    eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (ofR_respects hτ) (eqv_refl _)) (zero_mul_c _)))
      (add_zero_c z)
  exact eqv_trans (mul_respects (mul_respects (eqv_trans (add_respects (hFe hP) (eqv_refl _)) (sub_self_zero _))
    (eqv_refl _)) (eqv_refl _)) (eqv_trans (mul_respects (zero_mul_c _) (eqv_refl _)) (zero_mul_c _))

theorem phi_zero (F : C → C) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (z0 : C)
    (m : Nat) (z : C) (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {τ : R}
    (hτ : R.Eqv τ (R.ofQ 0)) {ω : Nat → Nat} (hg : UC01 (Aint F z0 m z hz τ) ω) : Eqv (int01 _ hg) (ofR (R.ofQ 0)) :=
  eqv_trans (int01_congr hg (uc_const _) (A_zero_pt F hFe z0 m z hz hτ)) (int01_const _ _)

theorem A_one_pt (F : C → C) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (z0 : C)
    (m : Nat) (z : C) (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {τ : R}
    (hτ : R.Eqv τ (R.ofQ 1)) (t : R) :
    Eqv (Aint F z0 m z hz τ t) (((F (cpath z0 (R.ofQ (rho m)) t) + -F z) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t) := by
  unfold Aint
  have hP : Eqv (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) (cpath z0 (R.ofQ (rho m)) t) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects (ofR_respects hτ) (eqv_refl _))) (zc_alg _ _)
  exact mul_respects (mul_respects (add_respects (hFe hP) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)

theorem Aint_congr (F : C → C) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (z0 : C)
    (m : Nat) (z : C) (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {τ τ' : R}
    (h : R.Eqv τ τ') (t : R) : Eqv (Aint F z0 m z hz τ t) (Aint F z0 m z hz τ' t) :=
  mul_respects (mul_respects (add_respects (hFe (add_respects (eqv_refl _) (mul_respects (ofR_respects h) (eqv_refl _))))
    (eqv_refl _)) (eqv_refl _)) (eqv_refl _)

/-! ### One step -/

/-- The step constant `1/(K+1) · 3/(N+1) · 2(2m+2) · 16`. -/
abbrev cstep (m N K : Nat) : Q := invSucc K * (qn 3 * invSucc N) * qn (2 * (2 * m + 1 + 1)) * qn 16

theorem cstep_nonneg (m N K : Nat) : Q.Le 0 (cstep m N K) :=
  Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)))
    (Q.ofNat_nonneg _)) (Q.ofNat_nonneg _)

/-- **One step, pointwise**: `A_{τ+δ} − A_τ − δ B_τ = (F(P + δW) − F(P) − F'(P) δW)/W · γ'`. -/
theorem E_pt {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F F' : C → C} {ωF : Nat → Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) {N K : Nat} (hN : 3 * (ωF K + 1) ≤ N + 1)
    {τ τ' : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) (hτ1 : R.Le (R.abs τ') (R.ofQ (qn 1)))
    (hτ' : R.Eqv τ' (τ + R.ofQ (invSucc N))) (t : R) :
    R.Le (n1 (Aint F z0 m z hz τ' t + -Aint F z0 m z hz τ t + -(ofR (R.ofQ (invSucc N)) * Bint F' z0 m z τ t)))
      (R.ofQ (cstep m N K)) := by
  have hP' : Eqv (z + ofR τ' * (cpath z0 (R.ofQ (rho m)) t + -z))
      ((z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) + ofR (R.ofQ (invSucc N)) * (cpath z0 (R.ofQ (rho m)) t + -z)) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_trans (ofR_respects hτ') (ofR_add_c _ _)) (eqv_refl _)))
      (segd_alg _ _ _ _)
  have hδn : R.Le (n1 (ofR (R.ofQ (invSucc N)))) (R.ofQ (invSucc N)) := n1_ofQ_le (Q.invSucc_nonneg N)
  have hdW : R.Le (n1 (ofR (R.ofQ (invSucc N)) * (cpath z0 (R.ofQ (rho m)) t + -z))) (R.ofQ (qn 3 * invSucc N)) :=
    R.le_trans (n1_mul_le_of hδn (normW3 hz t)) (R.ofQ_le (Q.le_of_eqv (Q.mul_comm _ _)))
  have hdWs := R.le_trans hdW (R.ofQ_le (Q.ofNat_mul_invSucc_le (S := 3) hN))
  have rem := hF K _ _ (DS_sub z0 m (seg_mem hz hτ t)) (DB_respects z0 m hP' (DS_sub z0 m (seg_mem hz hτ1 t))) hdWs
  have hX := R.le_trans rem (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hdW) (R.le_of_eqv (R.ofQ_mulE _ _)))
  have hX' : R.Le (n1 (F (z + ofR τ' * (cpath z0 (R.ofQ (rho m)) t + -z)) + -F (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) +
      -(F' (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) * (ofR (R.ofQ (invSucc N)) * (cpath z0 (R.ofQ (rho m)) t + -z)))))
      (R.ofQ (invSucc K * (qn 3 * invSucc N))) :=
    R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hFe hP') (eqv_refl _)) (eqv_refl _))) hX
  have hiv : R.Le (n1 (civ z0 m z hz t)) (R.ofQ (qn (2 * (2 * m + 1 + 1)))) := n1_invA_le _ _
  have hW1 : Eqv ((cpath z0 (R.ofQ (rho m)) t + -z) * civ z0 m z hz t) (ofR (R.ofQ 1)) := mul_invA _ _
  have h0 : R.Le (n1 (((ofR (R.ofQ (invSucc N)) * F' (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z))) * dpath (R.ofQ (rho m)) t) *
      ((cpath z0 (R.ofQ (rho m)) t + -z) * civ z0 m z hz t + -ofR (R.ofQ 1)))) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects hW1 (eqv_refl _))
      (sub_self_zero _))) (mul_zero_c _)))
  unfold Aint Bint
  refine R.le_of_eqv_of_le (n1_respects (step_alg _ _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (n1_mul_le_of (n1_mul_le_of hX' hiv) (n1_dpath_le (abs_rho_le m) t)) h0)
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))))
  show Q.Eqv (invSucc K * (qn 3 * invSucc N) * qn (2 * (2 * m + 1 + 1)) * qn (16 * 1) + 0)
    (invSucc K * (qn 3 * invSucc N) * qn (2 * (2 * m + 1 + 1)) * qn 16)
  generalize invSucc K * (qn 3 * invSucc N) * qn (2 * (2 * m + 1 + 1)) = a; pring

/-- **One step**: `n1 (φ(τ+δ) − φ(τ) − δ ∫ B_τ) ≤ 2 · cstep`. -/
theorem A_step {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F F' : C → C} {ωF : Nat → Nat} {BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF'))) {N K : Nat}
    (hN : 3 * (ωF K + 1) ≤ N + 1) {τ τ' : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1)))
    (hτ1 : R.Le (R.abs τ') (R.ofQ (qn 1))) (hτ' : R.Eqv τ' (τ + R.ofQ (invSucc N)))
    {ωA ωB : Nat → Nat} (hA' : UC01 (Aint F z0 m z hz τ') ωA) (hA : UC01 (Aint F z0 m z hz τ) ωA)
    (hB : UC01 (Bint F' z0 m z τ) ωB) :
    R.Le (n1 (int01 _ hA' + -int01 _ hA + -(ofR (R.ofQ (invSucc N)) * int01 _ hB))) (R.ofQ (cstep m N K + cstep m N K)) := by
  have hδn : R.Le (n1 (ofR (R.ofQ (invSucc N)))) (R.ofQ (qn 1)) :=
    R.le_trans (n1_ofQ_le (Q.invSucc_nonneg N)) (R.ofQ_le (Q.le_trans (Q.invSucc_le_one N) (by decide)))
  have hB2 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (Bint F' z0 m z τ t)) (R.ofQ (qn (BF' * (16 * 1)))) :=
    fun t _ => R.le_trans (n1_mul_le_ofQ (hBF' _ (DS_sub z0 m (seg_mem hz hτ t))))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_dpath_le (abs_rho_le m) t)) (R.le_of_eqv (qn_mul_eqv _ _)))
  have hdB := uc_mul (uc_const (ofR (R.ofQ (invSucc N)))) hB (fun _ _ => hδn) hB2
  have hAA := uc_add hA' (uc_neg hA)
  have hE := uc_add hAA (uc_neg hdB)
  have e : Eqv (int01 _ hE) (int01 _ hA' + -int01 _ hA + -(ofR (R.ofQ (invSucc N)) * int01 _ hB)) :=
    eqv_trans (int01_add hAA (uc_neg hdB) hE) (add_respects (eqv_trans (int01_add hA' (uc_neg hA) hAA)
      (add_respects (eqv_refl _) (int01_neg hA (uc_neg hA)))) (eqv_trans (int01_neg hdB (uc_neg hdB))
        (neg_respects (int01_cmul _ hB hdB))))
  exact R.le_of_eqv_of_le (n1_respects (eqv_symm e)) (int01_bound_q hE (cstep_nonneg m N K) fun t _ =>
    E_pt hz hF hFe hN hτ hτ1 hτ' t)

/-! ### The core of the Cauchy integral formula -/

/-- **The core of the Cauchy integral formula**: `∮ (F(w) − F(z))/(w − z) dw = 0` for `n1 (z − z₀) ≤ r/2`,
`r = 1/(m+1)`, and `F` with a uniform complex derivative on `n1 (w − z₀) ≤ 4r`. -/
theorem cauchy_core {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F F' : C → C}
    {ωF : Nat → Nat} {BF BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF'))) {ω : Nat → Nat}
    (hg : UC01 (fun t => ((F (cpath z0 (R.ofQ (rho m)) t) + -F z) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t) ω) :
    Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  obtain ⟨ωA, hA⟩ := ucA_ex hz hF hFe hBF hBF'
  obtain ⟨ωB, hB⟩ := ucB_ex hz hF hFe hBF'
  have bnd : ∀ k, R.Le (n1 (int01 _ hg)) (R.ofQ (qn 1 * invSucc k)) := by
    intro k
    obtain ⟨K, hK⟩ : ∃ K, K = 2 * (3 * (2 * (2 * m + 1 + 1)) * 16) * (k + 1) := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * (ωF K + 1) := ⟨_, rfl⟩
    have hN' : 3 * (ωF K + 1) ≤ N + 1 := hN ▸ Nat.le_succ _
    let v : Nat → C := fun i => int01 (Aint F z0 m z hz (R.ofQ (qn (gmin i (N + 1)) * invSucc N))) (hA _ (grid_abs N i))
    have hstep : ∀ i, i < N + 1 → R.Le (n1 (v (i + 1) + -v i)) (R.ofQ (cstep m N K + cstep m N K)) := by
      intro i hi
      have h1 := tau_abs (i + 1) N hi
      have h0 := tau_abs i N (Nat.le_of_lt hi)
      have hv1 : Eqv (v (i + 1)) (int01 _ (hA _ h1)) :=
        int01_congr _ _ (Aint_congr F hFe z0 m z hz (grid_eq (gmin_eq_left hi)))
      have hv0 : Eqv (v i) (int01 _ (hA _ h0)) :=
        int01_congr _ _ (Aint_congr F hFe z0 m z hz (grid_eq (gmin_eq_left (Nat.le_of_lt hi))))
      have hBz : Eqv (int01 _ (hB _ h0)) (ofR (R.ofQ 0)) := by
        cases i with
        | zero => exact B_zero0 hz hF'e hBF' (tau_zero N) _
        | succ j => exact B_zero_pos hz hF hFe hBF' j N (Nat.le_of_lt hi) _
      have st := A_step hz hF hFe hBF' hN' h0 h1 (tau_succ i N) (hA _ h1) (hA _ h0) (hB _ h0)
      have hd0 : Eqv (ofR (R.ofQ (invSucc N)) * int01 _ (hB _ h0)) (ofR (R.ofQ 0)) :=
        eqv_trans (mul_respects (eqv_refl _) hBz) (mul_zero_c _)
      refine R.le_of_eqv_of_le (n1_respects (add_respects hv1 (neg_respects hv0))) (R.le_of_eqv_of_le (n1_respects ?_) st)
      exact eqv_symm (eqv_trans (add_respects (eqv_refl _) (neg_respects hd0)) (neg0_alg _))
    have tel := telescope_le v (N + 1) hstep
    have hv0 : Eqv (v 0) (ofR (R.ofQ 0)) :=
      phi_zero F hFe z0 m z hz (R.eqv_trans (grid_eq (gmin_eq_left (Nat.zero_le _))) (tau_zero N)) _
    have hvN : Eqv (v (N + 1)) (int01 _ hg) :=
      int01_congr _ _ (fun t => A_one_pt F hFe z0 m z hz (R.eqv_trans (grid_eq (gmin_eq_left (Nat.le_refl _))) (tau_one N)) t)
    refine R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans (add_respects hvN (neg_respects hv0)) (neg0_alg _))))
      (R.le_trans tel (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le ?_)))
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans (Q.ofNat_mul_invSucc_le (S := 2 * (3 * (2 * (2 * m + 1 + 1)) * 16))
      (p := K) (m := k) (hK ▸ Nat.le_succ _)) (Q.le_of_eqv (show Q.Eqv (invSucc k) (qn 1 * invSucc k) by
        generalize invSucc k = i; pring)))
    show Q.Eqv (qn (N + 1) * (invSucc K * (qn 3 * invSucc N) * qn (2 * (2 * m + 1 + 1)) * qn 16 +
      invSucc K * (qn 3 * invSucc N) * qn (2 * (2 * m + 1 + 1)) * qn 16)) (qn (2 * (3 * (2 * (2 * m + 1 + 1)) * 16)) * invSucc K)
    generalize invSucc K = iK; pring
  generalize int01 _ hg = I at bnd ⊢
  exact eqv_zero_of_n1 (R.le_of_le_add_small (c := 1) fun k => R.le_trans (bnd k) (R.le_of_eqv (R.eqv_symm (zero_add_r _))))

end C

end TDLean.PureReal

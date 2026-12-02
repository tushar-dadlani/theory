/-
  TDLean.Millennium.GRHp3EulerNZ -- **`Λ(E_p, w) ≠ 0` for `Re w > 3/2` and, by the functional equation, for
  `Re w < 1/2`, for every odd prime `p`** (choice-free).

  * `hbdP`: the coefficients `cP p n = aₙ(E_p)` (`cP_eq_aN`) satisfy the divisor bound of `BSDSharp` (`aN_pow_le`);
  * `LL_cP`: on `SigL t j` the Dirichlet series `LL` of `GRHp3EulerMellin` is the tower's `L(E_p, w) = Lsharp`;
  * **`Lsharp_ne`**: `L(E, s) ≠ 0` on `Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`, for every integral model `E`: by the Euler
    product with a rate (`CF.euler_product_small`), `‖Π_{i<I} F_{pᵢ}(s) · L(E, s) − 1‖ ≤ K/(K+1) < 1`, which is
    impossible if `L(E, s) = 0`;
  * `Γ(w)` is apart from `0` on `Re w ≥ 1/4` (`Cx.gaA`) and `e^z` is invertible, so
    **`LamWp_ne_right`**: `Λ(E_p, w) = 0` is impossible on `Re w ≥ 3/2 + 2^{−(t+1)} + 2/(j+1)` (any `Re w > 3/2`);
  * **`LamWp_ne_left`**: by `Λ(2 − w) = ε Λ(w)`, `Λ(E_p, w) = 0` is impossible on
    `Re w ≤ 1/2 − 2^{−(t+1)} − 2/(j+1)` (any `Re w < 1/2`);
  * **`LamWp_ne_gt`**, **`LamWp_ne_lt`**: the same on `Re w ≥ 3/2 + 1/(n+1)` and `Re w ≤ 1/2 − 1/(n+1)`, for every `n`
    (`t = n`, `j = 4n + 3`, from `2ⁿ ≥ n + 1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3EulerMellin
import TDLean.Millennium.BSDEulerCx
import TDLean.Constructive.CxDigammaBd

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

/-! ## `L(E, s) ≠ 0` from the Euler product -/

theorem cx_mul0_sub1 (A Z : Cx) (h : Eqv Z (ofR (R.ofQ 0))) :
    Eqv (A * Z + -ofR (R.ofQ 1)) (-ofR (R.ofQ 1)) :=
  eqv_trans (add_respects (mul_respects (eqv_refl A) h) (eqv_refl _))
    (CE.eqv [A] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.const 1))) (e2 := .neg (.const 1))
      (fun v => by cering) (fun v => by cering))

theorem norm_neg_one_eqv : R.Eqv (norm (-ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.eqv_trans (norm_neg _) norm_ofR_one

theorem one_not_le_frac (K : Nat) (h : R.Le (R.ofQ 1) (R.ofQ (mq K) * R.ofQ (invSucc K))) : False := by
  have h' := R.ofQ_le_reflect (R.le_of_le_of_eqv h (R.eqv_symm (ofQ_mulA (mq K) (invSucc K))))
  unfold Q.Le mq ofInt invSucc at h'
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at h'
  push_cast at h'
  omega

/-- **`L(E, s) ≠ 0` on `Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`**, for every integral Weierstrass model. -/
theorem Lsharp_ne (W : WeierstrassCurve Int) {t j : Nat} {s : Cx} (hs : CF.ZSharp t j s)
    (h0 : Eqv (CF.Lsharp W t j hs) (ofR (R.ofQ 0))) : False := by
  have h := CF.euler_product_small W t j hs (2 * CF.KmN (2 ^ t) * (j + 1)) ((2 * CF.KmN (2 ^ t) * (j + 1) + 1) ^ (j + 1))
    (Nat.le_refl _)
  have e := cx_mul0_sub1 (CF.eulC W s ((2 * CF.KmN (2 ^ t) * (j + 1) + 1) ^ (j + 1))) _ h0
  exact one_not_le_frac _ (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects e) norm_neg_one_eqv)) h)

/-! ## Cancelling `Γ(w)` and the exponential -/

theorem eqv0_of_mul_apart {a b : Cx} (ha : Apart0 a) (h : Eqv (a * b) (ofR (R.ofQ 0))) : Eqv b (ofR (R.ofQ 0)) := by
  have e1 : Eqv b ((a * inv a ha) * b) :=
    eqv_trans (CE.eqv [b] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (fun v => by cering) (fun v => by cering))
      (mul_respects (eqv_symm (mul_inv a ha)) (eqv_refl b))
  refine eqv_trans e1 (eqv_trans (CE.eqv [a, inv a ha, b] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects (eqv_refl _) h) ?_))
  exact CE.eqv [inv a ha] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering)

theorem eqv0_of_exp_mul {z b : Cx} (h : Eqv (exp z * b) (ofR (R.ofQ 0))) : Eqv b (ofR (R.ofQ 0)) := by
  refine eqv_trans (eqv_symm (expneg_cancel z b)) (eqv_trans (mul_respects (eqv_refl _) h) ?_)
  exact CE.eqv [exp (-z)] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-- `Γ(w)` is apart from `0` on `Re w ≥ 1/2`. -/
def gamA1 {S : Nat} {w : Cx} (hw : ZStrip 1 w) (hS : R.Le (norm w) (R.ofQ (mq S))) : Apart0 (Gam 1 S w hw hS) :=
  have h3 : ZStrip 3 w := R.le_trans (R.ofQ_le (by decide)) hw
  (gaA h3 hS).congr (Gam_resp (eqv_refl w) h3 hS hw hS)

/-- If `(e^z Γ(w)) L = 0` then `L = 0`. -/
theorem eqv0_of_expGam {z w L : Cx} {S : Nat} (hw : ZStrip 1 w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (h : Eqv ((exp z * Gam 1 S w hw hS) * L) (ofR (R.ofQ 0))) : Eqv L (ofR (R.ofQ 0)) :=
  eqv0_of_mul_apart (gamA1 hw hS) (eqv0_of_exp_mul (eqv_trans (eqv_symm (mul_assoc _ _ _)) h))

/-! ## `Λ(E_p, w) ≠ 0` on `Re w > 3/2` -/

/-- **The divisor bound for `aₙ(E_p)`**. -/
theorem hbdP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (t : Nat) : HBd (cP p) t := fun n => by
  rw [cP_eq_aN hp h3 n]
  exact CF.aN_pow_le (CF.Wp p) _ (Nat.succ_pos n)

theorem zsharpL {t j : Nat} {w : Cx} (hσ : SigL t j w) : CF.ZSharp t j w :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (CF.hq t)) (.const 1)) (.const (invSucc j)))
    (e2 := .const (kL t j)) fun _ => by unfold kL; exact Q.eqv_refl _)) (kL_le_re hσ)

/-- **On `SigL t j`, `Σ cP(n) n^{−w}` is the tower's `L(E_p, w)`.** -/
theorem LL_cP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) {K t j : Nat} (hK : CoefL (cP p) K t j) {w : Cx}
    (hσ : SigL t j w) : Eqv (LL (cP p) hK hσ) (CF.Lsharp (CF.Wp p) t j (zsharpL hσ)) :=
  dLim_congr _ _ fun m => by rw [cP_eq_aN hp h3 m]; exact eqv_refl _

/-- **`Λ(E_p, w)` has no zero on `Re w ≥ 3/2 + 2^{−(t+1)} + 2/(j+1)`**, for every odd prime `p` (so on all of
  `Re w > 3/2`). `Λ(E_p, ·)` is the completed `L`-function of `L_Wp_cf`. -/
theorem LamWp_ne_right {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) {t j : Nat} {w : Cx} (hσ : SigL t j w)
    (h0 : Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) w) (ofR (R.ofQ 0))) : False := by
  have hΨ := PhiP_feq hp h3 (LatP_transform p hp h3) (cP_eq_L (by omega)) (cP_bd (by omega))
  have hK := coefL_of (hbdP hp h3 t) j
  have e := LamP_eqL p (cP_bd (by omega)) hK (rootNP p) hΨ hσ (norm_le_cxM w)
  have hL := eqv0_of_expGam (zstripL hσ) (norm_le_cxM w) (eqv_trans (eqv_symm e) h0)
  exact Lsharp_ne (CF.Wp p) (zsharpL hσ) (eqv_trans (eqv_symm (LL_cP hp h3 hK hσ)) hL)

/-- **`Λ(E_p, w)` has no zero on `Re w ≤ 1/2 − 2^{−(t+1)} − 2/(j+1)`** (so on all of `Re w < 1/2`), by the
  functional equation `Λ(2 − w) = ε Λ(w)`. -/
theorem LamWp_ne_left {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) {t j : Nat} {w : Cx}
    (hσ : R.Le w.re (R.ofQ (mq 2 + -(kL t j + invSucc j))))
    (h0 : Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) w) (ofR (R.ofQ 0))) : False := by
  have hσ' : SigL t j (two + -w) := by
    show R.Le (R.ofQ (kL t j + invSucc j)) (R.ofQ (mq 2) + -w.re)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (kL t j + invSucc j))
      (e2 := .add (.const (mq 2)) (.neg (.const (mq 2 + -(kL t j + invSucc j))))) fun v => by qrv))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg hσ))
  have fe := LamP_symm p (rootNP p) (cP p) (cP_bd (by omega)) (rootP_sq h3 (sgnP_sq p)) w
  refine LamWp_ne_right hp h3 hσ' (eqv_trans fe (eqv_trans (mul_respects (eqv_refl _) h0) ?_))
  exact CE.eqv [ofZ (rootNP p)] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-! ## Every `Re w > 3/2`, every `Re w < 1/2` -/

/-- `3/2 + 2^{−(n+1)} + 2/(4n+4) ≤ 3/2 + 1/(n+1)` (from `2ⁿ ≥ n + 1`). -/
theorem kL_gap (n : Nat) : Q.Le (kL n (4 * n + 3) + invSucc (4 * n + 3)) (⟨3, 2, by decide⟩ + invSucc n) := by
  unfold kL CF.hq Q.Le invSucc
  simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  have hT : (n : Int) + 1 ≤ 2 ^ n := by
    have := @Nat.lt_two_pow_self n
    have h : ((n + 1 : Nat) : Int) ≤ ((2 ^ n : Nat) : Int) := Int.ofNat_le.2 this
    push_cast at h; exact h
  generalize (2 : Int) ^ n = T at *
  have h1 : ((n : Int) + 1) * (((n : Int) + 1) * ((n : Int) + 1)) ≤ T * (((n : Int) + 1) * ((n : Int) + 1)) :=
    Int.mul_le_mul_of_nonneg_right hT (Int.mul_nonneg (by omega) (by omega))
  ring_nf at h1 ⊢
  generalize T * (n : Int) ^ 3 = A at *
  generalize T * (n : Int) ^ 2 = B at *
  generalize T * (n : Int) = C at *
  generalize (n : Int) ^ 3 = D at *
  generalize (n : Int) ^ 2 = E at *
  omega
/-- **`Λ(E_p, w)` has no zero on `Re w ≥ 3/2 + 1/(n+1)`**, for every odd prime `p` and every `n`. -/
theorem LamWp_ne_gt {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (n : Nat) {w : Cx}
    (hσ : R.Le (R.ofQ (⟨3, 2, by decide⟩ + invSucc n)) w.re)
    (h0 : Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) w) (ofR (R.ofQ 0))) : False :=
  LamWp_ne_right (t := n) (j := 4 * n + 3) hp h3 (R.le_trans (R.ofQ_le (kL_gap n)) hσ) h0

/-- **`Λ(E_p, w)` has no zero on `Re w ≤ 1/2 − 1/(n+1)`**, for every odd prime `p` and every `n`. -/
theorem LamWp_ne_lt {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (n : Nat) {w : Cx}
    (hσ : R.Le w.re (R.ofQ (⟨1, 2, by decide⟩ + -invSucc n)))
    (h0 : Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) w) (ofR (R.ofQ 0))) : False := by
  refine LamWp_ne_left (t := n) (j := 4 * n + 3) hp h3 (R.le_trans hσ ?_) h0
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (⟨1, 2, by decide⟩ + -invSucc n))
    (e2 := .add (.const (mq 2)) (.neg (.const (⟨3, 2, by decide⟩ + invSucc n)))) fun v => by qrv))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (kL_gap n)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq 2)) (.neg (.const (kL n (4 * n + 3) + invSucc (4 * n + 3)))))
    (e2 := .const (mq 2 + -(kL n (4 * n + 3) + invSucc (4 * n + 3)))) fun v => by qrv

end TDLean.Millennium.BSD.MCx

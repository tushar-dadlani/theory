/-
  TDLean.PureReal.CGamma -- **H30: the Gamma function `Γ(s) = ∫_ℝ e^{su − e^u} du`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxGamma` the RH chain uses).

  The integral over `ℝ` is a series of unit integrals: `Γ(s) = Σ_{n≥0} ∫_n^{n+1} + Σ_{n≥0} ∫_{−n−1}^{−n}` (`C.gR`, `C.gL`).
  Here: `n1 (e^a − e^b) ≤ n1 (e^b) (1 + W e^W) n1 (a − b)` (`C.exp_sub_le`, from the sharp remainder `C.exp_rem_sharp`),
  the integrand `g_s(u) = e^{su − e^u}` is Lipschitz on `[−A, A]` (`C.gu_lip`), so the unit integrands have explicit
  moduli (`C.phi_uc`); `e^{σu − e^u} ≤ m! e^{(σ−m)u}` (`C.gexp_bound`) makes both halves summable (`C.gR_bound`,
  `C.gL_bound`), and **`C.Gam`** is their sum.

  Guards: `TDLean/Audit/PureRealWave68.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTermwise
import TDLean.PureReal.CZetaDeriv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `log(n+1) ≤ n`. -/
theorem R.lnat_le_natG (n : Nat) : R.Le (R.lnat n) (R.ofQ (qn n)) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat n) (R.le_of_eqv_of_le (R.ofQ_eqv (show Q.Eqv (qn (n + 1)) (1 + qn n) by pring))
    (R.exp_ge_one_add (Q.ofNat_nonneg n))))

namespace C

/-- `m!`. -/
def fact : Nat → Nat
  | 0 => 1
  | m + 1 => (m + 1) * fact m

def ex_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.var 0)))
def ex_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.ofQ 1))))

theorem ex_alg (B W : C) : Eqv ((B * W) + (-B)) (B * (W + (-(ofR (R.ofQ 1))))) := by
  have e : Eqv (ex_algL.toC [B, W]) (ex_algR.toC [B, W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ab_algL : CE := (.var 0)
def ab_algR : CE := (.add (.var 1) (.add (.var 0) (.neg (.var 1))))

theorem ab_alg (a b : C) : Eqv a (b + (a + (-b))) := by
  have e : Eqv (ab_algL.toC [a, b]) (ab_algR.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def w1_algL : CE := (.add (.var 0) (.neg (.ofQ 1)))
def w1_algR : CE := (.add (.add (.var 0) (.neg (.add (.ofQ 1) (.var 1)))) (.var 1))

theorem w1_alg (E w : C) : Eqv (E + (-(ofR (R.ofQ 1)))) ((E + (-(((ofR (R.ofQ 1)) + w)))) + w) := by
  have e : Eqv (w1_algL.toC [E, w]) (w1_algR.toC [E, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dif_algL : CE := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.var 3))) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.var 4)))))
def dif_algR : CE := (.add (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.neg (.add (.var 3) (.neg (.var 4)))))

theorem dif_alg (s x y ex ey : C) : Eqv (((s * x) + (-ex)) + (-(((s * y) + (-ey))))) ((s * (x + (-y))) + (-((ex + (-ey))))) := by
  have e : Eqv (dif_algL.toC [s, x, y, ex, ey]) (dif_algR.toC [s, x, y, ex, ey]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem expsub_alg (W E : Nat) (x : Q) : Q.Eqv (x * (qn W * qn E) + x) (qn (1 + W * E) * x) := by pring

/-- **`n1 (e^a − e^b) ≤ n1 (e^b) (1 + W e^W) n1 (a − b)`** for `n1 (a − b) ≤ W`. -/
theorem exp_sub_le (a b : C) {W : Nat} (hw : R.Le (n1 (a + -b)) (R.ofQ (qn W))) :
    R.Le (n1 (cexp a + -cexp b)) (n1 (cexp b) * (R.ofQ (qn (1 + W * eB W)) * n1 (a + -b))) := by
  have hn := n1_nonneg (a + -b)
  have ea : Eqv (cexp a) (cexp b * cexp (a + -b)) := eqv_trans (cexp_respects (ab_alg a b)) (cexp_add _ _)
  have hE : R.Le (R.exp (n1 (a + -b))) (R.ofQ (qn (eB W))) :=
    R.le_trans (R.exp_le_exp hw) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))
  have h2 : R.Le (n1 (a + -b) * n1 (a + -b) * R.exp (n1 (a + -b))) (n1 (a + -b) * (R.ofQ (qn W) * R.ofQ (qn (eB W)))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [n1 (a + -b), R.exp (n1 (a + -b))] (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1))
      (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (v 0 * v 0 * v 1) (v 0 * (v 0 * v 1))
        generalize v 0 = x; generalize v 1 = y; pring))
      (R.mul_le_mul_left hn (rmul_le2 hw hE (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)))
  have h1 : R.Le (n1 (cexp (a + -b) + -ofR (R.ofQ 1))) (R.ofQ (qn (1 + W * eB W)) * n1 (a + -b)) := by
    refine R.le_of_eqv_of_le (n1_respects (w1_alg _ (a + -b))) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (exp_rem_sharp _) h2) (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqv [n1 (a + -b)] (e1 := .add (.mul (.var 0) (.mul (.const (qn W)) (.const (qn (eB W))))) (.var 0))
      (e2 := .mul (.const (qn (1 + W * eB W))) (.var 0)) fun v => by
        exact expsub_alg W (eB W) (v 0)
  exact R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects ea (eqv_refl _)) (ex_alg _ _)))
    (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) h1))

/-! ### The integrand `g_s(u) = e^{su − e^u}` -/

/-- **The integrand** `g_s(u) = e^{su − e^u}` (`= t^{s} e^{−t}` with `t = e^u`). -/
abbrev gu (s : C) (u : R) : C := cexp (s * ofR u + -ofR (R.exp u))

/-- The Lipschitz constant of `e^x` on `[−A, A]` for steps `≤ 1`, plus `S`. -/
abbrev gW (S A : Nat) : Nat := S + 2 * eB A * (1 + 1 * eB 1)

/-- **The Lipschitz constant of `g_s`** on `[−A, A]`, `n1 s ≤ S`. -/
abbrev Lg (S A : Nat) : Nat := 2 * eB (S * A + eB A) * ((1 + gW S A * eB (gW S A)) * gW S A)

theorem rexp_le_eB {A : Nat} {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn A))) : R.Le (n1 (ofR (R.exp y))) (R.ofQ (qn (eB A))) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.exp_nonneg _))
    (R.le_trans (R.exp_le_exp (R.le_trans (R.le_abs_self' _) hy)) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))))

/-- Generic arithmetic of the Lipschitz constants (stated for free naturals, so that no bound is ever evaluated). -/
theorem lipA_alg (E F : Nat) (z : Q) : Q.Eqv (qn (2 * E) * (qn (1 + 1 * F) * z)) (qn (2 * E * (1 + 1 * F)) * z) := by pring
theorem lipB_alg (S E F : Nat) (z : Q) : Q.Eqv (qn S * z + qn (2 * E * (1 + 1 * F)) * z) (qn (S + 2 * E * (1 + 1 * F)) * z) := by pring
theorem lipC_alg (E1 G E2 : Nat) (z : Q) :
    Q.Eqv (qn (2 * E1) * (qn (1 + G * E2) * (qn G * z))) (qn (2 * E1 * ((1 + G * E2) * G)) * z) := by pring
theorem lipD_alg (G : Nat) : Q.Eqv (qn G * qn 1) (qn G) := by pring

/-- **`g_s` is Lipschitz** on `[−A, A]`. -/
theorem gu_lip {s : C} {S A : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) {x y : R}
    (_hx : R.Le (R.abs x) (R.ofQ (qn A))) (hy : R.Le (R.abs y) (R.ofQ (qn A))) (hxy : R.Le (R.abs (x + -y)) (R.ofQ (qn 1))) :
    R.Le (n1 (gu s x + -gu s y)) (R.ofQ (qn (Lg S A)) * R.abs (x + -y)) := by
  have hd := R.abs_nonneg (x + -y)
  have hxy' : R.Le (n1 (ofR x + -ofR y)) (R.abs (x + -y)) := norm_ofR_sub x y
  have hey : R.Le (n1 (cexp (ofR y))) (R.ofQ (qn (2 * eB A))) := norm_exp_ball (n1_ofR_le hy)
  have hE : R.Le (n1 (ofR (R.exp x) + -ofR (R.exp y))) (R.ofQ (qn (2 * eB A * (1 + 1 * eB 1))) * R.abs (x + -y)) := by
    have e := exp_sub_le (ofR x) (ofR y) (W := 1) (R.le_trans hxy' hxy)
    refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (cexp_ofR x)) (neg_respects (eqv_symm (cexp_ofR y)))))
      (R.le_trans e (R.le_trans (rmul_le2 hey (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hxy') (R.ofQ_le (Q.ofNat_nonneg _))
        (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (R.le_of_eqv ?_)))
    exact RE.eqv [R.abs (x + -y)] (e1 := .mul (.const (qn (2 * eB A))) (.mul (.const (qn (1 + 1 * eB 1))) (.var 0)))
      (e2 := .mul (.const (qn (2 * eB A * (1 + 1 * eB 1)))) (.var 0)) fun v => by
        exact lipA_alg (eB A) (eB 1) (v 0)
  have hw : R.Le (n1 (s * ofR x + -ofR (R.exp x) + -(s * ofR y + -ofR (R.exp y)))) (R.ofQ (qn (gW S A)) * R.abs (x + -y)) := by
    refine R.le_of_eqv_of_le (n1_respects (dif_alg _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (n1_mul_le _ _) (rmul_le2 hS hxy' (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)))
        (R.le_of_eqv_of_le (n1_neg _) hE)) (R.le_of_eqv ?_)))
    exact RE.eqv [R.abs (x + -y)] (e1 := .add (.mul (.const (qn S)) (.var 0)) (.mul (.const (qn (2 * eB A * (1 + 1 * eB 1)))) (.var 0)))
      (e2 := .mul (.const (qn (gW S A))) (.var 0)) fun v => by
        exact lipB_alg S (eB A) (eB 1) (v 0)
  have hw1 : R.Le (n1 (s * ofR x + -ofR (R.exp x) + -(s * ofR y + -ofR (R.exp y)))) (R.ofQ (qn (gW S A))) :=
    R.le_trans hw (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hxy) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _)
      (R.ofQ_eqv (lipD_alg (gW S A))))))
  have hg : R.Le (n1 (gu s y)) (R.ofQ (qn (2 * eB (S * A + eB A)))) :=
    norm_exp_ball (bd_add (bd_mul hS (n1_ofR_le hy)) (bd_neg (rexp_le_eB hy)))
  have e := exp_sub_le _ _ hw1
  refine R.le_trans e (R.le_trans (rmul_le2 hg (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hw) (R.ofQ_le (Q.ofNat_nonneg _))
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [R.abs (x + -y)] (e1 := .mul (.const (qn (2 * eB (S * A + eB A))))
    (.mul (.const (qn (1 + gW S A * eB (gW S A)))) (.mul (.const (qn (gW S A))) (.var 0))))
    (e2 := .mul (.const (qn (Lg S A))) (.var 0)) fun v => by
      exact lipC_alg (eB (S * A + eB A)) (gW S A) (eB (gW S A)) (v 0)

/-! ### The unit integrals -/

theorem clamp01_lo (τ : R) : R.Le (R.ofQ 0) (R.clampQ 0 1 τ) := R.clampQ_lo 0 1 τ
theorem clamp01_hi (τ : R) : R.Le (R.clampQ 0 1 τ) (R.ofQ 1) := R.clampQ_hi (show Q.Le 0 1 by decide) τ

/-- **Uniform continuity of `τ ↦ g_s(a + τ)`** on `[0, 1]`, with an explicit modulus. -/
theorem phi_uc (s : C) (a : R) {A : Nat} (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (qn A))) :
    UCI (fun τ => gu s (a + R.clampQ 0 1 τ)) 1 (fun k => Lg (cxM s) A * (k + 1)) := by
  intro k x y _ _ h
  have hc : R.Le (R.abs ((a + R.clampQ 0 1 x) + -(a + R.clampQ 0 1 y))) (R.ofQ (invSucc (Lg (cxM s) A * (k + 1)))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, R.clampQ 0 1 x, R.clampQ 0 1 y]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
        generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring)))
      (R.le_trans (R.clampQ_lip _ _ x y) h)
  have hc1 : R.Le (R.abs ((a + R.clampQ 0 1 x) + -(a + R.clampQ 0 1 y))) (R.ofQ (qn 1)) :=
    R.le_trans hc (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (by decide)))
  exact R.le_trans (gu_lip (n1_le_cxM s) (ha x) (ha y) hc1) (small_mul hc)

theorem argR_abs (n : Nat) (τ : R) : R.Le (R.abs (R.ofQ (qn n) + R.clampQ 0 1 τ)) (R.ofQ (qn (n + 1))) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans (show Q.Le (-qn (n + 1)) 0 by
      exact Q.le_of_eqv_of_le (show Q.Eqv (0 + -qn (n + 1)) (-qn (n + 1)) by pring)
        (Q.le_of_le_of_eqv (Q.add_le_add (Q.ofNat_nonneg (n + 1)) (Q.le_refl _)) (Q.add_neg_self _)))
      (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide))))
      (R.le_of_eqv_of_le (R.ofQ_add (p := 0) (q := 0) |> R.eqv_symm) (R.add_le_add (R.ofQ_le (Q.ofNat_nonneg n)) (clamp01_lo τ))))
    (R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi τ)) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring)))))

theorem argL_abs (n : Nat) (τ : R) : R.Le (R.abs (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ)) (R.ofQ (qn (n + 1))) :=
  R.abs_le_of_two (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-qn (n + 1))) (e2 := .add (.neg (.const (qn (n + 1)))) (.const 0))
      fun _ => show Q.Eqv (-qn (n + 1)) (-qn (n + 1) + 0) by pring)) (R.add_le_add (R.le_refl _) (clamp01_lo τ)))
    (R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi τ)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.neg (.const (qn (n + 1)))) (.const 1))
      (e2 := .const (-qn n)) fun _ => show Q.Eqv (-qn (n + 1) + 1) (-qn n) by pring))
      (R.ofQ_le (Q.le_trans (Q.le_of_eqv_of_le (show Q.Eqv (0 + -qn n) (-qn n) by pring)
        (Q.le_of_le_of_eqv (Q.add_le_add (Q.ofNat_nonneg n) (Q.le_refl _)) (Q.add_neg_self _))) (Q.ofNat_nonneg _)))))

/-- **`∫_n^{n+1} e^{su − e^u} du`.** -/
def gR (s : C) (n : Nat) : C := intI (fun τ => gu s (R.ofQ (qn n) + R.clampQ 0 1 τ)) (phi_uc s _ (argR_abs n)) q_abs0 q_abs1

/-- **`∫_{−n−1}^{−n} e^{su − e^u} du`.** -/
def gL (s : C) (n : Nat) : C := intI (fun τ => gu s (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ)) (phi_uc s _ (argL_abs n)) q_abs0 q_abs1

/-! ### Bounds: `e^{e^u} ≥ e^{mu}/m!` -/

theorem tm_fact : ∀ m, Q.Eqv (qn (fact m) * tm (qn 1) m) 1
  | 0 => show Q.Eqv (qn 1 * 1) 1 by decide
  | m + 1 => by
    refine Q.eqv_trans' ?_ (tm_fact m)
    show Q.Eqv (qn ((m + 1) * fact m) * (tm (qn 1) m * qn 1 * invSucc m)) (qn (fact m) * tm (qn 1) m)
    generalize tm (qn 1) m = T; generalize fact m = F; pring

theorem term_le_exp {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ m, R.Le (R.ofQ (tm (qn 1) m) * R.pw x m) (R.exp x)
  | 0 => R.esum_le_exp hx 0
  | m + 1 => R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (zero_add_r _))) (R.add_le_add (R.esum_nonneg hx m) (R.le_refl _)))
      (R.esum_le_exp hx (m + 1))

/-- **`x^m ≤ m! e^x`** for `x ≥ 0`. -/
theorem pw_le_fact_exp {x : R} (hx : R.Le (R.ofQ 0) x) (m : Nat) : R.Le (R.pw x m) (R.ofQ (qn (fact m)) * R.exp x) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (term_le_exp hx m))
  refine R.eqv_trans (RE.eqv [R.pw x m] (e1 := .var 0) (e2 := .mul (.const (qn (fact m) * tm (qn 1) m)) (.var 0)) fun v => ?_)
    (RE.eqv [R.pw x m] (e1 := .mul (.const (qn (fact m) * tm (qn 1) m)) (.var 0)) (e2 := .mul (.const (qn (fact m))) (.mul (.const (tm (qn 1) m)) (.var 0)))
      fun v => by
        show Q.Eqv (qn (fact m) * tm (qn 1) m * v 0) (qn (fact m) * (tm (qn 1) m * v 0))
        generalize v 0 = y; generalize qn (fact m) = a; generalize tm (qn 1) m = b; pring)
  show Q.Eqv (v 0) (qn (fact m) * tm (qn 1) m * v 0)
  exact Q.eqv_trans' (show Q.Eqv (v 0) (1 * v 0) by generalize v 0 = y; pring) (Q.mul_respects (Q.eqv_symm' (tm_fact m)) (Q.eqv_refl' _))

theorem pw_exp (u : R) : ∀ m, R.Eqv (R.pw (R.exp u) m) (R.exp (R.ofQ (qn m) * u))
  | 0 => R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [u] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (qn 0 * v 0) 0
      generalize v 0 = y; pring)) R.exp_zero)
  | m + 1 => R.eqv_trans (R.mul_respects (pw_exp u m) (R.eqv_refl _)) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
      (R.exp_respects (RE.eqv [u] (e1 := .add (.mul (.const (qn m)) (.var 0)) (.var 0)) (e2 := .mul (.const (qn (m + 1))) (.var 0)) fun v => by
        show Q.Eqv (qn m * v 0 + v 0) (qn (m + 1) * v 0)
        generalize v 0 = y; pring)))

/-- **`e^{σu − e^u} ≤ m! e^{(σ−m)u}`.** -/
theorem gexp_bound (σ u : R) (m : Nat) :
    R.Le (R.exp (σ * u + -R.exp u)) (R.ofQ (qn (fact m)) * R.exp ((σ + -R.ofQ (qn m)) * u)) := by
  have e1 : R.Eqv (R.exp (σ * u + -R.exp u)) (R.exp ((σ + -R.ofQ (qn m)) * u) * (R.exp (R.ofQ (qn m) * u) * R.exp (-R.exp u))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [σ, u, R.exp u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.mul (.add (.var 0) (.neg (.const (qn m)))) (.var 1)) (.add (.mul (.const (qn m)) (.var 1)) (.neg (.var 2)))) fun v => by
        show Q.Eqv (v 0 * v 1 + -v 2) ((v 0 + -qn m) * v 1 + (qn m * v 1 + -v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize qn m = d; pring))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))
  have h2 : R.Le (R.exp (R.ofQ (qn m) * u) * R.exp (-R.exp u)) (R.ofQ (qn (fact m))) := by
    have hp := pw_le_fact_exp (R.exp_nonneg u) m
    refine R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.le_of_eqv (R.eqv_symm (pw_exp u m))) hp) (R.exp_nonneg _)) (R.le_of_eqv ?_)
    refine R.eqv_trans (RE.eqv [R.exp (R.exp u), R.exp (-R.exp u)] (e1 := .mul (.mul (.const (qn (fact m))) (.var 0)) (.var 1))
      (e2 := .mul (.const (qn (fact m))) (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (qn (fact m) * v 0 * v 1) (qn (fact m) * (v 0 * v 1))
        generalize v 0 = a; generalize v 1 = b; generalize qn (fact m) = c; pring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg _)) (RE.eqv [] (e1 := .mul (.const (qn (fact m))) (.const 1))
        (e2 := .const (qn (fact m))) fun _ => show Q.Eqv (qn (fact m) * 1) (qn (fact m)) by generalize qn (fact m) = c; pring))
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left (R.exp_nonneg _) h2) (R.le_of_eqv (R.mul_comm _ _)))

/-- `n1 (g_s(u)) ≤ 2 e^{σu − e^u}`. -/
theorem gu_norm (s : C) (u : R) : R.Le (n1 (gu s u)) (R.ofQ (qn 2) * R.exp (s.re * u + -R.exp u)) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv (R.exp_respects (RE.eqv [s.re, s.im, u, R.exp u]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by
      show Q.Eqv (v 0 * v 2 + -(v 1 * 0) + -v 3) (v 0 * v 2 + -v 3)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring))))

/-! ### Summability -/

theorem re_le_S {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) : R.Le s.re (R.ofQ (qn S)) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (re_le_n1 s) hS)

theorem two_rpow (n : Nat) : R.Eqv (R.exp (-(R.ofQ (qn 2) * R.lnat n))) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
  R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv [] (e1 := .const (qn 2)) (e2 := .add (.const 1) (.const (invSucc 0)))
    fun _ => show Q.Eqv (qn 2) (1 + invSucc 0) by decide) (R.eqv_refl _)))

theorem q10_eqv (Cr : R) : R.Eqv (Cr * R.ofQ (Q.abs (1 - 0)) + Cr * R.ofQ (Q.abs (1 - 0))) (R.ofQ (qn 2) * Cr) :=
  RE.eqv [Cr] (e1 := .add (.mul (.var 0) (.const (Q.abs (1 - 0)))) (.mul (.var 0) (.const (Q.abs (1 - 0)))))
    (e2 := .mul (.const (qn 2)) (.var 0)) fun v => by
      show Q.Eqv (v 0 * Q.abs (1 - 0) + v 0 * Q.abs (1 - 0)) (qn 2 * v 0)
      have ha : Q.Eqv (Q.abs (1 - 0)) 1 := by decide
      refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) ha) (Q.mul_respects (Q.eqv_refl' _) ha)) ?_
      generalize v 0 = x; pring

theorem qmul_c (a b : Nat) (x : R) : R.Eqv (R.ofQ (qn a) * (R.ofQ (qn b) * x)) (R.ofQ (qn (a * b)) * x) :=
  RE.eqv [x] (e1 := .mul (.const (qn a)) (.mul (.const (qn b)) (.var 0))) (e2 := .mul (.const (qn (a * b))) (.var 0)) fun v => by
    show Q.Eqv (qn a * (qn b * v 0)) (qn (a * b) * v 0)
    generalize v 0 = y; pring

/-- **The right half is summable**: `n1 (∫_n^{n+1}) ≤ 4 (S+2)! (n+1)^{−2}`. -/
theorem gR_bound {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) : DBound (gR s) (4 * fact (S + 2)) 0 := by
  intro n
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn (2 * fact (S + 2))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hr
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => ?_) (R.le_of_eqv (R.eqv_trans (q10_eqv _)
    (R.eqv_trans (qmul_c _ _ _) (R.mul_respects (R.ofQ_eqv (by generalize fact (S + 2) = F; pring)) (R.eqv_refl _)))))
  have hu0 : R.Le (R.ofQ (qn n)) (R.ofQ (qn n) + R.clampQ 0 1 τ) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r _))) (R.add_le_add (R.le_refl _) (clamp01_lo τ))
  have hu : R.Le (R.ofQ 0) (R.ofQ (qn n) + R.clampQ 0 1 τ) := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu0
  have hσ : R.Le (s.re + -R.ofQ (qn (S + 2))) (-R.ofQ (qn 2)) :=
    R.le_trans (R.add_le_add (re_le_S hS) (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn S)) (.neg (.const (qn (S + 2)))))
      (e2 := .neg (.const (qn 2))) fun _ => show Q.Eqv (qn S + -qn (S + 2)) (-qn 2) by pring))
  have he : R.Le ((s.re + -R.ofQ (qn (S + 2))) * (R.ofQ (qn n) + R.clampQ 0 1 τ)) (-(R.ofQ (qn 2) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_right_r hσ hu) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (qn n) + R.clampQ 0 1 τ]
      (e1 := .mul (.neg (.const (qn 2))) (.var 0)) (e2 := .neg (.mul (.const (qn 2)) (.var 0))) fun v => by
        show Q.Eqv (-qn 2 * v 0) (-(qn 2 * v 0))
        generalize v 0 = y; pring)) (R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
          (R.le_trans (R.lnat_le_natG n) hu0))))
  refine R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (gexp_bound _ _ (S + 2)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_trans (R.exp_le_exp he) (R.le_of_eqv (two_rpow n)))))) (R.le_of_eqv (qmul_c _ _ _)))

theorem inv_sq_rpow (n : Nat) : R.Eqv (R.ofQ (invSucc n * invSucc n)) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
  R.eqv_symm (R.eqv_trans (R.eqv_symm (two_rpow n)) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n]
    (e1 := .neg (.mul (.const (qn 2)) (.var 0))) (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by
      show Q.Eqv (-(qn 2 * v 0)) (-v 0 + -v 0)
      generalize v 0 = y; pring))
    (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_neg_lnat n) (R.exp_neg_lnat n)) (R.ofQ_mulE _ _)))))

theorem nat_sq_le (n : Nat) : (n + 1) * (n + 1) ≤ 2 + 2 * (n * n) :=
  match n with
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have e : 2 + 2 * ((m + 2) * (m + 2)) = (m + 2 + 1) * (m + 2 + 1) + (m * m + 2 * m + 1) := by nring
    rw [e]; exact Nat.le_add_right _ _

theorem nat_six_le (j : Nat) : 2 + 2 * (j + 1) * (j + 1) * 2 ≤ 6 * (j + 1) * (j + 1) := by
  have e : 6 * (j + 1) * (j + 1) = (2 + 2 * (j + 1) * (j + 1) * 2) + 2 * (j * j + 2 * j) := by nring
  rw [e]; exact Nat.le_add_right _ _

/-- `e^{−n/(j+1)} ≤ 6(j+1)² (n+1)^{−2}`. -/
theorem exp_neg_lin_le (j n : Nat) :
    R.Le (R.exp (-R.ofQ (invSucc j * qn n))) (R.ofQ (qn (6 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx : R.Le (R.ofQ 0) (R.ofQ (invSucc j * qn n)) := R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _))
  have he0 := R.exp_nonneg (-R.ofQ (invSucc j * qn n))
  have he1 : R.Le (R.exp (-R.ofQ (invSucc j * qn n))) (R.ofQ 1) :=
    R.le_trans (R.exp_le_exp (R.le_trans (R.neg_le_neg hx) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun _ => show Q.Eqv (-0) 0 by decide)))) (R.le_of_eqv R.exp_zero)
  generalize hX : R.ofQ (invSucc j * qn n) = X at hx he0 he1
  have hx2 : R.Le (X * X * R.exp (-X)) (R.ofQ (qn 2)) := by
    have hp := pw_le_fact_exp hx 2
    refine R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.mul (.const 1) (.var 0)) (.var 0)) fun v => by
        show Q.Eqv (v 0 * v 0) (1 * v 0 * v 0)
        generalize v 0 = y; pring)) hp) he0) (R.le_of_eqv ?_)
    refine R.eqv_trans (RE.eqv [R.exp X, R.exp (-X)] (e1 := .mul (.mul (.const (qn (fact 2))) (.var 0)) (.var 1))
      (e2 := .mul (.const (qn 2)) (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (qn 2 * v 0 * v 1) (qn 2 * (v 0 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg _)) (RE.eqv [] (e1 := .mul (.const (qn 2)) (.const 1)) (e2 := .const (qn 2))
        fun _ => show Q.Eqv (qn 2 * 1) (qn 2) by decide))
  have hq : Q.Le (qn ((n + 1) * (n + 1))) (2 + qn (2 * (j + 1) * (j + 1)) * ((invSucc j * qn n) * (invSucc j * qn n))) :=
    Q.le_trans (Q.ofZ_le (Z.ofNat_le (nat_sq_le n))) (Q.le_of_eqv (by pring))
  have hA : R.Le (R.exp (-X) * R.ofQ (qn ((n + 1) * (n + 1)))) (R.ofQ (qn (6 * (j + 1) * (j + 1)))) := by
    refine R.le_trans (R.mul_le_mul_left he0 (R.ofQ_le hq)) ?_
    have hsplit : R.Eqv (R.exp (-X) * R.ofQ (2 + qn (2 * (j + 1) * (j + 1)) * ((invSucc j * qn n) * (invSucc j * qn n))))
        (R.ofQ 2 * R.exp (-X) + R.ofQ (qn (2 * (j + 1) * (j + 1))) * (X * X * R.exp (-X))) := by
      rw [← hX]
      exact RE.eqv [R.exp (-R.ofQ (invSucc j * qn n))]
        (e1 := .mul (.var 0) (.const (2 + qn (2 * (j + 1) * (j + 1)) * ((invSucc j * qn n) * (invSucc j * qn n)))))
        (e2 := .add (.mul (.const 2) (.var 0)) (.mul (.const (qn (2 * (j + 1) * (j + 1))))
          (.mul (.mul (.const (invSucc j * qn n)) (.const (invSucc j * qn n))) (.var 0)))) fun v => by
          show Q.Eqv (v 0 * (2 + qn (2 * (j + 1) * (j + 1)) * ((invSucc j * qn n) * (invSucc j * qn n))))
            (2 * v 0 + qn (2 * (j + 1) * (j + 1)) * ((invSucc j * qn n) * (invSucc j * qn n) * v 0))
          generalize v 0 = y; generalize qn (2 * (j + 1) * (j + 1)) = c; generalize invSucc j * qn n = x; pring
    refine R.le_trans (R.le_of_eqv hsplit) (R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (by decide)) he1)
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hx2)) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (R.ofQ_mulE _ _) (R.ofQ_mulE _ _))
        R.ofQ_add)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv ?_) (Q.ofZ_le (Z.ofNat_le (nat_six_le j)))))))
    show Q.Eqv (2 * 1 + qn (2 * (j + 1) * (j + 1)) * qn 2) (qn (2 + 2 * (j + 1) * (j + 1) * 2))
    pring
  have hI : Q.Eqv (qn ((n + 1) * (n + 1)) * (invSucc n * invSucc n)) 1 := by pring
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (-X)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 * 1)
      generalize v 0 = y; pring) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (Q.eqv_symm' hI)))
      (RE.eqv [R.exp (-X)] (e1 := .mul (.var 0) (.const (qn ((n + 1) * (n + 1)) * (invSucc n * invSucc n))))
        (e2 := .mul (.mul (.var 0) (.const (qn ((n + 1) * (n + 1))))) (.const (invSucc n * invSucc n))) fun v => by
          show Q.Eqv (v 0 * (qn ((n + 1) * (n + 1)) * (invSucc n * invSucc n))) (v 0 * qn ((n + 1) * (n + 1)) * (invSucc n * invSucc n))
          generalize v 0 = y; generalize qn ((n + 1) * (n + 1)) = a; generalize invSucc n * invSucc n = b; pring))))
    (R.le_trans (R.mul_le_mul_right_r hA (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))))
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv (inv_sq_rpow n))))

/-- **The left half is summable**: `n1 (∫_{−n−1}^{−n}) ≤ 24(j+1)² (n+1)^{−2}` on `Re s ≥ 1/(j+1)`. -/
theorem gL_bound {j : Nat} {s : C} (hs : ZStrip j s) : DBound (gL s) (24 * (j + 1) * (j + 1)) 0 := by
  intro n
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn (12 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hr
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => ?_) (R.le_of_eqv (R.eqv_trans (q10_eqv _)
    (R.eqv_trans (qmul_c _ _ _) (R.mul_respects (R.ofQ_eqv (by pring)) (R.eqv_refl _)))))
  have hun : R.Le (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ) (-R.ofQ (qn n)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi τ)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.neg (.const (qn (n + 1)))) (.const 1))
      (e2 := .neg (.const (qn n))) fun _ => show Q.Eqv (-qn (n + 1) + 1) (-qn n) by pring))
  have hu0 : R.Le (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ) (R.ofQ 0) :=
    R.le_trans hun (R.le_trans (R.neg_le_neg (R.ofQ_le (Q.ofNat_nonneg n))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun _ => show Q.Eqv (-0) 0 by decide)))
  have hre : R.Le (s.re * (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ) + -R.exp (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ))
      (-R.ofQ (invSucc j * qn n)) := by
    have hδ : R.Le (R.ofQ 0) (s.re + -R.ofQ (invSucc j)) := R.sub_nonneg hs
    have hnu : R.Le (R.ofQ 0) (-(-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide)) (R.neg_le_neg hu0)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg _))) ?_
    generalize -R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ = u at hun hnu ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re, u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.const 0)))
      (e2 := .add (.mul (.const (invSucc j)) (.var 1)) (.neg (.mul (.add (.var 0) (.neg (.const (invSucc j)))) (.neg (.var 1))))) fun v => by
        show Q.Eqv (v 0 * v 1 + -0) (invSucc j * v 1 + -((v 0 + -invSucc j) * -v 1))
        generalize v 0 = a; generalize v 1 = b; generalize invSucc j = i; pring)) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg j)) hun) (R.neg_le_neg (R.mul_nonneg hδ hnu))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (qn n)))) (.neg (.const 0))) (e2 := .neg (.const (invSucc j * qn n)))
      fun _ => show Q.Eqv (invSucc j * -qn n + -0) (-(invSucc j * qn n)) by generalize invSucc j = i; pring
  refine R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_le_exp hre) (exp_neg_lin_le j n))) (R.le_of_eqv (R.eqv_trans (qmul_c _ _ _)
      (R.mul_respects (R.ofQ_eqv (by pring)) (R.eqv_refl _)))))

/-! ### `Γ` -/

/-- **The Gamma function** `Γ(s) = ∫_ℝ e^{su − e^u} du = ∫_0^∞ t^{s−1} e^{−t} dt` on `Re s ≥ 1/(j+1)`, `n1 s ≤ S`. -/
def Gam (j S : Nat) (s : C) (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) : C :=
  dLim (gR s) (gR_bound hS) + dLim (gL s) (gL_bound hs)

end C

end TDLean.PureReal

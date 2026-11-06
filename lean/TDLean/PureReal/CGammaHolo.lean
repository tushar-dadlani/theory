/-
  TDLean.PureReal.CGammaHolo -- **H32: `Γ` is holomorphic on `Re s ≥ 1/(j+1)`, `n1 s ≤ S`, with no axioms at all** (the parts
  of `TDLean.Constructive.CxGammaHolo` the RH chain uses).

  Each unit piece `∫_n^{n+1} e^{su − e^u} du` has derivative `∫ u e^{su − e^u} du`, with the second-order remainder
  `n1 (g_{s+h}(u) − g_s(u) − h u g_s(u)) ≤ n1 (g_s(u)) (n1 h |u|)² e^{n1 h |u|}` (`C.gu_rem_pt`). On the right `e^{−e^u}`
  absorbs everything (`C.gu_rem_right`); on the left a margin `n1 h ≤ 1/(2j+2)` keeps `e^{(Re s − n1 h) u}` decaying
  (`C.gu_rem_left`). Term-by-term differentiation (`C.series_hasDeriv`) concludes: **`C.Gam_hasDeriv`**, **`C.Gam_holo`**.

  Guards: `TDLean/Audit/PureRealWave70.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGammaRec

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `|x| = −x` for `x ≤ 0`. -/
theorem R.abs_of_nonposG {x : R} (hx : R.Le x (R.ofQ 0)) : R.Eqv (R.abs x) (-x) :=
  R.eqv_trans (R.eqv_symm (R.abs_neg_eqv x)) (R.abs_of_nonneg' (R.le_trans (R.le_of_eqv (R.eqv_symm R.neg_zero_eqv'))
    (R.neg_le_neg hx)))

namespace C

def shiftH_algL : CE := (.add (.mul (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 3)))
def shiftH_algR : CE := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.var 3))) (.mul (.var 1) (.var 2)))

theorem shiftH_alg (s h U E : C) : Eqv (((s + h) * U) + (-E)) (((s * U) + (-E)) + (h * U)) := by
  have e : Eqv (shiftH_algL.toC [s, h, U, E]) (shiftH_algR.toC [s, h, U, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def remG_algL : CE := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.mul (.var 2) (.var 0)) (.var 3))))
def remG_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.add (.ofQ 1) (.mul (.var 3) (.var 2))))))

theorem remG_alg (G X U h : C) : Eqv (((G * X) + (-G)) + (-(((U * G) * h)))) (G * (X + (-(((ofR (R.ofQ 1)) + (h * U)))))) := by
  have e : Eqv (remG_algL.toC [G, X, U, h]) (remG_algR.toC [G, X, U, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rem3_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))
def rem3_algR : CE := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 3) (.var 2))))

theorem rem3_alg (A B Cc h : C) : Eqv ((A + (-B)) + (-((Cc * h)))) ((A + (-B)) + (-((h * Cc)))) := by
  have e : Eqv (rem3_algL.toC [A, B, Cc, h]) (rem3_algR.toC [A, B, Cc, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dlsub_algL : CE := (.var 1)
def dlsub_algR : CE := (.add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))

theorem dlsub_alg (D L : C) : Eqv L (D + (-((D + (-L))))) := by
  have e : Eqv (dlsub_algL.toC [D, L]) (dlsub_algR.toC [D, L]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### Real estimates -/

theorem sq_le_two_exp {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (x * x) (R.ofQ (qn 2) * R.exp x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.mul (.const 1) (.var 0)) (.var 0)) fun v => by
    show Q.Eqv (v 0 * v 0) (1 * v 0 * v 0)
    generalize v 0 = y; pring)) (pw_le_fact_exp hx 2)

/-- `x² e^{−x} ≤ 2` for `x ≥ 0`. -/
theorem sqexp_le {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (x * x * R.exp (-x)) (R.ofQ (qn 2)) := by
  refine R.le_trans (R.mul_le_mul_right_r (sq_le_two_exp hx) (R.exp_nonneg _)) (R.le_of_eqv ?_)
  refine R.eqv_trans (RE.eqv [R.exp x, R.exp (-x)] (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.var 1))
    (e2 := .mul (.const (qn 2)) (.mul (.var 0) (.var 1))) fun v => by
      show Q.Eqv (qn 2 * v 0 * v 1) (qn 2 * (v 0 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg _)) (RE.eqv [] (e1 := .mul (.const (qn 2)) (.const 1)) (e2 := .const (qn 2))
      fun _ => show Q.Eqv (qn 2 * 1) (qn 2) by decide))

/-- **Right decay**: `e^{(σ+p)u − e^u} ≤ (S+4)! (n+1)^{−2}` for `σ ≤ S`, `p ≤ 2`, `u ≥ n`. -/
theorem rexp_right {S n p : Nat} (hp : p ≤ 2) {σ u : R} (hσ : R.Le σ (R.ofQ (qn S))) (hu : R.Le (R.ofQ (qn n)) u) :
    R.Le (R.exp ((σ + R.ofQ (qn p)) * u + -R.exp u)) (R.ofQ (qn (fact (S + 4))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have hσ' : R.Le ((σ + R.ofQ (qn p)) + -R.ofQ (qn (S + 4))) (-R.ofQ (qn 2)) :=
    R.le_trans (R.add_le_add (R.add_le_add hσ (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hp)))) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (qn S)) (.const (qn 2))) (.neg (.const (qn (S + 4))))) (e2 := .neg (.const (qn 2)))
        fun _ => show Q.Eqv (qn S + qn 2 + -qn (S + 4)) (-qn 2) by pring))
  have he : R.Le (((σ + R.ofQ (qn p)) + -R.ofQ (qn (S + 4))) * u) (-(R.ofQ (qn 2) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_right_r hσ' hu0) (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .mul (.neg (.const (qn 2))) (.var 0))
      (e2 := .neg (.mul (.const (qn 2)) (.var 0))) fun v => by
        show Q.Eqv (-qn 2 * v 0) (-(qn 2 * v 0))
        generalize v 0 = y; pring))
      (R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans (R.lnat_le_natG n) hu))))
  exact R.le_trans (gexp_bound _ _ (S + 4)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_mono he) (R.le_of_eqv (two_rpow n))))

/-- The left constant `12 (4j+4)⁴`. -/
abbrev gKL (j : Nat) : Nat := 2 * ((4 * j + 4) * (4 * j + 4)) * (6 * (4 * j + 3 + 1) * (4 * j + 3 + 1))

theorem inv2_eqv (j : Nat) : Q.Eqv (invSucc (2 * j + 1)) (invSucc (4 * j + 3) + invSucc (4 * j + 3)) := by pring

theorem inv4_eqv (j : Nat) : Q.Eqv (qn (4 * j + 4) * invSucc (4 * j + 3)) 1 := by pring

theorem rr_err (K F : Nat) (a x : R) :
    R.Eqv ((a * a * R.ofQ (qn K)) * (R.ofQ (qn F) * x)) ((a * a * R.ofQ (qn (K * F))) * x) :=
  RE.eqv [a, x] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn K))) (.mul (.const (qn F)) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn (K * F)))) (.var 1)) fun v => by
      show Q.Eqv (v 0 * v 0 * qn K * (qn F * v 1)) (v 0 * v 0 * qn (K * F) * v 1)
      generalize v 0 = y; generalize v 1 = z; pring

theorem rl_err (X Y : Nat) (z : R) :
    R.Eqv ((R.ofQ (qn X) * R.ofQ (qn 2)) * (R.ofQ (qn Y) * z)) (R.ofQ (qn (2 * X * Y)) * z) :=
  RE.eqv [z] (e1 := .mul (.mul (.const (qn X)) (.const (qn 2))) (.mul (.const (qn Y)) (.var 0))) (e2 := .mul (.const (qn (2 * X * Y))) (.var 0))
    fun v => by
      show Q.Eqv (qn X * qn 2 * (qn Y * v 0)) (qn (2 * X * Y) * v 0)
      generalize v 0 = y; pring

theorem rl_mid (m : Nat) (a b : R) :
    R.Eqv (R.ofQ (qn m) * a * (R.ofQ (qn m) * a) * (b * b)) (R.ofQ (qn (m * m)) * (a * a * b) * b) :=
  RE.eqv [a, b] (e1 := .mul (.mul (.mul (.const (qn m)) (.var 0)) (.mul (.const (qn m)) (.var 0))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.const (qn (m * m))) (.mul (.mul (.var 0) (.var 0)) (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (qn m * v 0 * (qn m * v 0) * (v 1 * v 1)) (qn (m * m) * (v 0 * v 0 * v 1) * v 1)
      generalize v 0 = y; generalize v 1 = z; pring

theorem gdl_err (A K : Nat) (z : R) :
    R.Eqv (R.ofQ (qn 2) * (R.ofQ (qn A) * z + R.ofQ (qn K) * z)) (R.ofQ (qn (2 * (A + K))) * z) :=
  RE.eqv [z] (e1 := .mul (.const (qn 2)) (.add (.mul (.const (qn A)) (.var 0)) (.mul (.const (qn K)) (.var 0))))
    (e2 := .mul (.const (qn (2 * (A + K)))) (.var 0)) fun v => by
      show Q.Eqv (qn 2 * (qn A * v 0 + qn K * v 0)) (qn (2 * (A + K)) * v 0)
      generalize v 0 = y; pring

/-- **Left decay**: `x² e^{−dx} ≤ 12(4j+4)⁴ (n+1)^{−2}` for `d ≥ 1/(2j+2)`, `x ≥ n`. -/
theorem rexp_left {j n : Nat} {d x : R} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) d) (hx : R.Le (R.ofQ (qn n)) x) :
    R.Le (x * x * R.exp (-(d * x))) (R.ofQ (qn (gKL j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hx
  have hc0 : Q.Le 0 (invSucc (4 * j + 3)) := Q.invSucc_nonneg _
  generalize hy : R.ofQ (invSucc (4 * j + 3)) * x = y
  have hy0 : R.Le (R.ofQ 0) y := hy ▸ R.mul_nonneg (R.ofQ_le hc0) hx0
  have h1 : R.Le (-(d * x)) (-(y + y)) := by
    refine R.neg_le_neg (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_right_r hd hx0))
    rw [← hy]
    exact R.eqv_trans (RE.eqv [x] (e1 := .add (.mul (.const (invSucc (4 * j + 3))) (.var 0)) (.mul (.const (invSucc (4 * j + 3))) (.var 0)))
      (e2 := .mul (.const (invSucc (4 * j + 3) + invSucc (4 * j + 3))) (.var 0)) fun v => by
        show Q.Eqv (invSucc (4 * j + 3) * v 0 + invSucc (4 * j + 3) * v 0) ((invSucc (4 * j + 3) + invSucc (4 * j + 3)) * v 0)
        generalize v 0 = z; generalize invSucc (4 * j + 3) = i; pring)
      (R.mul_respects (R.ofQ_eqv (Q.eqv_symm' (inv2_eqv j))) (R.eqv_refl _))
  have hsplit : R.Eqv (R.exp (-(y + y))) (R.exp (-y) * R.exp (-y)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [y] (e1 := .neg (.add (.var 0) (.var 0))) (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by
      show Q.Eqv (-(v 0 + v 0)) (-v 0 + -v 0)
      generalize v 0 = z; pring)) (R.exp_add _ _)
  have hxy : R.Eqv x (R.ofQ (qn (4 * j + 4)) * y) := by
    rw [← hy]
    exact R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by
        show Q.Eqv (v 0) (1 * v 0)
        generalize v 0 = z; pring)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv (Q.eqv_symm' (inv4_eqv j))) (R.eqv_refl _))
        (RE.eqv [x] (e1 := .mul (.const (qn (4 * j + 4) * invSucc (4 * j + 3))) (.var 0))
          (e2 := .mul (.const (qn (4 * j + 4))) (.mul (.const (invSucc (4 * j + 3))) (.var 0))) fun v => by
            show Q.Eqv (qn (4 * j + 4) * invSucc (4 * j + 3) * v 0) (qn (4 * j + 4) * (invSucc (4 * j + 3) * v 0))
            generalize v 0 = z; generalize qn (4 * j + 4) = a; generalize invSucc (4 * j + 3) = i; pring))
  have he0 := R.exp_nonneg (-y)
  have hy2 := sqexp_le hy0
  have hyn : R.Le (R.exp (-y)) (R.exp (-R.ofQ (invSucc (4 * j + 3) * qn n))) := by
    refine R.exp_mono (R.neg_le_neg ?_)
    rw [← hy]
    exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.mul_le_mul_left (R.ofQ_le hc0) hx)
  have hlin := R.le_trans hyn (exp_neg_lin_le (4 * j + 3) n)
  refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg hx0 hx0) (R.exp_mono h1)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.mul_respects hxy hxy) hsplit)
    (rl_mid (4 * j + 4) y (R.exp (-y))))) ?_
  refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hy2) he0)
    (R.le_trans (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) hlin) (R.le_of_eqv ?_))
  exact rl_err ((4 * j + 4) * (4 * j + 4)) (6 * (4 * j + 3 + 1) * (4 * j + 3 + 1)) _

/-! ### The pointwise remainder -/

/-- The derivative integrand `u e^{su − e^u}`. -/
abbrev gd (s : C) (u : R) : C := ofR u * gu s u

theorem gu_shift (s h : C) (u : R) : Eqv (gu (s + h) u) (gu s u * cexp (h * ofR u)) :=
  eqv_trans (cexp_respects (shiftH_alg _ _ _ _)) (cexp_add _ _)

/-- **`n1 (g_{s+h}(u) − g_s(u) − h u g_s(u)) ≤ 2 e^{σu − e^u} (n1 h |u|)² e^{n1 h |u|}`**. -/
theorem gu_rem_pt (s h : C) (u : R) :
    R.Le (n1 (gu (s + h) u + -gu s u + -(gd s u * h)))
      ((R.ofQ (qn 2) * R.exp (s.re * u + -R.exp u)) * (n1 h * R.abs u * (n1 h * R.abs u) * R.exp (n1 h * R.abs u))) := by
  have hw : R.Le (n1 (h * ofR u)) (n1 h * R.abs u) :=
    R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) (R.le_of_eqv (n1_ofR u)))
  have hw0 := n1_nonneg (h * ofR u)
  have hr : R.Le (n1 (cexp (h * ofR u) + -(ofR (R.ofQ 1) + h * ofR u))) (n1 h * R.abs u * (n1 h * R.abs u) * R.exp (n1 h * R.abs u)) :=
    R.le_trans (exp_rem_sharp _) (rmul_le2 (rmul_le2 hw hw (R.le_trans hw0 hw) hw0)
      (R.exp_mono hw) (R.mul_nonneg (R.le_trans hw0 hw) (R.le_trans hw0 hw)) (R.exp_nonneg _))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (gu_shift s h u) (eqv_refl _)) (eqv_refl _))) ?_
  exact R.le_of_eqv_of_le (n1_respects (remG_alg _ _ _ _)) (R.le_trans (n1_mul_le _ _)
    (rmul_le2 (gu_norm s u) hr (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)) (n1_nonneg _)))

/-- **Right pieces**: the remainder is `≤ 4 (S+4)! (n1 h)² (n+1)^{−2}` for `u ≥ n`, `n1 h ≤ 1`. -/
theorem gu_rem_right {S n : Nat} {s h : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (hh : R.Le (n1 h) (R.ofQ 1)) {u : R}
    (hu : R.Le (R.ofQ (qn n)) u) :
    R.Le (n1 (gu (s + h) u + -gu s u + -(gd s u * h)))
      ((n1 h * n1 h * R.ofQ (qn (4 * fact (S + 4)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hU0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have ha0 := n1_nonneg h
  have hab : R.Eqv (R.abs u) u := R.abs_of_nonneg' hU0
  have heU := R.exp_nonneg u
  have hE0 := R.exp_nonneg (s.re * u + -R.exp u)
  have haa := R.mul_nonneg ha0 ha0
  refine R.le_trans (gu_rem_pt s h u) ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects
    (R.mul_respects (R.eqv_refl _) hab) (R.mul_respects (R.eqv_refl _) hab)) (R.exp_respects (R.mul_respects (R.eqv_refl _) hab)))) ?_
  have h2 : R.Le (R.exp (n1 h * u)) (R.exp u) :=
    R.exp_mono (R.le_trans (R.mul_le_mul_right_r hh hU0) (R.le_of_eqv (RE.eqv [u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (1 * v 0) (v 0)
      generalize v 0 = z; pring)))
  have h3 : R.Le (n1 h * u * (n1 h * u) * R.exp (n1 h * u)) (n1 h * n1 h * (R.ofQ (qn 2) * R.exp u) * R.exp u) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (RE.eqv [n1 h, u] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by
        show Q.Eqv (v 0 * v 1 * (v 0 * v 1)) (v 0 * v 0 * (v 1 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring) (R.eqv_refl _)))
      (rmul_le2 (R.mul_le_mul_left haa (sq_le_two_exp hU0)) h2 (R.mul_nonneg haa (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) heU))
        (R.exp_nonneg _))
  refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hE0) h3) ?_
  have e5 : R.Eqv (R.exp u * R.exp u * R.exp (s.re * u + -R.exp u)) (R.exp ((s.re + R.ofQ (qn 2)) * u + -R.exp u)) :=
    R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [s.re, u, R.exp u]
      (e1 := .add (.mul (.add (.var 0) (.const (qn 2))) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 1) (.var 1)) (.add (.mul (.var 0) (.var 1)) (.neg (.var 2)))) fun v => by
        show Q.Eqv ((v 0 + qn 2) * v 1 + -v 2) (v 1 + v 1 + (v 0 * v 1 + -v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))))
  have hb := rexp_right (S := S) (n := n) (p := 2) (Nat.le_refl 2) (re_le_S hS) hu
  refine R.le_trans (R.le_of_eqv (RE.eqv [n1 h, R.exp u, R.exp (s.re * u + -R.exp u)]
    (e1 := .mul (.mul (.const (qn 2)) (.var 2)) (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.const (qn 2)) (.var 1))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn 4))) (.mul (.mul (.var 1) (.var 1)) (.var 2))) fun v => by
      show Q.Eqv (qn 2 * v 2 * (v 0 * v 0 * (qn 2 * v 1) * v 1)) (v 0 * v 0 * qn 4 * (v 1 * v 1 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) ?_
  refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg haa (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_trans (R.le_of_eqv e5) hb)) (R.le_of_eqv ?_)
  exact rr_err 4 (fact (S + 4)) _ _

theorem neg_qn_le_zero (n : Nat) : R.Le (-R.ofQ (qn n)) (R.ofQ 0) :=
  R.le_trans (R.neg_le_neg (R.ofQ_le (Q.ofNat_nonneg n))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    fun _ => show Q.Eqv (-0) 0 by decide))

theorem qn_le_neg {n : Nat} {u : R} (hu : R.Le u (-R.ofQ (qn n))) : R.Le (R.ofQ (qn n)) (-u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn n)) (e2 := .neg (.neg (.const (qn n))))
    fun _ => show Q.Eqv (qn n) (-(-qn n)) by pring)) (R.neg_le_neg hu)

theorem exp_left_le (s : C) (u : R) : R.Le (R.exp (s.re * u + -R.exp u)) (R.exp (-(s.re * -u))) :=
  R.exp_mono (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg u)))
    (R.le_of_eqv (RE.eqv [s.re, u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.const 0))) (e2 := .neg (.mul (.var 0) (.neg (.var 1))))
      fun v => by
        show Q.Eqv (v 0 * v 1 + -0) (-(v 0 * -v 1))
        generalize v 0 = a; generalize v 1 = b; pring)))

/-- **Left pieces**: the remainder is `≤ 2 K_L (n1 h)² (n+1)^{−2}` for `u ≤ −n`, on `Re s ≥ 1/(j+1)` with the margin
  `n1 h ≤ 1/(2j+2)`. -/
theorem gu_rem_left {j n : Nat} {s h : C} (hs : ZStrip j s) (hh : R.Le (n1 h) (R.ofQ (invSucc (2 * j + 1)))) {u : R}
    (hu : R.Le u (-R.ofQ (qn n))) :
    R.Le (n1 (gu (s + h) u + -gu s u + -(gd s u * h)))
      ((n1 h * n1 h * R.ofQ (qn (2 * gKL j))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx := qn_le_neg hu
  have hx0 : R.Le (R.ofQ 0) (-u) := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hx
  have hab := R.abs_of_nonposG (R.le_trans hu (neg_qn_le_zero n))
  have ha0 := n1_nonneg h
  have haa := R.mul_nonneg ha0 ha0
  have hE := exp_left_le s u
  have hd : R.Le (R.ofQ (invSucc (2 * j + 1))) (s.re + -n1 h) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1)))
      (e2 := .add (.add (.const (invSucc (2 * j + 1))) (.const (invSucc (2 * j + 1)))) (.neg (.const (invSucc (2 * j + 1))))) fun _ => by
        show Q.Eqv (invSucc (2 * j + 1)) (invSucc (2 * j + 1) + invSucc (2 * j + 1) + -invSucc (2 * j + 1))
        generalize invSucc (2 * j + 1) = i; pring))
      (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * j + 1))) (.const (invSucc (2 * j + 1))))
        (e2 := .const (invSucc j)) fun _ => show Q.Eqv (invSucc (2 * j + 1) + invSucc (2 * j + 1)) (invSucc j) by pring)) hs) (R.neg_le_neg hh))
  refine R.le_trans (gu_rem_pt s h u) ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects
    (R.mul_respects (R.eqv_refl _) hab) (R.mul_respects (R.eqv_refl _) hab)) (R.exp_respects (R.mul_respects (R.eqv_refl _) hab)))) ?_
  generalize R.exp (s.re * u + -R.exp u) = E at hE ⊢
  generalize -u = x at hx hx0 hE ⊢
  have hT : R.Le (R.ofQ 0) (n1 h * x * (n1 h * x) * R.exp (n1 h * x)) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_nonneg ha0 hx0) (R.mul_nonneg ha0 hx0)) (R.exp_nonneg _)
  refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hE) hT) ?_
  have ee : R.Eqv (R.exp (-(s.re * x)) * R.exp (n1 h * x)) (R.exp (-((s.re + -n1 h) * x))) :=
    R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [s.re, n1 h, x] (e1 := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)))
      (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.mul (.var 1) (.var 2))) fun v => by
        show Q.Eqv (-((v 0 + -v 1) * v 2)) (-(v 0 * v 2) + v 1 * v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (R.exp_add _ _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [n1 h, x, R.exp (-(s.re * x)), R.exp (n1 h * x)]
    (e1 := .mul (.mul (.const (qn 2)) (.var 2)) (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn 2))) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 3)))) fun v => by
      show Q.Eqv (qn 2 * v 2 * (v 0 * v 1 * (v 0 * v 1) * v 3)) (v 0 * v 0 * qn 2 * (v 1 * v 1 * (v 2 * v 3)))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ee)))) ?_
  refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg haa (R.ofQ_le (Q.ofNat_nonneg _))) (rexp_left hd hx)) (R.le_of_eqv ?_)
  exact rr_err 2 (gKL j) _ _

/-! ### The derivative integrand -/

theorem gd_norm (s : C) (u : R) : R.Le (n1 (gd s u)) (R.abs u * (R.ofQ (qn 2) * R.exp (s.re * u + -R.exp u))) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv (n1_ofR u)) (n1_nonneg _))
    (R.mul_le_mul_left (R.abs_nonneg _) (gu_norm s u)))

/-- `n1 (u e^{su − e^u}) ≤ 2 (S+4)! (n+1)^{−2}` for `u ≥ n`. -/
theorem gd_right {S n : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) {u : R} (hu : R.Le (R.ofQ (qn n)) u) :
    R.Le (n1 (gd s u)) (R.ofQ (qn (2 * fact (S + 4))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hU0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have hE0 := R.exp_nonneg (s.re * u + -R.exp u)
  have hue : R.Le u (R.exp u) := R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by
      show Q.Eqv (v 0) (1 * v 0)
      generalize v 0 = y; pring)) (R.le_trans (pw_le_fact_exp hU0 1) (R.le_of_eqv (RE.eqv [R.exp u] (e1 := .mul (.const (qn 1)) (.var 0))
        (e2 := .var 0) fun v => by
          show Q.Eqv (qn 1 * v 0) (v 0)
          generalize v 0 = y; pring)))
  refine R.le_trans (gd_norm s u) (R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.le_of_eqv (R.abs_of_nonneg' hU0)) hue)
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hE0)) ?_)
  have e5 : R.Eqv (R.exp u * (R.ofQ (qn 2) * R.exp (s.re * u + -R.exp u))) (R.ofQ (qn 2) * R.exp ((s.re + R.ofQ (qn 1)) * u + -R.exp u)) :=
    R.eqv_trans (RE.eqv [R.exp u, R.exp (s.re * u + -R.exp u)] (e1 := .mul (.var 0) (.mul (.const (qn 2)) (.var 1)))
      (e2 := .mul (.const (qn 2)) (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (v 0 * (qn 2 * v 1)) (qn 2 * (v 0 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [s.re, u, R.exp u]
          (e1 := .add (.mul (.add (.var 0) (.const (qn 1))) (.var 1)) (.neg (.var 2)))
          (e2 := .add (.var 1) (.add (.mul (.var 0) (.var 1)) (.neg (.var 2)))) fun v => by
            show Q.Eqv ((v 0 + qn 1) * v 1 + -v 2) (v 1 + (v 0 * v 1 + -v 2))
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (R.exp_add _ _))))
  refine R.le_trans (R.le_of_eqv e5) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (rexp_right (p := 1) (Nat.le_succ 1) (re_le_S hS) hu)) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (qn 2)) (.mul (.const (qn (fact (S + 4)))) (.var 0))) (e2 := .mul (.const (qn (2 * fact (S + 4)))) (.var 0)) fun v => by
      show Q.Eqv (qn 2 * (qn (fact (S + 4)) * v 0)) (qn (2 * fact (S + 4)) * v 0)
      generalize v 0 = x; generalize fact (S + 4) = F; pring

/-- `x ≤ 1 + x²`. -/
theorem le_one_add_sq (x : R) : R.Le x (R.ofQ 1 + x * x) := by
  have hc : R.Le (R.ofQ 0) ((x + -R.ofQ (invSucc 1)) * (x + -R.ofQ (invSucc 1)) + R.ofQ (1 + -(invSucc 1 * invSucc 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide))
      (R.add_le_add (R.sq_nonneg _) (R.ofQ_le (by decide)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
    show Q.Eqv (v 0) (v 0 + 0)
    generalize v 0 = a; pring)) (R.le_trans (R.add_le_add (R.le_refl x) hc) (R.le_of_eqv ?_))
  exact RE.eqv [x] (e1 := .add (.var 0) (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.add (.var 0) (.neg (.const (invSucc 1)))))
      (.const (1 + -(invSucc 1 * invSucc 1)))))
    (e2 := .add (.const 1) (.mul (.var 0) (.var 0))) fun v => by
      show Q.Eqv (v 0 + ((v 0 + -invSucc 1) * (v 0 + -invSucc 1) + (1 + -(invSucc 1 * invSucc 1)))) (1 + v 0 * v 0)
      generalize v 0 = a; pring

/-- The left derivative constant. -/
abbrev gKD (j : Nat) : Nat := 2 * (6 * (j + 1) * (j + 1) + gKL j)

/-- `n1 (u e^{su − e^u}) ≤ K (n+1)^{−2}` for `u ≤ −n` on `Re s ≥ 1/(j+1)`. -/
theorem gd_left {j n : Nat} {s : C} (hs : ZStrip j s) {u : R} (hu : R.Le u (-R.ofQ (qn n))) :
    R.Le (n1 (gd s u)) (R.ofQ (qn (gKD j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx := qn_le_neg hu
  have hx0 : R.Le (R.ofQ 0) (-u) := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hx
  have hu0 : R.Le u (R.ofQ 0) := R.le_trans hu (neg_qn_le_zero n)
  have hE := exp_left_le s u
  have hd : R.Le (R.ofQ (invSucc (2 * j + 1))) s.re := R.le_trans (R.ofQ_le (Q.invSucc_anti (Nat.le_trans (Nat.le_add_left j j)
    (Nat.le_trans (Nat.le_of_eq (Nat.two_mul j).symm) (Nat.le_succ _))))) hs
  refine R.le_trans (gd_norm s u) (R.le_of_eqv_of_le (R.mul_respects (R.abs_of_nonposG hu0) (R.eqv_refl _)) ?_)
  have hE0 := R.exp_nonneg (s.re * u + -R.exp u)
  generalize R.exp (s.re * u + -R.exp u) = E at hE hE0 ⊢
  generalize -u = x at hx hx0 hE ⊢
  have hlin : R.Le (R.exp (-(s.re * x))) (R.ofQ (qn (6 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.le_trans (R.exp_mono (R.neg_le_neg (R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
      (rmul_le2 hs hx (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hs) (R.ofQ_le (Q.ofNat_nonneg _)))))) (exp_neg_lin_le j n)
  have hsq := rexp_left hd hx
  refine R.le_trans (R.mul_le_mul_right_r (le_one_add_sq x) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hE0)) ?_
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + x * x) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    fun _ => show Q.Eqv 0 (0 + 0) by decide)) (R.add_le_add (R.ofQ_le (by decide)) (R.mul_nonneg hx0 hx0))
  refine R.le_trans (R.mul_le_mul_left h1x (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hE)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [x, R.exp (-(s.re * x))]
    (e1 := .mul (.add (.const 1) (.mul (.var 0) (.var 0))) (.mul (.const (qn 2)) (.var 1)))
    (e2 := .mul (.const (qn 2)) (.add (.var 1) (.mul (.mul (.var 0) (.var 0)) (.var 1)))) fun v => by
      show Q.Eqv ((1 + v 0 * v 0) * (qn 2 * v 1)) (qn 2 * (v 1 + v 0 * v 0 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring)) ?_
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.add_le_add hlin hsq)) (R.le_of_eqv ?_)
  exact gdl_err (6 * (j + 1) * (j + 1)) (gKL j) _

/-! ### The derivative pieces -/

theorem ofR_uc (a : R) : UC01 (fun τ => ofR (a + R.clampQ 0 1 τ)) (fun k => k) := by
  intro k x y _ _ h
  exact R.le_trans (norm_ofR_sub _ _) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, R.clampQ 0 1 x, R.clampQ 0 1 y]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
      show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
      generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring))) (R.le_trans (R.clampQ_lip _ _ x y) h))

/-- The sup bound of `g_s` on a piece. -/
abbrev gB (s : C) (A : Nat) : Nat := 2 * eB (cxM s * A + eB A)

theorem gu_piece_bd (s : C) {a : R} {A : Nat} (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (qn A))) (τ : R) :
    R.Le (n1 (gu s (a + R.clampQ 0 1 τ))) (R.ofQ (qn (gB s A))) :=
  norm_exp_ball (bd_add (bd_mul (n1_le_cxM s) (R.le_of_eqv_of_le (n1_ofR _) (ha τ))) (bd_neg (rexp_le_eB (ha τ))))

/-- Uniform continuity of `τ ↦ (a+τ) g_s(a+τ)`. -/
theorem phd_uc (s : C) (a : R) {A : Nat} (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (qn A))) :
    UCI (fun τ => gd s (a + R.clampQ 0 1 τ)) 1 (fun k => gB s A * (2 * k + 1 + 1) + Lg (cxM s) A * (A * (2 * k + 1 + 1) + 1)) :=
  by
    have h := uc_mul (B1 := A) (B2 := gB s A) (ofR_uc a) (phi_uc s a ha) (fun t _ => R.le_of_eqv_of_le (n1_ofR _) (ha t))
      (fun t _ => gu_piece_bd s ha t)
    exact h

/-- **`∫_n^{n+1} u e^{su − e^u} du`.** -/
def gRd (s : C) (n : Nat) : C := intI (fun τ => gd s (R.ofQ (qn n) + R.clampQ 0 1 τ)) (phd_uc s _ (argR_abs n)) q_abs0 q_abs1

/-- **`∫_{−n−1}^{−n} u e^{su − e^u} du`.** -/
def gLd (s : C) (n : Nat) : C := intI (fun τ => gd s (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ)) (phd_uc s _ (argL_abs n)) q_abs0 q_abs1

theorem argR_ge (n : Nat) (τ : R) : R.Le (R.ofQ (qn n)) (R.ofQ (qn n) + R.clampQ 0 1 τ) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r _))) (R.add_le_add (R.le_refl _) (clamp01_lo τ))

theorem argL_le (n : Nat) (τ : R) : R.Le (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ) (-R.ofQ (qn n)) :=
  R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi τ)) (R.le_of_eqv (negmq_succ_eqv n))

theorem two_C_eqv (K : Nat) (x : R) : R.Eqv (R.ofQ (qn 2) * (R.ofQ (qn K) * x)) (R.ofQ (qn (2 * K)) * x) := qmul_c 2 K x

theorem gRd_bound {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) : DBound (gRd s) (2 * (2 * fact (S + 4))) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn (2 * fact (S + 4))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => gd_right hS (argR_ge n τ)) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem gLd_bound {j : Nat} {s : C} (hs : ZStrip j s) : DBound (gLd s) (2 * gKD j) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn (gKD j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => gd_left hs (argL_le n τ)) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

/-! ### The remainder of a piece -/

/-- `n1 (∫ (g_{s+h} − g_s − h u g_s)) ≤ 2C` from the pointwise bound `C`. -/
theorem piece_rem (s h : C) (a : R) {A : Nat} (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (qn A))) {Cr : R}
    (hC : R.Le (R.ofQ 0) Cr)
    (hpt : ∀ τ, R.Le (n1 (gu (s + h) (a + R.clampQ 0 1 τ) + -gu s (a + R.clampQ 0 1 τ) + -(gd s (a + R.clampQ 0 1 τ) * h))) Cr) :
    R.Le (n1 (intI (fun τ => gu (s + h) (a + R.clampQ 0 1 τ)) (phi_uc (s + h) a ha) q_abs0 q_abs1 +
        -intI (fun τ => gu s (a + R.clampQ 0 1 τ)) (phi_uc s a ha) q_abs0 q_abs1 +
        -(intI (fun τ => gd s (a + R.clampQ 0 1 τ)) (phd_uc s a ha) q_abs0 q_abs1 * h)))
      (R.ofQ (qn 2) * Cr) := by
  have u1 := phi_uc (s + h) a ha
  have u2 := phi_uc s a ha
  have u3 := phd_uc s a ha
  have n2 := uci_neg u2
  have c3 := uci_cmul h u3
  have n3 := uci_neg c3
  have A12 := uci_add u1 n2
  have T := uci_add A12 n3
  have e1 := intI_add A12 n3 T q_abs0 q_abs1
  have e2 := intI_add u1 n2 A12 q_abs0 q_abs1
  have e3 := intI_neg u2 n2 q_abs0 q_abs1
  have e4 := intI_neg c3 n3 q_abs0 q_abs1
  have e5 := intI_cmul h u3 c3 q_abs0 q_abs1
  have hb := intI_bound_R T q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le (n1_respects (eqv_symm (rem3_alg _ _ _ _))) (hpt τ)
  refine R.le_of_eqv_of_le (n1_respects (rem3_alg _ _ _ _)) ?_
  refine R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2 (add_respects (eqv_refl _) e3))
    (eqv_trans e4 (neg_respects e5)))))) ?_
  exact R.le_trans hb (R.le_of_eqv (q10_eqv _))

/-! ### `Γ` is holomorphic -/

/-- The domain `Re s ≥ 1/(j+1)`, `n1 s ≤ S`. -/
abbrev GD (j S : Nat) (s : C) : Prop := ZStrip j s ∧ R.Le (n1 s) (R.ofQ (qn S))

theorem two_C' (K : Nat) (a x : R) : R.Eqv (R.ofQ (qn 2) * ((a * a * R.ofQ (qn K)) * x)) ((a * a * R.ofQ (qn (2 * K))) * x) :=
  RE.eqv [a, x] (e1 := .mul (.const (qn 2)) (.mul (.mul (.mul (.var 0) (.var 0)) (.const (qn K))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn (2 * K)))) (.var 1)) fun v => by
      show Q.Eqv (qn 2 * (v 0 * v 0 * qn K * v 1)) (v 0 * v 0 * qn (2 * K) * v 1)
      generalize v 0 = y; generalize v 1 = z; pring

theorem hremR (j S : Nat) : ∀ n s h, GD j S s → GD j S (s + h) → R.Le (n1 h) (R.ofQ (invSucc 0)) →
    R.Le (n1 (gR (s + h) n + -gR s n + -(gRd s n * h)))
      ((n1 h * n1 h * R.ofQ (qn (2 * (4 * fact (S + 4))))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := fun n s h hd _ hh => by
  have hC : R.Le (R.ofQ 0) ((n1 h * n1 h * R.ofQ (qn (4 * fact (S + 4)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (n1_nonneg _) (n1_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) (R.rpow_nonneg _ n)
  exact R.le_trans (piece_rem s h _ (argR_abs n) hC fun τ => gu_rem_right hd.2 (R.le_trans hh (R.ofQ_le (Q.invSucc_le_one 0))) (argR_ge n τ))
    (R.le_of_eqv (two_C' _ _ _))

theorem hremL (j S : Nat) : ∀ n s h, GD j S s → GD j S (s + h) → R.Le (n1 h) (R.ofQ (invSucc (2 * j + 1))) →
    R.Le (n1 (gL (s + h) n + -gL s n + -(gLd s n * h)))
      ((n1 h * n1 h * R.ofQ (qn (2 * (2 * gKL j)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := fun n s h hd _ hh => by
  have hC : R.Le (R.ofQ 0) ((n1 h * n1 h * R.ofQ (qn (2 * gKL j))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (n1_nonneg _) (n1_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) (R.rpow_nonneg _ n)
  exact R.le_trans (piece_rem s h _ (argL_abs n) hC fun τ => gu_rem_left hd.1 hh (argL_le n τ)) (R.le_of_eqv (two_C' _ _ _))

/-- **`Γ'(s) = ∫_ℝ u e^{su − e^u} du`.** -/
def GamD (j S : Nat) (s : C) (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) : C :=
  dLim (gRd s) (gRd_bound hS) + dLim (gLd s) (gLd_bound hs)

/-- The derivative modulus of `Γ`. -/
abbrev gω (j S k : Nat) : Nat :=
  2 * (4 * fact (S + 4)) * (0 + 2) * (2 * k + 1 + 1) + 0 + (2 * (2 * gKL j) * (0 + 2) * (2 * k + 1 + 1) + (2 * j + 1))

/-- **`Γ` is differentiable** on `Re s ≥ 1/(j+1)`, `n1 s ≤ S`, with `Γ' = ∫ u e^{su − e^u} du` and an explicit modulus. -/
theorem Gam_hasDeriv (j S : Nat) :
    HasDerivOnD (GD j S) (fun s hs => Gam j S s hs.1 hs.2) (fun s hs => GamD j S s hs.1 hs.2) (gω j S) := by
  have hR := series_hasDeriv (D := GD j S) (fun n s => gR s n) (fun n s => gRd s n) (fun s hs => gR_bound hs.2) (fun s hs => gRd_bound hs.2)
    (hremR j S)
  have hL := series_hasDeriv (D := GD j S) (fun n s => gL s n) (fun n s => gLd s n) (fun s hs => gL_bound hs.1) (fun s hs => gLd_bound hs.1)
    (hremL j S)
  have h := addD hR hL
  exact h

/-- `n1 (Σ fₙ) ≤ K(j+2) + 2`. -/
theorem dLim_bd {f : Nat → C} {K j : Nat} (hf : DBound f K j) : R.Le (n1 (dLim f hf)) (R.ofQ (qn (K * (j + 2) + 2))) := by
  have e := dLim_spec hf 0 (dμ K j 0) (Nat.le_refl _)
  have hs := dsum_le_real' (R.ofQ_le (Q.ofNat_nonneg K)) hf (dμ K j 0)
  refine R.le_of_eqv_of_le (n1_respects (dlsub_alg (dsum f (dμ K j 0)) _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hs (R.le_of_eqv_of_le (n1_neg _) e)) (R.le_of_eqv ?_)))
  exact R.eqv_trans (R.add_respects (R.ofQ_mulE _ _) (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring)))

/-- **`Γ` is holomorphic** on `Re s ≥ 1/(j+1)`, `n1 s ≤ S`. -/
theorem Gam_holo (j S : Nat) : HoloOn (GD j S) (fun s hs => Gam j S s hs.1 hs.2) :=
  ⟨_, _, _, _, Gam_hasDeriv j S, fun _ _ => bd_add (dLim_bd _) (dLim_bd _), fun _ _ => bd_add (dLim_bd _) (dLim_bd _)⟩

end C

end TDLean.PureReal

/-
  TDLean.PureReal.CCauchy -- **H17: the setting of the Cauchy integral formula, with no axioms at all** (the parts of
  `TDLean.Constructive.CxCauchy` the RH chain uses).

  Setting: the circle `γ(t) = z₀ + r e(t)` with `r = 1/(m+1)`, a point `n1 (z − z₀) ≤ r/2`, and `F` with a complex
  derivative (uniform modulus) on `n1 (w − z₀) ≤ 4r` (`C.DB`).
  * Geometry: `|cos θ| + |sin θ| ≥ 1` (`C.one_le_n1_ee`, from `|c| ≥ c²` on `|c| ≤ 1`), so `n1 (γ(t) − z) ≥ r/2`
    (`C.circ_apart`); the segments `z + τ(γ(t) − z)`, `|τ| ≤ 1`, stay in `n1 (w − z₀) ≤ 3r` (`C.seg_mem`).
  * The integrands `A_τ = (F(z + τ(γ − z)) − F(z))/(γ − z) · γ'` (`C.Aint`, with `C.civ = 1/(γ − z)`) and
    `B_τ = F'(z + τ(γ − z)) γ'` (`C.Bint`) are uniformly continuous with moduli independent of `τ`
    (`C.ucA_ex`, `C.ucB_ex`).

  Guards: `TDLean/Audit/PureRealWave55.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZero

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def step_algL : CE := (.add (.add (.mul (.mul (.add (.var 0) (.neg (.var 2))) (.var 3)) (.var 4)) (.neg (.mul (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)) (.var 4)))) (.neg (.mul (.var 5) (.mul (.var 6) (.var 4)))))
def step_algR : CE := (.add (.mul (.mul (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 6) (.mul (.var 5) (.var 7))))) (.var 3)) (.var 4)) (.mul (.mul (.mul (.var 5) (.var 6)) (.var 4)) (.add (.mul (.var 7) (.var 3)) (.neg (.ofQ 1)))))

theorem step_alg (a b c iv dp d f W : C) : Eqv (((((a + -c) * iv) * dp) + -((((b + -c) * iv) * dp))) + -((d * (f * dp)))) (((((a + -b) + -((f * (d * W)))) * iv) * dp) + (((d * f) * dp) * ((W * iv) + -ofR (R.ofQ 1)))) := by
  have e : Eqv (step_algL.toC [a, b, c, iv, dp, d, f, W]) (step_algR.toC [a, b, c, iv, dp, d, f, W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def segh_algL : CE := (.add (.var 0) (.mul (.var 1) (.add (.add (.var 2) (.var 3)) (.neg (.var 0)))))
def segh_algR : CE := (.add (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.neg (.var 0))))) (.mul (.var 1) (.var 3)))

theorem segh_alg (z t w h : C) : Eqv (z + (t * ((w + h) + -z))) ((z + (t * (w + -z))) + (t * h)) := by
  have e : Eqv (segh_algL.toC [z, t, w, h]) (segh_algR.toC [z, t, w, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def segd_algL : CE := (.add (.var 0) (.mul (.add (.var 1) (.var 2)) (.var 3)))
def segd_algR : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 3)))

theorem segd_alg (z t d W : C) : Eqv (z + ((t + d) * W)) ((z + (t * W)) + (d * W)) := by
  have e : Eqv (segd_algL.toC [z, t, d, W]) (segd_algR.toC [z, t, d, W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def tfh_algL : CE := (.mul (.mul (.var 0) (.var 1)) (.var 2))
def tfh_algR : CE := (.mul (.var 1) (.mul (.var 0) (.var 2)))

theorem tfh_alg (t f h : C) : Eqv ((t * f) * h) (f * (t * h)) := by
  have e : Eqv (tfh_algL.toC [t, f, h]) (tfh_algR.toC [t, f, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def wz2_algL : CE := (.add (.var 0) (.neg (.var 1)))
def wz2_algR : CE := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))

theorem wz2_alg (w z z0 : C) : Eqv (w + -z) ((w + -z0) + -((z + -z0))) := by
  have e : Eqv (wz2_algL.toC [w, z, z0]) (wz2_algR.toC [w, z, z0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zc_algL : CE := (.add (.var 0) (.mul (.ofQ 1) (.add (.var 1) (.neg (.var 0)))))
def zc_algR : CE := (.var 1)

theorem zc_alg (z c : C) : Eqv (z + (ofR (R.ofQ 1) * (c + -z))) c := by
  have e : Eqv (zc_algL.toC [z, c]) (zc_algR.toC [z, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sh_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 2)))
def sh_algR : CE := (.add (.add (.var 0) (.neg (.var 2))) (.var 1))

theorem sh_alg (w h z0 : C) : Eqv ((w + h) + -z0) ((w + -z0) + h) := by
  have e : Eqv (sh_algL.toC [w, h, z0]) (sh_algR.toC [w, h, z0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def segsub_algL : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.add (.var 0) (.mul (.var 1) (.var 3)))))
def segsub_algR : CE := (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))

theorem segsub_alg (z t W1 W2 : C) : Eqv ((z + (t * W1)) + -((z + (t * W2)))) (t * (W1 + -W2)) := by
  have e : Eqv (segsub_algL.toC [z, t, W1, W2]) (segsub_algR.toC [z, t, W1, W2]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def wsub_algL : CE := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
def wsub_algR : CE := (.add (.var 0) (.neg (.var 1)))

theorem wsub_alg (C1 C2 z : C) : Eqv ((C1 + -z) + -((C2 + -z))) (C1 + -C2) := by
  have e : Eqv (wsub_algL.toC [C1, C2, z]) (wsub_algR.toC [C1, C2, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def csub_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
def csub_algR : CE := (.var 1)

theorem csub_alg (z0 Rr : C) : Eqv ((z0 + Rr) + -z0) Rr := by
  have e : Eqv (csub_algL.toC [z0, Rr]) (csub_algR.toC [z0, Rr]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def tri1_algL : CE := (.var 1)
def tri1_algR : CE := (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.add (.var 2) (.neg (.var 0))))

theorem tri1_alg (z0 Rr z : C) : Eqv Rr (((z0 + Rr) + -z) + (z + -z0)) := by
  have e : Eqv (tri1_algL.toC [z0, Rr, z]) (tri1_algR.toC [z0, Rr, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def wz_alg'L : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 2)))
def wz_alg'R : CE := (.add (.var 1) (.neg (.add (.var 2) (.neg (.var 0)))))

theorem wz_alg' (z0 Rr z : C) : Eqv ((z0 + Rr) + -z) (Rr + -((z + -z0))) := by
  have e : Eqv (wz_alg'L.toC [z0, Rr, z]) (wz_alg'R.toC [z0, Rr, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def segz_algL : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.var 3)))
def segz_algR : CE := (.add (.add (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2)))

theorem segz_alg (z t W z0 : C) : Eqv ((z + (t * W)) + -z0) ((z + -z0) + (t * W)) := by
  have e : Eqv (segz_algL.toC [z, t, W, z0]) (segz_algR.toC [z, t, W, z0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### `n1 (e t) ≥ 1` -/

/-- `n1 (x · w) = |x| · n1 w` for a real `x`. -/
theorem n1_ofR_mul_eqv (x : R) (w : C) : R.Eqv (n1 (ofR x * w)) (R.abs x * n1 w) :=
  RE.eqv [x, w.re, w.im]
    (e1 := .add (.abs (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (.abs (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))))
    (e2 := .mul (.abs (.var 0)) (.add (.abs (.var 1)) (.abs (.var 2)))) fun v => by
      show Q.Eqv (Q.abs (v 0 * v 1 + -(0 * v 2)) + Q.abs (v 0 * v 2 + 0 * v 1)) (Q.abs (v 0) * (Q.abs (v 1) + Q.abs (v 2)))
      have a1 : Q.Eqv (Q.abs (v 0 * v 1 + -(0 * v 2))) (Q.abs (v 0) * Q.abs (v 1)) :=
        Q.eqv_trans' (Q.abs_respects (show Q.Eqv (v 0 * v 1 + -(0 * v 2)) (v 0 * v 1) by
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_mul _ _)
      have a2 : Q.Eqv (Q.abs (v 0 * v 2 + 0 * v 1)) (Q.abs (v 0) * Q.abs (v 2)) :=
        Q.eqv_trans' (Q.abs_respects (show Q.Eqv (v 0 * v 2 + 0 * v 1) (v 0 * v 2) by
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_mul _ _)
      refine Q.eqv_trans' (Q.add_respects a1 a2) ?_
      generalize Q.abs (v 0) = a; generalize Q.abs (v 1) = b; generalize Q.abs (v 2) = c; pring

/-- `c² ≤ |c|` for `|c| ≤ 1`. -/
theorem sq_le_abs {c : R} (h : R.Le (R.abs c) (R.ofQ 1)) : R.Le (c * c) (R.abs c) := by
  have h1 : R.Le (R.abs c * R.abs c) (R.abs c * R.ofQ 1) := R.mul_le_mul_left (R.abs_nonneg c) h
  have h2 : R.Eqv (R.abs c * R.ofQ 1) (R.abs c) :=
    RE.eqv [R.abs c] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 * 1) (v 0)
      generalize v 0 = a; pring
  exact R.le_of_eqv_of_le (R.eqv_symm (abs_sq_eqv c)) (R.le_of_le_of_eqv h1 h2)

theorem one_le_n1_ee (t : R) : R.Le (R.ofQ 1) (n1 (ee t)) := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (n1_respects (ee_trig t)))
  show R.Le (R.ofQ 1) (R.abs (R.cos (R.twoPi * t)) + R.abs (R.sin (R.twoPi * t)))
  exact R.le_of_eqv_of_le (R.eqv_symm (R.cos_sq_add_sin_sq _))
    (R.add_le_add (sq_le_abs (R.abs_cos_le_one _)) (sq_le_abs (R.abs_sin_le_one _)))

/-! ### The setting -/

/-- `ρ = 1/(m+1)`. -/
abbrev rho (m : Nat) : Q := invSucc m

/-- The big disk `n1 (w − z₀) ≤ 4ρ`. -/
abbrev DB (z0 : C) (m : Nat) (w : C) : Prop := R.Le (n1 (w + -z0)) (R.ofQ (qn 4 * rho m))

/-- The disk of the segments, `n1 (w − z₀) ≤ 3ρ`. -/
abbrev DS (z0 : C) (m : Nat) (w : C) : Prop := R.Le (n1 (w + -z0)) (R.ofQ (qn 3 * rho m))

theorem DB_respects (z0 : C) (m : Nat) {a b : C} (h : Eqv a b) (ha : DB z0 m a) : DB z0 m b :=
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm h) (eqv_refl _))) ha

theorem DS_respects (z0 : C) (m : Nat) {a b : C} (h : Eqv a b) (ha : DS z0 m a) : DS z0 m b :=
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm h) (eqv_refl _))) ha

theorem DS_sub (z0 : C) (m : Nat) {w : C} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (Q.mul_le_mul (Q.ofNat_nonneg 3) (by decide) (Q.invSucc_nonneg m) (Q.le_refl _)))

theorem abs_rho (m : Nat) : R.Eqv (R.abs (R.ofQ (rho m))) (R.ofQ (rho m)) :=
  RE.eqv [] (e1 := .abs (.const (rho m))) (e2 := .const (rho m)) fun _ => Q.abs_of_nonneg (Q.invSucc_nonneg m)

theorem abs_rho_le (m : Nat) : R.Le (R.abs (R.ofQ (rho m))) (R.ofQ (qn 1)) :=
  R.le_of_eqv_of_le (abs_rho m) (R.ofQ_le (Q.le_trans (Q.invSucc_le_one m) (by decide)))

theorem n1_circ_le (m : Nat) (t : R) : R.Le (n1 (ofR (R.ofQ (rho m)) * ee t)) (R.ofQ (qn 2 * rho m)) :=
  R.le_of_eqv_of_le (n1_ofR_mul_eqv _ _) (R.le_trans (R.le_of_eqv (R.mul_respects (abs_rho m) (R.eqv_refl _)))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg m)) (n1_ee_le t))
      (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (Q.mul_comm _ _))))))

theorem n1_circ_ge (m : Nat) (t : R) : R.Le (R.ofQ (rho m)) (n1 (ofR (R.ofQ (rho m)) * ee t)) :=
  R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (rho m)) (e2 := .mul (.const (rho m)) (.const 1))
    fun _ => show Q.Eqv (rho m) (rho m * 1) by generalize rho m = a; pring))
    (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg m)) (one_le_n1_ee t)))
    (R.eqv_symm (R.eqv_trans (n1_ofR_mul_eqv _ _) (R.mul_respects (abs_rho m) (R.eqv_refl _))))

/-- **`n1 (γ(t) − z) ≥ r/2`** for `n1 (z − z₀) ≤ r/2`. -/
theorem circ_apart {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (R.ofQ (invSucc (2 * m + 1))) (n1 (cpath z0 (R.ofQ (rho m)) t + -z)) := by
  have h : R.Le (R.ofQ (rho m)) (n1 (cpath z0 (R.ofQ (rho m)) t + -z) + R.ofQ (invSucc (2 * m + 1))) :=
    R.le_trans (n1_circ_ge m t) (R.le_of_eqv_of_le (n1_respects (tri1_alg z0 _ z))
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) hz)))
  generalize n1 (cpath z0 (R.ofQ (rho m)) t + -z) = W at h ⊢
  have hq : R.Eqv (R.ofQ (invSucc (2 * m + 1))) (R.ofQ (rho m) + -R.ofQ (invSucc (2 * m + 1))) :=
    RE.eqv [] (e1 := .const (invSucc (2 * m + 1))) (e2 := .add (.const (rho m)) (.neg (.const (invSucc (2 * m + 1))))) fun _ => by
      show Q.Eqv (invSucc (2 * m + 1)) (invSucc m + -invSucc (2 * m + 1))
      pring
  exact R.le_of_eqv_of_le hq (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _))
    (RE.eqv [W] (e1 := .add (.add (.var 0) (.const (invSucc (2 * m + 1)))) (.neg (.const (invSucc (2 * m + 1)))))
      (e2 := .var 0) fun v => by
        show Q.Eqv (v 0 + invSucc (2 * m + 1) + -invSucc (2 * m + 1)) (v 0)
        generalize v 0 = a; generalize invSucc (2 * m + 1) = i; pring))

theorem normW {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (n1 (cpath z0 (R.ofQ (rho m)) t + -z)) (R.ofQ (qn 2 * rho m + invSucc (2 * m + 1))) :=
  R.le_of_eqv_of_le (n1_respects (wz_alg' _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (n1_circ_le m t) (R.le_of_eqv_of_le (n1_neg _) hz)) (R.le_of_eqv R.ofQ_add)))

theorem z_mem {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) : DS z0 m z := by
  have hq : Q.Le (invSucc (2 * m + 1)) (qn 3 * rho m) :=
    Q.le_trans (Q.invSucc_anti (Nat.le_trans (Nat.le_mul_of_pos_left m (by decide)) (Nat.le_succ _)))
      (Q.le_trans (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg m)))
        (Q.le_of_eqv (show Q.Eqv (invSucc m + (invSucc m + invSucc m)) (qn 3 * invSucc m) by generalize invSucc m = i; pring)))
  exact R.le_trans hz (R.ofQ_le hq)

/-- **The segments `z + τ(γ(t) − z)`, `|τ| ≤ 1`, stay in `n1 (w − z₀) ≤ 3ρ`.** -/
theorem seg_mem {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) (t : R) : DS z0 m (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) := by
  have hW := normW hz t
  have hτW : R.Le (n1 (ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z))) (R.ofQ (qn 2 * rho m + invSucc (2 * m + 1))) :=
    R.le_trans (n1_mul_le_ofQ (n1_ofR_le hτ)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 1)) hW)
      (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by generalize qn 2 * rho m + invSucc (2 * m + 1) = a; pring)))))
  refine R.le_of_eqv_of_le (n1_respects (segz_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hz hτW) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv ?_)))))
  show Q.Eqv (invSucc (2 * m + 1) + (qn 2 * invSucc m + invSucc (2 * m + 1))) (qn 3 * invSucc m)
  pring

theorem circ_mem (z0 : C) (m : Nat) (t : R) : DS z0 m (cpath z0 (R.ofQ (rho m)) t) :=
  R.le_of_eqv_of_le (n1_respects (csub_alg _ _)) (R.le_trans (n1_circ_le m t)
    (R.ofQ_le (Q.mul_le_mul (Q.ofNat_nonneg 2) (by decide) (Q.invSucc_nonneg m) (Q.le_refl _))))

theorem DS_shift (z0 : C) (m : Nat) {w : C} (n : Nat) (hw : DS z0 m w) (hn : m ≤ n) :
    DB z0 m (w + ofR (R.ofQ (invSucc n))) :=
  R.le_of_eqv_of_le (n1_respects (sh_alg _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hw (n1_ofQ_le (Q.invSucc_nonneg n))) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le
      (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.invSucc_anti hn)) (Q.le_of_eqv (by
        show Q.Eqv (qn 3 * invSucc m + invSucc m) (qn 4 * invSucc m)
        generalize invSucc m = i; pring)))))))

/-! ### Lipschitz paths -/

theorem uc_of_lip {p : R → C} {δ0 L : Nat} (hp : LipP p δ0 L) : UC01 p (fun k => δ0 + L * (k + 1)) := fun _ s t hs ht hst =>
  R.le_trans (hp s t hs ht (R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))))
    (small_mul (R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))))

theorem one_mul_r (L : Nat) (a : R) : R.Eqv (R.ofQ (qn 1) * (R.ofQ (qn L) * a)) (R.ofQ (qn L) * a) :=
  RE.eqv [a] (e1 := .mul (.const (qn 1)) (.mul (.const (qn L)) (.var 0))) (e2 := .mul (.const (qn L)) (.var 0)) fun v => by
    show Q.Eqv (qn 1 * (qn L * v 0)) (qn L * v 0)
    generalize v 0 = x; generalize qn L = l; pring

theorem lip_cpath (z0 : C) (m : Nat) : LipP (cpath z0 (R.ofQ (rho m))) (eeω 0) 17 :=
  fun _ _ _ ht hst => R.le_of_eqv_of_le (n1_respects (psub_alg _ _ _ _)) (R.le_trans
    (n1_mul_le_ofQ (n1_ofR_le (abs_rho_le m))) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (ee_lip ht hst)) (R.le_of_eqv (one_mul_r 17 _))))

theorem lip_W (z0 z : C) (m : Nat) : LipP (fun t => cpath z0 (R.ofQ (rho m)) t + -z) (eeω 0) 17 :=
  fun s t hs ht hst => R.le_of_eqv_of_le (n1_respects (wsub_alg _ _ _)) (lip_cpath z0 m s t hs ht hst)

theorem lip_seg (z0 z : C) (m : Nat) {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (qn 1))) :
    LipP (fun t => z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) (eeω 0) 17 :=
  fun s t hs ht hst => R.le_of_eqv_of_le (n1_respects (segsub_alg _ _ _ _)) (R.le_trans
    (n1_mul_le_ofQ (n1_ofR_le hτ)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_of_eqv_of_le (n1_respects (wsub_alg _ _ _)) (lip_cpath z0 m s t hs ht hst))) (R.le_of_eqv (one_mul_r 17 _))))

theorem lip_dpath (m : Nat) : LipP (dpath (R.ofQ (rho m))) (eeω 0) 136 := by
  intro s t _ ht hst
  have hrc : R.Le (n1 (ofR (R.ofQ (rho m)) * c2pi)) (R.ofQ (qn 8)) :=
    R.le_trans (n1_mul_le_ofQ (n1_ofR_le (abs_rho_le m))) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      n1_c2pi_le) (R.le_of_eqv (qn_mul_eqv 1 8)))
  exact R.le_of_eqv_of_le (n1_respects (dsub_alg _ _ _ _)) (R.le_trans (n1_mul_le_ofQ hrc)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (ee_lip ht hst)) (R.le_of_eqv (RE.eqv
      [R.abs (s + -t)] (e1 := .mul (.const (qn 8)) (.mul (.const (qn 17)) (.var 0)))
      (e2 := .mul (.const (qn 136)) (.var 0)) fun v => by
        show Q.Eqv (qn 8 * (qn 17 * v 0)) (qn 136 * v 0)
        generalize v 0 = x; pring))))

/-! ### The integrand `B` -/

/-- `B_τ(t) = F'(z + τ(γ − z)) γ'`. -/
def Bint (F' : C → C) (z0 : C) (m : Nat) (z : C) (τ t : R) : C :=
  F' (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) * dpath (R.ofQ (rho m)) t

theorem n1_sub_le2 {a b : C} {B : Nat} (ha : R.Le (n1 a) (R.ofQ (qn B))) (hb : R.Le (n1 b) (R.ofQ (qn B))) :
    R.Le (n1 (a + -b)) (R.ofQ (qn (2 * B))) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add ha (R.le_of_eqv_of_le (n1_neg _) hb))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring)))))

theorem ucB_ex {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F F' : C → C} {ωF : Nat → Nat} {BF' : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF'))) :
    ∃ ω, ∀ τ, R.Le (R.abs τ) (R.ofQ (qn 1)) → UC01 (Bint F' z0 m z τ) ω := by
  have ucF' := deriv_uc (DS := DS z0 m) (Mδ := m) (DB_respects z0 m) hF hBF' hFe
    (fun _ h => DS_sub z0 m h) (fun _ n h hn => DS_shift z0 m n h hn)
  exact ⟨_, fun τ hτ => uc_mul (uc_comp ucF' (lip_seg z0 z m hτ) (seg_mem hz hτ))
    (uc_of_lip (lip_dpath m)) (fun t _ => hBF' _ (DS_sub z0 m (seg_mem hz hτ t)))
    (fun t _ => n1_dpath_le (abs_rho_le m) t)⟩

/-! ### The integrand `A` -/

/-- `1/(γ(t) − z)`, with the uniform rate `1/(2m+2)`. -/
def civ (z0 : C) (m : Nat) (z : C) (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) : C :=
  invA (cpath z0 (R.ofQ (rho m)) t + -z) ⟨2 * m + 1, circ_apart hz t⟩

/-- `A_τ(t) = (F(z + τ(γ − z)) − F(z))/(γ − z) · γ'`. -/
def Aint (F : C → C) (z0 : C) (m : Nat) (z : C) (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (τ t : R) : C :=
  ((F (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) + -F z) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t

theorem ucA_ex {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F F' : C → C} {ωF : Nat → Nat} {BF BF' : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
    (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF'))) :
    ∃ ω, ∀ τ, R.Le (R.abs τ) (R.ofQ (qn 1)) → UC01 (Aint F z0 m z hz τ) ω := by
  have ucF := deriv_ucF (DB_respects z0 m) hF hBF' hFe
  have hFz := hBF z (DS_sub z0 m (z_mem hz))
  have hiv : ∀ t, R.Le (n1 (civ z0 m z hz t)) (R.ofQ (qn (2 * (2 * m + 1 + 1)))) := fun t => n1_invA_le _ _
  have hinv : ∀ t, Eqv ((cpath z0 (R.ofQ (rho m)) t + -z) * civ z0 m z hz t) (ofR (R.ofQ 1)) := fun t => mul_invA _ _
  exact ⟨_, fun τ hτ => uc_mul (uc_mul (uc_add (uc_comp ucF (lip_seg z0 z m hτ)
    (fun t => DS_sub z0 m (seg_mem hz hτ t))) (uc_const (-F z))) (uc_inv_of (lip_W z0 z m) hinv hiv)
      (fun t _ => n1_sub_le2 (hBF _ (DS_sub z0 m (seg_mem hz hτ t))) hFz) (fun t _ => hiv t)) (uc_of_lip (lip_dpath m))
    (fun t _ => R.le_trans (n1_mul_le_ofQ (n1_sub_le2 (hBF _ (DS_sub z0 m (seg_mem hz hτ t))) hFz))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (hiv t)) (R.le_of_eqv (qn_mul_eqv _ _))))
    (fun t _ => n1_dpath_le (abs_rho_le m) t)⟩

end C

end TDLean.PureReal

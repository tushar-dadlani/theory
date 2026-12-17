/-
  TDLean.Constructive.CxSplineFT -- **the inverse transform of the test weight: `∫_{Im z=1} h(z)e^{izu} dx = 2π·g(u)`**
  (Move 7, stage 2, completed; W824).

  `h = f̂²` is the test weight of W817 (`Cx.tfH`, `f` the hat function, `f̂(z) = (2 − e^{iz} − e^{−iz})/z²`), and
  `g = f ∗ f̃` the cubic B-spline. On the line `Im z = 1`:
  * `Cx.sp_point`: `h(z)e^{iuz} = 6φ_u − 4φ_{u+1} − 4φ_{u−1} + φ_{u+2} + φ_{u−2}`, `φ_m = e^{imz}z^{−4}` (`Cx.PhiK4`);
  * `Cx.J_val`: `∫ φ_m(x + i) dx = −V_{m⁻}`, `m⁻ = min(m, 0)` (`Cx.mneg`), from `Cx.J_pos` / `Cx.J_neg`, for `m`
    of known sign; `−V_m = 2π·(−m³/6)` (`Cx.k4V_real`);
  * **`Cx.spline_ft`**: `∫ h(x+i)e^{iu(x+i)} dx = 2π·g(u)` with **`Cx.gSpl u = Σ_k a_k·(−(u+k)⁻³/6)`**
    (`a = 6, −4, −4, 1, 1` at `k = 0, 1, −1, 2, −2`) — the cubic B-spline, supported in `[−2, 2]`, `g(0) = 2/3` —
    for every `u` such that each `u + k` has a known sign (all `u = ±log n`, `n ≥ 2`, by rational bounds).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxShiftK4
import TDLean.Constructive.CxMellin
import TDLean.Constructive.CxGaussFT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem sp_T2 (a b E : Cx) :
    Eqv (((((ofR (R.ofQ (mq 2))) + (-a)) + (-b)) * (((ofR (R.ofQ (mq 2))) + (-a)) + (-b))) * E)
      (((((((ofR (R.ofQ (mq 6))) * E) + ((ofR (R.ofQ (-mq 4))) * (a * E))) + ((ofR (R.ofQ (-mq 4))) * (b * E))) + ((a * a) * E)) + ((b * b) * E)) + ((ofR (R.ofQ (mq 2))) * (((a * b) + (-(ofR (R.ofQ (1))))) * E))) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, E.re, E.im] (e1 := .add (.mul (.add (.mul (.add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 2))) (.add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 2)))) (.neg (.mul (.add (.add (.const (0)) (.neg (.var 1))) (.neg (.var 3))) (.add (.add (.const (0)) (.neg (.var 1))) (.neg (.var 3)))))) (.var 4)) (.neg (.mul (.add (.mul (.add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 2))) (.add (.add (.const (0)) (.neg (.var 1))) (.neg (.var 3)))) (.mul (.add (.add (.const (0)) (.neg (.var 1))) (.neg (.var 3))) (.add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 2))))) (.var 5))))
    (e2 := .add (.add (.add (.add (.add (.add (.mul (.const (mq 6)) (.var 4)) (.neg (.mul (.const (0)) (.var 5)))) (.add (.mul (.const (-mq 4)) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))) (.add (.mul (.const (-mq 4)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.const (0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.var 5))))) (.add (.mul (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.var 5))))) (.add (.mul (.const (mq 2)) (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const (1)))) (.var 4)) (.neg (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const (0)))) (.var 5))))) (.neg (.mul (.const (0)) (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const (1)))) (.var 5)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const (0)))) (.var 4)))))))
    fun v => by qrc,
   RE.eqv [a.re, a.im, b.re, b.im, E.re, E.im] (e1 := .add (.mul (.add (.mul (.add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 2))) (.add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 2)))) (.neg (.mul (.add (.add (.const (0)) (.neg (.var 1))) (.neg (.var 3))) (.add (.add (.const (0)) (.neg (.var 1))) (.neg (.var 3)))))) (.var 5)) (.mul (.add (.mul (.add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 2))) (.add (.add (.const (0)) (.neg (.var 1))) (.neg (.var 3)))) (.mul (.add (.add (.const (0)) (.neg (.var 1))) (.neg (.var 3))) (.add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 2))))) (.var 4)))
    (e2 := .add (.add (.add (.add (.add (.add (.mul (.const (mq 6)) (.var 5)) (.mul (.const (0)) (.var 4))) (.add (.mul (.const (-mq 4)) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) (.add (.mul (.const (-mq 4)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.const (0)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.var 4)))) (.add (.mul (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.var 4)))) (.add (.mul (.const (mq 2)) (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const (1)))) (.var 5)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const (0)))) (.var 4)))) (.mul (.const (0)) (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const (1)))) (.var 4)) (.neg (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const (0)))) (.var 5)))))))
    fun v => by qrc⟩

theorem sp_V (m p : R) :
    Eqv (-((⟨R.ofQ 0, R.ofQ (mq 2) * p⟩ : Cx) * ((((cIm m) * (cIm m)) * (cIm m)) * (ofR (R.ofQ (invSucc 5))))))
      (ofR (R.ofQ (mq 2) * p * (-(m * m * m) * R.ofQ (invSucc 5)))) :=
  ⟨RE.eqv [m, p] (e1 := .neg (.add (.mul (.const (0)) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.const (invSucc 5))) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.const (0)))))) (.neg (.mul (.mul (.const (mq 2)) (.var 1)) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.const (0))) (.mul (.add (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.const (invSucc 5))))))))
    (e2 := .mul (.mul (.const (mq 2)) (.var 1)) (.mul (.neg (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.const (invSucc 5))))
    fun v => by qrc,
   RE.eqv [m, p] (e1 := .neg (.add (.mul (.const (0)) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.const (0))) (.mul (.add (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.const (invSucc 5))))) (.mul (.mul (.const (mq 2)) (.var 1)) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.const (invSucc 5))) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0)))))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0)))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))))) (.const (0))))))))
    (e2 := .const (0))
    fun v => by qrc⟩

theorem sp_X (u a : R) (z : Cx) :
    Eqv (((cIm a) * z) + (((cIm u) * z) + (ofR (R.ofQ 0))))
      (((cIm (u + a)) * z) + (ofR (R.ofQ 0))) :=
  ⟨RE.eqv [u, a, z.re, z.im] (e1 := .add (.add (.mul (.add (.mul (.const (0)) (.var 1)) (.neg (.mul (.const (1)) (.const (0))))) (.var 2)) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 1))) (.var 3)))) (.add (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.var 2)) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.var 3)))) (.const (0))))
    (e2 := .add (.add (.mul (.add (.mul (.const (0)) (.add (.var 0) (.var 1))) (.neg (.mul (.const (1)) (.const (0))))) (.var 2)) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.add (.var 0) (.var 1)))) (.var 3)))) (.const (0)))
    fun v => by qrc,
   RE.eqv [u, a, z.re, z.im] (e1 := .add (.add (.mul (.add (.mul (.const (0)) (.var 1)) (.neg (.mul (.const (1)) (.const (0))))) (.var 3)) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 1))) (.var 2))) (.add (.add (.mul (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.const (0))))) (.var 3)) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.var 0))) (.var 2))) (.const (0))))
    (e2 := .add (.add (.mul (.add (.mul (.const (0)) (.add (.var 0) (.var 1))) (.neg (.mul (.const (1)) (.const (0))))) (.var 3)) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.add (.var 0) (.var 1)))) (.var 2))) (.const (0)))
    fun v => by qrc⟩

theorem sp_I1 (z : Cx) :
    Eqv (cI * z)
      ((cIm (R.ofQ 1)) * z) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const (1)) (.var 1))))
    (e2 := .add (.mul (.add (.mul (.const (0)) (.const (1))) (.neg (.mul (.const (1)) (.const (0))))) (.var 0)) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (1)))) (.var 1))))
    fun v => by qrc,
   RE.eqv [z.re, z.im] (e1 := .add (.mul (.const (0)) (.var 1)) (.mul (.const (1)) (.var 0)))
    (e2 := .add (.mul (.add (.mul (.const (0)) (.const (1))) (.neg (.mul (.const (1)) (.const (0))))) (.var 1)) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (1)))) (.var 0)))
    fun v => by qrc⟩

theorem sp_I2 (z : Cx) :
    Eqv ((-cI) * z)
      ((cIm (R.ofQ (-1))) * z) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.neg (.const (0))) (.var 0)) (.neg (.mul (.neg (.const (1))) (.var 1))))
    (e2 := .add (.mul (.add (.mul (.const (0)) (.const (-1))) (.neg (.mul (.const (1)) (.const (0))))) (.var 0)) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (-1)))) (.var 1))))
    fun v => by qrc,
   RE.eqv [z.re, z.im] (e1 := .add (.mul (.neg (.const (0))) (.var 1)) (.mul (.neg (.const (1))) (.var 0)))
    (e2 := .add (.mul (.add (.mul (.const (0)) (.const (-1))) (.neg (.mul (.const (1)) (.const (0))))) (.var 1)) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (-1)))) (.var 0)))
    fun v => by qrc⟩


/-! ## Linearity of `∫_ℝ` -/

theorem tdecay_add' {f g : R → Cx} {K1 K2 : Nat} (h1 : TDecay f K1) (h2 : TDecay g K2) :
    TDecay (fun u => f u + g u) (K1 + K2) := fun n u hu =>
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (h1 n u hu) (h2 n u hu)) (R.le_of_eqv (RE.eqv [r2 n]
    (e1 := .add (.mul (.const (mq K1)) (.var 0)) (.mul (.const (mq K2)) (.var 0)))
    (e2 := .mul (.const (mq (K1 + K2))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; push_cast; iring)))

theorem LInt_add' {f g : R → Cx} {ω1 ω2 ω3 : Nat → Nat → Nat} {K1 K2 K3 : Nat} (hU1 : LocUC f ω1) (hD1 : TDecay f K1)
    (hU2 : LocUC g ω2) (hD2 : TDecay g K2) (hU3 : LocUC (fun u => f u + g u) ω3) (hD3 : TDecay (fun u => f u + g u) K3) :
    Eqv (LInt (fun u => f u + g u) hU3 hD3) (LInt f hU1 hD1 + LInt g hU2 hD2) := by
  have e1 := HInt_add hU1 (rdecay_of hD1) hU2 (rdecay_of hD2) hU3 (rdecay_of hD3)
  have hU1n : LocUC (fun u => f (-u)) _ := locuc_neg hU1
  have hU2n : LocUC (fun u => g (-u)) _ := locuc_neg hU2
  have hU3n : LocUC (fun u => f (-u) + g (-u)) _ := fun A k x y hx hy h => locuc_neg hU3 A k x y hx hy h
  have hD3n : RDecay (fun u => f (-u) + g (-u)) K3 := fun n u hu => rdecay_neg hD3 n u hu
  have e2 := HInt_add (f := fun u => f (-u)) (g := fun u => g (-u)) hU1n (rdecay_neg hD1) hU2n (rdecay_neg hD2) hU3n hD3n
  unfold LInt
  generalize HInt f hU1 (rdecay_of hD1) = A at e1 ⊢
  generalize HInt g hU2 (rdecay_of hD2) = B at e1 ⊢
  generalize HInt (fun u => f (-u)) (locuc_neg hU1) (rdecay_neg hD1) = C at e2 ⊢
  generalize HInt (fun u => g (-u)) (locuc_neg hU2) (rdecay_neg hD2) = D at e2 ⊢
  refine eqv_trans (add_respects e1 (by exact e2)) ?_
  exact CE.eqv [A, B, C, D] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)

/-! ## The integrand on the line -/

theorem eIm_exp (m : R) (z : Cx) : Eqv (eIm m z) (exp (cIm m * z + ofR (R.ofQ 0))) := eqv_symm (exp_eqv_expS _)

/-- `e^{iaz}·e^{iuz} = e^{i(u+a)z}`. -/
theorem sp_shift (u a : R) (z : Cx) : Eqv (exp (cIm a * z) * eIm u z) (eIm (u + a) z) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eIm_exp u z)) (eqv_trans (eqv_symm (exp_add _ _)) ?_)
  exact eqv_trans (exp_respects (sp_X u a z)) (eqv_symm (eIm_exp _ _))

theorem eIm_resp {m m' : R} (h : R.Eqv m m') (z : Cx) : Eqv (eIm m z) (eIm m' z) :=
  eqv_trans (eIm_exp m z) (eqv_trans (exp_respects (add_respects (mul_respects (mul_respects (eqv_refl cI)
    (show Eqv (ofR m) (ofR m') from ⟨h, R.eqv_refl _⟩)) (eqv_refl z)) (eqv_refl (ofR (R.ofQ 0))))) (eqv_symm (eIm_exp m' z)))

/-- The line function `w ↦ h(w + i) e^{iu(w + i)}`. -/
abbrev hLine (u : R) (w : R) : Cx := tfH ⟨w, R.ofQ (mq 1)⟩ * eIm u ⟨w, R.ofQ (mq 1)⟩

/-- The five-term combination. -/
abbrev comb (u : R) (w : R) : Cx :=
  ofR (R.ofQ (mq 6)) * lineK4 1 u (mq 1) w + (ofR (R.ofQ (-mq 4)) * lineK4 1 (u + R.ofQ 1) (mq 1) w +
    (ofR (R.ofQ (-mq 4)) * lineK4 1 (u + R.ofQ (-1)) (mq 1) w + (lineK4 1 (u + R.ofQ (mq 2)) (mq 1) w +
      lineK4 1 (u + R.ofQ (-mq 2)) (mq 1) w)))

theorem sp_line_far (w : R) : Far 0 0 1 ⟨w, R.ofQ (mq 1)⟩ :=
  line_far (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 1) (Q.le_refl _))) (absQ_ge_pos 1)) w

section Pt
variable {z K S a b E : Cx}

theorem sp_S (hzK : Eqv (z * K) (ofR (R.ofQ 1))) (hcl : Eqv ((z * z * S + a) + b) (ofR (R.ofQ 2))) :
    Eqv S (K * K * (ofR (R.ofQ (mq 2)) + -a + -b)) := by
  have e1 : Eqv S ((z * K) * (z * K) * S) := eqv_symm (eqv_trans (mul_respects (mul_respects hzK hzK) (eqv_refl S))
    (CE.eqv [S] (e1 := .mul (.mul (.const 1) (.const 1)) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)))
  refine eqv_trans e1 (eqv_trans (CE.eqv [z, K, S] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 2))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.mul (.var 0) (.var 0)) (.var 2))) (fun v => by cering) (fun v => by cering))
    (mul_respects (eqv_refl _) ?_))
  have e2 : Eqv (z * z * S) ((z * z * S + a + b) + -a + -b) := CE.eqv [z * z * S, a, b] (e1 := .var 0)
    (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 1))) (.neg (.var 2))) (fun v => by cering)
    (fun v => by cering)
  have e3 : Eqv (ofR (R.ofQ 2)) (ofR (R.ofQ (mq 2))) := ⟨RE.eqv [] (e1 := .const 2) (e2 := .const (mq 2)) fun v => by
    simp only [RE.ev]; decide, R.eqv_refl _⟩
  exact eqv_trans e2 (add_respects (add_respects (eqv_trans hcl e3) (eqv_refl _)) (eqv_refl _))

theorem sp_ab (z : Cx) : Eqv (exp (cI * z) * exp (-cI * z)) (ofR (R.ofQ 1)) := by
  refine eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects ?_) exp_zero)
  exact ⟨RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
      (.add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))) (e2 := .const 0) fun v => by qrc,
    RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))
      (.add (.mul (.neg (.const 0)) (.var 1)) (.mul (.neg (.const 1)) (.var 0)))) (e2 := .const 0) fun v => by qrc⟩

theorem sp_x1 (u : R) (z : Cx) : Eqv (exp (cI * z) * eIm u z) (eIm (u + R.ofQ 1) z) :=
  eqv_trans (mul_respects (exp_respects (sp_I1 z)) (eqv_refl _)) (sp_shift u _ z)

theorem sp_x2 (u : R) (z : Cx) : Eqv (exp (-cI * z) * eIm u z) (eIm (u + R.ofQ (-1)) z) :=
  eqv_trans (mul_respects (exp_respects (sp_I2 z)) (eqv_refl _)) (sp_shift u _ z)

theorem sp_x3 (u : R) (z : Cx) : Eqv (exp (cI * z) * exp (cI * z) * eIm u z) (eIm (u + R.ofQ (mq 2)) z) := by
  refine eqv_trans (CE.eqv [exp (cI * z), eIm u z] (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1))
    (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects (eqv_refl _) (sp_x1 u z)) (eqv_trans (sp_x1 _ z) ?_))
  exact eIm_resp (RE.eqv [u] (e1 := .add (.add (.var 0) (.const 1)) (.const 1)) (e2 := .add (.var 0) (.const (mq 2)))
    fun v => by qrc) z

theorem sp_x4 (u : R) (z : Cx) : Eqv (exp (-cI * z) * exp (-cI * z) * eIm u z) (eIm (u + R.ofQ (-mq 2)) z) := by
  refine eqv_trans (CE.eqv [exp (-cI * z), eIm u z] (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1))
    (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects (eqv_refl _) (sp_x2 u z)) (eqv_trans (sp_x2 _ z) ?_))
  exact eIm_resp (RE.eqv [u] (e1 := .add (.add (.var 0) (.const (-1))) (.const (-1))) (e2 := .add (.var 0) (.const (-mq 2)))
    fun v => by qrc) z

theorem sp_t1 (hS : Eqv S (K * K * (ofR (R.ofQ (mq 2)) + -a + -b))) :
    Eqv (S * S * E) ((K * K * K * K) * ((ofR (R.ofQ (mq 2)) + -a + -b) * (ofR (R.ofQ (mq 2)) + -a + -b) * E)) := by
  refine eqv_trans (mul_respects (mul_respects hS hS) (eqv_refl E)) ?_
  generalize ofR (R.ofQ (mq 2)) + -a + -b = T
  exact CE.eqv [K, T, E] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1))
    (.mul (.mul (.var 0) (.var 0)) (.var 1))) (.var 2))
    (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem sp_fin (Q4 c6 cm4 E X1 X2 X3 X4 aE bE aaE bbE Z : Cx) (h1 : Eqv aE X1) (h2 : Eqv bE X2) (h3 : Eqv aaE X3)
    (h4 : Eqv bbE X4) (hz : Eqv Z (ofR (R.ofQ 0))) :
    Eqv (Q4 * (c6 * E + cm4 * aE + cm4 * bE + aaE + bbE + Z))
      (c6 * (E * Q4) + (cm4 * (X1 * Q4) + (cm4 * (X2 * Q4) + (X3 * Q4 + X4 * Q4)))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (add_respects (add_respects (add_respects (add_respects
    (eqv_refl _) (mul_respects (eqv_refl _) h1)) (mul_respects (eqv_refl _) h2)) h3) h4) hz)) ?_
  exact CE.eqv [Q4, c6, cm4, E, X1, X2, X3, X4]
    (e1 := .mul (.var 0) (.add (.add (.add (.add (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))) (.mul (.var 2) (.var 5)))
      (.var 6)) (.var 7)) (.const 0)))
    (e2 := .add (.mul (.var 1) (.mul (.var 3) (.var 0))) (.add (.mul (.var 2) (.mul (.var 4) (.var 0)))
      (.add (.mul (.var 2) (.mul (.var 5) (.var 0))) (.add (.mul (.var 6) (.var 0)) (.mul (.var 7) (.var 0))))))
    (fun v => by cering) (fun v => by cering)

end Pt

/-- **The pointwise identity** `h(z)e^{iuz} = Σ a_k φ_{u+k}(z)` on `Im z = 1`. -/
theorem sp_point (u w : R) : Eqv (hLine u w) (comb u w) := by
  have hzK : Eqv ((⟨w, R.ofQ (mq 1)⟩ : Cx) * rxKK 1 ⟨w, R.ofQ (mq 1)⟩) (ofR (R.ofQ 1)) := kmul_far (sp_line_far w)
  have hS := sp_S hzK (tfS_closed ⟨w, R.ofQ (mq 1)⟩)
  have t1 := sp_t1 (E := eIm u ⟨w, R.ofQ (mq 1)⟩) hS
  have t2 := sp_T2 (exp (cI * ⟨w, R.ofQ (mq 1)⟩)) (exp (-cI * ⟨w, R.ofQ (mq 1)⟩)) (eIm u ⟨w, R.ofQ (mq 1)⟩)
  have z0 : Eqv (ofR (R.ofQ (mq 2)) * ((exp (cI * ⟨w, R.ofQ (mq 1)⟩) * exp (-cI * ⟨w, R.ofQ (mq 1)⟩) + -ofR (R.ofQ 1)) *
      eIm u ⟨w, R.ofQ (mq 1)⟩)) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_trans (add_respects (sp_ab _) (eqv_refl _)) (add_neg _))
      (eqv_refl _))) (CE.eqv [ofR (R.ofQ (mq 2)), eIm u ⟨w, R.ofQ (mq 1)⟩] (e1 := .mul (.var 0) (.mul (.const 0) (.var 1)))
        (e2 := .const 0) (fun v => by cering) (fun v => by cering))
  exact eqv_trans t1 (eqv_trans (mul_respects (eqv_refl _) t2) (sp_fin _ _ _ _ _ _ _ _ _ _ _ _ _
    (sp_x1 u _) (sp_x2 u _) (sp_x3 u _) (sp_x4 u _) z0))

/-! ## The values -/

/-- `m⁻ = min(m, 0)`. -/
abbrev mneg (m : R) : R := (m + -R.abs m) * R.ofQ (invSucc 1)

theorem mneg_pos {m : R} (h : R.Le (R.ofQ 0) m) : R.Eqv (mneg m) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects (R.add_respects (R.eqv_refl m) (R.neg_respects (R.abs_of_nonneg h))) (R.eqv_refl _))
    (RE.eqv [m] (e1 := .mul (.add (.var 0) (.neg (.var 0))) (.const (invSucc 1))) (e2 := .const 0) fun v => by qrc)

theorem mneg_neg {m : R} (h : R.Le m (R.ofQ 0)) : R.Eqv (mneg m) m := by
  have h0 : R.Le (R.ofQ 0) (-m) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.neg_le_neg h)
  have ha : R.Eqv (R.abs m) (-m) := R.eqv_trans (R.abs_respects (RE.eqv [m] (e1 := .var 0) (e2 := .neg (.neg (.var 0)))
    fun v => by qrc)) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg h0))
  exact R.eqv_trans (R.mul_respects (R.add_respects (R.eqv_refl m) (R.neg_respects ha)) (R.eqv_refl _))
    (RE.eqv [m] (e1 := .mul (.add (.var 0) (.neg (.neg (.var 0)))) (.const (invSucc 1))) (e2 := .var 0) fun v => by qrc)

theorem k4V_resp {m m' : R} (h : R.Eqv m m') : Eqv (k4V m) (k4V m') := by
  have c : Eqv (cIm m) (cIm m') := mul_respects (eqv_refl cI) (show Eqv (ofR m) (ofR m') from ⟨h, R.eqv_refl _⟩)
  exact mul_respects (eqv_refl _) (mul_respects (mul_respects (mul_respects c c) c) (eqv_refl _))

theorem k4V_zero : Eqv (k4V (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  have c : Eqv (cIm (R.ofQ 0)) (ofR (R.ofQ 0)) := ⟨RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.neg (.mul (.const 1)
      (.const 0)))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide⟩
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (mul_respects (mul_respects c c) c) (eqv_refl _))) ?_
  exact CE.eqv [c2pi, rsS3c 0] (e1 := .mul (.var 0) (.mul (.mul (.mul (.const 0) (.const 0)) (.const 0)) (.var 1)))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-- **`∫ φ_m(x + i) dx = −V_{m⁻}`** for `m` of known sign. -/
theorem J_val {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) (hs : R.Le (R.ofQ 0) m ∨ R.Le m (R.ofQ 0))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (lineK4 1 m (mq 1)) ω) (hD : TDecay (lineK4 1 m (mq 1)) K) :
    Eqv (LInt (lineK4 1 m (mq 1)) hU hD) (-k4V (mneg m)) := by
  rcases hs with h | h
  · exact eqv_trans (J_pos hm h hU hD) (eqv_symm (eqv_trans (neg_respects (eqv_trans (k4V_resp (mneg_pos h)) k4V_zero))
      (CE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) (fun v => by simp only [CE.ri, RE.ev]; decide)
        (fun v => by simp only [CE.ri, RE.ev]; decide))))
  · exact eqv_trans (J_neg hm h hU hD) (neg_respects (k4V_resp (R.eqv_symm (mneg_neg h))))

theorem tm13 : Q.Eqv (tm (mq 1) 3) (invSucc 5) := by unfold Q.Eqv; decide

/-- `−(m⁻)³/6`. -/
abbrev spCub (n : R) : R := -(n * n * n) * R.ofQ (invSucc 5)

/-- The combination `Σ a_k c_k`. -/
abbrev gSum (n0 n1 n2 n3 n4 : R) : R :=
  R.ofQ (mq 6) * spCub n0 + R.ofQ (-mq 4) * spCub n1 + R.ofQ (-mq 4) * spCub n2 + spCub n3 + spCub n4

theorem sp_sum (p n0 n1 n2 n3 n4 : R) :
    Eqv (((ofR (R.ofQ (mq 6))) * (ofR (R.ofQ (mq 2) * p * (-(n0 * n0 * n0) * R.ofQ (invSucc 5))))) + (((ofR (R.ofQ (-mq 4))) * (ofR (R.ofQ (mq 2) * p * (-(n1 * n1 * n1) * R.ofQ (invSucc 5))))) + (((ofR (R.ofQ (-mq 4))) * (ofR (R.ofQ (mq 2) * p * (-(n2 * n2 * n2) * R.ofQ (invSucc 5))))) + ((ofR (R.ofQ (mq 2) * p * (-(n3 * n3 * n3) * R.ofQ (invSucc 5)))) + (ofR (R.ofQ (mq 2) * p * (-(n4 * n4 * n4) * R.ofQ (invSucc 5))))))))
      (ofR (R.ofQ (mq 2) * p * gSum n0 n1 n2 n3 n4)) :=
  ⟨RE.eqv [p, n0, n1, n2, n3, n4] (e1 := .add (.add (.mul (.const (mq 6)) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.var 1) (.var 1)) (.var 1))) (.const (invSucc 5))))) (.neg (.mul (.const (0)) (.const (0))))) (.add (.add (.mul (.const (-mq 4)) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.var 2) (.var 2)) (.var 2))) (.const (invSucc 5))))) (.neg (.mul (.const (0)) (.const (0))))) (.add (.add (.mul (.const (-mq 4)) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.var 3) (.var 3)) (.var 3))) (.const (invSucc 5))))) (.neg (.mul (.const (0)) (.const (0))))) (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.var 4) (.var 4)) (.var 4))) (.const (invSucc 5)))) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.var 5) (.var 5)) (.var 5))) (.const (invSucc 5))))))))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.add (.add (.add (.add (.mul (.const (mq 6)) (.mul (.neg (.mul (.mul (.var 1) (.var 1)) (.var 1))) (.const (invSucc 5)))) (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul (.var 2) (.var 2)) (.var 2))) (.const (invSucc 5))))) (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul (.var 3) (.var 3)) (.var 3))) (.const (invSucc 5))))) (.mul (.neg (.mul (.mul (.var 4) (.var 4)) (.var 4))) (.const (invSucc 5)))) (.mul (.neg (.mul (.mul (.var 5) (.var 5)) (.var 5))) (.const (invSucc 5)))))
    fun v => by qrc,
   RE.eqv [p, n0, n1, n2, n3, n4] (e1 := .add (.add (.mul (.const (mq 6)) (.const (0))) (.mul (.const (0)) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.var 1) (.var 1)) (.var 1))) (.const (invSucc 5)))))) (.add (.add (.mul (.const (-mq 4)) (.const (0))) (.mul (.const (0)) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.var 2) (.var 2)) (.var 2))) (.const (invSucc 5)))))) (.add (.add (.mul (.const (-mq 4)) (.const (0))) (.mul (.const (0)) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.var 3) (.var 3)) (.var 3))) (.const (invSucc 5)))))) (.add (.const (0)) (.const (0))))))
    (e2 := .const (0))
    fun v => by qrc⟩



/-- **The cubic B-spline** `g(u) = Σ_k a_k·(−(u+k)⁻³/6)`. -/
abbrev gSpl (u : R) : R :=
  gSum (mneg u) (mneg (u + R.ofQ 1)) (mneg (u + R.ofQ (-1))) (mneg (u + R.ofQ (mq 2))) (mneg (u + R.ofQ (-mq 2)))

/-- **`−V_m = 2π·(−m³/6)`.** -/
theorem k4V_real (m : R) : Eqv (-k4V m) (ofR (R.ofQ (mq 2) * R.pi * (-(m * m * m) * R.ofQ (invSucc 5)))) := by
  have e1 : Eqv c2pi (⟨R.ofQ 0, R.ofQ (mq 2) * R.pi⟩ : Cx) :=
    ⟨R.eqv_refl _, R.mul_respects (RE.eqv [] (e1 := .const 2) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide)
      (R.eqv_refl _)⟩
  have e2 : Eqv (rsS3c 0) (ofR (R.ofQ (invSucc 5))) := ⟨RE.eqv [] (e1 := .const (tm (mq 1) 3)) (e2 := .const (invSucc 5))
    fun v => tm13, R.eqv_refl _⟩
  exact eqv_trans (neg_respects (mul_respects e1 (mul_respects (eqv_refl _) e2))) (sp_V m R.pi)

theorem abs_shift {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) {c : Q} (hc : Q.Le (Q.abs c) (mq 2)) :
    R.Le (R.abs (u + R.ofQ c)) (R.ofQ (mq (Bu + 2))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hu (R.abs_ofQ_le hc)) (R.le_of_eqv (mq_add _ _)))

theorem hY1 : R.Le (R.abs (R.ofQ (mq 1))) (R.ofQ (mq 1)) := R.abs_ofQ_le (mq_abs_le 1)

theorem hF1 : R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ (mq 1))) :=
  R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 1) (Q.le_refl _))) (R.le_abs_self' _)

section Final
variable {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu)))

theorem qa1 : Q.Le (Q.abs (1 : Q)) (mq 2) := by unfold Q.Le Q.abs mq ofInt; decide
theorem qam1 : Q.Le (Q.abs (-1 : Q)) (mq 2) := by unfold Q.Le Q.abs mq ofInt; decide
theorem qa2 : Q.Le (Q.abs (mq 2)) (mq 2) := mq_abs_le 2
theorem qam2 : Q.Le (Q.abs (-mq 2)) (mq 2) := negmq_abs_le 2

theorem hm0 : R.Le (R.abs u) (R.ofQ (mq Bu)) → R.Le (R.abs u) (R.ofQ (mq (Bu + 2))) := fun h =>
  R.le_trans h (R.ofQ_le (mq_le_of (Nat.le_add_right _ _)))

set_option maxRecDepth 4000 in
include hu in
/-- **The inverse transform of the test weight**: `∫ h(x+i) e^{iu(x+i)} dx = 2π·g(u)`, for `u` with `u + k` of known
  sign (`k = 0, ±1, ±2`). -/
theorem spline_ft (s0 : R.Le (R.ofQ 0) u ∨ R.Le u (R.ofQ 0))
    (s1 : R.Le (R.ofQ 0) (u + R.ofQ 1) ∨ R.Le (u + R.ofQ 1) (R.ofQ 0))
    (s2 : R.Le (R.ofQ 0) (u + R.ofQ (-1)) ∨ R.Le (u + R.ofQ (-1)) (R.ofQ 0))
    (s3 : R.Le (R.ofQ 0) (u + R.ofQ (mq 2)) ∨ R.Le (u + R.ofQ (mq 2)) (R.ofQ 0))
    (s4 : R.Le (R.ofQ 0) (u + R.ofQ (-mq 2)) ∨ R.Le (u + R.ofQ (-mq 2)) (R.ofQ 0))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (hLine u) ω) (hD : TDecay (hLine u) K) :
    Eqv (LInt (hLine u) hU hD) (ofR (R.ofQ (mq 2) * R.pi * gSpl u)) := by
  have m0 := hm0 hu
  have m1 := abs_shift hu qa1
  have m2 := abs_shift hu qam1
  have m3 := abs_shift hu qa2
  have m4 := abs_shift hu qam2
  have U0 := (lineK4_loc 1 m0 hY1).2
  have U1 := (lineK4_loc 1 m1 hY1).2
  have U2 := (lineK4_loc 1 m2 hY1).2
  have U3 := (lineK4_loc 1 m3 hY1).2
  have U4 := (lineK4_loc 1 m4 hY1).2
  have D0 := lineK4_tdecay m0 hF1 hY1
  have D1 := lineK4_tdecay m1 hF1 hY1
  have D2 := lineK4_tdecay m2 hF1 hY1
  have D3 := lineK4_tdecay m3 hF1 hY1
  have D4 := lineK4_tdecay m4 hF1 hY1
  have U0c := locuc_cmul (ofR (R.ofQ (mq 6))) U0
  have U1c := locuc_cmul (ofR (R.ofQ (-mq 4))) U1
  have U2c := locuc_cmul (ofR (R.ofQ (-mq 4))) U2
  have D0c := decay_cmul (ofR (R.ofQ (mq 6))) D0
  have D1c := decay_cmul (ofR (R.ofQ (-mq 4))) D1
  have D2c := decay_cmul (ofR (R.ofQ (-mq 4))) D2
  have U34 := locuc_add U3 U4
  have D34 := tdecay_add' D3 D4
  have U234 := locuc_add U2c U34
  have D234 := tdecay_add' D2c D34
  have U1234 := locuc_add U1c U234
  have D1234 := tdecay_add' D1c D234
  have UA := locuc_add U0c U1234
  have DA := tdecay_add' D0c D1234
  have c1 := LInt_congr hU hD UA DA (sp_point u)
  have a1 := LInt_add' U0c D0c U1234 D1234 UA DA
  have a2 := LInt_add' U1c D1c U234 D234 U1234 D1234
  have a3 := LInt_add' U2c D2c U34 D34 U234 D234
  have a4 := LInt_add' U3 D3 U4 D4 U34 D34
  have k0 := LInt_cmul (ofR (R.ofQ (mq 6))) U0 D0 U0c D0c
  have k1 := LInt_cmul (ofR (R.ofQ (-mq 4))) U1 D1 U1c D1c
  have k2 := LInt_cmul (ofR (R.ofQ (-mq 4))) U2 D2 U2c D2c
  have j0 := J_val m0 s0 U0 D0
  have j1 := J_val m1 s1 U1 D1
  have j2 := J_val m2 s2 U2 D2
  have j3 := J_val m3 s3 U3 D3
  have j4 := J_val m4 s4 U4 D4
  refine eqv_trans c1 (eqv_trans a1 (eqv_trans (add_respects (eqv_trans k0 (mul_respects (eqv_refl _) (eqv_trans j0
    (k4V_real _)))) (eqv_trans a2 (add_respects (eqv_trans k1 (mul_respects (eqv_refl _) (eqv_trans j1 (k4V_real _))))
      (eqv_trans a3 (add_respects (eqv_trans k2 (mul_respects (eqv_refl _) (eqv_trans j2 (k4V_real _))))
        (eqv_trans a4 (add_respects (eqv_trans j3 (k4V_real _)) (eqv_trans j4 (k4V_real _))))))))) ?_))
  exact sp_sum R.pi _ _ _ _ _

end Final

end Cx

end TDLean.Constructive

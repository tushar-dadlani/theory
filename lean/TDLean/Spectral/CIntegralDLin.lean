/-
  TDLean.Spectral.CIntegralDLin

  ORACLE: spectral-theory/CIntegralDLin.v

  WHAT IS PROVED. All six Rocq results. For Rocq's Riemann integral: real scalar multiples
  are Riemann integrable (`RI_scal_int`, a witness built from scaled step functions, as the
  Rocq `Riemann_integrable` is data), `∫ l·g = l ∫ g` (`RI_scal_val`) and
  `∫ (l₁u + l₂v) = l₁∫u + l₂∫v` (`RI_lincomb_val`); for `CIntegralD.CintfD` (complex integral
  of Riemann-integrable integrands): additivity, subtraction, and complex scalar multiples
  (`CintfD_add`, `CintfD_sub`, `CintfD_cmul_l`).

  MATHLIB IDENTIFICATIONS. `RiemannInt pr = ∫ x in a..b, f x` (`RiemannInt.RiemannInt_eq`) and
  `CintfD f a b _ _ = ∫ x in a..b, f x` (`CIntegralD.CintfD_eq`), so the value statements are
  `intervalIntegral.integral_add`, `integral_sub`, `integral_const_mul`, with interval
  integrability supplied by the Rocq witnesses (`Riemann_integrable.intervalIntegrable`).

  FINDINGS. All true. The hypothesis `a ≤ b` of every Rocq result is unnecessary and is
  dropped (Rocq needs it for its `RiemannInt_P18` transfer; the witness constructions and
  `intervalIntegral` identities hold for any orientation). Axioms: the standard three.
-/
import TDLean.Spectral.CIntegralD

namespace TDLean.Spectral.CIntegralDLin

open MeasureTheory TDLean.Spectral.RiemannInt TDLean.Spectral.CIntegralD

/-! ## Scaled step functions -/

theorem pos_Rl_map_mul (l : ℝ) (v : List ℝ) (i : ℕ) :
    pos_Rl (v.map (l * ·)) i = l * pos_Rl v i := by
  induction v generalizing i with
  | nil => simp [pos_Rl]
  | cons x v ih => cases i <;> simp_all [pos_Rl]

theorem Int_SF_map_mul (l : ℝ) : ∀ v s : List ℝ, Int_SF (v.map (l * ·)) s = l * Int_SF v s
  | [], _ => by simp [Int_SF]
  | _ :: _, [] => by simp [Int_SF]
  | _ :: _, [_] => by simp [Int_SF]
  | x :: v, y :: z :: k => by
    simp only [List.map_cons, Int_SF] at *
    rw [show List.map (l * ·) v = v.map (l * ·) from rfl, Int_SF_map_mul l v (z :: k)]
    ring

/-- The step function `l · φ`, on `φ`'s subdivision. -/
def scalStep {a b : ℝ} (l : ℝ) (φ : StepFun a b) : StepFun a b where
  fe := fun x => l * φ.fe x
  subdivision := φ.subdivision
  subdivision_val := φ.subdivision_val.map (l * ·)
  pre := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := φ.pre
    exact ⟨h1, h2, h3, by simp [h4], fun i hi x hx => by
      change l * φ.fe x = _; rw [h5 i hi x hx, pos_Rl_map_mul]⟩

theorem RiemannInt_SF_scal {a b : ℝ} (l : ℝ) (φ : StepFun a b) :
    RiemannInt_SF (scalStep l φ) = l * RiemannInt_SF φ := by
  unfold RiemannInt_SF scalStep
  simp only [Int_SF_map_mul]
  split_ifs <;> ring

/-! ## Real scalar multiples and 2-term combinations -/

/-- ORACLE: spectral-theory/CIntegralDLin.v : RI_scal_int.
A real multiple of a Rocq-Riemann-integrable function is Rocq-Riemann-integrable (the
witness: `l·φ`, `|l|·ψ` at tolerance `ε/(|l|+1)`). Rocq's `a ≤ b` is not needed. -/
noncomputable def RI_scal_int (g : ℝ → ℝ) (a b l : ℝ) (pr : Riemann_integrable g a b) :
    Riemann_integrable (fun x => l * g x) a b := fun ε hε =>
  let p := pr (ε / (|l| + 1)) (by positivity)
  ⟨(scalStep l p.1.1, scalStep |l| p.1.2), fun t ht => by
      change |l * g t - l * _| ≤ |l| * _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (p.2.1 t ht) (abs_nonneg l), by
      rw [RiemannInt_SF_scal, abs_mul, abs_abs]
      have h1 : |l| * |RiemannInt_SF p.1.2| ≤ |l| * (ε / (|l| + 1)) :=
        mul_le_mul_of_nonneg_left p.2.2.le (abs_nonneg l)
      have h2 : |l| * (ε / (|l| + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg l]
      linarith⟩

/-- ORACLE: spectral-theory/CIntegralDLin.v : RI_scal_val. (Rocq's `a ≤ b` dropped.) -/
theorem RI_scal_val (g : ℝ → ℝ) (a b l : ℝ) (pr : Riemann_integrable g a b)
    (pr' : Riemann_integrable (fun x => l * g x) a b) :
    RiemannInt pr' = l * RiemannInt pr := by
  rw [RiemannInt_eq, RiemannInt_eq, intervalIntegral.integral_const_mul]

/-- ORACLE: spectral-theory/CIntegralDLin.v : RI_lincomb_val. (Rocq's `a ≤ b` dropped.) -/
theorem RI_lincomb_val (u v : ℝ → ℝ) (a b l1 l2 : ℝ) (pr1 : Riemann_integrable u a b)
    (pr2 : Riemann_integrable v a b)
    (pr : Riemann_integrable (fun x => l1 * u x + l2 * v x) a b) :
    RiemannInt pr = l1 * RiemannInt pr1 + l2 * RiemannInt pr2 := by
  rw [RiemannInt_eq, RiemannInt_eq, RiemannInt_eq, intervalIntegral.integral_add
    (pr1.intervalIntegrable.const_mul l1) (pr2.intervalIntegrable.const_mul l2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-! ## `CintfD` linearity -/

/-- ORACLE: spectral-theory/CIntegralDLin.v : CintfD_add. (Rocq's `a ≤ b` dropped.) -/
theorem CintfD_add (f g : ℝ → ℂ) (a b : ℝ)
    (prFRe : Riemann_integrable (fun t => (f t).re) a b)
    (prFIm : Riemann_integrable (fun t => (f t).im) a b)
    (prGRe : Riemann_integrable (fun t => (g t).re) a b)
    (prGIm : Riemann_integrable (fun t => (g t).im) a b)
    (prSRe : Riemann_integrable (fun t => (f t + g t).re) a b)
    (prSIm : Riemann_integrable (fun t => (f t + g t).im) a b) :
    CintfD (fun t => f t + g t) a b prSRe prSIm
      = CintfD f a b prFRe prFIm + CintfD g a b prGRe prGIm := by
  rw [CintfD_eq, CintfD_eq, CintfD_eq, intervalIntegral.integral_add
    (intervalIntegrable_of_witness prFRe prFIm) (intervalIntegrable_of_witness prGRe prGIm)]

/-- ORACLE: spectral-theory/CIntegralDLin.v : CintfD_sub. (Rocq's `a ≤ b` dropped.) -/
theorem CintfD_sub (f g : ℝ → ℂ) (a b : ℝ)
    (prFRe : Riemann_integrable (fun t => (f t).re) a b)
    (prFIm : Riemann_integrable (fun t => (f t).im) a b)
    (prGRe : Riemann_integrable (fun t => (g t).re) a b)
    (prGIm : Riemann_integrable (fun t => (g t).im) a b)
    (prSRe : Riemann_integrable (fun t => (f t - g t).re) a b)
    (prSIm : Riemann_integrable (fun t => (f t - g t).im) a b) :
    CintfD (fun t => f t - g t) a b prSRe prSIm
      = CintfD f a b prFRe prFIm - CintfD g a b prGRe prGIm := by
  rw [CintfD_eq, CintfD_eq, CintfD_eq, intervalIntegral.integral_sub
    (intervalIntegrable_of_witness prFRe prFIm) (intervalIntegrable_of_witness prGRe prGIm)]

/-- ORACLE: spectral-theory/CIntegralDLin.v : CintfD_cmul_l. (Rocq's `a ≤ b` dropped.) -/
theorem CintfD_cmul_l (c : ℂ) (f : ℝ → ℂ) (a b : ℝ)
    (prFRe : Riemann_integrable (fun t => (f t).re) a b)
    (prFIm : Riemann_integrable (fun t => (f t).im) a b)
    (prSRe : Riemann_integrable (fun t => (c * f t).re) a b)
    (prSIm : Riemann_integrable (fun t => (c * f t).im) a b) :
    CintfD (fun t => c * f t) a b prSRe prSIm = c * CintfD f a b prFRe prFIm := by
  rw [CintfD_eq, CintfD_eq]; exact intervalIntegral.integral_const_mul c f

end TDLean.Spectral.CIntegralDLin

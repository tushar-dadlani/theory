/-
  TDLean.Audit.BridgeDH -- **the Davenport–Heilbronn function in Mathlib: the DFT eigen identity and the functional
  equation (the DH control, part B)**.

  CONTROL, NOT PROGRESS ON RH. The Davenport–Heilbronn function `f(s) = Σ a(n) n^{−s}`, `a = (1, κ, −κ, −1, 0)`
  periodic mod 5, `κ = (√(10 − 2√5) − 2)/(√5 − 1)`, is a function KNOWN TO VIOLATE ITS OWN Riemann hypothesis
  (zeros off the critical line); it has a functional equation of ζ's kind but no Euler product. With the
  constructive certificate `TDLean.Constructive.Cx.dh_wflow_neg` (W1188–W1199: the arithmetic Weil pairing built
  from these data by the tower's recipe is negative at an explicit vector) this shows that the Weil-positivity
  criterion of moves 16–18 is a real constraint which the functional equation alone does not imply. Nothing here
  says anything about ζ; RH stays open.

  Here, with Mathlib's `ZMod.LFunction` (classical axioms; an audit file):
  * **`dft_dhPhi`**: the coefficient vector `Φ = (0, 1, κ, −κ, −1)` on `ZMod 5` is a DFT eigenvector,
    `𝓕 Φ = −i√5·Φ` (finite trigonometry: `sin(π/5) = √(10−2√5)/4`, `sin(2π/5) = √(10−2√5)(1+√5)/8`);
  * **`dh_fe`**: the functional equation `Λ(1 − s) = 5^{s − 1/2}·Λ(s)` for `Λ = completedLFunction Φ`, i.e.
    **`dhLam_fe`**: `Λ_DH(1 − s) = Λ_DH(s)` for `Λ_DH(s) = 5^{s/2}·completedLFunction Φ s` (from Mathlib's
    `completedLFunction_one_sub_odd`);
  * **`dhPhi_natCast`**: `Φ(n mod 5)` is the coefficient `a(n)` used by `TDLean.Constructive.Cx.dhA`
    (`1, κ, −κ, −1, 0` for `n ≡ 1, 2, 3, 4, 0`), and **`dhL_eq_LSeries`**: `LFunction Φ s = Σ Φ(n) n^{−s}` for
    `Re s > 1`.
-/
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace TDLean.Audit.BridgeDH

open Complex ZMod

/-- **The DH constant** `κ = (√(10 − 2√5) − 2)/(√5 − 1) = tan θ ≈ 0.28408`. -/
noncomputable def dhKappa : ℝ := (Real.sqrt (10 - 2 * Real.sqrt 5) - 2) / (Real.sqrt 5 - 1)

/-- **The DH coefficient vector** on `ZMod 5`: `(0, 1, κ, −κ, −1)`. -/
noncomputable def dhPhi : ZMod 5 → ℂ := ![0, 1, (dhKappa : ℂ), -(dhKappa : ℂ), -1]

/-- **The DH function** in Mathlib's terms. -/
noncomputable def dhL (s : ℂ) : ℂ := LFunction dhPhi s

theorem dhPhi_odd : dhPhi.Odd := by
  intro j; fin_cases j <;> simp [dhPhi] <;> rfl

/-! ## Finite trigonometry -/

theorem s5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem s5_gt1 : 1 < Real.sqrt 5 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem s5_lt5 : Real.sqrt 5 < 5 := by nlinarith [s5_sq, Real.sqrt_nonneg 5]

theorem w_sq : Real.sqrt (10 - 2 * Real.sqrt 5) ^ 2 = 10 - 2 * Real.sqrt 5 :=
  Real.sq_sqrt (by linarith [s5_lt5])

theorem sin_pi_div_five : Real.sin (Real.pi / 5) = Real.sqrt (10 - 2 * Real.sqrt 5) / 4 := by
  have hc := Real.cos_pi_div_five
  have hpos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h1 : Real.sin (Real.pi / 5) ^ 2 = (Real.sqrt (10 - 2 * Real.sqrt 5) / 4) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [hc] at this
    rw [div_pow, w_sq]; nlinarith [s5_sq]
  have h2 : 0 ≤ Real.sqrt (10 - 2 * Real.sqrt 5) / 4 := by positivity
  nlinarith [sq_nonneg (Real.sin (Real.pi / 5) - Real.sqrt (10 - 2 * Real.sqrt 5) / 4),
    sq_nonneg (Real.sin (Real.pi / 5) + Real.sqrt (10 - 2 * Real.sqrt 5) / 4)]

theorem sin_two_pi_div_five :
    Real.sin (2 * Real.pi / 5) = Real.sqrt (10 - 2 * Real.sqrt 5) * (1 + Real.sqrt 5) / 8 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul, sin_pi_div_five, Real.cos_pi_div_five]
  ring

/-- `κ(√5 − 1) = √(10 − 2√5) − 2`. -/
theorem kappa_mul : dhKappa * (Real.sqrt 5 - 1) = Real.sqrt (10 - 2 * Real.sqrt 5) - 2 := by
  unfold dhKappa; field_simp [show Real.sqrt 5 - 1 ≠ 0 by linarith [s5_gt1]]

/-- The two real identities behind the eigen relation. -/
theorem trig1 : Real.sin (2 * Real.pi / 5) + dhKappa * Real.sin (Real.pi / 5) = Real.sqrt 5 / 2 := by
  rw [sin_two_pi_div_five, sin_pi_div_five]
  have hk := kappa_mul
  have h5 := s5_sq
  have hw := w_sq
  have hne : Real.sqrt 5 - 1 ≠ 0 := by linarith [s5_gt1]
  have key : (Real.sqrt 5 - 1) * (Real.sqrt (10 - 2 * Real.sqrt 5) * (1 + Real.sqrt 5) / 8 +
      dhKappa * (Real.sqrt (10 - 2 * Real.sqrt 5) / 4) - Real.sqrt 5 / 2) = 0 := by
    rw [show (Real.sqrt 5 - 1) * (Real.sqrt (10 - 2 * Real.sqrt 5) * (1 + Real.sqrt 5) / 8 +
      dhKappa * (Real.sqrt (10 - 2 * Real.sqrt 5) / 4) - Real.sqrt 5 / 2) =
      (Real.sqrt 5 - 1) * (Real.sqrt (10 - 2 * Real.sqrt 5) * (1 + Real.sqrt 5) / 8) +
      (dhKappa * (Real.sqrt 5 - 1)) * (Real.sqrt (10 - 2 * Real.sqrt 5) / 4) - (Real.sqrt 5 - 1) * (Real.sqrt 5 / 2)
      by ring, hk]
    linear_combination (Real.sqrt (10 - 2 * Real.sqrt 5) / 8 - 1 / 2) * h5 + (1 / 4) * hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

theorem trig2 : Real.sin (Real.pi / 5) - dhKappa * Real.sin (2 * Real.pi / 5) = dhKappa * (Real.sqrt 5 / 2) := by
  rw [sin_two_pi_div_five, sin_pi_div_five]
  have hk := kappa_mul
  have h5 := s5_sq
  have hw := w_sq
  have hne : Real.sqrt 5 - 1 ≠ 0 := by linarith [s5_gt1]
  have key : (Real.sqrt 5 - 1) * (Real.sqrt (10 - 2 * Real.sqrt 5) / 4 -
      dhKappa * (Real.sqrt (10 - 2 * Real.sqrt 5) * (1 + Real.sqrt 5) / 8) - dhKappa * (Real.sqrt 5 / 2)) = 0 := by
    rw [show (Real.sqrt 5 - 1) * (Real.sqrt (10 - 2 * Real.sqrt 5) / 4 -
      dhKappa * (Real.sqrt (10 - 2 * Real.sqrt 5) * (1 + Real.sqrt 5) / 8) - dhKappa * (Real.sqrt 5 / 2)) =
      (Real.sqrt 5 - 1) * (Real.sqrt (10 - 2 * Real.sqrt 5) / 4) -
      (dhKappa * (Real.sqrt 5 - 1)) * (Real.sqrt (10 - 2 * Real.sqrt 5) * (1 + Real.sqrt 5) / 8 + Real.sqrt 5 / 2)
      by ring, hk]
    linear_combination (-(1 + Real.sqrt 5) / 8) * hw + (1 / 4) * h5
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

/-! ## The DFT eigen identity -/

theorem psi_int (m : ℤ) : stdAddChar ((m : ZMod 5)) = cexp (2 * Real.pi * I * m / 5) := by
  rw [stdAddChar_coe]; norm_num

theorem e_shift (m q : ℤ) : cexp (2 * Real.pi * I * ((m + 5 * q : ℤ) : ℂ) / 5) = cexp (2 * Real.pi * I * m / 5) := by
  rw [show 2 * (Real.pi : ℂ) * I * ((m + 5 * q : ℤ) : ℂ) / 5 = 2 * Real.pi * I * m / 5 + q * (2 * Real.pi * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem e_pair (r : ℝ) :
    cexp (2 * Real.pi * I * ((-r : ℝ) : ℂ) / 5) - cexp (2 * Real.pi * I * (r : ℂ) / 5) =
      -2 * I * (Real.sin (2 * Real.pi * r / 5) : ℂ) := by
  have h1 : 2 * (Real.pi : ℂ) * I * ((-r : ℝ) : ℂ) / 5 = ((-(2 * Real.pi * r / 5) : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * I * (r : ℂ) / 5 = ((2 * Real.pi * r / 5 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- `stdAddChar` at an integer, reduced to the representatives `−2, …, 2`. -/
theorem psi_red (m r q : ℤ) (h : m = r + 5 * q) : stdAddChar ((m : ZMod 5)) = cexp (2 * Real.pi * I * r / 5) := by
  rw [psi_int, h, e_shift]

theorem sin45 : Real.sin (2 * Real.pi * 2 / 5) = Real.sin (Real.pi / 5) := by
  rw [show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]

theorem sin25 : Real.sin (2 * Real.pi * 1 / 5) = Real.sin (2 * Real.pi / 5) := by ring_nf

/-- The DFT at `k` through the integer representative `v` of `k`: `𝓕Φ(k) = Σ_j Φ(j) ψ(−jv)`. -/
theorem dft_dhPhi_int (k : ZMod 5) (v : ℤ) (hv : (v : ZMod 5) = k) :
    dft dhPhi k = stdAddChar (((-v : ℤ) : ZMod 5)) - stdAddChar (((-4 * v : ℤ) : ZMod 5)) +
      (dhKappa : ℂ) * (stdAddChar (((-2 * v : ℤ) : ZMod 5)) - stdAddChar (((-3 * v : ℤ) : ZMod 5))) := by
  rw [dft_apply, show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  subst hv
  simp only [smul_eq_mul]
  simp [dhPhi]
  ring_nf

theorem e_pairZ (r : ℤ) :
    cexp (2 * Real.pi * I * ((-r : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * (r : ℂ) / 5) =
      -2 * I * (Real.sin (2 * Real.pi * r / 5) : ℂ) := by
  have h := e_pair (r : ℝ)
  push_cast at h ⊢; exact h

theorem s1c : ((Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) / 5) : ℝ) : ℂ) = (Real.sin (2 * Real.pi / 5) : ℂ) := by
  push_cast; ring_nf

theorem s2c : ((Real.sin (2 * Real.pi * ((2 : ℤ) : ℝ) / 5) : ℝ) : ℂ) = (Real.sin (Real.pi / 5) : ℂ) := by
  congr 1; push_cast; exact sin45

theorem trig1c : (Real.sin (2 * Real.pi / 5) : ℂ) + (dhKappa : ℂ) * (Real.sin (Real.pi / 5) : ℂ) =
    (Real.sqrt 5 : ℂ) / 2 := by
  exact_mod_cast trig1

theorem trig2c : (Real.sin (Real.pi / 5) : ℂ) - (dhKappa : ℂ) * (Real.sin (2 * Real.pi / 5) : ℂ) =
    (dhKappa : ℂ) * ((Real.sqrt 5 : ℂ) / 2) := by
  exact_mod_cast trig2

theorem dft_v0 : dft dhPhi 0 = -(I * (Real.sqrt 5 : ℂ)) * dhPhi 0 := by
  rw [dft_dhPhi_int 0 0 (by simp)]; simp [dhPhi]

theorem dft_v1 : dft dhPhi 1 = -(I * (Real.sqrt 5 : ℂ)) * dhPhi 1 := by
  rw [dft_dhPhi_int 1 1 (by simp), psi_red (-1) (-1) 0 (by norm_num), psi_red (-4 * 1) 1 (-1) (by norm_num),
    psi_red (-2 * 1) (-2) 0 (by norm_num), psi_red (-3 * 1) 2 (-1) (by norm_num), e_pairZ 1,
    show ((-2 : ℤ) : ℂ) = ((-(2 : ℤ) : ℤ) : ℂ) from rfl, e_pairZ 2, s1c, s2c]
  simp only [dhPhi]; simp
  have h := trig1c
  push_cast at h ⊢
  linear_combination (-2 * I) * h

theorem dft_v2 : dft dhPhi 2 = -(I * (Real.sqrt 5 : ℂ)) * dhPhi 2 := by
  rw [dft_dhPhi_int 2 2 (by simp), psi_red (-2) (-2) 0 (by norm_num), psi_red (-4 * 2) 2 (-2) (by norm_num),
    psi_red (-2 * 2) 1 (-1) (by norm_num), psi_red (-3 * 2) (-1) (-1) (by norm_num),
    show ((-2 : ℤ) : ℂ) = ((-(2 : ℤ) : ℤ) : ℂ) from rfl, e_pairZ 2,
    show cexp (2 * Real.pi * I * ((1 : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * ((-1 : ℤ) : ℂ) / 5) =
      -(cexp (2 * Real.pi * I * ((-(1 : ℤ) : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * ((1 : ℤ) : ℂ) / 5)) by ring,
    e_pairZ 1, s1c, s2c]
  simp only [dhPhi]; simp
  have h := trig2c
  push_cast at h ⊢
  linear_combination (-2 * I) * h

theorem dft_v3 : dft dhPhi 3 = -(I * (Real.sqrt 5 : ℂ)) * dhPhi 3 := by
  rw [dft_dhPhi_int 3 3 (by simp), psi_red (-3) 2 (-1) (by norm_num), psi_red (-4 * 3) (-2) (-2) (by norm_num),
    psi_red (-2 * 3) (-1) (-1) (by norm_num), psi_red (-3 * 3) 1 (-2) (by norm_num),
    show cexp (2 * Real.pi * I * ((2 : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * ((-2 : ℤ) : ℂ) / 5) =
      -(cexp (2 * Real.pi * I * ((-(2 : ℤ) : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * ((2 : ℤ) : ℂ) / 5)) by ring,
    e_pairZ 2, show ((-1 : ℤ) : ℂ) = ((-(1 : ℤ) : ℤ) : ℂ) from rfl, e_pairZ 1, s1c, s2c]
  simp only [dhPhi]; simp
  have h := trig2c
  push_cast at h ⊢
  linear_combination (2 * I) * h

theorem dft_v4 : dft dhPhi 4 = -(I * (Real.sqrt 5 : ℂ)) * dhPhi 4 := by
  rw [dft_dhPhi_int 4 4 (by simp), psi_red (-4) 1 (-1) (by norm_num), psi_red (-4 * 4) (-1) (-3) (by norm_num),
    psi_red (-2 * 4) 2 (-2) (by norm_num), psi_red (-3 * 4) (-2) (-2) (by norm_num),
    show cexp (2 * Real.pi * I * ((1 : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * ((-1 : ℤ) : ℂ) / 5) =
      -(cexp (2 * Real.pi * I * ((-(1 : ℤ) : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * ((1 : ℤ) : ℂ) / 5)) by ring,
    e_pairZ 1,
    show cexp (2 * Real.pi * I * ((2 : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * ((-2 : ℤ) : ℂ) / 5) =
      -(cexp (2 * Real.pi * I * ((-(2 : ℤ) : ℤ) : ℂ) / 5) - cexp (2 * Real.pi * I * ((2 : ℤ) : ℂ) / 5)) by ring,
    e_pairZ 2, s1c, s2c]
  simp only [dhPhi]; simp
  have h := trig1c
  push_cast at h ⊢
  linear_combination (2 * I) * h

/-- **The DFT eigen identity** `𝓕 Φ = −i√5·Φ`. -/
theorem dft_dhPhi : dft dhPhi = fun j => (-(I * (Real.sqrt 5 : ℂ))) * dhPhi j := by
  funext k
  fin_cases k
  · exact dft_v0
  · exact dft_v1
  · exact dft_v2
  · exact dft_v3
  · exact dft_v4

/-! ## The functional equation -/

theorem five_cpow (s : ℂ) : (5 : ℂ) ^ (s - 1 / 2) = (5 : ℂ) ^ (s - 1) * (Real.sqrt 5 : ℂ) := by
  rw [show s - 1 / 2 = (s - 1) + ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_add _ _ (by norm_num)]
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; push_cast; rfl

/-- **The functional equation of the DH function** (Mathlib's completed L-function of `Φ`):
  `Λ(1 − s) = 5^{s − 1/2}·Λ(s)`. -/
theorem dh_fe (s : ℂ) :
    completedLFunction dhPhi (1 - s) = (5 : ℂ) ^ (s - 1 / 2) * completedLFunction dhPhi s := by
  rw [completedLFunction_one_sub_odd dhPhi_odd, dft_dhPhi, completedLFunction_const_mul, five_cpow]
  push_cast
  linear_combination (-(5 : ℂ) ^ (s - 1) * (Real.sqrt 5 : ℂ) * completedLFunction dhPhi s) * I_sq

/-- `Λ_DH(s) = 5^{s/2}·completedLFunction Φ s` (`= (5/π)^{(s+1)/2} Γ((s+1)/2) f(s)` up to a constant). -/
noncomputable def dhLam (s : ℂ) : ℂ := (5 : ℂ) ^ (s / 2) * completedLFunction dhPhi s

/-- **`Λ_DH(1 − s) = Λ_DH(s)`** — the functional equation of ζ's kind (degree 1, conductor 5, odd Γ-factor). -/
theorem dhLam_fe (s : ℂ) : dhLam (1 - s) = dhLam s := by
  unfold dhLam
  rw [dh_fe, ← mul_assoc, ← Complex.cpow_add _ _ (by norm_num)]
  congr 2; ring

/-! ## The coefficients -/

/-- **`Φ(n mod 5)` is the coefficient `a(n)`** of `TDLean.Constructive.Cx.dhA` (`1, κ, −κ, −1, 0` for
  `n ≡ 1, 2, 3, 4, 0 mod 5`). -/
theorem dhPhi_natCast (n : ℕ) : dhPhi (n : ZMod 5) =
    if n % 5 = 1 then 1 else if n % 5 = 2 then (dhKappa : ℂ) else if n % 5 = 3 then -(dhKappa : ℂ)
      else if n % 5 = 4 then -1 else 0 := by
  rw [← ZMod.natCast_mod n 5]
  have h : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize n % 5 = r at h ⊢
  interval_cases r <;> simp [dhPhi]

/-- **The DH function is the Dirichlet series `Σ Φ(n) n^{−s}`** for `Re s > 1`. -/
theorem dhL_eq_LSeries {s : ℂ} (hs : 1 < s.re) : dhL s = LSeries (fun n => dhPhi n) s :=
  LFunction_eq_LSeries dhPhi hs

end TDLean.Audit.BridgeDH

/-- info: 'TDLean.Audit.BridgeDH.dhKappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dhKappa

/-- info: 'TDLean.Audit.BridgeDH.dhPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dhPhi

/-- info: 'TDLean.Audit.BridgeDH.dhL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dhL

/-- info: 'TDLean.Audit.BridgeDH.dhPhi_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dhPhi_odd

/-- info: 'TDLean.Audit.BridgeDH.s5_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.s5_sq

/-- info: 'TDLean.Audit.BridgeDH.s5_gt1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.s5_gt1

/-- info: 'TDLean.Audit.BridgeDH.s5_lt5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.s5_lt5

/-- info: 'TDLean.Audit.BridgeDH.w_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.w_sq

/-- info: 'TDLean.Audit.BridgeDH.sin_pi_div_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.sin_pi_div_five

/-- info: 'TDLean.Audit.BridgeDH.sin_two_pi_div_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.sin_two_pi_div_five

/-- info: 'TDLean.Audit.BridgeDH.kappa_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.kappa_mul

/-- info: 'TDLean.Audit.BridgeDH.trig1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.trig1

/-- info: 'TDLean.Audit.BridgeDH.trig2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.trig2

/-- info: 'TDLean.Audit.BridgeDH.psi_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.psi_int

/-- info: 'TDLean.Audit.BridgeDH.e_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.e_shift

/-- info: 'TDLean.Audit.BridgeDH.e_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.e_pair

/-- info: 'TDLean.Audit.BridgeDH.psi_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.psi_red

/-- info: 'TDLean.Audit.BridgeDH.sin45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.sin45

/-- info: 'TDLean.Audit.BridgeDH.sin25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.sin25

/-- info: 'TDLean.Audit.BridgeDH.dft_dhPhi_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dft_dhPhi_int

/-- info: 'TDLean.Audit.BridgeDH.e_pairZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.e_pairZ

/-- info: 'TDLean.Audit.BridgeDH.s1c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.s1c

/-- info: 'TDLean.Audit.BridgeDH.s2c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.s2c

/-- info: 'TDLean.Audit.BridgeDH.trig1c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.trig1c

/-- info: 'TDLean.Audit.BridgeDH.trig2c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.trig2c

/-- info: 'TDLean.Audit.BridgeDH.dft_v0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dft_v0

/-- info: 'TDLean.Audit.BridgeDH.dft_v1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dft_v1

/-- info: 'TDLean.Audit.BridgeDH.dft_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dft_v2

/-- info: 'TDLean.Audit.BridgeDH.dft_v3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dft_v3

/-- info: 'TDLean.Audit.BridgeDH.dft_v4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dft_v4

/-- info: 'TDLean.Audit.BridgeDH.dft_dhPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dft_dhPhi

/-- info: 'TDLean.Audit.BridgeDH.five_cpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.five_cpow

/-- info: 'TDLean.Audit.BridgeDH.dh_fe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dh_fe

/-- info: 'TDLean.Audit.BridgeDH.dhLam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dhLam

/-- info: 'TDLean.Audit.BridgeDH.dhLam_fe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dhLam_fe

/-- info: 'TDLean.Audit.BridgeDH.dhPhi_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dhPhi_natCast

/-- info: 'TDLean.Audit.BridgeDH.dhL_eq_LSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeDH.dhL_eq_LSeries

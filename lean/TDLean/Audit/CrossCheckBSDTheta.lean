import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TDLean.Millennium.BSD
import TDLean.Millennium.BSDThetaCoeffBridge

/-!
# CROSS-CHECK (banned imports): theta series of `y² = x³ − x` and the functional equation of `L(E, s)`

Not imported by `TDLean.lean`: it uses mathlib's `HurwitzZeta*` kernels and `AbstractFuncEq`, which
`LEDGER.md` §1 bans from headline dependency graphs. It is the oracle for the from-scratch version
(general Poisson summation + own Mellin argument). Check with
`lake env lean TDLean/Audit/CrossCheckBSDTheta.lean`.


`f(τ) = Σ_{a ≡ 1 (4), c ∈ ℤ} (−1)^c a q^{a² + 4c²} = η(4τ)²η(8τ)²`, on the imaginary axis
`F(y) = f(iy)`, is written as a product of two of mathlib's Hurwitz kernels,
`cosKernel(1/2)(8y) · 4·oddKernel(1/4)(32y)` (`F`, `hasSum_F`).

* `even_sin_eq`: the two-dimensional lattice identity
  `evenKernel(1/2)(4y) · sinKernel(1/4)(y) = 4F(y)` (the change of variables
  `(j, k) ↦ (j + k + 1, k − j)` on `ℤ²`, then symmetrisation under `u ↔ v`, `c ↦ −c`, `u ↦ −u`).
* **`F_transform`: `F(1/(32y)) = 32 y² F(y)`** (Fricke involution, weight 2, level 32,
  root number `+1`), from the kernels' functional equations and `even_sin_eq`.
* `P`: the strong FE pair `φ(x) = F(x/√32)`, `φ(1/x) = x² φ(x)`; `Lambda = P.Λ` is entire and
  **`Lambda_feq : Λ(2 − s) = Λ(s)`**.
* `Lambda_eq`: `Λ(s) = π^{−s} Γ(s) (2/√32)^{−s} Σ c_n n^{−s}` on `Re s > 3/2` (Mellin transform
  termwise, lattice summability from mathlib's Eisenstein bound, regrouping by `a² + 4c²`).
* With the choice-free coefficient identity `aN_W32_eq` (`BSDThetaCoeff`):
  **`L_W32_eq : L(E, s) = Σ c_n n^{−s}`**, **`L_W32_entire`** (entire continuation, the
  analytic half of `BSDAt`) and **`L_W32_functional_equation`**.
-/

namespace TDLean.Millennium.BSD.Theta

open Real Complex HurwitzZeta Filter Topology Asymptotics Set MeasureTheory

/-- The character mod 4 (`sin (π n / 2)`). -/
def chi (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma sin_quarter (n : ℤ) : Real.sin (2 * π * (1 / 4 : ℝ) * n) = chi n := by
  have hn : n = 4 * (n / 4) + n % 4 := (Int.mul_ediv_add_emod n 4).symm
  have h0 := Int.emod_nonneg n (by norm_num : (4:ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 4)
  have key : Real.sin (2 * π * (1 / 4 : ℝ) * n) = Real.sin (π / 2 * ((n % 4 : ℤ) : ℝ)) := by
    rw [show (2 * π * (1 / 4 : ℝ) * n) = π / 2 * ((n % 4 : ℤ) : ℝ) + ((n / 4 : ℤ) : ℝ) * (2 * π) by
      conv_lhs => rw [hn]
      push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ _
  rw [key]
  unfold chi
  interval_cases h : n % 4 <;> simp
  rw [show π / 2 * 3 = π / 2 + π by ring, Real.sin_add_pi]; simp

lemma cos_half (n : ℤ) : Real.cos (2 * π * (1 / 2 : ℝ) * n) = (-1 : ℝ) ^ n.natAbs := by
  rw [show 2 * π * (1 / 2 : ℝ) * n = (n : ℝ) * π by ring]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [Int.cast_natCast, Int.natAbs_natCast]; exact Real.cos_nat_mul_pi _
  · simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast, neg_mul,
      Real.cos_neg]; exact Real.cos_nat_mul_pi _

lemma hasSum_cos {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n.natAbs * rexp (-π * n ^ 2 * t))
      (cosKernel ((1 / 2 : ℝ) : UnitAddCircle) t) := by
  have h := Complex.hasSum_re (hasSum_int_cosKernel (1 / 2 : ℝ) ht)
  simp only [Complex.ofReal_re] at h
  convert h using 1
  ext n
  rw [← cos_half n, Complex.re_mul_ofReal]
  congr 1
  rw [show (2 * π * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ)) = ((2 * π * (1 / 2 : ℝ) * n : ℝ) : ℂ) * I by
    push_cast; ring]
  exact (Complex.exp_ofReal_mul_I_re _).symm

lemma hasSum_sin {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (chi n : ℝ) * n * rexp (-π * n ^ 2 * t))
      (sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t) := by
  have h := Complex.hasSum_re (hasSum_int_sinKernel (1 / 4 : ℝ) ht)
  simp only [Complex.ofReal_re] at h
  convert h using 1
  ext n
  have e : ∀ θ : ℝ, (-I * (n : ℂ) * cexp ((θ : ℂ) * I)).re = n * Real.sin θ := by
    intro θ
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [mul_add, neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im]
    ring
  rw [← sin_quarter n, Complex.re_mul_ofReal]
  rw [show (2 * π * I * ((1 / 4 : ℝ) : ℂ) * (n : ℂ)) = ((2 * π * (1 / 4 : ℝ) * n : ℝ) : ℂ) * I by
    push_cast; ring, e]
  ring

/-! ## The theta function of `y² = x³ − x` -/

/-- Lattice coefficient: `(−1)^c a` if `a ≡ 1 (mod 4)`, else `0`. -/
noncomputable def tc (x : ℤ × ℤ) : ℝ := if x.1 % 4 = 1 then (-1 : ℝ) ^ x.2.natAbs * x.1 else 0

/-- The norm form `a² + 4c²`. -/
def nrm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + 4 * x.2 ^ 2

/-- One term of the theta series `Σ (−1)^c a e^{−2π (a² + 4c²) y}`. -/
noncomputable def term (y : ℝ) (x : ℤ × ℤ) : ℝ := tc x * rexp (-2 * π * nrm x * y)

/-- **The theta function** `F(y) = f(iy)`, `f = η(4τ)²η(8τ)²`, as a product of two Hurwitz
kernels: `Σ_c (−1)^c e^{−8πc²y}` times `Σ_{a ≡ 1 (4)} a e^{−2πa²y}`. -/
noncomputable def F (y : ℝ) : ℝ :=
  cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (8 * y) * (4 * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (32 * y))

lemma summable_abs_of_summable {ι : Type*} {f : ι → ℝ} (h : Summable f) : Summable fun i => ‖f i‖ :=
  summable_norm_iff.mpr h

theorem hasSum_F {y : ℝ} (hy : 0 < y) : HasSum (term y) (F y) := by
  have hA := hasSum_cos (t := 8 * y) (by positivity)
  have hB := (hasSum_int_oddKernel (1 / 4 : ℝ) (x := 32 * y) (by positivity)).mul_left 4
  have hP := hA.mul hB (summable_mul_of_summable_norm (summable_abs_of_summable hA.summable)
    (summable_abs_of_summable hB.summable))
  let g : ℤ × ℤ → ℤ × ℤ := fun p => (4 * p.2 + 1, p.1)
  have hg : Function.Injective g := by
    intro p q h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext h.2 (by omega)
  have hzero : ∀ x, x ∉ Set.range g → term y x = 0 := by
    intro x hx
    have : x.1 % 4 ≠ 1 := by
      intro h1
      exact hx ⟨(x.2, x.1 / 4), by simp only [g]; ext <;> simp <;> omega⟩
    simp [term, tc, this]
  rw [← hg.hasSum_iff hzero]
  convert hP using 1
  ext p
  simp only [Function.comp, g, term, tc, nrm]
  rw [if_pos (by omega)]
  have e : rexp (-2 * π * (((4 * p.2 + 1) ^ 2 + 4 * p.1 ^ 2 : ℤ) : ℝ) * y) =
      rexp (-π * (p.1 : ℝ) ^ 2 * (8 * y)) * rexp (-π * ((p.2 : ℝ) + 1 / 4) ^ 2 * (32 * y)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]; push_cast; ring

/-! ## The lattice identity `evenKernel · sinKernel = 4 F` -/

lemma sgn_int (c : ℤ) : (-1 : ℝ) ^ c.natAbs = ((if c % 2 = 0 then 1 else -1 : ℤ) : ℝ) := by
  rcases Nat.even_or_odd c.natAbs with h | h
  · rw [h.neg_one_pow]
    have : c % 2 = 0 := Int.even_iff.mp (Int.natAbs_even.mp h)
    simp [this]
  · rw [h.neg_one_pow]
    have : c % 2 = 1 := Int.odd_iff.mp (Int.natAbs_odd.mp h)
    simp [this]

lemma chi_shift (u c : ℤ) (hu : u % 2 = 1) :
    chi (u + 2 * c) = (if c % 2 = 0 then 1 else -1) * chi u := by
  unfold chi; split_ifs <;> omega

lemma chi_even (u : ℤ) (hu : u % 2 = 0) : chi u = 0 := by
  unfold chi; split_ifs <;> omega

/-- The symmetric lattice function `χ(u+v)(u+v) e^{−2π(u²+v²)y}`. -/
noncomputable def G (y : ℝ) (x : ℤ × ℤ) : ℝ :=
  (chi (x.1 + x.2) : ℝ) * ((x.1 + x.2 : ℤ) : ℝ) * rexp (-2 * π * ((x.1 ^ 2 + x.2 ^ 2 : ℤ) : ℝ) * y)

lemma hasSum_G {y : ℝ} (hy : 0 < y) :
    HasSum (G y) (evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) *
      sinKernel ((1 / 4 : ℝ) : UnitAddCircle) y) := by
  have hE := hasSum_int_evenKernel (1 / 2 : ℝ) (t := 4 * y) (by positivity)
  have hS := hasSum_sin hy
  have hP := hE.mul hS (summable_mul_of_summable_norm (summable_abs_of_summable hE.summable)
    (summable_abs_of_summable hS.summable))
  -- drop the even `n`
  let g1 : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 2 * p.2 + 1)
  have hg1 : Function.Injective g1 := by
    intro p q h; simp only [g1, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  have hz1 : ∀ x, x ∉ Set.range g1 →
      rexp (-π * ((x.1 : ℝ) + 1 / 2) ^ 2 * (4 * y)) * ((chi x.2 : ℝ) * x.2 * rexp (-π * (x.2 : ℝ) ^ 2 * y)) = 0 := by
    intro x hx
    have : x.2 % 2 = 0 := by
      by_contra h
      exact hx ⟨(x.1, x.2 / 2), by simp only [g1]; ext <;> simp <;> omega⟩
    simp [chi_even _ this]
  have h1 := (hg1.hasSum_iff hz1).mpr hP
  -- change variables `(j, k) ↦ (j + k + 1, k − j)`
  let g2 : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 + p.2 + 1, p.2 - p.1)
  have hg2 : Function.Injective g2 := by
    intro p q h; simp only [g2, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hz2 : ∀ x, x ∉ Set.range g2 → G y x = 0 := by
    intro x hx
    have : (x.1 + x.2) % 2 = 0 := by
      by_contra h
      exact hx ⟨((x.1 - x.2 - 1) / 2, (x.1 + x.2 - 1) / 2), by simp only [g2]; ext <;> simp <;> omega⟩
    simp [G, chi_even _ this]
  rw [← hg2.hasSum_iff hz2]
  convert h1 using 1
  ext p
  simp only [Function.comp, g1, g2, G]
  rw [show p.1 + p.2 + 1 + (p.2 - p.1) = 2 * p.2 + 1 by ring]
  have e : rexp (-2 * π * (((p.1 + p.2 + 1) ^ 2 + (p.2 - p.1) ^ 2 : ℤ) : ℝ) * y) =
      rexp (-π * ((p.1 : ℝ) + 1 / 2) ^ 2 * (4 * y)) * rexp (-π * (((2 * p.2 + 1 : ℤ) : ℝ)) ^ 2 * y) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]; ring

/-- `G` restricted to odd first coordinate. -/
noncomputable def G1 (y : ℝ) (x : ℤ × ℤ) : ℝ := if x.1 % 2 = 1 then G y x else 0

lemma G_zero (y : ℝ) (x : ℤ × ℤ) (h : (x.1 + x.2) % 2 = 0) : G y x = 0 := by
  rw [G, chi_even _ h, Int.cast_zero, zero_mul, zero_mul]

lemma G_swap (y : ℝ) (x : ℤ × ℤ) : G y x.swap = G y x := by
  simp only [G, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm x.2 x.1, add_comm (x.2 ^ 2) (x.1 ^ 2)]

lemma G_eq (y : ℝ) (x : ℤ × ℤ) : G y x = G1 y x + G1 y x.swap := by
  unfold G1
  rw [G_swap, Prod.fst_swap]
  by_cases h1 : x.1 % 2 = 1 <;> by_cases h2 : x.2 % 2 = 1
  · rw [if_pos h1, if_pos h2, G_zero y x (by omega), add_zero]
  · rw [if_pos h1, if_neg h2, add_zero]
  · rw [if_neg h1, if_pos h2, zero_add]
  · rw [if_neg h1, if_neg h2, G_zero y x (by omega), add_zero]

lemma abs_G1_le (y : ℝ) (x : ℤ × ℤ) : ‖G1 y x‖ ≤ ‖G y x‖ := by
  unfold G1; split_ifs <;> simp

/-- `K(u, c) = χ(u) (−1)^c u e^{−2π(u² + 4c²)y}` for odd `u`. -/
noncomputable def K (y : ℝ) (x : ℤ × ℤ) : ℝ :=
  if x.1 % 2 = 1 then (chi x.1 : ℝ) * (-1 : ℝ) ^ x.2.natAbs * x.1 *
    rexp (-2 * π * ((x.1 ^ 2 + 4 * x.2 ^ 2 : ℤ) : ℝ) * y) else 0

lemma hasSum_K {y : ℝ} (hy : 0 < y) :
    HasSum (K y) (evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) *
      sinKernel ((1 / 4 : ℝ) : UnitAddCircle) y / 2) := by
  have hG := hasSum_G hy
  have hs1 : Summable (G1 y) :=
    Summable.of_norm_bounded (summable_abs_of_summable hG.summable) (abs_G1_le y)
  obtain ⟨s1, h1⟩ := hs1
  have h1s : HasSum (G1 y ∘ (Equiv.prodComm ℤ ℤ)) s1 := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr h1
  have h2 : HasSum (G y) (2 * s1) := by
    rw [two_mul]
    have := h1.add h1s
    refine this.congr_fun ?_
    intro x
    exact G_eq y x
  have hs1v : s1 = evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) *
      sinKernel ((1 / 4 : ℝ) : UnitAddCircle) y / 2 := by
    rw [hG.unique h2]; ring
  -- restrict to even second coordinate
  let g : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 2 * p.2)
  have hg : Function.Injective g := by
    intro p q h; simp only [g, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  have hz : ∀ x, x ∉ Set.range g → G1 y x = 0 := by
    intro x hx
    have : x.2 % 2 = 1 := by
      by_contra h
      exact hx ⟨(x.1, x.2 / 2), by simp only [g]; ext <;> simp <;> omega⟩
    unfold G1; split_ifs with h
    · simp [G, chi_even (x.1 + x.2) (by omega)]
    · rfl
  have h3 := (hg.hasSum_iff hz).mpr h1
  -- symmetrise `c ↦ −c`
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  have h3n : HasSum ((G1 y ∘ g) ∘ e) s1 := e.hasSum_iff.mpr h3
  have h4 := (h3.add h3n).div_const 2
  rw [hs1v.symm]
  rw [show (s1 + s1) / 2 = s1 by ring] at h4
  refine h4.congr_fun ?_
  intro p
  simp only [Function.comp, g, G1, G, K, e, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, Equiv.neg_apply]
  split_ifs with hu
  · rw [chi_shift p.1 p.2 hu, show p.1 + 2 * -p.2 = p.1 + 2 * (-p.2) by ring,
      chi_shift p.1 (-p.2) hu, sgn_int p.2]
    have hc : (-p.2) % 2 = 0 ↔ p.2 % 2 = 0 := by omega
    have e1 : ((p.1 ^ 2 + (2 * p.2) ^ 2 : ℤ) : ℝ) = ((p.1 ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℝ) := by
      push_cast; ring
    have e2 : ((p.1 ^ 2 + (2 * -p.2) ^ 2 : ℤ) : ℝ) = ((p.1 ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℝ) := by
      push_cast; ring
    rw [e1, e2]
    by_cases h0 : p.2 % 2 = 0
    · simp only [h0, hc.mpr h0, if_true]; push_cast; ring
    · simp only [h0, (not_congr hc).mpr h0, if_false]; push_cast; ring
  · simp


lemma K_eq (y : ℝ) (x : ℤ × ℤ) : K y x = term y x + term y (-x.1, x.2) := by
  have hn : ((nrm (-x.1, x.2) : ℤ) : ℝ) = ((x.1 ^ 2 + 4 * x.2 ^ 2 : ℤ) : ℝ) := by
    simp only [nrm]; push_cast; ring
  have hn' : ((nrm x : ℤ) : ℝ) = ((x.1 ^ 2 + 4 * x.2 ^ 2 : ℤ) : ℝ) := rfl
  simp only [K, term, tc, hn, hn']
  by_cases h1 : x.1 % 4 = 1
  · have h2 : ¬ (-x.1) % 4 = 1 := by omega
    have hc : chi x.1 = 1 := by unfold chi; simp [h1]
    rw [if_pos (by omega), if_pos h1, if_neg h2, hc]; push_cast; ring
  · by_cases h3 : x.1 % 4 = 3
    · have h2 : (-x.1) % 4 = 1 := by omega
      have hc : chi x.1 = -1 := by unfold chi; simp [h3]
      rw [if_pos (by omega), if_neg h1, if_pos h2, hc]; push_cast; ring
    · have h2 : ¬ (-x.1) % 4 = 1 := by omega
      rw [if_neg (by omega), if_neg h1, if_neg h2]; ring

/-- **The lattice identity**: `evenKernel(1/2)(4y) · sinKernel(1/4)(y) = 4 F(y)`. -/
theorem even_sin_eq {y : ℝ} (hy : 0 < y) :
    evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) * sinKernel ((1 / 4 : ℝ) : UnitAddCircle) y
      = 4 * F y := by
  have hT := hasSum_F hy
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  have hTn : HasSum (term y ∘ e) (F y) := e.hasSum_iff.mpr hT
  have hS : HasSum (K y) (F y + F y) := by
    refine (hT.add hTn).congr_fun ?_
    intro x
    simp only [Function.comp, e, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
      Equiv.neg_apply]
    exact K_eq y x
  have := (hasSum_K hy).unique hS
  linarith

/-! ## The transformation law `F(1/(32y)) = 32 y² F(y)` -/

/-- **Theta transformation** (the Fricke involution on `η(4τ)²η(8τ)²`, root number `+1`). -/
theorem F_transform {y : ℝ} (hy : 0 < y) : F (1 / (32 * y)) = 32 * y ^ 2 * F y := by
  have hE := evenKernel_functional_equation ((1 / 2 : ℝ) : UnitAddCircle) (4 * y)
  have hO := oddKernel_functional_equation ((1 / 4 : ℝ) : UnitAddCircle) (1 / y)
  have h4y : (0 : ℝ) < 4 * y := by positivity
  have hsq : (4 * y) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h4y _).ne'
  have hc : cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (1 / (4 * y)) =
      (4 * y) ^ (1 / 2 : ℝ) * evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) := by
    rw [hE]; field_simp
  have ho : oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (1 / y) =
      y ^ (3 / 2 : ℝ) * sinKernel ((1 / 4 : ℝ) : UnitAddCircle) y := by
    rw [hO, one_div_one_div, Real.div_rpow zero_le_one hy.le, Real.one_rpow, one_div_one_div]
  have h2 : (4 * y) ^ (1 / 2 : ℝ) = 2 * y ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hy.le]
    congr 1
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3 : y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) = y ^ 2 := by
    rw [← Real.rpow_add hy]; norm_num
  have key := even_sin_eq hy
  unfold F
  rw [show 8 * (1 / (32 * y)) = 1 / (4 * y) by field_simp; ring,
    show 32 * (1 / (32 * y)) = 1 / y by field_simp, hc, ho]
  unfold F at key
  calc (4 * y) ^ (1 / 2 : ℝ) * evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) *
        (4 * (y ^ (3 / 2 : ℝ) * sinKernel ((1 / 4 : ℝ) : UnitAddCircle) y))
      = 4 * (2 * (y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ))) *
        (evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) *
          sinKernel ((1 / 4 : ℝ) : UnitAddCircle) y) := by rw [h2]; ring
    _ = _ := by rw [h3, key]; ring

/-! ## The Mellin pair -/

lemma continuousOn_F : ContinuousOn F (Ioi 0) := by
  have h1 : ContinuousOn (fun y : ℝ => cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (8 * y)) (Ioi 0) :=
    (continuousOn_cosKernel _).comp (continuousOn_const.mul continuousOn_id)
      (fun y (hy : 0 < y) => show (0 : ℝ) < 8 * y by positivity)
  have h2 : ContinuousOn (fun y : ℝ => oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (32 * y)) (Ioi 0) :=
    (continuousOn_oddKernel _).comp (continuousOn_const.mul continuousOn_id)
      (fun y (hy : 0 < y) => show (0 : ℝ) < 32 * y by positivity)
  exact h1.mul (continuousOn_const.mul h2)

lemma isBigO_rpow_of_exp {g : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (h : g =O[atTop] fun x => rexp (-p * x))
    (r : ℝ) : g =O[atTop] fun x => x ^ r :=
  h.trans (isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO

lemma F_isBigO : ∃ p, 0 < p ∧ F =O[atTop] fun y => rexp (-p * y) := by
  obtain ⟨p, hp, hO⟩ := isBigO_atTop_oddKernel ((1 / 4 : ℝ) : UnitAddCircle)
  obtain ⟨q, hq, hC⟩ := isBigO_atTop_cosKernel_sub ((1 / 2 : ℝ) : UnitAddCircle)
  have t8 : Tendsto (fun y : ℝ => 8 * y) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have t32 : Tendsto (fun y : ℝ => 32 * y) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have hC1 : (fun x => cosKernel ((1 / 2 : ℝ) : UnitAddCircle) x) =O[atTop] fun _ => (1 : ℝ) := by
    have e1 : (fun x => rexp (-q * x)) =O[atTop] fun _ => (1 : ℝ) := by
      have := (isLittleO_exp_neg_mul_rpow_atTop hq 0).isBigO
      refine this.trans ?_
      exact (isBigO_refl _ _).congr_right (fun x => Real.rpow_zero x)
    have := (hC.trans e1).add (isBigO_refl (fun _ => (1 : ℝ)) atTop)
    simpa using this
  have hA := hC1.comp_tendsto t8
  have hB := ((hO.comp_tendsto t32).const_mul_left 4)
  refine ⟨p * 32, by positivity, ?_⟩
  have := hA.mul hB
  refine (this.congr_left (fun y => by simp [F, Function.comp])).congr_right ?_
  intro y; simp [Function.comp]; ring_nf

/-- `φ(x) = F(x/√32)`, the theta function normalised for the involution `x ↦ 1/x`. -/
noncomputable def phi (x : ℝ) : ℝ := F (x / Real.sqrt 32)

lemma sqrt32_pos : (0 : ℝ) < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt32_sq : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)

theorem phi_feq {x : ℝ} (hx : 0 < x) : phi (1 / x) = x ^ 2 * phi x := by
  have hy : 0 < x / Real.sqrt 32 := div_pos hx sqrt32_pos
  have h := F_transform hy
  have e : 1 / (32 * (x / Real.sqrt 32)) = 1 / x / Real.sqrt 32 := by
    have := sqrt32_pos.ne'
    field_simp
    nlinarith [sqrt32_sq]
  unfold phi
  rw [← e, h, div_pow, sqrt32_sq]
  field_simp

lemma phi_isBigO (r : ℝ) : phi =O[atTop] fun x => x ^ r := by
  obtain ⟨p, hp, h⟩ := F_isBigO
  have t : Tendsto (fun x : ℝ => x / Real.sqrt 32) atTop atTop :=
    tendsto_id.atTop_div_const sqrt32_pos
  refine isBigO_rpow_of_exp (p := p / Real.sqrt 32) (div_pos hp sqrt32_pos) ?_ r
  refine ((h.comp_tendsto t).congr_left (fun x => rfl)).congr_right ?_
  intro x; simp only [Function.comp]; ring_nf

lemma continuousOn_phi : ContinuousOn phi (Ioi 0) :=
  continuousOn_F.comp (continuousOn_id.div_const _)
    (fun x (hx : 0 < x) => show (0 : ℝ) < x / Real.sqrt 32 from div_pos hx sqrt32_pos)

lemma phiC_int : LocallyIntegrableOn (fun x => (phi x : ℂ)) (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn continuousOn_phi).locallyIntegrableOn
    measurableSet_Ioi

lemma phiC_top (r : ℝ) : (fun x => (phi x : ℂ) - 0) =O[atTop] fun x => x ^ r := by
  have h := (phi_isBigO r).norm_left
  refine isBigO_norm_left.mp (h.congr_left fun x => ?_)
  simp [Complex.norm_real]

/-- **The FE pair**: `f = g = φ`, weight `2`, root number `+1`. -/
noncomputable def P : StrongFEPair ℂ where
  f := fun x => (phi x : ℂ)
  g := fun x => (phi x : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := phiC_int
  hg_int := phiC_int
  hk := by norm_num
  hε := one_ne_zero
  h_feq := by
    intro x hx
    simp only [one_mul, smul_eq_mul]
    rw [phi_feq hx, Real.rpow_two]; push_cast; ring
  hf_top := phiC_top
  hg_top := phiC_top
  hf₀ := rfl
  hg₀ := rfl

/-- **The completed L-function** `Λ(s) = ∫₀^∞ φ(x) x^{s−1} dx`. -/
noncomputable def Lambda : ℂ → ℂ := P.Λ

/-- `Λ` is entire. -/
theorem differentiable_Lambda : Differentiable ℂ Lambda := P.differentiable_Λ

/-- **The functional equation** `Λ(2 − s) = Λ(s)`. -/
theorem Lambda_feq (s : ℂ) : Lambda (2 - s) = Lambda s := by
  have h := P.functional_equation s
  simp only [P, one_smul] at h
  exact_mod_cast h

/-! ## The Dirichlet series -/

lemma summable_lat {k : ℝ} (hk : 2 < k) : Summable fun x : ℤ × ℤ => ‖x‖ ^ (-k) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow hk
  rw [← (finTwoArrowEquiv ℤ).summable_iff]
  refine h.congr fun v => ?_
  simp only [Function.comp, finTwoArrowEquiv_apply, EisensteinSeries.norm_eq_max_natAbs,
    Prod.norm_def, Int.norm_eq_abs, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  rfl

lemma norm_le_nrm (x : ℤ × ℤ) : ‖x‖ ^ 2 ≤ ((nrm x : ℤ) : ℝ) := by
  rw [Prod.norm_def, Int.norm_eq_abs, Int.norm_eq_abs]
  simp only [nrm]; push_cast
  rcases le_total |(x.1 : ℝ)| |(x.2 : ℝ)| with h | h
  · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg (x.1 : ℝ)]
  · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg (x.2 : ℝ)]

lemma tc_zero_or (x : ℤ × ℤ) : tc x = 0 ∨ (|tc x| ≤ ‖x‖ ∧ 1 ≤ ‖x‖ ∧ (1 : ℝ) ≤ ((nrm x : ℤ) : ℝ)) := by
  unfold tc
  split_ifs with h
  · right
    have h1 : |(x.1 : ℝ)| ≤ ‖x‖ := by
      rw [Prod.norm_def, Int.norm_eq_abs]; exact le_max_left _ _
    have h2 : (1 : ℝ) ≤ |(x.1 : ℝ)| := by
      have : x.1 ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs this
    refine ⟨?_, h2.trans h1, ?_⟩
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h1
    · have : (1 : ℤ) ≤ nrm x := by
        simp only [nrm]; nlinarith [sq_nonneg x.2, Int.one_le_abs (show x.1 ≠ 0 by omega),
          sq_abs x.1, abs_nonneg x.1]
      exact_mod_cast this
  · left; rfl

/-- `|tc x| / nrm(x)^σ` is summable for `σ > 3/2`. -/
lemma summable_tc {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun x : ℤ × ℤ => |tc x| / ((nrm x : ℤ) : ℝ) ^ σ := by
  refine (summable_lat (k := 2 * σ - 1) (by linarith)).of_nonneg_of_le
    (fun x => div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by
      have := norm_le_nrm x; nlinarith [norm_nonneg x]) _)) (fun x => ?_)
  rcases tc_zero_or x with h | ⟨h1, h2, h3⟩
  · rw [h, abs_zero, zero_div]; exact Real.rpow_nonneg (norm_nonneg _) _
  · have hx : 0 < ‖x‖ := by linarith
    have hn : (‖x‖ ^ 2) ^ σ ≤ ((nrm x : ℤ) : ℝ) ^ σ :=
      Real.rpow_le_rpow (by positivity) (norm_le_nrm x) (by linarith)
    have e : (‖x‖ ^ 2) ^ σ = ‖x‖ ^ (2 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    rw [e] at hn
    have hp : 0 < ‖x‖ ^ (2 * σ) := Real.rpow_pos_of_pos hx _
    calc |tc x| / ((nrm x : ℤ) : ℝ) ^ σ ≤ ‖x‖ / ‖x‖ ^ (2 * σ) :=
          div_le_div₀ hx.le h1 hp hn
      _ = ‖x‖ ^ (-(2 * σ - 1)) := by
          rw [show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hx, Real.rpow_one]

/-- The theta coefficients `c_n = Σ_{a ≡ 1 (4), a² + 4c² = n} (−1)^c a` (as in `BSDThetaCoeff`). -/
noncomputable def cfC (n : ℕ) : ℂ :=
  ((∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, CF.tcTerm n p.1 p.2 : ℤ) : ℂ)

/-- The lattice Dirichlet series term `tc x / nrm(x)^s`. -/
noncomputable def D (s : ℂ) (x : ℤ × ℤ) : ℂ := (tc x : ℂ) / ((((nrm x : ℤ) : ℝ)) : ℂ) ^ s

lemma nrm_nonneg (x : ℤ × ℤ) : 0 ≤ nrm x := by simp only [nrm]; positivity

lemma norm_D (s : ℂ) (x : ℤ × ℤ) : ‖D s x‖ = |tc x| / ((nrm x : ℤ) : ℝ) ^ s.re := by
  rcases tc_zero_or x with h | ⟨_, _, h3⟩
  · simp [D, h]
  · rw [D, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]

lemma mem_box_of_nrm {n : ℕ} {x : ℤ × ℤ} (h : nrm x = n) :
    x ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n := by
  simp only [nrm] at h
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (x.1 + 1), sq_nonneg (x.1 - 1),
    sq_nonneg (x.2 + 1), sq_nonneg (x.2 - 1), sq_nonneg x.1, sq_nonneg x.2]

lemma fiber_sum (s : ℂ) (n : ℕ) :
    ∑' x : (fun x : ℤ × ℤ => (nrm x).toNat) ⁻¹' {n}, D s x = LSeries.term cfC s n := by
  classical
  rw [tsum_subtype ((fun x : ℤ × ℤ => (nrm x).toNat) ⁻¹' {n}) (D s)]
  have hiff : ∀ x : ℤ × ℤ, (nrm x).toNat = n ↔ nrm x = n := by
    intro x; have := nrm_nonneg x; omega
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)]
  · rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [Finset.sum_eq_single (0, 0)]
      · simp [D, tc]
      · intro b hb hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hb
        exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
      · intro h; exact absurd (by simp) h
    · rw [cfC, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Set.indicator_apply]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff]
      unfold CF.tcTerm
      by_cases hx : nrm x = n
      · rw [if_pos hx, D, hx]
        have hx' : x.1 ^ 2 + 4 * x.2 ^ 2 = (n : ℤ) := hx
        unfold tc
        by_cases h4 : x.1 % 4 = 1
        · rw [if_pos h4, if_pos ⟨h4, hx'⟩]; push_cast; rfl
        · rw [if_neg h4, if_neg (fun h => h4 h.1)]; simp
      · rw [if_neg hx, if_neg (fun h => hx h.2)]; simp
  · intro x hx
    rw [Set.indicator_apply, if_neg]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff]
    exact fun h => hx (mem_box_of_nrm h)

/-- **The Dirichlet series**: `Σ_{(a,c)} tc / nrm^s = Σ_n c_n n^{−s}` on `Re s > 3/2`. -/
theorem hasSum_D {s : ℂ} (hs : 3 / 2 < s.re) : HasSum (D s) (LSeries cfC s) := by
  have hsum : Summable (D s) :=
    Summable.of_norm ((summable_tc hs).congr fun x => (norm_D s x).symm)
  have hf := hsum.hasSum.tsum_fiberwise (fun x : ℤ × ℤ => (nrm x).toNat)
  simp only [fiber_sum] at hf
  rw [LSeries, hf.tsum_eq]
  exact hsum.hasSum

/-- The scale `2/√32` of the exponents. -/
noncomputable def cq : ℝ := 2 / Real.sqrt 32

lemma cq_pos : 0 < cq := div_pos (by norm_num) sqrt32_pos

/-- **`Λ` is the completed L-series**: `Λ(s) = π^{−s} Γ(s) (2/√32)^{−s} Σ c_n n^{−s}` on
`Re s > 3/2`. -/
theorem Lambda_eq {s : ℂ} (hs : 3 / 2 < s.re) :
    Lambda s = (π : ℂ) ^ (-s) * Complex.Gamma s / ((cq : ℝ) : ℂ) ^ s * LSeries cfC s := by
  have hs0 : 0 < s.re := by linarith
  have hM := hasSum_mellin_pi_mul (a := fun x : ℤ × ℤ => (tc x : ℂ))
    (q := fun x => cq * ((nrm x : ℤ) : ℝ)) (F := P.f) (s := s) ?_ hs0 ?_ ?_
  · have hD := (hasSum_D hs).mul_left ((π : ℂ) ^ (-s) * Complex.Gamma s / ((cq : ℝ) : ℂ) ^ s)
    refine hM.unique (hD.congr_fun fun x => ?_)
    have hn : (0 : ℝ) ≤ ((nrm x : ℤ) : ℝ) := by exact_mod_cast nrm_nonneg x
    simp only [D]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg cq_pos.le hn]
    ring
  · intro x
    rcases tc_zero_or x with h | ⟨_, _, h3⟩
    · left; simp [h]
    · right; exact mul_pos cq_pos (by linarith)
  · intro t ht
    have h := hasSum_F (y := t / Real.sqrt 32) (div_pos ht sqrt32_pos)
    have h' := Complex.hasSum_ofReal.mpr h
    show HasSum _ ((phi t : ℝ) : ℂ)
    refine h'.congr_fun fun x => ?_
    simp only [term, cq]; push_cast; congr 2; ring
  · refine ((summable_tc hs).mul_left ((cq ^ s.re)⁻¹)).congr fun x => ?_
    have hn : (0 : ℝ) ≤ ((nrm x : ℤ) : ℝ) := by exact_mod_cast nrm_nonneg x
    rw [Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow cq_pos.le hn]
    ring

/-! ## `L(E, s)` for `y² = x³ − x`: entire continuation and functional equation -/

/-- `L(E, s) = Σ c_n n^{−s}`: the L-series of `W32` is the theta Dirichlet series
(`an_W32_eq_theta`, through the choice-free `aN_W32_eq`). -/
theorem L_W32_eq (s : ℂ) : L CF.W32 s = LSeries cfC s := by
  unfold L
  refine LSeries_congr (fun {n} hn => ?_) s
  rw [cfC, an_W32_eq_theta (Nat.pos_of_ne_zero hn)]

/-- The continuation `L(E, s) = Λ(s) (2/√32)^s π^s / Γ(s)`, entire. -/
noncomputable def Lcont (s : ℂ) : ℂ :=
  Lambda s * ((cq : ℝ) : ℂ) ^ s * (π : ℂ) ^ s * (Complex.Gamma s)⁻¹

theorem differentiable_Lcont : Differentiable ℂ Lcont := by
  intro s
  have hc : ((cq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cq_pos.ne'
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (((differentiable_Lambda s).mul (differentiableAt_id.const_cpow (Or.inl hc))).mul
    (differentiableAt_id.const_cpow (Or.inl hp))).mul (Complex.differentiable_one_div_Gamma s)

theorem Lcont_eq {s : ℂ} (hs : 3 / 2 < s.re) : Lcont s = L CF.W32 s := by
  have hc : ((cq : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push_neg
    intro h; exact absurd (Complex.ofReal_eq_zero.mp h) cq_pos.ne'
  have hp : (π : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push_neg
    intro h; exact absurd (Complex.ofReal_eq_zero.mp h) Real.pi_ne_zero
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  rw [Lcont, Lambda_eq hs, L_W32_eq, Complex.cpow_neg]
  field_simp

/-- **`L(E, s)` of `y² = x³ − x` has an entire continuation** (the analytic half of `BSDAt`). -/
theorem L_W32_entire : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    ∀ s : ℂ, 3 / 2 < s.re → G s = L CF.W32 s :=
  ⟨Lcont, differentiable_Lcont, fun _ hs => Lcont_eq hs⟩

/-- **The functional equation of `L(E, s)`**: with `Λ(s) = (√32/2π)^s Γ(s) L(E, s)`
(entire, `differentiable_Lambda`; equal to the completed L-series on `Re s > 3/2`,
`Lambda_eq`, `L_W32_eq`), `Λ(2 − s) = Λ(s)`: conductor `32`, root number `+1`. -/
theorem L_W32_functional_equation :
    Differentiable ℂ Lambda ∧ (∀ s, Lambda (2 - s) = Lambda s) ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      Lambda s = (π : ℂ) ^ (-s) * Complex.Gamma s / ((cq : ℝ) : ℂ) ^ s * L CF.W32 s :=
  ⟨differentiable_Lambda, Lambda_feq, fun s hs => by rw [Lambda_eq hs, L_W32_eq]⟩

end TDLean.Millennium.BSD.Theta


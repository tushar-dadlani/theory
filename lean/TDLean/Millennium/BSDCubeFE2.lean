import TDLean.Millennium.BSDCubeFE1

/-!
# Cube sums `x³ + y³ = p`, functional equation II: the dual lattice coefficients, choice-free

For a prime `p ≡ 5 (mod 9)`, `N = 24p` and the integer dual table `V = VC p` of `BSDCubeFE1`
(`(1 + 2ω) Û = V`), the dual lattice coefficients `Σ_{3a² + b² = n} V(a, b) a` are, with
`c_θ = thetaG (chiI p)` (`Σ_{α primary, N α = m} Tr ψ(α)`):

    cUK 2 0 N V (64m) = −1152 p · c_θ(m)          (`cUK_VC`),
    cUK 2 0 N V n = 0  for 64 ∤ n                  (`cUK_VC_off`),

and the primal coefficients at `24p` are those at `144p` (`cUK_TC24`), so
`cUK 0 2 N (TC p) (4m) = 3 c_θ(m)`.

The proof: both the primal and the dual coefficient are circle sums `Σ_{N γ = m}` (`circ`) of
`Re λ(γ) Tr γ` and `(Re + Im) λ(γ) γ₂` (`cUK_TC_circ`, `cUK_VC_circ`, reindexing
`(a, b) ↦ ((a + b)/2, b)` resp. `(a, b) ↦ ((a + b)/8, a/4)`); the circle is stable under the six
units (`circ_mul`), `λ(εγ) = ε̄ λ(γ)` (`lamC_uW`), and the unit average of the sum of the two
weights vanishes identically (`avg_zero`, a polynomial identity), so the dual circle sum is minus
the primal one (`circ_avg`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (md_eq md_dvd md_lt)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Circle sums -/

/-- `Σ_{N γ = m} f(γ)`. -/
def circ (m : ℕ) (f : ZW → ℤ) : ℤ :=
  tcBox m (fun x y => if x ^ 2 - x * y + y ^ 2 = (m : ℤ) then f ⟨x, y⟩ else 0)

theorem circ_cond {m : ℕ} {f : ZW → ℤ} {x y : ℤ}
    (h : (if x ^ 2 - x * y + y ^ 2 = (m : ℤ) then f ⟨x, y⟩ else 0) ≠ 0) :
    x ^ 2 - x * y + y ^ 2 = (m : ℤ) := by
  by_cases hc : x ^ 2 - x * y + y ^ 2 = (m : ℤ)
  · exact hc
  · exact absurd (if_neg hc) h

/-- **Multiplication by a unit permutes the circle.** -/
theorem circ_mul {μ ν : ZW} (h : ν * μ = 1) (hμ : nW μ = 1) (hν : nW ν = 1) (m : ℕ) (f : ZW → ℤ) :
    circ m (fun z => f (μ * z)) = circ m f := by
  have hh : μ * ν = 1 := by rw [_root_.mul_comm]; exact h
  unfold circ
  refine tcBox_reindex (fun a c => (μ * ⟨a, c⟩).re) (fun a c => (μ * ⟨a, c⟩).im)
    (fun x y => (ν * ⟨x, y⟩).re) (fun x y => (ν * ⟨x, y⟩).im) ?_ ?_
  · intro a c hF
    have hc := circ_cond (f := fun z => f (μ * z)) hF
    have hz : nW (μ * ⟨a, c⟩) = m := by rw [nW_mul, hμ, _root_.one_mul]; exact hc
    unfold nW at hz
    have hb := nbox hz
    have e : ν * (μ * ⟨a, c⟩) = ⟨a, c⟩ := by rw [← _root_.mul_assoc, h, _root_.one_mul]
    refine ⟨hb.1, hb.2, congrArg ZW.re e, congrArg ZW.im e, ?_⟩
    show (if (μ * ⟨a, c⟩).re ^ 2 - (μ * ⟨a, c⟩).re * (μ * ⟨a, c⟩).im + (μ * ⟨a, c⟩).im ^ 2 = (m : ℤ)
      then f ⟨(μ * ⟨a, c⟩).re, (μ * ⟨a, c⟩).im⟩ else 0) = _
    rw [if_pos hz, if_pos hc]
  · intro x y hG
    have hc := circ_cond (f := f) hG
    have hz : nW (ν * ⟨x, y⟩) = m := by rw [nW_mul, hν, _root_.one_mul]; exact hc
    unfold nW at hz
    have hb := nbox hz
    have e : μ * (ν * ⟨x, y⟩) = ⟨x, y⟩ := by rw [← _root_.mul_assoc, hh, _root_.one_mul]
    refine ⟨hb.1, hb.2, congrArg ZW.re e, congrArg ZW.im e, ?_⟩
    show (if (ν * ⟨x, y⟩).re ^ 2 - (ν * ⟨x, y⟩).re * (ν * ⟨x, y⟩).im + (ν * ⟨x, y⟩).im ^ 2 = (m : ℤ)
      then f (μ * ⟨(ν * ⟨x, y⟩).re, (ν * ⟨x, y⟩).im⟩) else 0) = _
    rw [if_pos hz, if_pos hc]
    exact congrArg f e

theorem circ_add (m : ℕ) (f g : ZW → ℤ) : circ m (fun z => f z + g z) = circ m f + circ m g := by
  unfold circ
  rw [← tcBox_add]
  refine tcBox_congr fun x y _ _ => ?_
  by_cases h : x ^ 2 - x * y + y ^ 2 = (m : ℤ)
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; rfl

theorem circ_smul (m : ℕ) (c : ℤ) (f : ZW → ℤ) : circ m (fun z => c * f z) = c * circ m f := by
  unfold circ
  rw [← tcBox_mul]
  refine tcBox_congr fun x y _ _ => ?_
  by_cases h : x ^ 2 - x * y + y ^ 2 = (m : ℤ)
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; ring

theorem circ_zero (m : ℕ) {f : ZW → ℤ} (h : ∀ z, f z = 0) : circ m f = 0 := by
  unfold circ
  refine tcBox_zero fun x y _ _ => ?_
  rw [h]; split <;> rfl

theorem cjW_uW_inv : ∀ k, k < 6 → cjW (uW k) * uW k = 1 := by decide +kernel

theorem nW_cjuW : ∀ k, k < 6 → nW (cjW (uW k)) = 1 := by decide +kernel

theorem circ_uW {k : ℕ} (hk : k < 6) (m : ℕ) (f : ZW → ℤ) : circ m (fun z => f (uW k * z)) = circ m f :=
  circ_mul (cjW_uW_inv k hk) (uW_norm k hk) (nW_cjuW k hk) m f

/-- **Unit averaging**: if the six unit translates of `f` sum to `6g`, then `Σ f = Σ g`. -/
theorem circ_avg (m : ℕ) (f g : ZW → ℤ)
    (h : ∀ z, f z + f (uW 1 * z) + f (uW 2 * z) + f (uW 3 * z) + f (uW 4 * z) + f (uW 5 * z) = 6 * g z) :
    circ m f = circ m g := by
  have e : circ m (fun z => f z + f (uW 1 * z) + f (uW 2 * z) + f (uW 3 * z) + f (uW 4 * z) + f (uW 5 * z)) =
      circ m f + circ m f + circ m f + circ m f + circ m f + circ m f := by
    rw [circ_add, circ_add, circ_add, circ_add, circ_add, circ_uW (by decide), circ_uW (by decide),
      circ_uW (by decide), circ_uW (by decide), circ_uW (by decide)]
  rw [show (fun z => f z + f (uW 1 * z) + f (uW 2 * z) + f (uW 3 * z) + f (uW 4 * z) + f (uW 5 * z)) =
    fun z => 6 * g z from funext h, circ_smul] at e
  omega

/-- **Conjugation permutes the circle.** -/
theorem circ_cj (m : ℕ) (f : ZW → ℤ) : circ m (fun z => f (cjW z)) = circ m f := by
  unfold circ
  refine tcBox_reindex (fun a c => (cjW ⟨a, c⟩).re) (fun a c => (cjW ⟨a, c⟩).im)
    (fun x y => (cjW ⟨x, y⟩).re) (fun x y => (cjW ⟨x, y⟩).im) ?_ ?_
  · intro a c hF
    have hc := circ_cond (f := fun z => f (cjW z)) hF
    have hz : nW (cjW ⟨a, c⟩) = m := by rw [nW_cjW]; exact hc
    unfold nW at hz
    have hb := nbox hz
    have e : cjW (cjW ⟨a, c⟩) = ⟨a, c⟩ := cjW_cjW _
    refine ⟨hb.1, hb.2, congrArg ZW.re e, congrArg ZW.im e, ?_⟩
    show (if (cjW ⟨a, c⟩).re ^ 2 - (cjW ⟨a, c⟩).re * (cjW ⟨a, c⟩).im + (cjW ⟨a, c⟩).im ^ 2 = (m : ℤ)
      then f ⟨(cjW ⟨a, c⟩).re, (cjW ⟨a, c⟩).im⟩ else 0) = _
    rw [if_pos hz, if_pos hc]
  · intro x y hG
    have hc := circ_cond (f := f) hG
    have hz : nW (cjW ⟨x, y⟩) = m := by rw [nW_cjW]; exact hc
    unfold nW at hz
    have hb := nbox hz
    have e : cjW (cjW ⟨x, y⟩) = ⟨x, y⟩ := cjW_cjW _
    refine ⟨hb.1, hb.2, congrArg ZW.re e, congrArg ZW.im e, ?_⟩
    show (if (cjW ⟨x, y⟩).re ^ 2 - (cjW ⟨x, y⟩).re * (cjW ⟨x, y⟩).im + (cjW ⟨x, y⟩).im ^ 2 = (m : ℤ)
      then f (cjW ⟨(cjW ⟨x, y⟩).re, (cjW ⟨x, y⟩).im⟩) else 0) = _
    rw [if_pos hz, if_pos hc]
    exact congrArg f e

/-! ## 2. The unit average of the two weights -/

/-- The primal weight `Re L · Tr γ` plus the dual weight `(Re + Im) L · γ₂`. -/
def wPD (L z : ZW) : ℤ := L.re * trW z + (L.re + L.im) * z.im

theorem avg_zero (L z : ZW) :
    wPD L z + wPD (cjW (uW 1) * L) (uW 1 * z) + wPD (cjW (uW 2) * L) (uW 2 * z) +
      wPD (cjW (uW 3) * L) (uW 3 * z) + wPD (cjW (uW 4) * L) (uW 4 * z) + wPD (cjW (uW 5) * L) (uW 5 * z) =
      6 * (L * z).im := by
  obtain ⟨a, b⟩ := L
  obtain ⟨x, y⟩ := z
  simp only [wPD, trW, uW, cjW, ZW.re_mul, ZW.im_mul]
  ring

/-! ## 3. Residues of the tables -/

section P5

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)
include hp hp9

theorem lamU_fin : ∀ j, j < 6 → etaF (kP (uW j)) * cjW (uW ((2 * j) % 6)) = cjW (uW j) := by
  decide +kernel

/-- **`λ(ε γ) = ε̄ λ(γ)`** for the six units. -/
theorem lamC_uW {j : ℕ} (hj : j < 6) (z : ZW) : lamC p (uW j * z) = cjW (uW j) * lamC p z := by
  rw [lamC_mul hp hp9, lamC_eq hp (p3 hp hp9), etaC_eq hp hp9, chiI_uWk hp hp9 hj, lamU_fin hp hp9 j hj]

/-- The weight of the primal plus the dual sum has vanishing unit average. -/
theorem circ_PD (m : ℕ) : circ m (fun z => (lamC p z).re * trW z) +
    circ m (fun z => ((lamC p z).re + (lamC p z).im) * z.im) = 0 := by
  rw [← circ_add]
  have h1 : circ m (fun z => (lamC p z).re * trW z + ((lamC p z).re + (lamC p z).im) * z.im) =
      circ m (fun z => (lamC p z * z).im) := by
    refine circ_avg m _ _ fun z => ?_
    have h := avg_zero (lamC p z) z
    rw [← lamC_uW hp hp9 (by decide), ← lamC_uW hp hp9 (by decide), ← lamC_uW hp hp9 (by decide),
      ← lamC_uW hp hp9 (by decide), ← lamC_uW hp hp9 (by decide)] at h
    simp only [wPD] at h
    linear_combination h
  have h2 := circ_cj m (fun z => (lamC p z * z).im)
  have h3 : circ m (fun z => (lamC p (cjW z) * cjW z).im) = -circ m (fun z => (lamC p z * z).im) := by
    rw [show -circ m (fun z => (lamC p z * z).im) = (-1) * circ m (fun z => (lamC p z * z).im) by ring, ← circ_smul]
    congr 1
    funext z
    rw [lamC_cj hp hp9, ← cjW_mul]
    simp only [cjW]; ring
  rw [h1]
  omega

theorem wdvd_pair' {a b : ℤ} (ha : ((p * 3 : ℕ) : ℤ) ∣ a) (hb : ((p * 3 : ℕ) : ℤ) ∣ b) :
    WDvd ((p * 3 : ℕ) : ℤ) (⟨a, b⟩ : ZW) := wdvd_iff.mpr ⟨ha, hb⟩

/-- `TC p` on residues mod `N = 6pc`. -/
theorem TC_md {c : ℕ} (hc : 0 < c) (a b : ℤ) :
    TC p (mdP (p * 3 * 2 * c) a) (mdP (p * 3 * 2 * c) b) =
      if (a + b) % 2 = 0 then (lamC p ⟨(a + b) / 2, b⟩).re else 0 := by
  have h5 := p_ge5 hp hp9
  have hN : 0 < p * 3 * 2 * c := Nat.mul_pos (by omega) hc
  obtain ⟨u1, hu1⟩ := md_dvd hN a
  obtain ⟨u2, hu2⟩ := md_dvd hN b
  generalize mdP (p * 3 * 2 * c) a = A at hu1
  generalize mdP (p * 3 * 2 * c) b = B at hu2
  push_cast at hu1 hu2
  obtain ⟨W1, hW1⟩ : ∃ W : ℤ, W = (p : ℤ) * 3 * c * u1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W : ℤ, W = (p : ℤ) * 3 * c * u2 := ⟨_, rfl⟩
  have hA : (A : ℤ) = a + 2 * W1 := by rw [hW1]; linear_combination hu1
  have hB : (B : ℤ) = b + 2 * W2 := by rw [hW2]; linear_combination hu2
  unfold TC
  by_cases h : (a + b) % 2 = 0
  · rw [if_pos (by omega), if_pos h]
    congr 1
    refine lamC_eqv hp hp9 (wdvd_pair' hp hp9 ⟨(c : ℤ) * (u1 + u2), ?_⟩ ⟨2 * (c : ℤ) * u2, ?_⟩)
    · have e1 : (A : ℤ) + B = 2 * (W1 + W2 + (a + b) / 2) := by omega
      have e2 : (a + b) = 2 * ((a + b) / 2) := by omega
      show ((A : ℤ) + B) / 2 - (a + b) / 2 = _
      rw [e1, Int.mul_ediv_cancel_left _ (by decide), hW1, hW2]; push_cast; ring
    · show (B : ℤ) - b = _
      rw [hB, hW2]; push_cast; ring
  · rw [if_neg (by omega), if_neg h]

/-! ## 4. The primal coefficients as a circle sum -/

theorem cond_ab {a b : ℤ} {n : ℕ} {X : ℤ}
    (h : (if ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then X else 0) ≠ 0) :
    a * a + 3 * (b * b) = (n : ℤ) ∧ X ≠ 0 := by
  by_cases hc : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ)
  · rw [if_pos hc] at h; push_cast at hc; exact ⟨by linear_combination hc, h⟩
  · exact absurd (if_neg hc) h

/-- **The primal coefficient is a circle sum**: `Σ_{a² + 3b² = 4m} TC(a, b) a = Σ_{Nγ = m} Re λ(γ) Tr γ`. -/
theorem cUK_TC_circ {c : ℕ} (hc : 0 < c) (m : ℕ) :
    SXT.cUK 0 2 (p * 3 * 2 * c) (TC p) (4 * m) = circ m (fun z => (lamC p z).re * trW z) := by
  rw [cUK_box]
  unfold circ
  symm
  refine tcBox_reindex (fun x y => 2 * x - y) (fun x y => y) (fun a b => (a + b) / 2) (fun a b => b) ?_ ?_
  · intro x y hF
    beta_reduce
    have hc' := circ_cond (f := fun z => (lamC p z).re * trW z) hF
    have hb := nbox hc'
    unfold tcIn at hb
    refine ⟨?_, ?_, by omega, rfl, ?_⟩
    · unfold tcIn; rw [cast4]; exact ⟨by omega, by omega⟩
    · unfold tcIn; rw [cast4]; exact ⟨by omega, by omega⟩
    · have e4 : ((0 + 1 : ℕ) : ℤ) * ((2 * x - y) * (2 * x - y)) + ((2 + 1 : ℕ) : ℤ) * (y * y) = ((4 * m : ℕ) : ℤ) := by
        rw [cast4]; push_cast; linear_combination 4 * hc'
      rw [if_pos e4, if_pos hc', TC_md hp hp9 hc, if_pos (by omega),
        show (2 * x - y + y) / 2 = x by omega]
      unfold trW; rfl
  · intro a b hG
    beta_reduce
    obtain ⟨hcond, hX⟩ := cond_ab hp hp9 hG
    rw [TC_md hp hp9 hc] at hX
    have hpar : (a + b) % 2 = 0 := by
      by_cases h : (a + b) % 2 = 0
      · exact h
      · rw [if_neg h, zero_mul] at hX; exact absurd rfl hX
    have ha : a = 2 * ((a + b) / 2) - b := by omega
    have hn : ((a + b) / 2) ^ 2 - ((a + b) / 2) * b + b ^ 2 = (m : ℤ) := by
      rw [cast4] at hcond
      have h4 : 4 * (((a + b) / 2) ^ 2 - ((a + b) / 2) * b + b ^ 2) = 4 * (m : ℤ) := by
        rw [← hcond]; nth_rewrite 3 [ha]; nth_rewrite 4 [ha]; ring
      exact Int.eq_of_mul_eq_mul_left (by decide) h4
    have hb := nbox hn
    refine ⟨hb.1, hb.2, by omega, rfl, ?_⟩
    rw [if_pos hn]
    rw [if_pos (by rw [cast4] at hcond ⊢; push_cast; linear_combination hcond), TC_md hp hp9 hc, if_pos hpar]
    unfold trW
    rw [show 2 * ((a + b) / 2) - b = a by omega]

/-- The primal coefficients do not depend on the modulus `6pc`. -/
theorem cUK_TC_mod {c c' : ℕ} (hc : 0 < c) (hc' : 0 < c') (n : ℕ) :
    SXT.cUK 0 2 (p * 3 * 2 * c) (TC p) n = SXT.cUK 0 2 (p * 3 * 2 * c') (TC p) n := by
  rw [cUK_box, cUK_box]
  refine tcBox_congr fun a b _ _ => ?_
  rw [TC_md hp hp9 hc, TC_md hp hp9 hc']

theorem NS_p : NS (p : ℤ) = p * 3 * 2 * 24 := by
  unfold NS MS
  rw [Int.natAbs_natCast]; ring

/-- **The primal coefficients mod `24p`**: `Σ_{a² + 3b² = 4m} TC(a, b) a = 3 c_θ(m)`. -/
theorem cUK_TC24 (m : ℕ) : SXT.cUK 0 2 (p * 3 * 2 * 4) (TC p) (4 * m) = 3 * thetaG (chiI p) m := by
  rw [cUK_TC_mod hp hp9 (c' := 24) (by decide) (by decide), ← NS_p hp hp9]
  exact cUK_TC hp (p3 hp hp9) m

theorem cUK_TC24_off (n : ℕ) (hn : n % 4 ≠ 0) : SXT.cUK 0 2 (p * 3 * 2 * 4) (TC p) n = 0 := by
  rw [cUK_TC_mod hp hp9 (c' := 24) (by decide) (by decide), ← NS_p hp hp9]
  exact cUK_TC_off hp (p3 hp hp9) n hn

/-! ## 5. The dual coefficients as a circle sum -/

/-- `V` on residues mod `24p`. -/
theorem VC_md (a b : ℤ) :
    VC p (mdP (p * 3 * 2 * 4) a) (mdP (p * 3 * 2 * 4) b) =
      if a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 then
        96 * p * ((lamC p ⟨(a / 4 + b / 4) / 2, a / 4⟩).re + (lamC p ⟨(a / 4 + b / 4) / 2, a / 4⟩).im)
      else 0 := by
  have h5 := p_ge5 hp hp9
  have hN : 0 < p * 3 * 2 * 4 := by omega
  obtain ⟨u1, hu1⟩ := md_dvd hN a
  obtain ⟨u2, hu2⟩ := md_dvd hN b
  generalize mdP (p * 3 * 2 * 4) a = A at hu1
  generalize mdP (p * 3 * 2 * 4) b = B at hu2
  push_cast at hu1 hu2
  obtain ⟨W1, hW1⟩ : ∃ W : ℤ, W = (p : ℤ) * u1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W : ℤ, W = (p : ℤ) * u2 := ⟨_, rfl⟩
  have hA : (A : ℤ) = a + 24 * W1 := by rw [hW1]; linear_combination hu1
  have hB : (B : ℤ) = b + 24 * W2 := by rw [hW2]; linear_combination hu2
  unfold VC
  by_cases h : a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0
  · have hA4 : (((A / 4 : ℕ)) : ℤ) = a / 4 + 6 * W1 := by omega
    have hB4 : (((B / 4 : ℕ)) : ℤ) = b / 4 + 6 * W2 := by omega
    have hAB : ((((A / 4 + B / 4) / 2 : ℕ)) : ℤ) = (a / 4 + b / 4) / 2 + 3 * (W1 + W2) := by omega
    rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos h, hA4, hAB]
    have e : lamC p ⟨(a / 4 + b / 4) / 2 + 3 * (W1 + W2), a / 4 + 6 * W1⟩ =
        lamC p ⟨(a / 4 + b / 4) / 2, a / 4⟩ :=
      lamC_eqv hp hp9 (wdvd_pair' hp hp9 ⟨u1 + u2, by rw [hW1, hW2]; push_cast; ring⟩
        ⟨2 * u1, by rw [hW1]; push_cast; ring⟩)
    rw [e]
  · rw [if_neg h, if_neg (fun h' => h ⟨by omega, by omega, by omega⟩)]

theorem cond_ab' {a b : ℤ} {n : ℕ} {X : ℤ}
    (h : (if ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then X else 0) ≠ 0) :
    3 * (a * a) + b * b = (n : ℤ) ∧ X ≠ 0 := by
  by_cases hc : ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ)
  · rw [if_pos hc] at h; push_cast at hc; exact ⟨by linear_combination hc, h⟩
  · exact absurd (if_neg hc) h

theorem VC_ne {a b : ℤ} (h : VC p (mdP (p * 3 * 2 * 4) a) (mdP (p * 3 * 2 * 4) b) * a ≠ 0) :
    a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 := by
  rw [VC_md hp hp9] at h
  by_cases h' : a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0
  · exact h'
  · rw [if_neg h', zero_mul] at h; exact absurd rfl h

theorem cast64 (m : ℕ) : (((64 * m : ℕ)) : ℤ) = 64 * (m : ℤ) := by rw [Int.natCast_mul]; rfl

/-- **The dual coefficient is a circle sum**: `Σ_{3a² + b² = 64m} V(a, b) a = 384p Σ_{Nγ = m} (Re + Im) λ(γ) γ₂`. -/
theorem cUK_VC_circ (m : ℕ) :
    SXT.cUK 2 0 (p * 3 * 2 * 4) (VC p) (64 * m) =
      circ m (fun z => (384 * (p : ℤ)) * (((lamC p z).re + (lamC p z).im) * z.im)) := by
  rw [cUK_box]
  unfold circ
  symm
  refine tcBox_reindex (fun x y => 4 * y) (fun x y => 4 * (2 * x - y)) (fun a b => (a / 4 + b / 4) / 2)
    (fun a b => a / 4) ?_ ?_
  · intro x y hF
    beta_reduce
    have hc' := circ_cond (f := fun z => (384 * (p : ℤ)) * (((lamC p z).re + (lamC p z).im) * z.im)) hF
    have hb := nbox hc'
    unfold tcIn at hb
    refine ⟨?_, ?_, by omega, by omega, ?_⟩
    · unfold tcIn; push_cast; exact ⟨by omega, by omega⟩
    · unfold tcIn; push_cast; exact ⟨by omega, by omega⟩
    · have e4 : ((2 + 1 : ℕ) : ℤ) * ((4 * y) * (4 * y)) + ((0 + 1 : ℕ) : ℤ) * ((4 * (2 * x - y)) * (4 * (2 * x - y))) =
          ((64 * m : ℕ) : ℤ) := by
        push_cast; linear_combination 64 * hc'
      rw [if_pos e4, if_pos hc', VC_md hp hp9, if_pos ⟨by omega, by omega, by omega⟩,
        show (4 * y / 4 + 4 * (2 * x - y) / 4) / 2 = x by omega, show 4 * y / 4 = y by omega]
      ring
  · intro a b hG
    beta_reduce
    obtain ⟨hcond, hX⟩ := cond_ab' hp hp9 hG
    obtain ⟨h4a, h4b, hpar⟩ := VC_ne hp hp9 hX
    have ha : a = 4 * (a / 4) := by omega
    have hbb : b = 4 * (2 * ((a / 4 + b / 4) / 2) - a / 4) := by omega
    have hn : ((a / 4 + b / 4) / 2) ^ 2 - ((a / 4 + b / 4) / 2) * (a / 4) + (a / 4) ^ 2 = (m : ℤ) := by
      push_cast at hcond
      generalize (a / 4 + b / 4) / 2 = x at hbb ⊢
      generalize a / 4 = y at ha hbb ⊢
      have h64 : 64 * (x ^ 2 - x * y + y ^ 2) = 64 * (m : ℤ) := by
        rw [← hcond, ha, hbb]; ring
      exact Int.eq_of_mul_eq_mul_left (by decide) h64
    have hb := nbox hn
    refine ⟨hb.1, hb.2, by omega, by omega, ?_⟩
    rw [if_pos hn]
    rw [if_pos (by push_cast at hcond ⊢; linear_combination hcond), VC_md hp hp9, if_pos ⟨h4a, h4b, hpar⟩]
    generalize (lamC p ⟨(a / 4 + b / 4) / 2, a / 4⟩).re = R1
    generalize (lamC p ⟨(a / 4 + b / 4) / 2, a / 4⟩).im = R2
    generalize a / 4 = y at ha ⊢
    rw [ha]; ring

/-- The dual coefficients vanish off `64ℕ`. -/
theorem cUK_VC_off (n : ℕ) (hn : n % 64 ≠ 0) : SXT.cUK 2 0 (p * 3 * 2 * 4) (VC p) n = 0 := by
  rw [cUK_box]
  refine tcBox_zero fun a b _ _ => ?_
  by_cases hG : (if ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then
      VC p (mdP (p * 3 * 2 * 4) a) (mdP (p * 3 * 2 * 4) b) * a else 0) = 0
  · exact hG
  · exfalso
    obtain ⟨hcond, hX⟩ := cond_ab' hp hp9 hG
    obtain ⟨h4a, h4b, hpar⟩ := VC_ne hp hp9 hX
    have ha : a = 4 * (a / 4) := by omega
    have hbb : b = 4 * (2 * ((a / 4 + b / 4) / 2) - a / 4) := by omega
    generalize (a / 4 + b / 4) / 2 = x at hbb
    generalize a / 4 = y at ha hbb
    have h64 : (n : ℤ) = 64 * (x ^ 2 - x * y + y ^ 2) := by rw [← hcond, ha, hbb]; ring
    generalize x ^ 2 - x * y + y ^ 2 = K at h64
    omega

/-- **The dual coefficients**: `Σ_{3a² + b² = 64m} V(a, b) a = −1152 p c_θ(m)`. -/
theorem cUK_VC (m : ℕ) :
    SXT.cUK 2 0 (p * 3 * 2 * 4) (VC p) (64 * m) = -(1152 * (p : ℤ)) * thetaG (chiI p) m := by
  rw [cUK_VC_circ hp hp9, circ_smul]
  have h1 := circ_PD hp hp9 m
  have h2 := cUK_TC_circ hp hp9 (c := 4) (by decide) m
  have h3 := cUK_TC24 hp hp9 m
  linear_combination 384 * (p : ℤ) * h1 + 384 * (p : ℤ) * h2 - 384 * (p : ℤ) * h3

end P5

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_VC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_VC

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_VC_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_VC_off

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_TC24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_TC24

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_TC24_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_TC24_off

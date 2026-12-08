import TDLean.Millennium.BSDCube2FE1
import TDLean.Millennium.BSDCubeFE2

/-!
# Cube sums `x³ + y³ = p`, `p ≡ 2 (mod 9)`, functional equation II: the dual lattice coefficients,
choice-free

For a prime `p ≡ 2 (mod 9)`, `p ≠ 2`, `N = 24p` and the integer dual table `V = VK p` of `BSDCube2FE1`
(`Û = (1 + 2ω) V`), with `c_θ = thetaG (chiI p)`:

    cUK 2 0 N V (192m) = 1152 p · c_θ(m)          (`cUK_VK`),
    cUK 2 0 N V n = 0  for 192 ∤ n                 (`cUK_VK_off`),

and the primal coefficients at `24p` are `cUK 0 2 N (TC p) (4m) = 3 c_θ(m)` (`cUK_TC24K`, copied from
`BSDCubeFE2` for `p ≡ 2`).

The proof: `V(a, b) ≠ 0` forces `(a, b) = (4 Tr γ', −12 γ'₂)` with `κ γ' = ((a + b)/8, a/4)`, so the dual
coefficient is the circle sum `384p Σ_{N γ' = m} (Re − Im) λ(γ') Tr γ'` (`cUK_VK_circ`; `V` is periodic
because `λ` is periodic mod `κp`, `lamC_kapK`), and `Σ Im λ(γ) Tr γ = 0` (`λ(γ̄) = conj λ(γ)`,
`circ_Im0`), while `Σ Re λ(γ) Tr γ = 3 c_θ(m)` is the primal coefficient.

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

theorem etaF2_kap_fin : ∀ a : ℕ, a < 3 → ∀ b : ℕ, b < 3 → ∀ c : ℕ, c < 3 → ∀ d : ℕ, d < 3 →
    etaF2 (kP ((⟨(a : ℤ), (b : ℤ)⟩ : ZW) + kapW * ⟨(c : ℤ), (d : ℤ)⟩)) = etaF2 (kP ⟨(a : ℤ), (b : ℤ)⟩) := by
  decide +kernel

/-- `η` is periodic mod `κ`. -/
theorem etaF2_kap (z t : ZW) : etaF2 (kP (z + kapW * t)) = etaF2 (kP z) := by
  have e : z + kapW * t = (z3 z + kapW * z3 t) + ((3 : ℤ) : ZW) * (⟨z.re / 3, z.im / 3⟩ + kapW * ⟨t.re / 3, t.im / 3⟩) := by
    conv_lhs => rw [z3_dec z, z3_dec t]
    ring
  have h1 : kP (z + kapW * t) = kP (z3 z + kapW * z3 t) := by
    refine kP_congr ?_ ?_
    · rw [e, ZW.re_add, ZW.re_mul ((3 : ℤ) : ZW), re_intCast, im_intCast]
      generalize (z3 z + kapW * z3 t).re = A
      generalize (⟨z.re / 3, z.im / 3⟩ + kapW * ⟨t.re / 3, t.im / 3⟩ : ZW).re = B
      generalize (⟨z.re / 3, z.im / 3⟩ + kapW * ⟨t.re / 3, t.im / 3⟩ : ZW).im = C
      omega
    · rw [e, ZW.im_add, ZW.im_mul ((3 : ℤ) : ZW), re_intCast, im_intCast]
      generalize (z3 z + kapW * z3 t).im = A
      generalize (⟨z.re / 3, z.im / 3⟩ + kapW * ⟨t.re / 3, t.im / 3⟩ : ZW).re = B
      generalize (⟨z.re / 3, z.im / 3⟩ + kapW * ⟨t.re / 3, t.im / 3⟩ : ZW).im = C
      omega
  rw [h1, ← kP_z3 z, etaF2_kap_fin _ (r3_lt _) _ (r3_lt _) _ (r3_lt _) _ (r3_lt _)]

theorem kP_kap (z : ZW) : kP (kapW * z) = 6 := by
  rw [kP_mul, show kP kapW = 6 by decide]
  unfold kcomb
  rw [if_neg (fun h => absurd h.1 (by decide))]

theorem divK_kap (z : ZW) : divK (kapW * z) = z := by
  refine ZW.ext ?_ ?_ <;> simp only [divK, ZW.re_mul, ZW.im_mul] <;> omega

theorem kP6_sum {g : ZW} (h : kP g = 6) : ∃ c : ℤ, g.re + g.im = 3 * c := by
  obtain ⟨c, hc⟩ := kP6_dvd h
  have h1 := congrArg ZW.re hc
  simp only [ZW.re_mul, ZW.im_mul, re_intCast, im_intCast] at h1
  exact ⟨c.re, by linear_combination h1⟩

section P2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

theorem wdvd_pairK' {a b : ℤ} (ha : ((p * 3 : ℕ) : ℤ) ∣ a) (hb : ((p * 3 : ℕ) : ℤ) ∣ b) :
    WDvd ((p * 3 : ℕ) : ℤ) (⟨a, b⟩ : ZW) := wdvd_iff.mpr ⟨ha, hb⟩

/-- `TC p` on residues mod `N = 6pc`. -/
theorem TC_mdK {c : ℕ} (hc : 0 < c) (a b : ℤ) :
    TC p (mdP (p * 3 * 2 * c) a) (mdP (p * 3 * 2 * c) b) =
      if (a + b) % 2 = 0 then (lamC p ⟨(a + b) / 2, b⟩).re else 0 := by
  have h5 := p_ge11 hp hp9 hp2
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
    refine lamC_eqvK hp hp9 hp2 (wdvd_pairK' hp hp9 hp2 ⟨(c : ℤ) * (u1 + u2), ?_⟩ ⟨2 * (c : ℤ) * u2, ?_⟩)
    · have e1 : (A : ℤ) + B = 2 * (W1 + W2 + (a + b) / 2) := by omega
      have e2 : (a + b) = 2 * ((a + b) / 2) := by omega
      show ((A : ℤ) + B) / 2 - (a + b) / 2 = _
      rw [e1, Int.mul_ediv_cancel_left _ (by decide), hW1, hW2]; push_cast; ring
    · show (B : ℤ) - b = _
      rw [hB, hW2]; push_cast; ring
  · rw [if_neg (by omega), if_neg h]

/-! ## 4. The primal coefficients as a circle sum -/

theorem cond_abK {a b : ℤ} {n : ℕ} {X : ℤ}
    (h : (if ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then X else 0) ≠ 0) :
    a * a + 3 * (b * b) = (n : ℤ) ∧ X ≠ 0 := by
  by_cases hc : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ)
  · rw [if_pos hc] at h; push_cast at hc; exact ⟨by linear_combination hc, h⟩
  · exact absurd (if_neg hc) h

/-- **The primal coefficient is a circle sum**: `Σ_{a² + 3b² = 4m} TC(a, b) a = Σ_{Nγ = m} Re λ(γ) Tr γ`. -/
theorem cUK_TC_circK {c : ℕ} (hc : 0 < c) (m : ℕ) :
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
      rw [if_pos e4, if_pos hc', TC_mdK hp hp9 hp2 hc, if_pos (by omega),
        show (2 * x - y + y) / 2 = x by omega]
      unfold trW; rfl
  · intro a b hG
    beta_reduce
    obtain ⟨hcond, hX⟩ := cond_abK hp hp9 hp2 hG
    rw [TC_mdK hp hp9 hp2 hc] at hX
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
    rw [if_pos (by rw [cast4] at hcond ⊢; push_cast; linear_combination hcond), TC_mdK hp hp9 hp2 hc, if_pos hpar]
    unfold trW
    rw [show 2 * ((a + b) / 2) - b = a by omega]

/-- The primal coefficients do not depend on the modulus `6pc`. -/
theorem cUK_TC_modK {c c' : ℕ} (hc : 0 < c) (hc' : 0 < c') (n : ℕ) :
    SXT.cUK 0 2 (p * 3 * 2 * c) (TC p) n = SXT.cUK 0 2 (p * 3 * 2 * c') (TC p) n := by
  rw [cUK_box, cUK_box]
  refine tcBox_congr fun a b _ _ => ?_
  rw [TC_mdK hp hp9 hp2 hc, TC_mdK hp hp9 hp2 hc']

theorem NS_pK : NS (p : ℤ) = p * 3 * 2 * 24 := by
  unfold NS MS
  rw [Int.natAbs_natCast]; ring

/-- **The primal coefficients mod `24p`**: `Σ_{a² + 3b² = 4m} TC(a, b) a = 3 c_θ(m)`. -/
theorem cUK_TC24K (m : ℕ) : SXT.cUK 0 2 (p * 3 * 2 * 4) (TC p) (4 * m) = 3 * thetaG (chiI p) m := by
  rw [cUK_TC_modK hp hp9 hp2 (c' := 24) (by decide) (by decide), ← NS_pK hp hp9 hp2]
  exact cUK_TC hp (p3K hp hp9 hp2) m

theorem cUK_TC24_offK (n : ℕ) (hn : n % 4 ≠ 0) : SXT.cUK 0 2 (p * 3 * 2 * 4) (TC p) n = 0 := by
  rw [cUK_TC_modK hp hp9 hp2 (c' := 24) (by decide) (by decide), ← NS_pK hp hp9 hp2]
  exact cUK_TC_off hp (p3K hp hp9 hp2) n hn

/-! ## 5. The dual coefficients as a circle sum -/


theorem cond_abK' {a b : ℤ} {n : ℕ} {X : ℤ}
    (h : (if ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then X else 0) ≠ 0) :
    3 * (a * a) + b * b = (n : ℤ) ∧ X ≠ 0 := by
  by_cases hc : ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ)
  · rw [if_pos hc] at h; push_cast at hc; exact ⟨by linear_combination hc, h⟩
  · exact absurd (if_neg hc) h


/-! ## The dual coefficients for `p ≡ 2 (mod 9)` -/

/-- **`λ` is periodic mod `κp`.** -/
theorem lamC_kapK (z t : ZW) : lamC p (z + ((p : ℤ) : ZW) * (kapW * t)) = lamC p z := by
  have hp3 := p3K hp hp9 hp2
  rw [lamC_eq hp hp3, lamC_eq hp hp3, etaC_eqK hp hp9 hp2, etaC_eqK hp hp9 hp2,
    show z + ((p : ℤ) : ZW) * (kapW * t) = z + kapW * (((p : ℤ) : ZW) * t) by ring, etaF2_kap,
    chiI_congr hp hp3 (z := z + kapW * (((p : ℤ) : ZW) * t)) (z' := z) ⟨kapW * t, by ring⟩]

/-- `Σ_{Nγ = m} Im λ(γ) Tr γ = 0`. -/
theorem circ_Im0 (m : ℕ) : circ m (fun z => (lamC p z).im * trW z) = 0 := by
  have h := circ_cj m (fun z => (lamC p z).im * trW z)
  beta_reduce at h
  have e : circ m (fun z => (lamC p (cjW z)).im * trW (cjW z)) =
      (-1) * circ m (fun z => (lamC p z).im * trW z) := by
    rw [← circ_smul]
    congr 1
    funext z
    rw [lamC_cjK hp hp9 hp2]
    simp only [cjW, trW]; ring
  rw [e] at h
  omega

/-- `V` on residues mod `24p`. -/
theorem VK_mdK (a b : ℤ) :
    VK p (mdP (p * 3 * 2 * 4) a) (mdP (p * 3 * 2 * 4) b) =
      if a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6 then
        96 * p * ((lamC p (divK ⟨(a / 4 + b / 4) / 2, a / 4⟩)).re - (lamC p (divK ⟨(a / 4 + b / 4) / 2, a / 4⟩)).im)
      else 0 := by
  have h5 := p_ge11 hp hp9 hp2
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
  unfold VK
  by_cases h : a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0
  · have hA4 : (((A / 4 : ℕ)) : ℤ) = a / 4 + 6 * W1 := by omega
    have hAB : ((((A / 4 + B / 4) / 2 : ℕ)) : ℤ) = (a / 4 + b / 4) / 2 + 3 * (W1 + W2) := by omega
    rw [hA4, hAB]
    have hk : kP ⟨(a / 4 + b / 4) / 2 + 3 * (W1 + W2), a / 4 + 6 * W1⟩ = kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ :=
      kP_congr (by show ((a / 4 + b / 4) / 2 + 3 * (W1 + W2)) % 3 = ((a / 4 + b / 4) / 2) % 3; omega)
        (by show (a / 4 + 6 * W1) % 3 = (a / 4) % 3; omega)
    rw [hk]
    by_cases h6 : kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6
    · rw [if_pos (show A % 4 = 0 ∧ B % 4 = 0 ∧ (A / 4 + B / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6 from
          ⟨by omega, by omega, by omega, h6⟩), if_pos ⟨h.1, h.2.1, h.2.2, h6⟩]
      obtain ⟨c, hc⟩ := kP6_sum h6
      have hc' : (a / 4 + b / 4) / 2 + a / 4 = 3 * c := hc
      have e1 : divK ⟨(a / 4 + b / 4) / 2 + 3 * (W1 + W2), a / 4 + 6 * W1⟩ =
          divK ⟨(a / 4 + b / 4) / 2, a / 4⟩ + ⟨3 * W1 - W2, -2 * W2⟩ := by
        refine ZW.ext ?_ ?_ <;> simp only [divK, ZW.re_add, ZW.im_add] <;> omega
      have e2 : (⟨3 * W1 - W2, -2 * W2⟩ : ZW) = ((p : ℤ) : ZW) * (kapW * ⟨-u1 - u2, -2 * u1⟩) := by
        rw [hW1, hW2]
        refine ZW.ext ?_ ?_ <;> simp only [ZW.re_mul, ZW.im_mul, re_intCast, im_intCast] <;> ring
      rw [e1, e2, lamC_kapK hp hp9 hp2]
    · rw [if_neg (show ¬ (A % 4 = 0 ∧ B % 4 = 0 ∧ (A / 4 + B / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6) from
          fun h' => h6 h'.2.2.2),
        if_neg (show ¬ (a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6) from
          fun h' => h6 h'.2.2.2)]
  · rw [if_neg (show ¬ (A % 4 = 0 ∧ B % 4 = 0 ∧ (A / 4 + B / 4) % 2 = 0 ∧
          kP ⟨((((A / 4 + B / 4) / 2 : ℕ)) : ℤ), (((A / 4 : ℕ)) : ℤ)⟩ = 6) from
        fun h' => h ⟨by omega, by omega, by omega⟩),
      if_neg (show ¬ (a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6) from
        fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]

theorem VK_neK {a b : ℤ} (h : VK p (mdP (p * 3 * 2 * 4) a) (mdP (p * 3 * 2 * 4) b) * a ≠ 0) :
    a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6 := by
  rw [VK_mdK hp hp9 hp2] at h
  by_cases h' : a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6
  · exact h'
  · rw [if_neg h', zero_mul] at h; exact absurd rfl h

/-- **The dual coefficient is a circle sum**: `Σ_{3a² + b² = 192m} V(a, b) a = 384p Σ_{Nγ = m} (Re − Im) λ(γ) Tr γ`. -/
theorem cUK_VK_circ (m : ℕ) :
    SXT.cUK 2 0 (p * 3 * 2 * 4) (VK p) (192 * m) =
      circ m (fun z => (384 * (p : ℤ)) * (((lamC p z).re - (lamC p z).im) * trW z)) := by
  rw [cUK_box]
  unfold circ
  symm
  refine tcBox_reindex (fun x y => 4 * (2 * x - y)) (fun x y => -(12 * y))
    (fun a b => (2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) (fun a b => (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) ?_ ?_
  · intro x y hF
    beta_reduce
    have hc' := circ_cond (f := fun z => (384 * (p : ℤ)) * (((lamC p z).re - (lamC p z).im) * trW z)) hF
    have hb := nbox hc'
    unfold tcIn at hb
    refine ⟨?_, ?_, by omega, by omega, ?_⟩
    · unfold tcIn; push_cast; exact ⟨by omega, by omega⟩
    · unfold tcIn; push_cast; exact ⟨by omega, by omega⟩
    · have e4 : ((2 + 1 : ℕ) : ℤ) * ((4 * (2 * x - y)) * (4 * (2 * x - y))) +
          ((0 + 1 : ℕ) : ℤ) * ((-(12 * y)) * (-(12 * y))) = ((192 * m : ℕ) : ℤ) := by
        push_cast; linear_combination 192 * hc'
      have hg : (⟨(4 * (2 * x - y) / 4 + -(12 * y) / 4) / 2, 4 * (2 * x - y) / 4⟩ : ZW) = kapW * ⟨x, y⟩ := by
        refine ZW.ext ?_ ?_ <;> simp only [ZW.re_mul, ZW.im_mul] <;> omega
      rw [if_pos e4, if_pos hc', VK_mdK hp hp9 hp2, hg,
        if_pos (show 4 * (2 * x - y) % 4 = 0 ∧ -(12 * y) % 4 = 0 ∧ (4 * (2 * x - y) / 4 + -(12 * y) / 4) % 2 = 0 ∧
          kP (kapW * ⟨x, y⟩) = 6 from ⟨by omega, by omega, by omega, kP_kap _⟩), divK_kap]
      unfold trW
      ring
  · intro a b hG
    beta_reduce
    obtain ⟨hcond, hX⟩ := cond_abK' hp hp9 hp2 hG
    obtain ⟨h4a, h4b, hpar, h6⟩ := VK_neK hp hp9 hp2 hX
    obtain ⟨c, hc⟩ := kP6_sum h6
    have hc' : (a / 4 + b / 4) / 2 + a / 4 = 3 * c := hc
    have ha : a = 4 * (2 * ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) - (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) := by
      omega
    have hbb : b = -(12 * ((a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3)) := by omega
    have hn : ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) ^ 2 -
        ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) * ((a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) +
        ((a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) ^ 2 = (m : ℤ) := by
      push_cast at hcond
      generalize (2 * (a / 4) - (a / 4 + b / 4) / 2) / 3 = x at ha hbb ⊢
      generalize (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3 = y at ha hbb ⊢
      have h192 : 192 * (x ^ 2 - x * y + y ^ 2) = 192 * (m : ℤ) := by
        rw [← hcond, ha, hbb]; ring
      exact Int.eq_of_mul_eq_mul_left (by decide) h192
    have hb := nbox hn
    refine ⟨hb.1, hb.2, by omega, by omega, ?_⟩
    rw [if_pos hn]
    rw [if_pos (by push_cast at hcond ⊢; linear_combination hcond), VK_mdK hp hp9 hp2, if_pos ⟨h4a, h4b, hpar, h6⟩]
    have key : (2 * ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) - (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) * 4 = a := by
      omega
    rw [show divK ⟨(a / 4 + b / 4) / 2, a / 4⟩ =
      ⟨(2 * (a / 4) - (a / 4 + b / 4) / 2) / 3, (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3⟩ from rfl]
    generalize (lamC p ⟨(2 * (a / 4) - (a / 4 + b / 4) / 2) / 3, (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3⟩).re = R1
    generalize (lamC p ⟨(2 * (a / 4) - (a / 4 + b / 4) / 2) / 3, (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3⟩).im = R2
    unfold trW
    show 384 * (p : ℤ) * ((R1 - R2) * (2 * ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) -
      (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3)) = 96 * (p : ℤ) * (R1 - R2) * a
    generalize (2 * (a / 4) - (a / 4 + b / 4) / 2) / 3 = x at key ⊢
    generalize (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3 = y at key ⊢
    rw [← key]; ring

/-- The dual coefficients vanish off `192ℕ`. -/
theorem cUK_VK_off (n : ℕ) (hn : n % 192 ≠ 0) : SXT.cUK 2 0 (p * 3 * 2 * 4) (VK p) n = 0 := by
  rw [cUK_box]
  refine tcBox_zero fun a b _ _ => ?_
  by_cases hG : (if ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then
      VK p (mdP (p * 3 * 2 * 4) a) (mdP (p * 3 * 2 * 4) b) * a else 0) = 0
  · exact hG
  · exfalso
    obtain ⟨hcond, hX⟩ := cond_abK' hp hp9 hp2 hG
    obtain ⟨h4a, h4b, hpar, h6⟩ := VK_neK hp hp9 hp2 hX
    obtain ⟨c, hc⟩ := kP6_sum h6
    have hc' : (a / 4 + b / 4) / 2 + a / 4 = 3 * c := hc
    have ha : a = 4 * (2 * ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) - (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) := by
      omega
    have hbb : b = -(12 * ((a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3)) := by omega
    generalize (2 * (a / 4) - (a / 4 + b / 4) / 2) / 3 = x at ha hbb
    generalize (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3 = y at ha hbb
    have h192 : (n : ℤ) = 192 * (x ^ 2 - x * y + y ^ 2) := by rw [← hcond, ha, hbb]; ring
    generalize x ^ 2 - x * y + y ^ 2 = K at h192
    omega

/-- **The dual coefficients**: `Σ_{3a² + b² = 192m} V(a, b) a = 1152 p c_θ(m)`. -/
theorem cUK_VK (m : ℕ) :
    SXT.cUK 2 0 (p * 3 * 2 * 4) (VK p) (192 * m) = 1152 * (p : ℤ) * thetaG (chiI p) m := by
  rw [cUK_VK_circ hp hp9 hp2, circ_smul]
  have e : circ m (fun z => ((lamC p z).re - (lamC p z).im) * trW z) =
      circ m (fun z => (lamC p z).re * trW z) + (-1) * circ m (fun z => (lamC p z).im * trW z) := by
    rw [← circ_smul, ← circ_add]; congr 1; funext z; ring
  have h2 := cUK_TC_circK hp hp9 hp2 (c := 4) (by decide) m
  have h3 := cUK_TC24K hp hp9 hp2 m
  rw [e, circ_Im0 hp hp9 hp2, ← h2, h3]; ring

end P2

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_TC24K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_TC24K

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_TC24_offK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_TC24_offK

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_VK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_VK

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_VK_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_VK_off

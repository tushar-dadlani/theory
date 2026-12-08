import TDLean.Millennium.BSDCubeGauss1

/-!
# Cube sums `x³ + y³ = p`, Gauss sums II: the transform of `λ` mod `3p` for `p ≡ 5 (mod 9)`,
choice-free

For a prime `p ≡ 5 (mod 9)` (so `p ≡ 2 mod 3`, inert in `ℤ[ω]`, and `χ_p(1 + ω) = ω²·... `, i.e.
`χ_p(uW k) = uW (2k)`, `chiI_uWk`), the unit `λ = lamC p = η · conj χ_p` of `BSDCubeTable`:

* `η(β) = etaF (kP β)` depends on `β mod 3` only (`etaC_eq`), and `kP (zw)` is determined by
  `kP z`, `kP w` (`kP_mul`, a kernel check on residues mod 3), so **`lamC_mul`**: `λ` is
  multiplicative;
* **`lamC_loc`**: `λ` satisfies `LocW (3p)` (`BSDCubeGauss1`): inverses mod `3p` from `N β` prime
  to `3p`; the witnesses `ν = (1 + p) − pω` (`≡ ω mod 3`, `≡ 1 mod p`, for `(1 − ω) ∣ γ`) and
  `ν = −p + (1 + p)ω` (`≡ 1 mod 3`, `≡ ω mod p`, for `p ∣ γ`), both with `λ(ν) = ω` (here
  `p ≡ 5 mod 9` is used);
* **`dftW_one`**: `L(1) = Σ_{β mod 3p} λ(β) e(β₂/3p) = 3p` — by the CRT (`crt_prodK`,
  `eQ_splitN`) into the `p`-part `Σ_{β mod p} conj χ_p(β) e(xβ₂/p) = p` (row sums, as
  `QG.tau_eq`; `Σ conj χ_p = 0` because `χ_p(ω) ≠ 1`) and the `3`-part
  `Σ_{β mod 3} η(β) e(2β₂/3) = 3` (a kernel check in `ℤ[ω]`);
* **`dftW_lamC`**: `L(γ) = 3p · conj λ(γ)` for every `γ` (root number `+1`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (bsum bsum_respects md_eq md_dvd md_lt nat_cancel bsum_smul esum_mulM
  esum_constZ tau_alg)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Residues mod `3` -/

/-- `kP` of a product. -/
def kcomb (a b : ℕ) : ℕ := if a < 6 ∧ b < 6 then (a + b) % 6 else 6

theorem kP_mul_fin : ∀ a : ℕ, a < 3 → ∀ b : ℕ, b < 3 → ∀ c : ℕ, c < 3 → ∀ d : ℕ, d < 3 →
    kP ((⟨(a : ℤ), (b : ℤ)⟩ : ZW) * ⟨(c : ℤ), (d : ℤ)⟩) = kcomb (kTab a b) (kTab c d) := by decide +kernel

theorem kP6_fin : ∀ a : ℕ, a < 3 → ∀ b : ℕ, b < 3 → kTab a b = 6 →
    ((⟨1, -1⟩ : ZW) * ⟨(a : ℤ), (b : ℤ)⟩).re % 3 = 0 ∧ ((⟨1, -1⟩ : ZW) * ⟨(a : ℤ), (b : ℤ)⟩).im % 3 = 0 := by decide +kernel

/-- `z mod 3`. -/
abbrev z3 (z : ZW) : ZW := ⟨((r3 z.re : ℕ) : ℤ), ((r3 z.im : ℕ) : ℤ)⟩

theorem z3_dec (z : ZW) : z = z3 z + ((3 : ℤ) : ZW) * ⟨z.re / 3, z.im / 3⟩ := by
  refine ZW.ext ?_ ?_
  · rw [ZW.re_add, ZW.re_mul, re_intCast, im_intCast]
    show z.re = ((r3 z.re : ℕ) : ℤ) + (3 * (z.re / 3) - 0 * (z.im / 3))
    rw [r3_cast z.re]
    have := Int.emod_add_ediv z.re 3; omega
  · rw [ZW.im_add, ZW.im_mul, re_intCast, im_intCast]
    show z.im = ((r3 z.im : ℕ) : ℤ) + (3 * (z.im / 3) + 0 * (z.re / 3) - 0 * (z.im / 3))
    rw [r3_cast z.im]
    have := Int.emod_add_ediv z.im 3; omega

theorem kP_z3 (z : ZW) : kP (z3 z) = kP z := by
  refine kP_congr ?_ ?_
  · show ((r3 z.re : ℕ) : ℤ) % 3 = z.re % 3
    rw [r3_cast]; exact Int.emod_emod_of_dvd _ (dvd_refl _)
  · show ((r3 z.im : ℕ) : ℤ) % 3 = z.im % 3
    rw [r3_cast]; exact Int.emod_emod_of_dvd _ (dvd_refl _)

theorem kP_mul (z w : ZW) : kP (z * w) = kcomb (kP z) (kP w) := by
  have e : z * w = z3 z * z3 w + ((3 : ℤ) : ZW) * (⟨z.re / 3, z.im / 3⟩ * z3 w +
      z3 z * ⟨w.re / 3, w.im / 3⟩ + ((3 : ℤ) : ZW) * (⟨z.re / 3, z.im / 3⟩ * ⟨w.re / 3, w.im / 3⟩)) := by
    conv_lhs => rw [z3_dec z, z3_dec w]
    ring
  have h1 : kP (z * w) = kP (z3 z * z3 w) := by
    refine kP_congr ?_ ?_
    · rw [e, ZW.re_add, ZW.re_mul ((3 : ℤ) : ZW), re_intCast, im_intCast]
      generalize (z3 z * z3 w).re = A
      generalize (⟨z.re / 3, z.im / 3⟩ * z3 w + z3 z * ⟨w.re / 3, w.im / 3⟩ +
        ((3 : ℤ) : ZW) * (⟨z.re / 3, z.im / 3⟩ * ⟨w.re / 3, w.im / 3⟩)).re = B
      generalize (⟨z.re / 3, z.im / 3⟩ * z3 w + z3 z * ⟨w.re / 3, w.im / 3⟩ +
        ((3 : ℤ) : ZW) * (⟨z.re / 3, z.im / 3⟩ * ⟨w.re / 3, w.im / 3⟩)).im = C
      omega
    · rw [e, ZW.im_add, ZW.im_mul ((3 : ℤ) : ZW), re_intCast, im_intCast]
      generalize (z3 z * z3 w).im = A
      generalize (⟨z.re / 3, z.im / 3⟩ * z3 w + z3 z * ⟨w.re / 3, w.im / 3⟩ +
        ((3 : ℤ) : ZW) * (⟨z.re / 3, z.im / 3⟩ * ⟨w.re / 3, w.im / 3⟩)).re = B
      generalize (⟨z.re / 3, z.im / 3⟩ * z3 w + z3 z * ⟨w.re / 3, w.im / 3⟩ +
        ((3 : ℤ) : ZW) * (⟨z.re / 3, z.im / 3⟩ * ⟨w.re / 3, w.im / 3⟩)).im = C
      omega
  rw [h1, kP_mul_fin _ (r3_lt _) _ (r3_lt _) _ (r3_lt _) _ (r3_lt _)]
  rfl

/-- `kP γ = 6` (i.e. `(1 − ω) ∣ γ`) gives `3 ∣ (1 − ω)γ`. -/
theorem kP6_dvd {g : ZW} (h : kP g = 6) : WDvd 3 ((⟨1, -1⟩ : ZW) * g) := by
  have e : (⟨1, -1⟩ : ZW) * g = (⟨1, -1⟩ : ZW) * z3 g + ((3 : ℤ) : ZW) * ((⟨1, -1⟩ : ZW) * ⟨g.re / 3, g.im / 3⟩) := by
    conv_lhs => rw [z3_dec g]
    ring
  obtain ⟨h1, h2⟩ := kP6_fin _ (r3_lt g.re) _ (r3_lt g.im) h
  rw [e]
  refine wdvd_add (wdvd_iff.mpr ⟨Int.dvd_of_emod_eq_zero h1, Int.dvd_of_emod_eq_zero h2⟩) ?_
  exact ⟨_, rfl⟩

/-! ## 2. `χ_p` on units and the factor `η` for `p ≡ 5 (mod 9)` -/

/-- `η` as a function of `kP`. -/
def etaF (k : ℕ) : ZW := cjW (uW ((2 * k) % 6)) * uW k

theorem etaF_mul : ∀ a, a < 7 → ∀ b, b < 7 → etaF (kcomb a b) = etaF a * etaF b := by decide +kernel

theorem uW_pow1 : ∀ k, k < 6 → uW k = uW 1 ^ k := by decide +kernel

theorem uW2_pow : ∀ k, k < 6 → uW 2 ^ k = uW ((2 * k) % 6) := by decide +kernel

section P5

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)
include hp hp9

theorem p3 : p % 3 = 2 := by omega

theorem p_ge5 : 5 ≤ p := by omega

theorem chiI_pow (z : ZW) : ∀ k : ℕ, chiI p (z ^ k) = chiI p z ^ k
  | 0 => by
    rw [pow_zero, pow_zero, show (1 : ZW) = ((1 : ℤ) : ZW) by rfl]
    exact chiI_int hp (p3 hp hp9) (fun h => by have := Int.le_of_dvd (by decide) h; have := p_ge5 hp hp9; omega)
  | k + 1 => by rw [pow_succ, pow_succ, chiI_mul hp (p3 hp hp9), chiI_pow z k]

theorem e9_p : e9 (p : ℤ) = 2 := by
  unfold e9
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- **`χ_p(uW k) = uW (2k)`** for `p ≡ 5 (mod 9)`. -/
theorem chiI_uWk {k : ℕ} (hk : k < 6) : chiI p (uW k) = uW ((2 * k) % 6) := by
  have h1 : chiI p (uW 1) = uW 2 := by rw [chiI_uW1 hp (p3 hp hp9), e9_p hp hp9]; rfl
  rw [uW_pow1 k hk, chiI_pow hp hp9, h1, uW2_pow k hk]

theorem chiI_zero : chiI p 0 = 0 := chiI_dvd hp (p3 hp hp9) (wdvd_zero _)

theorem etaC_eq (z : ZW) : etaC p z = etaF (kP z) := by
  unfold etaC etaF
  rcases Nat.lt_or_ge (kP z) 6 with h | h
  · rw [chiI_uWk hp hp9 h]
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    rw [h6, show uW 6 = 0 from rfl, chiI_zero hp hp9, MulZeroClass.mul_zero, MulZeroClass.mul_zero]

theorem etaC_mul (z w : ZW) : etaC p (z * w) = etaC p z * etaC p w := by
  rw [etaC_eq hp hp9, etaC_eq hp hp9, etaC_eq hp hp9, kP_mul]
  exact etaF_mul _ (kP_lt7 z) _ (kP_lt7 w)

/-- **`λ` is multiplicative.** -/
theorem lamC_mul (z w : ZW) : lamC p (z * w) = lamC p z * lamC p w := by
  rw [lamC_eq hp (p3 hp hp9), lamC_eq hp (p3 hp hp9), lamC_eq hp (p3 hp hp9), etaC_mul hp hp9,
    chiI_mul hp (p3 hp hp9), cjW_mul]
  ring

theorem lamC_one : lamC p 1 = 1 := by
  rw [lamC_eq hp (p3 hp hp9), etaC_eq hp hp9, show kP 1 = 0 by decide,
    show (1 : ZW) = ((1 : ℤ) : ZW) by rfl,
    chiI_int hp (p3 hp hp9) (fun h => by have := Int.le_of_dvd (by decide) h; have := p_ge5 hp hp9; omega)]
  decide

theorem chiI_ne_zero {z : ZW} (hz : ¬ WDvd p z) : chiI p z ≠ 0 := by
  obtain ⟨hk, -⟩ := chiKI_spec hp (p3 hp hp9) hz
  unfold chiI
  rcases hk with h | h | h <;> rw [h] <;> decide

theorem lamC_zero_cases {g : ZW} (h : lamC p g = 0) : kP g = 6 ∨ (kP g < 6 ∧ WDvd p g) := by
  rcases Nat.lt_or_ge (kP g) 6 with hk | hk
  · refine Or.inr ⟨hk, ?_⟩
    unfold lamC at h
    rcases zw_mul_eq_zero h with h1 | h1
    · have h2 : chiI p (uW (kP g) * g) = 0 := by
        have := congrArg cjW h1; rwa [cjW_cjW] at this
      rcases wdvd_dec hp (p3 hp hp9) (uW (kP g) * g) with hd | hd
      · have := wdvd_mul_left (cjW (uW (kP g))) hd
        rwa [← _root_.mul_assoc, _root_.mul_comm (cjW _), uW_inv_fin _ hk, _root_.one_mul] at this
      · exact absurd h2 (chiI_ne_zero hp hp9 hd)
    · exact absurd h1 (uW_ne_zero _ hk)
  · exact Or.inl (by have := kP_lt7 g; omega)

theorem p_dvd_three_false : ¬ (p : ℤ) ∣ 3 := fun h => by
  have := Int.le_of_dvd (by decide) h; have := p_ge5 hp hp9; omega

theorem dvd_p3 {X : ℤ} (h3 : (3 : ℤ) ∣ X) (hp' : (p : ℤ) ∣ X) : (((p * 3 : ℕ) : ℤ)) ∣ X := by
  obtain ⟨c, hc⟩ := h3
  rw [hc] at hp'
  rcases zdvd_mul hp _ _ hp' with h | ⟨d, hd⟩
  · exact absurd h (p_dvd_three_false hp hp9)
  · exact ⟨d, by rw [hc, hd]; push_cast; ring⟩

theorem lamC_inv {z : ZW} (hz : lamC p z ≠ 0) : ∃ w : ZW, WDvd ((p * 3 : ℕ) : ℤ) (z * w - 1) := by
  have hk : kP z < 6 := by
    rcases Nat.lt_or_ge (kP z) 6 with h | h
    · exact h
    · exfalso; apply hz
      unfold lamC; rw [show kP z = 6 by have := kP_lt7 z; omega, show uW 6 = 0 from rfl, MulZeroClass.mul_zero]
  have hnd : ¬ WDvd p z := fun hd => hz (by
    unfold lamC
    rw [chiI_dvd hp (p3 hp hp9) (wdvd_mul_left _ hd), show cjW 0 = 0 from rfl, MulZeroClass.zero_mul])
  have hN3 : nW z % 3 = 1 := by
    have hpr := kP_spec hk
    have : nW (uW (kP z) * z) % 3 = 1 := prim_norm hpr.1 hpr.2
    rwa [nW_mul, uW_norm _ hk, _root_.one_mul] at this
  have hNp : ¬ (p : ℤ) ∣ nW z := fun h => hnd (inert_dvd_norm hp (p3 hp hp9) h)
  have hN0 := nW_nonneg z
  have hn : (((nW z).toNat : ℕ) : ℤ) = nW z := Int.toNat_of_nonneg hN0
  have ht1 := invp_mul hp (nW z).toNat (by rw [hn]; exact hNp)
  rw [hn] at ht1
  generalize ((invp p (nW z).toNat : ℕ) : ℤ) = t1 at ht1
  refine ⟨cjW z * (((1 + (t1 - 1) * (p + 1) : ℤ)) : ZW), ?_⟩
  have e : z * (cjW z * (((1 + (t1 - 1) * (p + 1) : ℤ)) : ZW)) - 1 =
      ((nW z * (1 + (t1 - 1) * (p + 1)) - 1 : ℤ) : ZW) := by
    rw [← _root_.mul_assoc, mul_cjW]; push_cast; ring
  rw [e]
  refine wdvd_intCast (dvd_p3 hp hp9 ?_ ?_)
  · obtain ⟨a, ha⟩ : (3 : ℤ) ∣ nW z - 1 := ⟨nW z / 3, by omega⟩
    obtain ⟨b, hb⟩ : (3 : ℤ) ∣ (p : ℤ) + 1 := ⟨((p : ℤ) + 1) / 3, by have := p3 hp hp9; omega⟩
    exact ⟨a + nW z * (t1 - 1) * b, by linear_combination ha + nW z * (t1 - 1) * hb⟩
  · obtain ⟨c, hc⟩ := ht1
    exact ⟨c + nW z * (t1 - 1), by linear_combination hc⟩

theorem lamC_wit {g : ZW} (h : lamC p g = 0) : ∃ ν w : ZW, WDvd ((p * 3 : ℕ) : ℤ) (ν * w - 1) ∧
    WDvd ((p * 3 : ℕ) : ℤ) ((ν - 1) * g) ∧ (lamC p ν = uW 2 ∨ lamC p ν = uW 4) := by
  have hp3 := p3 hp hp9
  rcases lamC_zero_cases hp hp9 h with h6 | ⟨_, hd⟩
  · -- `ν = (1 + p) − pω`
    refine ⟨⟨1 + p, -p⟩, ⟨1 + p, -p⟩ * ⟨1 + p, -p⟩, ⟨⟨1 - (p : ℤ) * p, -1 - 3 * p - 2 * (p * p)⟩, ?_⟩, ?_, Or.inl ?_⟩
    · refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, ZW.re_one, ZW.im_one,
        re_natCast, im_natCast, re_intCast, im_intCast] <;> push_cast <;> ring
    · obtain ⟨c, hc⟩ := kP6_dvd h6
      refine ⟨c, ?_⟩
      · have e : ((⟨1 + p, -p⟩ : ZW) - 1) * g = (p : ZW) * ((⟨1, -1⟩ : ZW) * g) := by
          refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, ZW.re_one, ZW.im_one,
            re_natCast, im_natCast, re_intCast, im_intCast] <;> ring
        rw [e, hc]; push_cast; ring
    · rw [lamC_eq hp hp3, etaC_eq hp hp9]
      have hk : kP ⟨1 + p, -p⟩ = kP ⟨0, 1⟩ := kP_congr (by show (1 + (p : ℤ)) % 3 = (0 : ℤ) % 3; omega)
        (by show (-(p : ℤ)) % 3 = (1 : ℤ) % 3; omega)
      have hc : chiI p ⟨1 + p, -p⟩ = chiI p 1 := chiI_congr hp hp3 ⟨⟨1, -1⟩, by
        refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, ZW.re_one, ZW.im_one,
          re_natCast, im_natCast, re_intCast, im_intCast] <;> ring⟩
      rw [hk, hc, show (1 : ZW) = ((1 : ℤ) : ZW) by rfl,
        chiI_int hp hp3 (fun h => by have := Int.le_of_dvd (by decide) h; have := p_ge5 hp hp9; omega)]
      decide
  · -- `ν = −p + (1 + p)ω`
    obtain ⟨m, hm⟩ : (3 : ℤ) ∣ (p : ℤ) + 1 := ⟨((p : ℤ) + 1) / 3, by omega⟩
    refine ⟨⟨-p, 1 + p⟩, ⟨-p, 1 + p⟩ * ⟨-p, 1 + p⟩, ⟨⟨2 + 3 * p + (p : ℤ) * p, 1 + 3 * p + 2 * (p * p)⟩, ?_⟩, ?_, Or.inl ?_⟩
    · refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, ZW.re_one, ZW.im_one,
        re_natCast, im_natCast, re_intCast, im_intCast] <;> push_cast <;> ring
    · obtain ⟨c, hc⟩ := hd
      refine ⟨(m : ZW) * ((⟨-1, 1⟩ : ZW) * c), ?_⟩
      have e : ((⟨-p, 1 + p⟩ : ZW) - 1) = (((p : ℤ) + 1 : ℤ) : ZW) * ⟨-1, 1⟩ := by
        refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, ZW.re_one, ZW.im_one,
          re_intCast, im_intCast] <;> ring
      rw [e, hc, hm]; push_cast; ring
    · rw [lamC_eq hp hp3, etaC_eq hp hp9]
      have hk : kP ⟨-p, 1 + p⟩ = kP ⟨1, 0⟩ := kP_congr (by show (-(p : ℤ)) % 3 = (1 : ℤ) % 3; omega)
        (by show (1 + (p : ℤ)) % 3 = (0 : ℤ) % 3; omega)
      have hc : chiI p ⟨-p, 1 + p⟩ = chiI p (uW 2) := chiI_congr hp hp3 ⟨⟨-1, 1⟩, by
        refine ZW.ext ?_ ?_ <;> simp only [uW, ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul,
          re_natCast, im_natCast, re_intCast, im_intCast] <;> ring⟩
      rw [hk, hc, chiI_uWk hp hp9 (by decide)]
      decide

/-- **`λ = lamC p` is a character of `(ℤ[ω]/3p)ˣ`** in the sense of `LocW`. -/
theorem lamC_loc : LocW (p * 3) (lamC p) where
  cong z z' h := lamC_congr hp (p3 hp hp9) (by
    obtain ⟨w, hw⟩ := h; exact ⟨w, by rw [hw]; push_cast; ring⟩)
  mul := lamC_mul hp hp9
  one := lamC_one hp hp9
  unit z := by
    obtain ⟨k, hk⟩ := lamC_isU p z
    rcases Nat.lt_or_ge k 6 with h | h
    · exact Or.inr ⟨k, h, hk⟩
    · exact Or.inl (by rw [hk, uW_big k h])
  inv z hz := lamC_inv hp hp9 hz
  wit g h := lamC_wit hp hp9 h

end P5

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.lamC_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.lamC_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.lamC_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.lamC_loc

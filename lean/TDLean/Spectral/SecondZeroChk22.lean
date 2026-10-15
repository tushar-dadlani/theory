/-
  TDLean.Spectral.SecondZeroChk22

  ORACLE: spectral-theory/SecondZeroChk22.v

  WHAT THE ROCQ FILE PROVES. One lemma, `chk22`: a `vm_compute` run of Rocq's interval Simpson
  sum (`XirSignChange.Issum`, `t = 22`, `512` panels of width `1/256` on `[0, 2]`) returns an
  interval with upper end `≤ 0.001032517`. No sign of `Ξ` is stated in the file.

  PORT. `chk22` is PENDING (`chk22_statement`): it is a computation of Rocq's evaluator, about
  `1536 × 0.7 s` in Lean's kernel inside a fold whose kernel cost grows with each step, and
  `native_decide` is not allowed. What it means is proved: `chk22_meaning` (it implies
  `ssum (gint 22) 0 (1/256) 512 ≤ 0.001032517`), and that conclusion holds unconditionally:
  `ssum22_le`.

  BEYOND ROCQ.
  * A fast exact evaluator of `gint t x = ψ(eˣ) e^{x/4} cos(tx/2)` over `ℤ` (section A):
    exact Taylor sums of `exp` (`texpR`) and `cos` (`ccos`) with the remainder of
    `Complex.exp_bound'` (`texpR_bound`, `ccos_bound`), outward rounding to `2⁻⁶⁴ ℤ`,
    `π ∈ [3.1415926533, 3.1415926546]` (`CertifiedPi`), `ψ` from `PsiXSpace.Psi_simple`;
    soundness `g_sound : gOK → gLo/2¹⁹² ≤ gint T (X/B) ≤ gHi/2¹⁹²`. Block certificates for
    the composite Simpson sum (`cert`, `allBlk_spec`, `S3_eq`): `64` kernel checks of `16`
    nodes each against exact block sums `tbl22`.
  * `ssum22_le`; with `ReTCSimpson.ReTC_simpson` (`L = 2`, `M4fin 22 ≤ 2040`,
    truncation `≤ 4·10⁻¹¹`): **`xir_22_pos : Ξ(22) > 0`**; with `XirSignChange.xir_15_neg`:
    `xir_zero_15_22`, and `zetaCont_zero_15_22 : ∃ t ∈ (15, 22), ζ(½ + it) = 0`
    (`ζ = TDLean.Zeta.zetaCont`; the zero `21.022…`). Nothing about simplicity, other zeros,
    or RH.

  FINDINGS. `chk22` is a finite computation, not a sign theorem; the sign `Ξ(22) > 0` and the
  zero are not in the Rocq file. No floating point enters any proof; `decide +kernel` only.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.XirSignChange
import TDLean.Spectral.XirConstants
import TDLean.Spectral.ReTCSimpson
import TDLean.Spectral.SimpsonQuad
import TDLean.Spectral.ZeroCounting
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.PsiXSpace

namespace TDLean.Spectral.SecondZeroChk22

open Real Complex
open TDLean.Spectral.IntegrandLip (gint)

/-! ## A. A fast exact evaluator of the integrand (beyond Rocq)

All arithmetic is over `ℤ` (the kernel's `Nat` operations are GMP-backed): Taylor sums of
`exp` and `cos` are computed exactly over a common denominator, the remainder is bounded by
`Complex.exp_bound'`, and results are rounded outward to the grid `2⁻⁶⁴ ℤ`. -/

/-! ## Exact Taylor sums over `ℤ` -/

/-- `k` further steps of the exact Taylor recursion for `exp x`, `x = a/B`: the state
`s/d`, `t/d` holds `Σ_{i<m} xⁱ/i!` and `xᵐ/m!`, `d = Bᵐ m!`. -/
def rgo (a B : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ × ℤ
  | 0, _, s, _, d => (s, d)
  | k + 1, m, s, t, d =>
    rgo a B k (m + 1) ((s + t) * (B * ((m : ℤ) + 1))) (t * a) (d * (B * ((m : ℤ) + 1)))

theorem rgo_spec (a B : ℤ) (hB : B ≠ 0) (k : ℕ) :
    ∀ (m : ℕ) (s t d : ℤ), (d : ℝ) = (B : ℝ) ^ m * (m.factorial : ℝ) →
      (s : ℝ) / d = ∑ i ∈ Finset.range m, ((a : ℝ) / B) ^ i / (i.factorial : ℝ) →
      (t : ℝ) / d = ((a : ℝ) / B) ^ m / (m.factorial : ℝ) →
      ((rgo a B k m s t d).2 : ℝ) = (B : ℝ) ^ (m + k) * ((m + k).factorial : ℝ) ∧
        ((rgo a B k m s t d).1 : ℝ) / (rgo a B k m s t d).2
          = ∑ i ∈ Finset.range (m + k), ((a : ℝ) / B) ^ i / (i.factorial : ℝ) := by
  induction k with
  | zero => intro m s t d hd hs _; exact ⟨by simpa [rgo] using hd, by simpa [rgo] using hs⟩
  | succ k ih =>
    intro m s t d hd hs ht
    have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB
    have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hd0 : (d : ℝ) ≠ 0 := by rw [hd]; exact mul_ne_zero (pow_ne_zero _ hB') hf
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have H1 : ((d * (B * ((m : ℤ) + 1)) : ℤ) : ℝ)
        = (B : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) := by
      push_cast; rw [hd, Nat.factorial_succ]; push_cast; ring
    have H2 : (((s + t) * (B * ((m : ℤ) + 1)) : ℤ) : ℝ) / ((d * (B * ((m : ℤ) + 1)) : ℤ) : ℝ)
        = ∑ i ∈ Finset.range (m + 1), ((a : ℝ) / B) ^ i / (i.factorial : ℝ) := by
      rw [Finset.sum_range_succ, ← hs, ← ht]; push_cast; field_simp
    have H3 : ((t * a : ℤ) : ℝ) / ((d * (B * ((m : ℤ) + 1)) : ℤ) : ℝ)
        = ((a : ℝ) / B) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]
      have e : ((a : ℝ) / B) ^ m * ((a : ℝ) / B) / (((m + 1 : ℕ) * m.factorial : ℕ) : ℝ)
          = (((a : ℝ) / B) ^ m / (m.factorial : ℝ)) * ((a : ℝ) / B) / ((m : ℝ) + 1) := by
        push_cast; field_simp
      rw [e, ← ht]; push_cast; field_simp
    obtain ⟨h1, h2⟩ := ih (m + 1) _ _ _ H1 H2 H3
    rw [show m + (k + 1) = m + 1 + k by omega]
    exact ⟨h1, h2⟩

/-- The Taylor sum `Σ_{i<n} xⁱ/i!`, `x = a/B`, as `(numerator, denominator)`. -/
def texpR (a B : ℤ) (n : ℕ) : ℤ × ℤ := rgo a B n 0 0 1 1

/-- `k` further steps of the exact Taylor recursion for `cos θ`, `θ² = b2/B2`: the state holds
`Σ_{j<m} (−1)ʲ θ²ʲ/(2j)!` and `(−1)ᵐ θ²ᵐ/(2m)!` over `d = B2ᵐ (2m)!`. -/
def cgo (b2 B2 : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ × ℤ
  | 0, _, s, _, d => (s, d)
  | k + 1, m, s, t, d =>
    cgo b2 B2 k (m + 1) ((s + t) * (B2 * ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2))))
      (-(t * b2)) (d * (B2 * ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2))))

theorem cgo_spec (b B : ℤ) (hB : B ≠ 0) (k : ℕ) :
    ∀ (m : ℕ) (s t d : ℤ), (d : ℝ) = (B : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) →
      (s : ℝ) / d = ∑ j ∈ Finset.range m,
        (-1) ^ j * ((b : ℝ) / B) ^ (2 * j) / ((2 * j).factorial : ℝ) →
      (t : ℝ) / d = (-1) ^ m * ((b : ℝ) / B) ^ (2 * m) / ((2 * m).factorial : ℝ) →
      ((cgo (b * b) (B * B) k m s t d).2 : ℝ)
          = (B : ℝ) ^ (2 * (m + k)) * ((2 * (m + k)).factorial : ℝ) ∧
        ((cgo (b * b) (B * B) k m s t d).1 : ℝ) / (cgo (b * b) (B * B) k m s t d).2
          = ∑ j ∈ Finset.range (m + k),
            (-1) ^ j * ((b : ℝ) / B) ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  induction k with
  | zero => intro m s t d hd hs _; exact ⟨by simpa [cgo] using hd, by simpa [cgo] using hs⟩
  | succ k ih =>
    intro m s t d hd hs ht
    have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB
    have hf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hd0 : (d : ℝ) ≠ 0 := by rw [hd]; exact mul_ne_zero (pow_ne_zero _ hB') hf
    have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hfac : ((2 * (m + 1)).factorial : ℝ)
        = (2 * (m : ℝ) + 2) * ((2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have H1 : (((d * (B * B * ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2)))) : ℤ) : ℝ)
        = (B : ℝ) ^ (2 * (m + 1)) * ((2 * (m + 1)).factorial : ℝ) := by
      rw [hfac]; push_cast; rw [hd]; ring
    have H2 : ((((s + t) * (B * B * ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2)))) : ℤ) : ℝ)
        / (((d * (B * B * ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2)))) : ℤ) : ℝ)
        = ∑ j ∈ Finset.range (m + 1),
          (-1) ^ j * ((b : ℝ) / B) ^ (2 * j) / ((2 * j).factorial : ℝ) := by
      rw [Finset.sum_range_succ, ← hs, ← ht]; push_cast; field_simp
    have H3 : ((-(t * (b * b)) : ℤ) : ℝ)
        / (((d * (B * B * ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2)))) : ℤ) : ℝ)
        = (-1) ^ (m + 1) * ((b : ℝ) / B) ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) := by
      rw [hfac]
      have e : (-1 : ℝ) ^ (m + 1) * ((b : ℝ) / B) ^ (2 * (m + 1))
          / ((2 * (m : ℝ) + 2) * ((2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ)))
          = ((-1) ^ m * ((b : ℝ) / B) ^ (2 * m) / ((2 * m).factorial : ℝ))
            * (-(((b : ℝ) / B) ^ 2) / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2))) := by
        rw [pow_succ, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; field_simp
      rw [e, ← ht]; push_cast; field_simp
    obtain ⟨h1, h2⟩ := ih (m + 1) _ _ _ H1 H2 H3
    rw [show m + (k + 1) = m + 1 + k by omega]
    exact ⟨h1, h2⟩

/-- The cosine Taylor sum `Σ_{j<n} (−1)ʲ θ²ʲ/(2j)!`, `θ = b/B`. -/
def ccos (b B : ℤ) (n : ℕ) : ℤ × ℤ := cgo (b * b) (B * B) n 0 0 1 1

/-- `Re Σ_{m<2n} (iθ)ᵐ/m! = Σ_{j<n} (−1)ʲ θ²ʲ/(2j)!`. -/
theorem re_sum_I (θ : ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (2 * n), ((θ : ℂ) * I) ^ m / (m.factorial : ℂ)).re
      = ∑ j ∈ Finset.range n, (-1) ^ j * θ ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  have key : ∀ j : ℕ, ((θ : ℂ) * I) ^ (2 * j) = (((-1) ^ j * θ ^ (2 * j) : ℝ) : ℂ) := by
    intro j; rw [pow_mul, mul_pow, I_sq]; push_cast; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Complex.add_re, Complex.add_re, ih, Finset.sum_range_succ, pow_succ, key]
    have h1 : ((((-1) ^ n * θ ^ (2 * n) : ℝ) : ℂ) / (((2 * n).factorial : ℕ) : ℂ)).re
        = (-1) ^ n * θ ^ (2 * n) / ((2 * n).factorial : ℝ) := by
      rw [show (((2 * n).factorial : ℕ) : ℂ) = (((2 * n).factorial : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_div, Complex.ofReal_re]
    have h2 : ∀ (r : ℝ) (k : ℕ), ((r : ℂ) * ((θ : ℂ) * I) / (k : ℂ)).re = 0 := by
      intro r k
      rw [show (r : ℂ) * ((θ : ℂ) * I) / (k : ℂ) = (((r * θ / k : ℝ)) : ℂ) * I by
        push_cast; ring]
      simp
    rw [h1, h2]; ring

/-- Remainder bound for the real Taylor sum. -/
theorem texpR_bound (a B : ℤ) (n : ℕ) (hB : 0 < B) (hg : 2 * |a| ≤ B * ((n : ℤ) + 1)) :
    0 < (texpR a B n).2 ∧ |Real.exp ((a : ℝ) / B) - ((texpR a B n).1 : ℝ) / (texpR a B n).2|
      ≤ ((2 * |a| ^ n : ℤ) : ℝ) / (texpR a B n).2 := by
  obtain ⟨hd, hs⟩ := rgo_spec a B hB.ne' n 0 0 1 1 (by simp) (by simp) (by simp)
  rw [zero_add] at hd hs
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hdpos : (0 : ℝ) < (texpR a B n).2 := by
    change (0 : ℝ) < (rgo a B n 0 0 1 1).2; rw [hd]; positivity
  refine ⟨by exact_mod_cast hdpos, ?_⟩
  set x : ℝ := (a : ℝ) / B
  have hx : |x| = (|a| : ℝ) / B := by simp [x, abs_div, abs_of_pos hBR]
  have hgR : 2 * (|a| : ℝ) ≤ B * ((n : ℝ) + 1) := by exact_mod_cast hg
  have hz2 : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hx, Nat.cast_succ, div_div,
      div_le_iff₀ (by positivity)]
    linarith
  have HB := Complex.exp_bound' hz2
  have e1 : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range n, (x : ℂ) ^ m / (m.factorial : ℂ)
      = ((Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e1, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, hx] at HB
  change |Real.exp x - ((rgo a B n 0 0 1 1).1 : ℝ) / (rgo a B n 0 0 1 1).2| ≤ _
  rw [hs]
  refine HB.trans (le_of_eq ?_)
  change _ = ((2 * |a| ^ n : ℤ) : ℝ) / (rgo a B n 0 0 1 1).2
  rw [hd, div_pow]; push_cast; field_simp

/-- Remainder bound for the cosine Taylor sum (`2n` terms of `exp(iθ)`). -/
theorem ccos_bound (b B : ℤ) (n : ℕ) (hB : 0 < B) (hg : 2 * |b| ≤ B * (2 * (n : ℤ) + 1)) :
    0 < (ccos b B n).2 ∧ |Real.cos ((b : ℝ) / B) - ((ccos b B n).1 : ℝ) / (ccos b B n).2|
      ≤ ((2 * |b| ^ (2 * n) : ℤ) : ℝ) / (ccos b B n).2 := by
  obtain ⟨hd, hs⟩ := cgo_spec b B hB.ne' n 0 0 1 1 (by simp) (by simp) (by simp)
  rw [zero_add] at hd hs
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hdpos : (0 : ℝ) < (ccos b B n).2 := by
    change (0 : ℝ) < (cgo (b * b) (B * B) n 0 0 1 1).2; rw [hd]; positivity
  refine ⟨by exact_mod_cast hdpos, ?_⟩
  set θ : ℝ := (b : ℝ) / B
  have hx : |θ| = (|b| : ℝ) / B := by simp [θ, abs_div, abs_of_pos hBR]
  have hgR : 2 * (|b| : ℝ) ≤ B * (2 * (n : ℝ) + 1) := by exact_mod_cast hg
  have hz2 : ‖(θ : ℂ) * I‖ / ((2 * n).succ : ℝ) ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hx,
      Nat.cast_succ, div_div, div_le_iff₀ (by positivity)]
    push_cast; linarith
  have HB := Complex.exp_bound' hz2
  have hre := Complex.abs_re_le_norm
    (Complex.exp ((θ : ℂ) * I) - ∑ m ∈ Finset.range (2 * n), ((θ : ℂ) * I) ^ m / (m.factorial : ℂ))
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, re_sum_I] at hre
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hx] at HB
  change |Real.cos θ - ((cgo (b * b) (B * B) n 0 0 1 1).1 : ℝ) / (cgo (b * b) (B * B) n 0 0 1 1).2|
    ≤ _
  rw [hs]
  refine (hre.trans HB).trans (le_of_eq ?_)
  change _ = ((2 * |b| ^ (2 * n) : ℤ) : ℝ) / (cgo (b * b) (B * B) n 0 0 1 1).2
  rw [hd, div_pow]; push_cast; field_simp

/-! ## Outward rounding to the grid `2⁻⁶⁴ ℤ` -/

/-- The scale `2⁶⁴`. -/
def S : ℤ := 2 ^ 64

theorem S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; positivity

/-- Floor division (`D > 0`). -/
def fdiv (N D : ℤ) : ℤ := N / D

/-- Ceiling division (`D > 0`). -/
def cdiv (N D : ℤ) : ℤ := -((-N) / D)

theorem fdiv_le (N D : ℤ) (hD : 0 < D) : ((fdiv N D : ℤ) : ℝ) ≤ (N : ℝ) / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [le_div_iff₀ hD']
  exact_mod_cast Int.ediv_mul_le N hD.ne'

theorem le_cdiv (N D : ℤ) (hD : 0 < D) : (N : ℝ) / D ≤ ((cdiv N D : ℤ) : ℝ) := by
  have h := fdiv_le (-N) D hD
  simp only [cdiv, fdiv] at h ⊢
  push_cast at h ⊢
  rw [neg_div] at h; linarith

/-! ## `exp` and `cos` at a rational point -/

/-- Lower bound (`× 2⁻⁶⁴`) for `exp (a/B)` from `n` Taylor terms. -/
def eLo (a B : ℤ) (n : ℕ) : ℤ :=
  fdiv (((texpR a B n).1 - 2 * |a| ^ n) * S) (texpR a B n).2

/-- Upper bound (`× 2⁻⁶⁴`) for `exp (a/B)`. -/
def eHi (a B : ℤ) (n : ℕ) : ℤ :=
  cdiv (((texpR a B n).1 + 2 * |a| ^ n) * S) (texpR a B n).2

/-- Lower bound (`× 2⁻⁶⁴`) for `cos (b/B)` from `n` even Taylor terms. -/
def cLo (b B : ℤ) (n : ℕ) : ℤ :=
  fdiv (((ccos b B n).1 - 2 * |b| ^ (2 * n)) * S) (ccos b B n).2

/-- Upper bound (`× 2⁻⁶⁴`) for `cos (b/B)`. -/
def cHi (b B : ℤ) (n : ℕ) : ℤ :=
  cdiv (((ccos b B n).1 + 2 * |b| ^ (2 * n)) * S) (ccos b B n).2

/-- The admissibility check `2 |a| ≤ B (n + 1)` of `Complex.exp_bound'`. -/
def adm (a B : ℤ) (n : ℕ) : Bool := decide (0 < B) && decide (2 * |a| ≤ B * ((n : ℤ) + 1))

/-- The admissibility check for `ccos`. -/
def admc (b B : ℤ) (n : ℕ) : Bool :=
  decide (0 < B) && decide (2 * |b| ≤ B * (2 * (n : ℤ) + 1))

theorem adm_iff (a B : ℤ) (n : ℕ) (h : adm a B n = true) :
    0 < B ∧ 2 * |a| ≤ B * ((n : ℤ) + 1) := by
  simp only [adm, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem lo_of (V : ℝ) (N D E : ℤ) (hD : 0 < D) (h : |V - (N : ℝ) / D| ≤ (E : ℝ) / D) :
    ((fdiv ((N - E) * S) D : ℤ) : ℝ) / S ≤ V := by
  have h1 := fdiv_le ((N - E) * S) D hD
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hS := S_pos
  rw [div_le_iff₀ hS]
  have h2 : (((N - E) * S : ℤ) : ℝ) / D = ((N : ℝ) / D - (E : ℝ) / D) * S := by
    push_cast; field_simp
  have h3 := (abs_le.1 h).1
  rw [h2] at h1
  nlinarith

theorem hi_of (V : ℝ) (N D E : ℤ) (hD : 0 < D) (h : |V - (N : ℝ) / D| ≤ (E : ℝ) / D) :
    V ≤ ((cdiv ((N + E) * S) D : ℤ) : ℝ) / S := by
  have h1 := le_cdiv ((N + E) * S) D hD
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hS := S_pos
  rw [le_div_iff₀ hS]
  have h2 : (((N + E) * S : ℤ) : ℝ) / D = ((N : ℝ) / D + (E : ℝ) / D) * S := by
    push_cast; field_simp
  have h3 := (abs_le.1 h).2
  rw [h2] at h1
  nlinarith

theorem exp_texp (a B : ℤ) (n : ℕ) (h : adm a B n = true) :
    0 < (texpR a B n).2 ∧ |Real.exp ((a : ℝ) / B) - ((texpR a B n).1 : ℝ) / (texpR a B n).2|
      ≤ ((2 * |a| ^ n : ℤ) : ℝ) / (texpR a B n).2 := by
  simp only [adm, Bool.and_eq_true, decide_eq_true_eq] at h
  exact texpR_bound a B n h.1 h.2

theorem cos_texp (b B : ℤ) (n : ℕ) (h : admc b B n = true) :
    0 < (ccos b B n).2 ∧ |Real.cos ((b : ℝ) / B) - ((ccos b B n).1 : ℝ) / (ccos b B n).2|
      ≤ ((2 * |b| ^ (2 * n) : ℤ) : ℝ) / (ccos b B n).2 := by
  simp only [admc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ccos_bound b B n h.1 h.2

theorem eLo_le (a B : ℤ) (n : ℕ) (h : adm a B n = true) :
    ((eLo a B n : ℤ) : ℝ) / S ≤ Real.exp ((a : ℝ) / B) := by
  obtain ⟨h0, h1⟩ := exp_texp a B n h
  exact lo_of _ _ _ _ h0 h1

theorem le_eHi (a B : ℤ) (n : ℕ) (h : adm a B n = true) :
    Real.exp ((a : ℝ) / B) ≤ ((eHi a B n : ℤ) : ℝ) / S := by
  obtain ⟨h0, h1⟩ := exp_texp a B n h
  exact hi_of _ _ _ _ h0 h1

theorem cLo_le (b B : ℤ) (n : ℕ) (h : admc b B n = true) :
    ((cLo b B n : ℤ) : ℝ) / S ≤ Real.cos ((b : ℝ) / B) := by
  obtain ⟨h0, h1⟩ := cos_texp b B n h
  exact lo_of _ _ _ _ h0 h1

theorem le_cHi (b B : ℤ) (n : ℕ) (h : admc b B n = true) :
    Real.cos ((b : ℝ) / B) ≤ ((cHi b B n : ℤ) : ℝ) / S := by
  obtain ⟨h0, h1⟩ := cos_texp b B n h
  exact hi_of _ _ _ _ h0 h1

/-! ## `π`, `ψ(eˣ)` and the integrand -/

/-- `⌊3.1415926533 · 2⁶⁴⌋`. -/
def piLo : ℤ := fdiv (31415926533 * S) (10 ^ 10)
/-- `⌈3.1415926546 · 2⁶⁴⌉`. -/
def piHi : ℤ := cdiv (31415926546 * S) (10 ^ 10)

theorem piLo_le : (piLo : ℝ) / S ≤ π := by
  have h := fdiv_le (31415926533 * S) (10 ^ 10) (by norm_num)
  have hS := S_pos
  refine le_trans ?_ TDLean.Spectral.CertifiedPi.PI_lower
  rw [div_le_iff₀ hS]
  calc (piLo : ℝ) ≤ ((31415926533 * S : ℤ) : ℝ) / ((10 ^ 10 : ℤ) : ℝ) := h
    _ = 3.1415926533 * S := by push_cast; ring

theorem le_piHi : π ≤ (piHi : ℝ) / S := by
  have h := le_cdiv (31415926546 * S) (10 ^ 10) (by norm_num)
  have hS := S_pos
  refine le_trans TDLean.Spectral.CertifiedPi.PI_upper ?_
  rw [le_div_iff₀ hS]
  calc 3.1415926546 * (S : ℝ) = ((31415926546 * S : ℤ) : ℝ) / ((10 ^ 10 : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ piHi := h

theorem piLo_nonneg : (0 : ℝ) ≤ (piLo : ℝ) / S := by
  have : (0 : ℤ) ≤ piLo := by decide +kernel
  have hS := S_pos
  positivity

/-- Taylor orders: `eˣ` (`x ≤ 2`), `e^{x/4}`, `e^{−πeˣ}`, `cos (tx/2)`. -/
def nU : ℕ := 30
def nQ : ℕ := 20
def nE : ℕ := 100
def nC : ℕ := 56

/-- Lower bound (`× 2⁻⁶⁴`) for `e^{−πu}` from an upper bound `uh` of `u`. -/
def e1Lo (uh : ℤ) : ℤ := eLo (fdiv (-(piHi * uh)) S) S nE
/-- Upper bound (`× 2⁻⁶⁴`) for `e^{−πu}` from a lower bound `ul` of `u`. -/
def e1Hi (ul : ℤ) : ℤ := eHi (-(fdiv (piLo * ul) S)) S nE

/-- Lower bound for `ψ(u)`: `l + l⁴` with `l = max(E, 0)` (`PsiXSpace.Psi_simple`). -/
def psiLo (E : ℤ) : ℤ := fdiv (max E 0 * S ^ 3 + max E 0 ^ 4) (S ^ 3)
/-- Upper bound for `ψ(u)`: `h + h⁴ + 2h⁹`. -/
def psiHi (E : ℤ) : ℤ := cdiv (E * S ^ 8 + E ^ 4 * S ^ 5 + 2 * E ^ 9) (S ^ 8)

/-- The guards: all Taylor sums admissible, `x ≥ 0`. -/
def gOK (T X Bx : ℤ) : Bool :=
  decide (0 ≤ X) && adm X Bx nU && adm X (4 * Bx) nQ && admc (T * X) (2 * Bx) nC
    && adm (fdiv (-(piHi * eHi X Bx nU)) S) S nE && adm (-(fdiv (piLo * eLo X Bx nU) S)) S nE

/-- Lower bound (`× 2⁻¹⁹²`) for `gint T (X/Bx)`. -/
def gLo (T X Bx : ℤ) : ℤ :=
  let pl := psiLo (e1Lo (eHi X Bx nU))
  let ph := psiHi (e1Hi (eLo X Bx nU))
  let ql := max (eLo X (4 * Bx) nQ) 0
  let qh := eHi X (4 * Bx) nQ
  let cl := cLo (T * X) (2 * Bx) nC
  if 0 ≤ cl then pl * ql * cl else ph * qh * cl

/-- Upper bound (`× 2⁻¹⁹²`) for `gint T (X/Bx)`. -/
def gHi (T X Bx : ℤ) : ℤ :=
  let pl := psiLo (e1Lo (eHi X Bx nU))
  let ph := psiHi (e1Hi (eLo X Bx nU))
  let ql := max (eLo X (4 * Bx) nQ) 0
  let qh := eHi X (4 * Bx) nQ
  let ch := cHi (T * X) (2 * Bx) nC
  if 0 ≤ ch then ph * qh * ch else pl * ql * ch

theorem psiLo_le (E : ℤ) :
    ((psiLo E : ℤ) : ℝ) / S ≤ ((max E 0 : ℤ) : ℝ) / S + (((max E 0 : ℤ) : ℝ) / S) ^ 4 := by
  have hS := S_pos
  have h := fdiv_le (max E 0 * S ^ 3 + max E 0 ^ 4) (S ^ 3) (by unfold S; positivity)
  rw [div_le_iff₀ hS]
  refine h.trans (le_of_eq ?_)
  push_cast; field_simp

theorem le_psiHi (E : ℤ) :
    (E : ℝ) / S + ((E : ℝ) / S) ^ 4 + 2 * ((E : ℝ) / S) ^ 9 ≤ ((psiHi E : ℤ) : ℝ) / S := by
  have hS := S_pos
  have h := le_cdiv (E * S ^ 8 + E ^ 4 * S ^ 5 + 2 * E ^ 9) (S ^ 8) (by unfold S; positivity)
  rw [le_div_iff₀ hS]
  refine le_trans (le_of_eq ?_) h
  push_cast; field_simp

/-- `ψ` bounds from bounds `l ≤ e^{−πu} ≤ h`. -/
theorem psi_bounds (u l h : ℝ) (hu : 1 ≤ u) (hl : l ≤ Real.exp (-(π * u)))
    (hh : Real.exp (-(π * u)) ≤ h) :
    max l 0 + (max l 0) ^ 4 ≤ TDLean.Spectral.RiemannPsi.Psi u ∧
      TDLean.Spectral.RiemannPsi.Psi u ≤ h + h ^ 4 + 2 * h ^ 9 := by
  obtain ⟨P1, P2⟩ := TDLean.Spectral.PsiXSpace.Psi_simple u hu
  set y := Real.exp (-(π * u)) with hy
  have y0 : 0 < y := Real.exp_pos _
  have e4 : Real.exp (-(π * 4 * u)) = y ^ 4 := by
    rw [hy, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e9 : Real.exp (-(9 * (π * u))) = y ^ 9 := by
    rw [hy, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e4] at P1 P2; rw [e9] at P2
  have hm : max l 0 ≤ y := max_le hl y0.le
  have hm0 : 0 ≤ max l 0 := le_max_right _ _
  constructor
  · have := pow_le_pow_left₀ hm0 hm 4; linarith
  · have h4 := pow_le_pow_left₀ y0.le hh 4
    have h9 := pow_le_pow_left₀ y0.le hh 9
    linarith

theorem prod_lo (p A B c cl : ℝ) (hA : 0 ≤ A) (hAp : A ≤ p) (hpB : p ≤ B) (hc : cl ≤ c) :
    (if 0 ≤ cl then A * cl else B * cl) ≤ p * c := by
  split_ifs with h
  · nlinarith
  · nlinarith

theorem prod_hi (p A B c ch : ℝ) (hA : 0 ≤ A) (hAp : A ≤ p) (hpB : p ≤ B) (hc : c ≤ ch) :
    p * c ≤ (if 0 ≤ ch then B * ch else A * ch) := by
  split_ifs with h
  · nlinarith
  · nlinarith

theorem max_div0 (a s : ℝ) (hs : 0 < s) : max a 0 / s = max (a / s) 0 := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hs.le), zero_div]
  · rw [max_eq_left h, max_eq_left (div_nonneg h hs.le)]

theorem cast_ite (a b c : ℤ) (hS : (0 : ℝ) < S) :
    ((if 0 ≤ c then a * c else b * c : ℤ) : ℝ) / S ^ 3
      = if 0 ≤ (c : ℝ) / S then (a : ℝ) / S ^ 2 * ((c : ℝ) / S)
        else (b : ℝ) / S ^ 2 * ((c : ℝ) / S) := by
  have e : (0 ≤ c) ↔ (0 ≤ (c : ℝ) / S) := by
    rw [div_nonneg_iff]; constructor
    · intro h; left; exact ⟨by exact_mod_cast h, hS.le⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact_mod_cast h
      · exact absurd h (not_le.2 hS)
  by_cases h : 0 ≤ c
  · rw [if_pos h, if_pos (e.1 h)]; push_cast; field_simp
  · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]; push_cast; field_simp

/-- **Soundness of the integer evaluator.** If the guards pass, then
`gLo/2¹⁹² ≤ gint T (X/Bx) ≤ gHi/2¹⁹²`. -/
theorem g_sound (T X Bx : ℤ) (h : gOK T X Bx = true) :
    ((gLo T X Bx : ℤ) : ℝ) / S ^ 3 ≤ gint T ((X : ℝ) / Bx) ∧
      gint T ((X : ℝ) / Bx) ≤ ((gHi T X Bx : ℤ) : ℝ) / S ^ 3 := by
  simp only [gOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hX, hU⟩, hQ⟩, hC⟩, hE1⟩, hE2⟩ := h
  have hS := S_pos
  have hBx : (0 : ℝ) < Bx := by
    have := (adm_iff _ _ _ hU).1; exact_mod_cast this
  have hX' : (0 : ℝ) ≤ X := by exact_mod_cast hX
  set u := Real.exp ((X : ℝ) / Bx) with hu
  have hu1 : 1 ≤ u := Real.one_le_exp (div_nonneg hX' hBx.le)
  have hu0 : (0 : ℝ) ≤ u := by linarith
  -- `u`
  have uL := eLo_le X Bx nU hU
  have uH := le_eHi X Bx nU hU
  rw [← hu] at uL uH
  set ul := eLo X Bx nU
  set uh := eHi X Bx nU
  -- `e^{−πu}` from below
  have hπ0 := Real.pi_pos.le
  have E1L : ((e1Lo uh : ℤ) : ℝ) / S ≤ Real.exp (-(π * u)) := by
    refine (eLo_le _ _ _ hE1).trans (Real.exp_le_exp.2 ?_)
    have h1 := fdiv_le (-(piHi * uh)) S (by unfold S; positivity)
    have h2 : π * u ≤ ((piHi : ℝ) / S) * ((uh : ℝ) / S) :=
      mul_le_mul le_piHi uH hu0 (hπ0.trans le_piHi)
    rw [div_le_iff₀ hS]
    have : ((-(piHi * uh) : ℤ) : ℝ) / S = -(((piHi : ℝ) / S) * ((uh : ℝ) / S)) * S := by
      push_cast; field_simp
    rw [this] at h1; nlinarith
  -- `e^{−πu}` from above
  have E1H : Real.exp (-(π * u)) ≤ ((e1Hi ul : ℤ) : ℝ) / S := by
    refine (Real.exp_le_exp.2 ?_).trans (le_eHi _ _ _ hE2)
    have h1 := fdiv_le (piLo * ul) S (by unfold S; positivity)
    have h2 : ((piLo : ℝ) / S) * ((ul : ℝ) / S) ≤ π * u :=
      (mul_le_mul_of_nonneg_left uL piLo_nonneg).trans
        (mul_le_mul_of_nonneg_right piLo_le hu0)
    rw [le_div_iff₀ hS]
    have : ((piLo * ul : ℤ) : ℝ) / S = (((piLo : ℝ) / S) * ((ul : ℝ) / S)) * S := by
      push_cast; field_simp
    rw [this] at h1; push_cast; nlinarith
  -- `ψ(u)`
  obtain ⟨PL, PH⟩ := psi_bounds u _ _ hu1 E1L E1H
  have pL := psiLo_le (e1Lo uh)
  have pH := le_psiHi (e1Hi ul)
  have hmax : ((max (e1Lo uh) 0 : ℤ) : ℝ) / S = max (((e1Lo uh : ℤ) : ℝ) / S) 0 := by
    push_cast; exact max_div0 _ _ hS
  rw [hmax] at pL
  -- `e^{x/4}`
  have qL := eLo_le X (4 * Bx) nQ hQ
  have qH := le_eHi X (4 * Bx) nQ hQ
  have e4 : ((X : ℝ) / ((4 * Bx : ℤ) : ℝ)) = 4⁻¹ * ((X : ℝ) / Bx) := by push_cast; field_simp
  rw [e4] at qL qH
  set q := Real.exp (4⁻¹ * ((X : ℝ) / Bx))
  have q0 : 0 < q := Real.exp_pos _
  have qmax : ((max (eLo X (4 * Bx) nQ) 0 : ℤ) : ℝ) / S ≤ q := by
    push_cast; rw [max_div0 _ _ hS]; exact max_le qL q0.le
  have qmax0 : (0 : ℝ) ≤ ((max (eLo X (4 * Bx) nQ) 0 : ℤ) : ℝ) / S := by
    have : (0 : ℤ) ≤ max (eLo X (4 * Bx) nQ) 0 := le_max_right _ _
    exact div_nonneg (by exact_mod_cast this) hS.le
  -- `cos (Tx/2)`
  have cL := cLo_le (T * X) (2 * Bx) nC hC
  have cH := le_cHi (T * X) (2 * Bx) nC hC
  have ec : (((T * X : ℤ) : ℝ) / ((2 * Bx : ℤ) : ℝ)) = (T : ℝ) / 2 * ((X : ℝ) / Bx) := by
    push_cast; field_simp
  rw [ec] at cL cH
  -- assemble
  have hg : gint T ((X : ℝ) / Bx)
      = (TDLean.Spectral.RiemannPsi.Psi u * q) * Real.cos ((T : ℝ) / 2 * ((X : ℝ) / Bx)) := by
    simp only [gint, TDLean.Spectral.PsiXDeriv.GPsi, TDLean.Spectral.IntegrandLip.Qe,
      TDLean.Spectral.IntegrandLip.Ct, hu, q]
  set pl := psiLo (e1Lo uh)
  set ph := psiHi (e1Hi ul)
  set ql := max (eLo X (4 * Bx) nQ) 0
  set qh := eHi X (4 * Bx) nQ
  have pl0 : (0 : ℝ) ≤ (pl : ℝ) / S := by
    have : (0 : ℤ) ≤ pl := by
      simp only [pl, psiLo, fdiv]
      apply Int.ediv_nonneg _ (by unfold S; positivity)
      have : (0 : ℤ) ≤ max (e1Lo uh) 0 := le_max_right _ _
      have hS3 : (0 : ℤ) ≤ S ^ 3 := by unfold S; positivity
      exact add_nonneg (mul_nonneg this hS3) (pow_nonneg this 4)
    exact div_nonneg (by exact_mod_cast this) hS.le
  have hA0 : 0 ≤ ((pl : ℝ) / S) * ((ql : ℝ) / S) := mul_nonneg pl0 qmax0
  have hAp : ((pl : ℝ) / S) * ((ql : ℝ) / S) ≤ TDLean.Spectral.RiemannPsi.Psi u * q :=
    mul_le_mul (pL.trans PL) qmax qmax0 (pl0.trans (pL.trans PL))
  have hpB : TDLean.Spectral.RiemannPsi.Psi u * q ≤ ((ph : ℝ) / S) * ((qh : ℝ) / S) :=
    mul_le_mul (PH.trans pH) qH q0.le ((le_trans (add_nonneg (le_max_right _ _)
      (pow_nonneg (le_max_right _ _) 4)) PL).trans
      (PH.trans pH))
  have e2 : ∀ a b : ℤ, (a : ℝ) / S * ((b : ℝ) / S) = ((a * b : ℤ) : ℝ) / S ^ 2 := by
    intro a b; push_cast; field_simp
  rw [e2] at hA0 hAp hpB
  rw [hg]
  constructor
  · have := prod_lo _ _ _ _ _ hA0 hAp hpB cL
    have hL : gLo T X Bx = if 0 ≤ cLo (T * X) (2 * Bx) nC then pl * ql * cLo (T * X) (2 * Bx) nC
        else ph * qh * cLo (T * X) (2 * Bx) nC := rfl
    rw [hL, cast_ite _ _ _ hS]; exact this
  · have := prod_hi _ _ _ _ _ hA0 hAp hpB cH
    have hH : gHi T X Bx = if 0 ≤ cHi (T * X) (2 * Bx) nC then ph * qh * cHi (T * X) (2 * Bx) nC
        else pl * ql * cHi (T * X) (2 * Bx) nC := rfl
    rw [hH, cast_ite _ _ _ hS]; exact this

/-! ## Block certificates for the composite Simpson sum -/

/-- `Σ_{i<k} (2 F(j + 2i) + 4 F(j + 2i + 1))`. -/
def blk (F : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | k + 1, j => 2 * F j + 4 * F (j + 1) + blk F k (j + 2)

/-- `ok` holds at the nodes `j, …, j + 2k − 1`. -/
def okAll (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, j => ok j && ok (j + 1) && okAll ok k (j + 2)

/-- One block of `8` panels starting at node `16 b`: guards pass, pair sum `≤ c`. -/
def blkChk (F : ℕ → ℤ) (ok : ℕ → Bool) (b : ℕ) (c : ℤ) : Bool :=
  okAll ok 8 (16 * b) && decide (blk F 8 (16 * b) ≤ c)

/-- Blocks `a, …, a + len − 1` against the table. -/
def allBlk (F : ℕ → ℤ) (ok : ℕ → Bool) (tbl : List ℤ) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, len + 1 => blkChk F ok a (tbl.getD a 0) && allBlk F ok tbl (a + 1) len

theorem allBlk_cons (F : ℕ → ℤ) (ok : ℕ → Bool) (tbl : List ℤ) (a len : ℕ)
    (h1 : blkChk F ok a (tbl.getD a 0) = true) (h2 : allBlk F ok tbl (a + 1) len = true) :
    allBlk F ok tbl a (len + 1) = true := by
  simp only [allBlk, Bool.and_eq_true]; exact ⟨h1, h2⟩

/-- `Σ_{b<m} tbl[b]`. -/
def tsum (tbl : List ℤ) : ℕ → ℤ
  | 0 => 0
  | b + 1 => tsum tbl b + tbl.getD b 0

theorem blk_succ (F : ℕ → ℤ) (k : ℕ) : ∀ j,
    blk F (k + 1) j = blk F k j + (2 * F (j + 2 * k) + 4 * F (j + 2 * k + 1)) := by
  induction k with
  | zero => intro j; simp [blk]
  | succ k ih =>
    intro j
    rw [blk, ih (j + 2), blk]
    rw [show j + 2 + 2 * k = j + 2 * (k + 1) by ring]; ring

theorem blk_add (F : ℕ → ℤ) (k₂ : ℕ) :
    ∀ k₁ j, blk F (k₁ + k₂) j = blk F k₁ j + blk F k₂ (j + 2 * k₁) := by
  induction k₂ with
  | zero => intro k₁ j; simp [blk]
  | succ k ih =>
    intro k₁ j
    rw [← add_assoc, blk_succ, ih, blk_succ]
    rw [show j + 2 * k₁ + 2 * k = j + 2 * (k₁ + k) by ring]; ring

theorem okAll_spec (ok : ℕ → Bool) (k : ℕ) : ∀ j, okAll ok k j = true →
    ∀ i, j ≤ i → i < j + 2 * k → ok i = true := by
  induction k with
  | zero => intro j _ i h1 h2; omega
  | succ k ih =>
    intro j h i h1 h2
    simp only [okAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i (j + 2) with hi | hi
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact h.1.1
      · rw [show i = j + 1 by omega]; exact h.1.2
    · exact ih (j + 2) h.2 i hi (by omega)

theorem allBlk_spec (F : ℕ → ℤ) (ok : ℕ → Bool) (tbl : List ℤ) (len : ℕ) : ∀ a,
    allBlk F ok tbl a len = true →
      (∀ i, 16 * a ≤ i → i < 16 * (a + len) → ok i = true) ∧
        blk F (8 * len) (16 * a) ≤ tsum tbl (a + len) - tsum tbl a := by
  induction len with
  | zero => intro a _; refine ⟨fun i h1 h2 => by omega, by simp [blk]⟩
  | succ len ih =>
    intro a h
    simp only [allBlk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [blkChk, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hok, hle⟩ := ih (a + 1) h2
    refine ⟨fun i hi1 hi2 => ?_, ?_⟩
    · rcases Nat.lt_or_ge i (16 * (a + 1)) with hi | hi
      · exact okAll_spec ok 8 _ h1.1 i hi1 (by omega)
      · exact hok i hi (by omega)
    · rw [show 8 * (len + 1) = 8 + 8 * len by ring, blk_add,
        show 16 * a + 2 * 8 = 16 * (a + 1) by ring]
      have : tsum tbl (a + (len + 1)) = tsum tbl (a + 1 + len) := by rw [add_assoc, add_comm 1]
      rw [this]
      simp only [tsum] at *
      linarith [h1.2]

/-- `S3 (F/D) n · D = Σ_{k<n} (2F(2k) + 4F(2k+1)) − F 0 + F (2n)`. -/
theorem S3_eq (F : ℕ → ℤ) (D : ℚ) (hD : D ≠ 0) (n : ℕ) :
    TDLean.Spectral.XirSignChange.S3 (fun j => (F j : ℚ) / D) n
      = ((blk F n 0 - F 0 + F (2 * n) : ℤ) : ℚ) / D := by
  induction n with
  | zero => simp [TDLean.Spectral.XirSignChange.S3_zero, blk]
  | succ n ih =>
    rw [TDLean.Spectral.XirSignChange.S3_succ, ih, blk_succ]
    push_cast
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, zero_add]
    field_simp
    ring

/-- **The Simpson certificate (upper form).** If `f(j/n) ≤ F j / 2¹⁹²` wherever `ok j`, the
blocks check against `tbl`, and `ok (2n)`, with `n = 8m`, then
`ssum f 0 (2/n) n ≤ (2/n)/6 · (Σ tbl − F 0 + F (2n)) / 2¹⁹²`. -/
theorem cert (f : ℝ → ℝ) (F : ℕ → ℤ) (ok : ℕ → Bool) (tbl : List ℤ) (m : ℕ)
    (hsound : ∀ j, ok j = true → f ((j : ℝ) / ((8 * m : ℕ) : ℝ)) ≤ (F j : ℝ) / (S : ℝ) ^ 3)
    (hb : allBlk F ok tbl 0 m = true) (he : ok (16 * m) = true) :
    TDLean.Spectral.SimpsonQuad.ssum f 0 (((2 / (8 * m : ℕ) : ℚ)) : ℝ) (8 * m)
      ≤ (((2 / (8 * m : ℕ) : ℚ)) : ℝ) / 6
        * ((tsum tbl m - F 0 + F (16 * m) : ℤ) : ℝ) / (S : ℝ) ^ 3 := by
  obtain ⟨hok, hsum⟩ := allBlk_spec F ok tbl m 0 hb
  simp only [Nat.mul_zero, zero_add] at hok hsum
  have hS := S_pos
  have hD : ((S : ℚ) ^ 3) ≠ 0 := by
    have : (0 : ℚ) < S := by unfold S; positivity
    positivity
  have hq0 : (0 : ℚ) ≤ 2 / (8 * m : ℕ) := by positivity
  have H := TDLean.Spectral.XirSignChange.ssum_le_of_nodes f (2 / (8 * m : ℕ)) hq0
    (fun j => (F j : ℚ) / (S : ℚ) ^ 3) (8 * m) (fun j hj => ?_)
  · rw [S3_eq F _ hD] at H
    refine H.trans ?_
    have hb' : blk F (8 * m) 0 - F 0 + F (2 * (8 * m)) ≤ tsum tbl m - F 0 + F (16 * m) := by
      rw [show 2 * (8 * m) = 16 * m by ring]; simp [tsum] at hsum; linarith
    have hb'' : ((blk F (8 * m) 0 - F 0 + F (2 * (8 * m)) : ℤ) : ℝ)
        ≤ ((tsum tbl m - F 0 + F (16 * m) : ℤ) : ℝ) := by exact_mod_cast hb'
    push_cast at hb'' ⊢
    have h6 : (0 : ℝ) ≤ 2 / (8 * (m : ℝ)) / 6 := by positivity
    have := mul_le_mul_of_nonneg_left hb'' h6
    calc _ = 2 / (8 * (m : ℝ)) / 6 * ((blk F (8 * m) 0 : ℝ) - F 0 + F (2 * (8 * m))) / S ^ 3 := by
            ring
      _ ≤ _ := by gcongr
  · have hokj : ok j = true := by
      rcases Nat.lt_or_ge j (16 * m) with h | h
      · exact hok j (Nat.zero_le _) h
      · rw [show j = 16 * m by omega]; exact he
    have := hsound j hokj
    have e : (j : ℝ) * ((((2 / (8 * m : ℕ) : ℚ)) : ℝ) / 2) = (j : ℝ) / ((8 * m : ℕ) : ℝ) := by
      push_cast; ring
    rw [e]; push_cast at this ⊢; exact this

/-- `ssum` of a negated integrand. -/
theorem ssum_neg (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    TDLean.Spectral.SimpsonQuad.ssum (fun x => -f x) a h n
      = -TDLean.Spectral.SimpsonQuad.ssum f a h n := by
  induction n with
  | zero => simp [TDLean.Spectral.SimpsonQuad.ssum]
  | succ n ih => simp only [TDLean.Spectral.SimpsonQuad.ssum, ih]; ring

/-! ## B. The Rocq lemma `chk22` -/

/-- ORACLE (pending): spectral-theory/SecondZeroChk22.v : chk22.
Rocq's statement: the accumulated interval Simpson sum `XirSignChange.Issum` (precisions
`60 25 40 14 40 12 40 5 4 60`, `t = 22`, `h = 1/256`, `512` panels) returns an interval with
upper end `≤ 0.001032517`. Pending because it is a `vm_compute` run of Rocq's evaluator
(`1536` evaluations of `IntervalGint.Igint`, each about `0.7 s` in Lean's kernel, inside a fold
whose kernel cost grows with each step); `native_decide` is not allowed. Its real content,
`chk22_meaning`, is proved unconditionally as `ssum22_le` by an independent certificate. -/
def chk22_statement : Prop :=
  (match XirSignChange.Issum 60 25 40 14 40 12 40 5 4 60 22 (1 / 256) 512 with
    | some i => decide (i.ihi ≤ 1032517 / 1000000000)
    | none => false) = true

/-- What `chk22` means: it implies `ssum (gint 22) 0 (1/256) 512 ≤ 0.001032517`
(`XirSignChange.Issum_sound`). -/
theorem chk22_meaning (h : chk22_statement) :
    TDLean.Spectral.SimpsonQuad.ssum (gint 22) 0 (1 / 256) 512 ≤ 1032517 / 1000000000 := by
  unfold chk22_statement at h
  split at h
  · rename_i i hi
    have H := XirSignChange.Issum_sound 60 25 40 14 40 12 40 5 4 60 22 (1 / 256) 512 i
      (by norm_num) hi
    have h2 : ((i.ihi : ℚ) : ℝ) ≤ ((1032517 / 1000000000 : ℚ) : ℝ) := by
      exact_mod_cast of_decide_eq_true h
    have := H.2
    push_cast at this h2 ⊢
    linarith
  · cases h

/-! ## C. The certificate at `t = 22` (beyond Rocq) -/

/-- Node upper bounds (`× 2⁻¹⁹²`) for `gint 22` at `x = j/512`. -/
def F22 (j : ℕ) : ℤ := gHi 22 j 512

/-- Guards at `x = j/512`. -/
def ok22 (j : ℕ) : Bool := gOK 22 j 512

/-- Exact pair sums of the `64` blocks (`8` panels each) for `F22`. -/
def tbl22 : List ℤ :=
  [12244295286573043117620264098840167096159801004349926296678,
    9885732308732856844383062780674009224991096769805653207122,
    6775752689056381852998033082580590626063822045203991310990,
    3424058902891544498292963736189145876124973691819355562696,
    285303143975823581377825653730769265453147685000673299614,
    -2292060531787269873731127980880115788499301200228140185092,
    -4094072363993947013438579486448679421204651672885250893850,
    -5046290879435879104378475551687963664656805593024536318554,
    -5198603447135307153795637294477937559768326475824820536238,
    -4695383270029398504958926339734875456412526957414483229332,
    -3737825304737964477131938706747506980400127010900256520472,
    -2545318701345886246099404537488526983834104836592149699268,
    -1321676423569634253511863203100621622130579080130489934602,
    -230275099523618696562754700851705947184631399069835300556,
    619938874126827374036131148554604271748158830305587936716,
    1177654095879249391957572771489322604360102987640121260876,
    1443336629664509898606421714290878209207831891785632789900,
    1457100869430656436221131174630769265488493508223550252410,
    1283508685172046841370913257826527597248531450045094630544,
    996306026131046085301224135681566401624734480601100835332,
    665463392364761664108975038718962843384066620358737556456,
    347990231987878110512879988550269903964675720379605368308,
    83047875829163459010213305162206773893290170361591055002,
    -108936342792656935683741812958065915980963149354434169682,
    -224034217925169227923128451669079088410820565377462905508,
    -270637307939035478696287856374299492748287756921904153982,
    -264531871067180823541918630510708686803779117988493927790,
    -224236726581531245442007310093561240128421266812923190228,
    -167295568558982226981513412615282358950111245362917908914,
    -107860237692966662101104838673819180199388859482824785540,
    -55582966224573906326716511082777259057244027712552063772,
    -15602578482334473459618569799183938636636349863864719646,
    10717899889398931555565489325179147134878791894117285014,
    24672354408134032720972922221365971750170994648564478612,
    29032641022325679732306756259556150783621019483039971610,
    27037312862984663798677891803086632027193785186767286492,
    21669180315433624975029560379012648596589591216508723700,
    15248093206757979242158647333986630138972225598670610424,
    9297236426278683922696156680781321660936052054770975734,
    4604616037528904915157213173271189482601707393197895714,
    1393049426967730823296164473642329358540759319728672570,
    -476196559533864803350122415322123834965070327457572708,
    -1318538030671275290889893592110750345325898759939542460,
    -1487868203785924083271564942418828040132900179220814430,
    -1292219256096875583908972229178740121318623451509363220,
    -956580641691881814142038451904385267686222392438521140,
    -619351132463416437860558776709138296233762027131523124,
    -347821324398703865931079818497680674909330274758113568,
    -160610361555771813016860479178788182531971315785037938,
    -49028915584030744852420131884187888856006327742689268,
    6661510669357089880785901126295485541091339587400562,
    27066504334684983234826628145107920379673416543957774,
    28692982159196191080216191129568528524457602102368190,
    22588928601588737722147949596156761616685078307490858,
    14974929564213971937038704797239130009815409100610016,
    8635026985225448575986752111205530615013665417062390,
    4315244843373671770886131470050823858372784291976644,
    1788563320395586887079204011177209837109966977362948,
    518524056470616510206796795262738912654044430467038,
    -6820461431117159370216840914679882693603026353066,
    -156536902875803425803202103529100285407555451612000,
    -151828189110886832817981155137736864898527937535460,
    -104338387762883850381141599419844787563070756887026,
    -59461404823771455496488832176826941198345229302184]

/-! Each block of `16` nodes is one kernel evaluation (`decide +kernel`). -/

theorem blk22_0 : blkChk F22 ok22 0 (tbl22.getD 0 0) = true := by decide +kernel
theorem blk22_1 : blkChk F22 ok22 1 (tbl22.getD 1 0) = true := by decide +kernel
theorem blk22_2 : blkChk F22 ok22 2 (tbl22.getD 2 0) = true := by decide +kernel
theorem blk22_3 : blkChk F22 ok22 3 (tbl22.getD 3 0) = true := by decide +kernel
theorem blk22_4 : blkChk F22 ok22 4 (tbl22.getD 4 0) = true := by decide +kernel
theorem blk22_5 : blkChk F22 ok22 5 (tbl22.getD 5 0) = true := by decide +kernel
theorem blk22_6 : blkChk F22 ok22 6 (tbl22.getD 6 0) = true := by decide +kernel
theorem blk22_7 : blkChk F22 ok22 7 (tbl22.getD 7 0) = true := by decide +kernel
theorem blk22_8 : blkChk F22 ok22 8 (tbl22.getD 8 0) = true := by decide +kernel
theorem blk22_9 : blkChk F22 ok22 9 (tbl22.getD 9 0) = true := by decide +kernel
theorem blk22_10 : blkChk F22 ok22 10 (tbl22.getD 10 0) = true := by decide +kernel
theorem blk22_11 : blkChk F22 ok22 11 (tbl22.getD 11 0) = true := by decide +kernel
theorem blk22_12 : blkChk F22 ok22 12 (tbl22.getD 12 0) = true := by decide +kernel
theorem blk22_13 : blkChk F22 ok22 13 (tbl22.getD 13 0) = true := by decide +kernel
theorem blk22_14 : blkChk F22 ok22 14 (tbl22.getD 14 0) = true := by decide +kernel
theorem blk22_15 : blkChk F22 ok22 15 (tbl22.getD 15 0) = true := by decide +kernel
theorem blk22_16 : blkChk F22 ok22 16 (tbl22.getD 16 0) = true := by decide +kernel
theorem blk22_17 : blkChk F22 ok22 17 (tbl22.getD 17 0) = true := by decide +kernel
theorem blk22_18 : blkChk F22 ok22 18 (tbl22.getD 18 0) = true := by decide +kernel
theorem blk22_19 : blkChk F22 ok22 19 (tbl22.getD 19 0) = true := by decide +kernel
theorem blk22_20 : blkChk F22 ok22 20 (tbl22.getD 20 0) = true := by decide +kernel
theorem blk22_21 : blkChk F22 ok22 21 (tbl22.getD 21 0) = true := by decide +kernel
theorem blk22_22 : blkChk F22 ok22 22 (tbl22.getD 22 0) = true := by decide +kernel
theorem blk22_23 : blkChk F22 ok22 23 (tbl22.getD 23 0) = true := by decide +kernel
theorem blk22_24 : blkChk F22 ok22 24 (tbl22.getD 24 0) = true := by decide +kernel
theorem blk22_25 : blkChk F22 ok22 25 (tbl22.getD 25 0) = true := by decide +kernel
theorem blk22_26 : blkChk F22 ok22 26 (tbl22.getD 26 0) = true := by decide +kernel
theorem blk22_27 : blkChk F22 ok22 27 (tbl22.getD 27 0) = true := by decide +kernel
theorem blk22_28 : blkChk F22 ok22 28 (tbl22.getD 28 0) = true := by decide +kernel
theorem blk22_29 : blkChk F22 ok22 29 (tbl22.getD 29 0) = true := by decide +kernel
theorem blk22_30 : blkChk F22 ok22 30 (tbl22.getD 30 0) = true := by decide +kernel
theorem blk22_31 : blkChk F22 ok22 31 (tbl22.getD 31 0) = true := by decide +kernel
theorem blk22_32 : blkChk F22 ok22 32 (tbl22.getD 32 0) = true := by decide +kernel
theorem blk22_33 : blkChk F22 ok22 33 (tbl22.getD 33 0) = true := by decide +kernel
theorem blk22_34 : blkChk F22 ok22 34 (tbl22.getD 34 0) = true := by decide +kernel
theorem blk22_35 : blkChk F22 ok22 35 (tbl22.getD 35 0) = true := by decide +kernel
theorem blk22_36 : blkChk F22 ok22 36 (tbl22.getD 36 0) = true := by decide +kernel
theorem blk22_37 : blkChk F22 ok22 37 (tbl22.getD 37 0) = true := by decide +kernel
theorem blk22_38 : blkChk F22 ok22 38 (tbl22.getD 38 0) = true := by decide +kernel
theorem blk22_39 : blkChk F22 ok22 39 (tbl22.getD 39 0) = true := by decide +kernel
theorem blk22_40 : blkChk F22 ok22 40 (tbl22.getD 40 0) = true := by decide +kernel
theorem blk22_41 : blkChk F22 ok22 41 (tbl22.getD 41 0) = true := by decide +kernel
theorem blk22_42 : blkChk F22 ok22 42 (tbl22.getD 42 0) = true := by decide +kernel
theorem blk22_43 : blkChk F22 ok22 43 (tbl22.getD 43 0) = true := by decide +kernel
theorem blk22_44 : blkChk F22 ok22 44 (tbl22.getD 44 0) = true := by decide +kernel
theorem blk22_45 : blkChk F22 ok22 45 (tbl22.getD 45 0) = true := by decide +kernel
theorem blk22_46 : blkChk F22 ok22 46 (tbl22.getD 46 0) = true := by decide +kernel
theorem blk22_47 : blkChk F22 ok22 47 (tbl22.getD 47 0) = true := by decide +kernel
theorem blk22_48 : blkChk F22 ok22 48 (tbl22.getD 48 0) = true := by decide +kernel
theorem blk22_49 : blkChk F22 ok22 49 (tbl22.getD 49 0) = true := by decide +kernel
theorem blk22_50 : blkChk F22 ok22 50 (tbl22.getD 50 0) = true := by decide +kernel
theorem blk22_51 : blkChk F22 ok22 51 (tbl22.getD 51 0) = true := by decide +kernel
theorem blk22_52 : blkChk F22 ok22 52 (tbl22.getD 52 0) = true := by decide +kernel
theorem blk22_53 : blkChk F22 ok22 53 (tbl22.getD 53 0) = true := by decide +kernel
theorem blk22_54 : blkChk F22 ok22 54 (tbl22.getD 54 0) = true := by decide +kernel
theorem blk22_55 : blkChk F22 ok22 55 (tbl22.getD 55 0) = true := by decide +kernel
theorem blk22_56 : blkChk F22 ok22 56 (tbl22.getD 56 0) = true := by decide +kernel
theorem blk22_57 : blkChk F22 ok22 57 (tbl22.getD 57 0) = true := by decide +kernel
theorem blk22_58 : blkChk F22 ok22 58 (tbl22.getD 58 0) = true := by decide +kernel
theorem blk22_59 : blkChk F22 ok22 59 (tbl22.getD 59 0) = true := by decide +kernel
theorem blk22_60 : blkChk F22 ok22 60 (tbl22.getD 60 0) = true := by decide +kernel
theorem blk22_61 : blkChk F22 ok22 61 (tbl22.getD 61 0) = true := by decide +kernel
theorem blk22_62 : blkChk F22 ok22 62 (tbl22.getD 62 0) = true := by decide +kernel
theorem blk22_63 : blkChk F22 ok22 63 (tbl22.getD 63 0) = true := by decide +kernel

/-- All `64` blocks. -/
theorem all22 : allBlk F22 ok22 tbl22 0 64 = true := by
  refine allBlk_cons _ _ _ 0 63 blk22_0 ?_
  refine allBlk_cons _ _ _ 1 62 blk22_1 ?_
  refine allBlk_cons _ _ _ 2 61 blk22_2 ?_
  refine allBlk_cons _ _ _ 3 60 blk22_3 ?_
  refine allBlk_cons _ _ _ 4 59 blk22_4 ?_
  refine allBlk_cons _ _ _ 5 58 blk22_5 ?_
  refine allBlk_cons _ _ _ 6 57 blk22_6 ?_
  refine allBlk_cons _ _ _ 7 56 blk22_7 ?_
  refine allBlk_cons _ _ _ 8 55 blk22_8 ?_
  refine allBlk_cons _ _ _ 9 54 blk22_9 ?_
  refine allBlk_cons _ _ _ 10 53 blk22_10 ?_
  refine allBlk_cons _ _ _ 11 52 blk22_11 ?_
  refine allBlk_cons _ _ _ 12 51 blk22_12 ?_
  refine allBlk_cons _ _ _ 13 50 blk22_13 ?_
  refine allBlk_cons _ _ _ 14 49 blk22_14 ?_
  refine allBlk_cons _ _ _ 15 48 blk22_15 ?_
  refine allBlk_cons _ _ _ 16 47 blk22_16 ?_
  refine allBlk_cons _ _ _ 17 46 blk22_17 ?_
  refine allBlk_cons _ _ _ 18 45 blk22_18 ?_
  refine allBlk_cons _ _ _ 19 44 blk22_19 ?_
  refine allBlk_cons _ _ _ 20 43 blk22_20 ?_
  refine allBlk_cons _ _ _ 21 42 blk22_21 ?_
  refine allBlk_cons _ _ _ 22 41 blk22_22 ?_
  refine allBlk_cons _ _ _ 23 40 blk22_23 ?_
  refine allBlk_cons _ _ _ 24 39 blk22_24 ?_
  refine allBlk_cons _ _ _ 25 38 blk22_25 ?_
  refine allBlk_cons _ _ _ 26 37 blk22_26 ?_
  refine allBlk_cons _ _ _ 27 36 blk22_27 ?_
  refine allBlk_cons _ _ _ 28 35 blk22_28 ?_
  refine allBlk_cons _ _ _ 29 34 blk22_29 ?_
  refine allBlk_cons _ _ _ 30 33 blk22_30 ?_
  refine allBlk_cons _ _ _ 31 32 blk22_31 ?_
  refine allBlk_cons _ _ _ 32 31 blk22_32 ?_
  refine allBlk_cons _ _ _ 33 30 blk22_33 ?_
  refine allBlk_cons _ _ _ 34 29 blk22_34 ?_
  refine allBlk_cons _ _ _ 35 28 blk22_35 ?_
  refine allBlk_cons _ _ _ 36 27 blk22_36 ?_
  refine allBlk_cons _ _ _ 37 26 blk22_37 ?_
  refine allBlk_cons _ _ _ 38 25 blk22_38 ?_
  refine allBlk_cons _ _ _ 39 24 blk22_39 ?_
  refine allBlk_cons _ _ _ 40 23 blk22_40 ?_
  refine allBlk_cons _ _ _ 41 22 blk22_41 ?_
  refine allBlk_cons _ _ _ 42 21 blk22_42 ?_
  refine allBlk_cons _ _ _ 43 20 blk22_43 ?_
  refine allBlk_cons _ _ _ 44 19 blk22_44 ?_
  refine allBlk_cons _ _ _ 45 18 blk22_45 ?_
  refine allBlk_cons _ _ _ 46 17 blk22_46 ?_
  refine allBlk_cons _ _ _ 47 16 blk22_47 ?_
  refine allBlk_cons _ _ _ 48 15 blk22_48 ?_
  refine allBlk_cons _ _ _ 49 14 blk22_49 ?_
  refine allBlk_cons _ _ _ 50 13 blk22_50 ?_
  refine allBlk_cons _ _ _ 51 12 blk22_51 ?_
  refine allBlk_cons _ _ _ 52 11 blk22_52 ?_
  refine allBlk_cons _ _ _ 53 10 blk22_53 ?_
  refine allBlk_cons _ _ _ 54 9 blk22_54 ?_
  refine allBlk_cons _ _ _ 55 8 blk22_55 ?_
  refine allBlk_cons _ _ _ 56 7 blk22_56 ?_
  refine allBlk_cons _ _ _ 57 6 blk22_57 ?_
  refine allBlk_cons _ _ _ 58 5 blk22_58 ?_
  refine allBlk_cons _ _ _ 59 4 blk22_59 ?_
  refine allBlk_cons _ _ _ 60 3 blk22_60 ?_
  refine allBlk_cons _ _ _ 61 2 blk22_61 ?_
  refine allBlk_cons _ _ _ 62 1 blk22_62 ?_
  exact allBlk_cons _ _ _ 63 0 blk22_63 rfl

theorem end22 : ok22 1024 = true := by decide +kernel

/-- The final rational comparison (`Σ tbl22`, two end nodes). -/
theorem fin22 : decide ((tsum tbl22 64 - F22 0 + F22 1024) * 1000000000
    ≤ 1032517 * 1536 * S ^ 3) = true := by decide +kernel

/-- **`ssum (gint 22) 0 (1/256) 512 ≤ 0.001032517`**, kernel-checked: the conclusion of the
Rocq `chk22`, proved without it. -/
theorem ssum22_le :
    TDLean.Spectral.SimpsonQuad.ssum (gint 22) 0 (1 / 256) 512 ≤ 1032517 / 1000000000 := by
  have H := cert (gint 22) F22 ok22 tbl22 64 (fun j hj => ?_) all22 end22
  · have e : (((2 / (8 * 64 : ℕ) : ℚ)) : ℝ) = 1 / 256 := by push_cast; norm_num
    rw [e] at H
    have hf : (((tsum tbl22 64 - F22 0 + F22 1024) * 1000000000 : ℤ) : ℝ)
        ≤ ((1032517 * 1536 * S ^ 3 : ℤ) : ℝ) := by exact_mod_cast of_decide_eq_true fin22
    have hS := S_pos
    refine H.trans ?_
    rw [show 16 * 64 = 1024 by norm_num]
    push_cast at hf ⊢
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · have h := (g_sound 22 j 512 hj).2
    have e : ((j : ℤ) : ℝ) / ((512 : ℤ) : ℝ) = (j : ℝ) / ((8 * 64 : ℕ) : ℝ) := by
      push_cast; norm_num
    rw [e, show ((22 : ℤ) : ℝ) = 22 by norm_num] at h
    exact h

/-! ## D. `Ξ(22) > 0` and a second zero (beyond Rocq) -/

/-- The Simpson error at `L = 2`, `n = 512`, `t = 22`. -/
theorem ReTC_simpson_22 :
    |(ThetaTailEntire.TC (CoherenceSingularity.crit 22)).re
        - TDLean.Spectral.SimpsonQuad.ssum (gint 22) 0 (1 / 256) 512|
      ≤ 2040 * 2 ^ 5 / (720 * 512 ^ 4) + 4 / 100000000000 := by
  have H := ReTCSimpson.ReTC_simpson 22 2 512 (by norm_num) (by norm_num)
  have e : (2 : ℝ) / ((512 : ℕ) : ℝ) = 1 / 256 := by norm_num
  rw [e] at H
  have hM := XirConstants.M4fin_22
  have hT := XirConstants.ET_ub2
  have hM' : IntegrandLip4.M4fin 22 * 2 ^ 5 / (720 * ((512 : ℕ) : ℝ) ^ 4)
      ≤ 2040 * 2 ^ 5 / (720 * 512 ^ 4) := by
    push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hM (by norm_num)
  linarith

/-- **`Ξ(22) > 0`**, kernel-checked (beyond Rocq: the Rocq file proves only `chk22`). -/
theorem xir_22_pos : 0 < CoherenceSingularity.xir 22 := by
  have HE := ReTC_simpson_22
  have HS := ssum22_le
  exact XirSignChange.xir_pos_of_gen 22 _ _ HE (by norm_num; linarith) (by norm_num)

/-- **A zero of `Ξ` in `(15, 22)`** (IVT from `Ξ(15) < 0 < Ξ(22)`). -/
theorem xir_zero_15_22 : ∃ t ∈ Set.Ioo (15 : ℝ) 22, CoherenceSingularity.xir t = 0 := by
  obtain ⟨t, ht, hz⟩ := ZeroCounting.sign_change_zero_up 15 22 (by norm_num)
    XirSignChange.xir_15_neg xir_22_pos
  exact ⟨t, ht, (BerryKeatingDilation.spec_Bxi_xir t).1 hz⟩

/-- `ζ(½ + it) = 0` from `Ξ(t) = 0` (`ζ = TDLean.Zeta.zetaCont`). -/
theorem zetaCont_zero_of_xir (t : ℝ) (h : CoherenceSingularity.xir t = 0) :
    TDLean.Zeta.zetaCont (1 / 2 + t * Complex.I) = 0 := by
  have hz := (ZeroCounting.xir_zero_iff_xi t).1 h
  have hre : (1 / 2 + t * Complex.I : ℂ).re = 1 / 2 := by simp
  have h0 : (1 / 2 + t * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  have h1 : (1 / 2 + t * Complex.I : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  rw [TDLean.FE.xi_eq_zero_iff h0 h1] at hz
  exact (TDLean.FE.completedZeta_eq_zero_iff (by rw [hre]; norm_num) h1).1 hz

/-- **A second zero of `ζ` on the critical line**, kernel-checked: `ζ(½ + it) = 0` for some
`t ∈ (15, 22)` (the zero `21.022…`), distinct from the one in `(14, 15)`
(`XirSignChange.zetaCont_zero_14_15`). Nothing about simplicity or RH. -/
theorem zetaCont_zero_15_22 :
    ∃ t ∈ Set.Ioo (15 : ℝ) 22, TDLean.Zeta.zetaCont (1 / 2 + t * Complex.I) = 0 := by
  obtain ⟨t, ht, hz⟩ := xir_zero_15_22
  exact ⟨t, ht, zetaCont_zero_of_xir t hz⟩

end TDLean.Spectral.SecondZeroChk22

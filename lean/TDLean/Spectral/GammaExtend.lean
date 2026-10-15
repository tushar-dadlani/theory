/-
  TDLean.Spectral.GammaExtend

  ORACLE: spectral-theory/GammaExtend.v

  WHAT IS PROVED. All 11 Rocq lemmas and the definitions `prodshift`, `GamN`. The shift product
  `prodshift s N = s(s+1)⋯(s+N−1)` (`prodshift_shift`: `s · prodshift (s+1) N =
  prodshift s (N+1)`) and the level-`N` extension `GamN s N = Γ(s+N) / prodshift s N`, which
  agrees with `Gam` on `(0, ∞)` (`GamN_agree0`, `GamN_pos`), is independent of the level
  (`GamN_coherent`), satisfies `GamN (s+1) N = s · GamN s (N+1)` (`GamN_FE`, `s ≠ 0`) and
  `GamN s 1 = Γ(s+1)/s` (`GamN_one`).

  TRANSCRIPTION. `Gam` (`GammaReal`) carries no positivity witness in Lean, so the three
  proof-irrelevance lemmas `gnear_pirr`, `Gam_pirr`, `GamN_pirr` are `rfl`; their actual content
  (an improper limit is unique) is `gnear_unique`. `GamN`'s witness `0 < s + N` is dropped from
  the definition and kept as a hypothesis where it is used. `INR N` is `(N : ℝ)`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `prodshift_eq_ascPochhammer`: `prodshift s N = (ascPochhammer ℝ N).eval s`;
    `prodshift_eq_prod`: `= ∏_{i<N} (s + i)`.
  * **`GamN_eq_Gamma`: `GamN s N = Real.Gamma s` for every `s > −N`**, poles included (there
    `prodshift s N = 0`, so `GamN s N = 0 = Real.Gamma s`, mathlib's convention). So the
    extension is mathlib's `Γ` on `(−N, ∞)`; `GamN_coherent` and `GamN_FE` are
    `Real.Gamma_add_one` read through it.
  * `Gamma_add_nat_eq`: `Γ(s+N) = prodshift s N · Γ(s)` away from the poles.

  FINDINGS. All true as stated, none vacuous. `GamN_FE` and `GamN_one` need no positivity
  witness (they are algebraic identities in `Gam`); `GamN_FE` does need `s ≠ 0` (`s = 0`, `N = 0`:
  `GamN 1 0 = 1`, `0 · GamN 0 1 = 0`). The header's "minus the poles": at a pole `GamN` is `0`
  (division by `0`), matching mathlib's `Real.Gamma (−k) = 0`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.GammaRecur
import TDLean.Spectral.ImproperCv0
import TDLean.Spectral.ImproperCv1
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace TDLean.Spectral.GammaExtend

open Real Filter Topology
open TDLean.Spectral.GammaReal (gnk gnear gnear_spec Gam Gam_eq_Gamma)
open TDLean.Spectral.ImproperCv0 (ImproperCv0 ImproperCv0_iff)

/-! ## Proof irrelevance -/

/-- ORACLE: spectral-theory/GammaExtend.v : gnear_pirr.
`gnear` carries no witness in Lean, so this is `rfl`; the content is `gnear_unique`. -/
theorem gnear_pirr (a c : ℝ) (_Ha _Ha' : 0 < a) (_Hc _Hc' : 0 < c) : gnear a c = gnear a c :=
  rfl

/-- The Rocq content of `gnear_pirr`: every improper value of `∫₀¹ gnk a c` is `gnear a c`. -/
theorem gnear_unique (a c I : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (h : ImproperCv0 (gnk a c) I) :
    I = gnear a c :=
  tendsto_nhds_unique ((ImproperCv0_iff _ _).1 h) ((ImproperCv0_iff _ _).1 (gnear_spec a c ha hc))

/-- ORACLE: spectral-theory/GammaExtend.v : Gam_pirr. `rfl` (no witness in Lean). -/
theorem Gam_pirr (a : ℝ) (_Ha _Hb : 0 < a) : Gam a = Gam a := rfl

/-- ORACLE: spectral-theory/GammaExtend.v : Gam_arg_eq. -/
theorem Gam_arg_eq (a b : ℝ) (_Ha : 0 < a) (_Hb : 0 < b) (hab : a = b) : Gam a = Gam b := by
  rw [hab]

/-! ## The shift product -/

/-- ORACLE: spectral-theory/GammaExtend.v : prodshift. `s(s+1)⋯(s+N−1)`. -/
noncomputable def prodshift (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | M + 1 => (s + M) * prodshift s M

/-- ORACLE: spectral-theory/GammaExtend.v : prodshift_shift. -/
theorem prodshift_shift (s : ℝ) (N : ℕ) : s * prodshift (s + 1) N = prodshift s (N + 1) := by
  induction N with
  | zero => simp [prodshift]
  | succ N ih =>
    have h : prodshift s (N + 1 + 1) = (s + ((N + 1 : ℕ) : ℝ)) * prodshift s (N + 1) := rfl
    rw [h, ← ih]
    simp only [prodshift]; push_cast; ring

/-- `prodshift s N = ∏_{i<N} (s + i)`. -/
theorem prodshift_eq_prod (s : ℝ) (N : ℕ) :
    prodshift s N = ∏ i ∈ Finset.range N, (s + i) := by
  induction N with
  | zero => simp [prodshift]
  | succ N ih => rw [Finset.prod_range_succ, ← ih, prodshift, mul_comm]

/-- **`prodshift` is mathlib's rising factorial**: `prodshift s N = (ascPochhammer ℝ N).eval s`. -/
theorem prodshift_eq_ascPochhammer (s : ℝ) (N : ℕ) :
    prodshift s N = (ascPochhammer ℝ N).eval s := by
  induction N with
  | zero => simp [prodshift]
  | succ N ih => rw [ascPochhammer_succ_eval, ← ih, prodshift, mul_comm]

/-- The zeros of `prodshift s N` are `s ∈ {0, −1, …, −(N−1)}`. -/
theorem prodshift_eq_zero_iff (s : ℝ) (N : ℕ) : prodshift s N = 0 ↔ ∃ k < N, (k : ℝ) = -s := by
  rw [prodshift_eq_ascPochhammer, ascPochhammer_eval_eq_zero_iff]

/-- ORACLE: spectral-theory/GammaExtend.v : cancel_s. -/
theorem cancel_s (s x y : ℝ) (hs : s ≠ 0) : s * x / (s * y) = x / y :=
  mul_div_mul_left x y hs

/-! ## The extended Gamma -/

/-- ORACLE: spectral-theory/GammaExtend.v : GamN. `Γ(s+N) / (s(s+1)⋯(s+N−1))` (witness dropped). -/
noncomputable def GamN (s : ℝ) (N : ℕ) : ℝ := Gam (s + N) / prodshift s N

/-- ORACLE: spectral-theory/GammaExtend.v : GamN_pirr. `rfl` (no witness in Lean). -/
theorem GamN_pirr (s : ℝ) (N : ℕ) (_H _H' : 0 < s + N) : GamN s N = GamN s N := rfl

/-- ORACLE: spectral-theory/GammaExtend.v : GamN_agree0. -/
theorem GamN_agree0 (s : ℝ) (_Hs : 0 < s) : GamN s 0 = Gam s := by
  simp [GamN, prodshift]

/-- `Γ(s + N + 1) = (s + N) Γ(s + N)` for `Gam`, from `GammaRecur.Gam_recur`. -/
private theorem Gam_succ (s : ℝ) (N : ℕ) (H : 0 < s + N) :
    Gam (s + ((N + 1 : ℕ) : ℝ)) = (s + N) * Gam (s + N) := by
  rw [show s + ((N + 1 : ℕ) : ℝ) = (s + N) + 1 by push_cast; ring]
  exact GammaRecur.Gam_recur _ H

/-- ORACLE: spectral-theory/GammaExtend.v : GamN_coherent. Level-independence, `s + N > 0`. -/
theorem GamN_coherent (s : ℝ) (N : ℕ) (H : 0 < s + N) : GamN s N = GamN s (N + 1) := by
  rw [GamN, GamN, Gam_succ s N H, prodshift, cancel_s _ _ _ H.ne']

/-- ORACLE: spectral-theory/GammaExtend.v : GamN_pos. On `(0, ∞)` every level is `Gam`. -/
theorem GamN_pos (N : ℕ) (s : ℝ) (Hs : 0 < s) : GamN s N = Gam s := by
  induction N with
  | zero => exact GamN_agree0 s Hs
  | succ N ih =>
    rw [← GamN_coherent s N (by positivity), ih]

/-- ORACLE: spectral-theory/GammaExtend.v : GamN_FE. `GamN (s+1) N = s · GamN s (N+1)`.
The Rocq positivity witnesses are unnecessary; `s ≠ 0` is needed. -/
theorem GamN_FE (s : ℝ) (N : ℕ) (hs : s ≠ 0) : GamN (s + 1) N = s * GamN s (N + 1) := by
  rw [GamN, GamN, ← prodshift_shift, show s + 1 + (N : ℝ) = s + ((N + 1 : ℕ) : ℝ) by
    push_cast; ring, mul_div_assoc', cancel_s _ _ _ hs]

/-- ORACLE: spectral-theory/GammaExtend.v : GamN_one. `GamN s 1 = Γ(s+1)/s` (no hypothesis). -/
theorem GamN_one (s : ℝ) : GamN s 1 = Gam (s + 1) / s := by
  simp [GamN, prodshift]

/-! ## Beyond Rocq: `GamN` is mathlib's `Γ` -/

/-- `Γ(s + N) = s(s+1)⋯(s+N−1) · Γ(s)` (mathlib's `Γ`) away from the poles. -/
theorem Gamma_add_nat_eq (s : ℝ) (N : ℕ) (h : prodshift s N ≠ 0) :
    Real.Gamma (s + N) = prodshift s N * Real.Gamma s := by
  induction N with
  | zero => simp [prodshift]
  | succ N ih =>
    have h' : (s + N) * prodshift s N ≠ 0 := h
    have h1 : s + N ≠ 0 := left_ne_zero_of_mul h'
    have h2 : prodshift s N ≠ 0 := right_ne_zero_of_mul h'
    rw [show s + ((N + 1 : ℕ) : ℝ) = (s + N) + 1 by push_cast; ring, Real.Gamma_add_one h1,
      ih h2, prodshift]
    ring

/-- **`GamN s N = Real.Gamma s` for every `s > −N`**, poles included (both sides `0` there). -/
theorem GamN_eq_Gamma (s : ℝ) (N : ℕ) (H : 0 < s + N) : GamN s N = Real.Gamma s := by
  rw [GamN, Gam_eq_Gamma _ H]
  by_cases hp : prodshift s N = 0
  · obtain ⟨k, -, hk⟩ := (prodshift_eq_zero_iff s N).1 hp
    rw [hp, div_zero, show s = -(k : ℝ) by linarith, Real.Gamma_neg_nat_eq_zero]
  · rw [Gamma_add_nat_eq s N hp, mul_div_cancel_left₀ _ hp]

/-- `GamN` at a pole `s = −k` (`k < N`) is `0`, as is mathlib's `Γ(−k)`. -/
theorem GamN_neg_nat (k N : ℕ) (hk : k < N) : GamN (-k) N = 0 := by
  have : (k : ℝ) < N := by exact_mod_cast hk
  rw [GamN_eq_Gamma _ _ (by linarith), Real.Gamma_neg_nat_eq_zero]

end TDLean.Spectral.GammaExtend

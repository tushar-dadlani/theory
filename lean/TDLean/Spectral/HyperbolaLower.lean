/-
  TDLean.Spectral.HyperbolaLower

  ORACLE: spectral-theory/HyperbolaLower.v

  WHAT IS PROVED. All eleven Rocq results and the definition `Bt`.
  * Part A (generic, any `F : ℕ → ℝ`, `RS F X = Σ_{n=1}^{X} F n`): `RS_le` (termwise
    comparison), `RS_le_ext`, `RS_step_ge` (monotone in `X` for `F ≥ 0`), `RS_squares`
    (dropping the non-squares), `RS_Harm` (`RS (1/m) N = Harm N`).
  * Part B, for a real character `χ = dchar p g A` mod a prime `p` (Rocq's section hypotheses
    become explicit arguments) and `f = χ ∗ 1` (`CRealChar.fchi`), `Bt n = f(n)/√n`:
    `Bt_nonneg`, `Bt_square_ge` (`1/m ≤ Bt (m²)`), `B_ge_harm` (`H_N ≤ Σ_{n≤N²} Bt n`) and
    `B_diverges` (`log (N+1) ≤ Σ_{n≤N²} Bt n`, `N ≥ 1`).

  BEYOND ROCQ.
  * The divergence that `B_diverges` names, as a limit: `Bt_tendsto_atTop`,
    `Tendsto (fun X ↦ Σ_{n≤X} f(n)/√n) atTop atTop`.
  * Both for EVERY `ℤ`-valued mathlib character `χ : MulChar (ZMod N) ℤ` (any modulus; these
    are the real characters), with `f(n) = Σ_{d ∣ n} χ(d)`: `mulChar_ge_harm`,
    `mulChar_tendsto_atTop`. The core is `harm_le_RS_gen`/`tendsto_RS_gen`: any
    `b : ℕ → ℤ` with `b ≥ 0` and `b(m²) ≥ 1`.
  `RS_Harm_harmonic`: the harmonic sum is mathlib's `harmonic N`.

  FINDINGS. All true as stated; none vacuous (the character hypotheses are satisfiable,
  `CRealChar.Hreal_zero`). `B_diverges` is misnamed: it is the lower bound
  `log(N+1) ≤ Σ_{n≤N²} Bt n` at perfect squares, not a divergence statement; the divergence
  is `Bt_tendsto_atTop` here. `L(1, χ) ≠ 0` (the header's goal) needs the matching upper
  bound under `L(1, χ) = 0`, which is not in this file (it is `HyperbolaUpper.Lchi1_ne0`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CRealCharPos
import TDLean.Spectral.HarmonicSum
import TDLean.Spectral.HyperbolaSplit

namespace TDLean.Spectral.HyperbolaLower

open Finset Filter Topology
open TDLean.Spectral.HyperbolaSplit (RS RS_eq_sum)
open TDLean.Spectral.HarmonicSum (Harm Harm_rec Harm_lower Harm_lower_all Harm_eq_harmonic)
open TDLean.Spectral.ZmodOrder (ord)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.CRealChar (fchi)

/-! ## Part A -- monotonicity of `RS` -/

/-- ORACLE: spectral-theory/HyperbolaLower.v : RS_le. -/
theorem RS_le (F G : ℕ → ℝ) (X : ℕ) (h : ∀ n, 1 ≤ n ∧ n ≤ X → F n ≤ G n) :
    RS F X ≤ RS G X := by
  rw [RS_eq_sum, RS_eq_sum]
  exact sum_le_sum fun n hn => h n (mem_Icc.1 hn)

/-- ORACLE: spectral-theory/HyperbolaLower.v : RS_le_ext. -/
theorem RS_le_ext (F : ℕ → ℝ) (X Y : ℕ) (hXY : X ≤ Y)
    (h : ∀ n, X < n ∧ n ≤ Y → 0 ≤ F n) : RS F X ≤ RS F Y := by
  rw [RS_eq_sum, RS_eq_sum]
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hXY) fun n hn hn' => ?_
  rw [mem_Icc] at hn hn'
  exact h n ⟨by omega, hn.2⟩

/-- ORACLE: spectral-theory/HyperbolaLower.v : RS_step_ge. -/
theorem RS_step_ge (F : ℕ → ℝ) (X Y : ℕ) (hXY : X < Y)
    (h : ∀ n, X < n ∧ n ≤ Y → 0 ≤ F n) : RS F X + F Y ≤ RS F Y := by
  obtain ⟨Y, rfl⟩ : ∃ Z, Y = Z + 1 := ⟨Y - 1, by omega⟩
  rw [RS]
  have := RS_le_ext F X Y (by omega) fun n hn => h n ⟨hn.1, by omega⟩
  linarith

/-- ORACLE: spectral-theory/HyperbolaLower.v : RS_squares. Only the squares are kept. -/
theorem RS_squares (F : ℕ → ℝ) (N : ℕ) (h : ∀ n, 1 ≤ n ∧ n ≤ N * N → 0 ≤ F n) :
    RS (fun m => F (m * m)) N ≤ RS F (N * N) := by
  induction N with
  | zero => simp [RS]
  | succ N ih =>
    rw [RS]
    have h1 := ih fun n hn => h n ⟨hn.1, hn.2.trans (Nat.mul_le_mul (by omega) (by omega))⟩
    have h2 := RS_step_ge F (N * N) ((N + 1) * (N + 1)) (by nlinarith)
      fun n hn => h n ⟨by omega, hn.2⟩
    linarith

/-- ORACLE: spectral-theory/HyperbolaLower.v : RS_Harm. -/
theorem RS_Harm (N : ℕ) : RS (fun m => ((m : ℕ) : ℝ)⁻¹) N = Harm N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [RS, ih, Harm_rec]

/-- `RS (1/m) N` is mathlib's harmonic number. -/
theorem RS_Harm_harmonic (N : ℕ) : RS (fun m => ((m : ℕ) : ℝ)⁻¹) N = (harmonic N : ℝ) := by
  rw [RS_Harm, Harm_eq_harmonic]

/-! ## Generic core: `b ≥ 0`, `b(m²) ≥ 1` -/

/-- ORACLE: spectral-theory/HyperbolaLower.v : sqrtSk_pos. -/
theorem sqrtSk_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Real.sqrt n :=
  Real.sqrt_pos.2 (by exact_mod_cast hn)

/-- ORACLE: spectral-theory/HyperbolaLower.v : sqrt_sq_INR. `√(m·m) = m`. -/
theorem sqrt_sq_INR (m : ℕ) : Real.sqrt ((m * m : ℕ) : ℝ) = m := by
  rw [Nat.cast_mul]; exact Real.sqrt_mul_self m.cast_nonneg

/-- `b(n)/√n` for an integer-valued `b`. -/
noncomputable def Bgen (b : ℕ → ℤ) (n : ℕ) : ℝ := (b n : ℝ) / Real.sqrt n

theorem Bgen_nonneg (b : ℕ → ℤ) (h0 : ∀ n, 1 ≤ n → 0 ≤ b n) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ Bgen b n :=
  div_nonneg (by exact_mod_cast h0 n hn) (Real.sqrt_nonneg _)

theorem Bgen_square_ge (b : ℕ → ℤ) (h1 : ∀ m, 1 ≤ m → 1 ≤ b (m * m)) (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℕ) : ℝ)⁻¹ ≤ Bgen b (m * m) := by
  rw [Bgen, sqrt_sq_INR, div_eq_mul_inv]
  have : (1 : ℝ) ≤ b (m * m) := by exact_mod_cast h1 m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  nlinarith [inv_pos.2 hm']

/-- `H_N ≤ Σ_{n≤N²} b(n)/√n` for any `b ≥ 0` with `b(m²) ≥ 1`. -/
theorem harm_le_RS_gen (b : ℕ → ℤ) (h0 : ∀ n, 1 ≤ n → 0 ≤ b n)
    (h1 : ∀ m, 1 ≤ m → 1 ≤ b (m * m)) (N : ℕ) : Harm N ≤ RS (Bgen b) (N * N) := by
  rw [← RS_Harm]
  exact (RS_le _ _ N fun m hm => Bgen_square_ge b h1 m hm.1).trans
    (RS_squares _ N fun n hn => Bgen_nonneg b h0 n hn.1)

/-- `Σ_{n≤X} b(n)/√n → ∞` for any `b ≥ 0` with `b(m²) ≥ 1`. -/
theorem tendsto_RS_gen (b : ℕ → ℤ) (h0 : ∀ n, 1 ≤ n → 0 ≤ b n)
    (h1 : ∀ m, 1 ≤ m → 1 ≤ b (m * m)) : Tendsto (RS (Bgen b)) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun C => ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Real.exp C ≤ N := exists_nat_ge _
  refine ⟨N * N, fun X hX => ?_⟩
  have hlog : C ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; push_cast; linarith
  calc C ≤ Real.log ((N + 1 : ℕ) : ℝ) := hlog
    _ ≤ Harm N := Harm_lower_all N
    _ ≤ RS (Bgen b) (N * N) := harm_le_RS_gen b h0 h1 N
    _ ≤ RS (Bgen b) X := RS_le_ext _ _ _ hX fun n hn => Bgen_nonneg b h0 n (by omega)

/-! ## Part B -- the real character `dchar p g A` -/

/-- ORACLE (definition): spectral-theory/HyperbolaLower.v : Bt. `f(n)/√n`, `f = χ ∗ 1`. -/
noncomputable def Bt (p g A : ℕ) (n : ℕ) : ℝ := (fchi p g A n : ℝ) / Real.sqrt n

theorem Bt_eq_Bgen (p g A : ℕ) : Bt p g A = Bgen (fchi p g A) := rfl

section Lower

variable (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
  (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)

include hp hg hord hreal

/-- ORACLE: spectral-theory/HyperbolaLower.v : Bt_nonneg. -/
theorem Bt_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ Bt p g A n :=
  Bgen_nonneg _ (CRealCharPos.fchi_nonneg p g A hp hg hord hreal) n hn

/-- ORACLE: spectral-theory/HyperbolaLower.v : Bt_square_ge. `1/m ≤ Bt (m²)`. -/
theorem Bt_square_ge (m : ℕ) (hm : 1 ≤ m) : ((m : ℕ) : ℝ)⁻¹ ≤ Bt p g A (m * m) :=
  Bgen_square_ge _ (CRealCharPos.fchi_sq_ge1 p g A hp hg hord hreal) m hm

/-- ORACLE: spectral-theory/HyperbolaLower.v : B_ge_harm. `H_N ≤ Σ_{n≤N²} f(n)/√n`. -/
theorem B_ge_harm (N : ℕ) : Harm N ≤ RS (Bt p g A) (N * N) :=
  harm_le_RS_gen _ (CRealCharPos.fchi_nonneg p g A hp hg hord hreal)
    (CRealCharPos.fchi_sq_ge1 p g A hp hg hord hreal) N

/-- ORACLE: spectral-theory/HyperbolaLower.v : B_diverges.
A lower bound, despite the name: `log (N+1) ≤ Σ_{n≤N²} f(n)/√n` for `N ≥ 1`. -/
theorem B_diverges (N : ℕ) (hN : 1 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ RS (Bt p g A) (N * N) :=
  (Harm_lower N hN).trans (B_ge_harm p g A hp hg hord hreal N)

/-- **The divergence** (beyond Rocq): `Σ_{n≤X} f(n)/√n → ∞` as `X → ∞`. -/
theorem Bt_tendsto_atTop : Tendsto (RS (Bt p g A)) atTop atTop :=
  tendsto_RS_gen _ (CRealCharPos.fchi_nonneg p g A hp hg hord hreal)
    (CRealCharPos.fchi_sq_ge1 p g A hp hg hord hreal)

end Lower

/-! ## Beyond Rocq: every `ℤ`-valued mathlib character -/

/-- `f(n) = Σ_{d ∣ n} χ(d)` for a mathlib character `χ : MulChar (ZMod M) ℤ`. -/
def fMC {M : ℕ} (χ : MulChar (ZMod M) ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, χ (d : ZMod M)

theorem fMC_nonneg {M : ℕ} (χ : MulChar (ZMod M) ℤ) (n : ℕ) (_hn : 1 ≤ n) : 0 ≤ fMC χ n :=
  CRealCharPos.sum_divisors_mulChar_nonneg χ n

theorem fMC_sq_ge1 {M : ℕ} (χ : MulChar (ZMod M) ℤ) (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ fMC χ (m * m) := by
  rw [fMC, ← pow_two]; exact CRealCharPos.one_le_sum_divisors_mulChar_sq χ m (by omega)

/-- `log (N+1) ≤ H_N ≤ Σ_{n≤N²} (Σ_{d∣n} χ(d))/√n` for every real mathlib character. -/
theorem mulChar_ge_harm {M : ℕ} (χ : MulChar (ZMod M) ℤ) (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ Harm N ∧
      Harm N ≤ ∑ n ∈ Icc 1 (N * N), (fMC χ n : ℝ) / Real.sqrt n := by
  refine ⟨Harm_lower_all N, ?_⟩
  have := harm_le_RS_gen _ (fMC_nonneg χ) (fMC_sq_ge1 χ) N
  rwa [RS_eq_sum] at this

/-- **Divergence for every real mathlib character**:
`Σ_{n≤X} (Σ_{d∣n} χ(d))/√n → ∞`, `χ : MulChar (ZMod M) ℤ`. -/
theorem mulChar_tendsto_atTop {M : ℕ} (χ : MulChar (ZMod M) ℤ) :
    Tendsto (fun X => ∑ n ∈ Icc 1 X, (fMC χ n : ℝ) / Real.sqrt n) atTop atTop := by
  have := tendsto_RS_gen _ (fMC_nonneg χ) (fMC_sq_ge1 χ)
  refine this.congr fun X => ?_
  rw [RS_eq_sum]; rfl

end TDLean.Spectral.HyperbolaLower

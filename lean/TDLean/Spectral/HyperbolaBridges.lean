/-
  TDLean.Spectral.HyperbolaBridges

  ORACLE: spectral-theory/HyperbolaBridges.v

  WHAT IS PROVED. The reindexing `RS F (M+1) = sum_f_R0 (k ↦ F (k+1)) M` between the 1-indexed
  `HyperbolaSplit.RS` and the 0-indexed `sum_f_R0`, discharged for `bh`, `ach`, `w1s`
  (`RS_bh_bridge`, `RS_ach_bridge`, `RS_w1s_bridge`), and the three estimates in `RS` form,
  for `Y ≥ 1`:
    `bh_asym  : |Σ_{n≤Y} 1/√n − 2√Y − Csq| ≤ 2/√Y`,
    `ach_tail : |Σ_{n≤Y} χ(n)/√n − Lchih| ≤ 2p/√(Y+1)`,
    `w1s_tail : |Σ_{n≤Y} χ(n)/n − Lchi1| ≤ 2p/(Y+1)`,
  for a real nonprincipal character `χ = dchar p g A` mod a prime `p`, plus the crude bounds
  `bh_bounded`, `ach_bounded`, and the generic `RS_abs_le`, `INR_ge1`, `sqrt_INR_ge1`.
  All 11 Rocq results and the definition `w1s` are ported.

  TRANSCRIPTION. `RS` is `HyperbolaSplit.RS` (`= Σ_{n ∈ [1, X]}`, `RS_eq_sum`); `Sq` uses
  `CoqReals.sum_f_R0` and `Lchih`/`Lchi1` use `RAbelSum.sum_f_R0` (both `Σ_{k ≤ N}`).
  `prime (Z.of_nat p)` is `p.Prime`; `ComplexField.Cconj` is `starRingEnd ℂ`; `INR (S Y)` is
  `(Y : ℝ) + 1`; `Rabs` is `|·|`. The section variables `p g A` and hypotheses are explicit,
  each only where used (the bridges use none).

  BEYOND ROCQ. `ach_tail_Icc`, `w1s_tail_Icc`: the tails as `Finset` sums over `[1, Y]` of the
  honest Dirichlet-series terms `χ(n)/√n`, `χ(n)/n`.

  FINDINGS. True as stated, none vacuous (`Hreal` holds for the Legendre character,
  `CRealChar.Hreal_half`). `Y ≥ 1` is needed in `bh_asym` (at `Y = 0` it would say
  `|Csq| ≤ 0`). The file only re-indexes `SqrtSumAsym.sqrt_sum_asym` and
  `CharTailBound.Lchih_tail`/`Lchi1_tail`; `bh_asym` is `SqrtSumAsym.sqrt_sum_asym'`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.HyperbolaDouble
import TDLean.Spectral.CharTailBound
import TDLean.Spectral.SqrtSumAsym

namespace TDLean.Spectral.HyperbolaBridges

open Finset
open TDLean.Spectral.HyperbolaSplit (RS RS_eq_sum)
open TDLean.Spectral.HyperbolaDouble (ach bh)
open TDLean.Spectral.SqrtSumAsym (Sq Csq)
open TDLean.Spectral.CharTailBound (ca cr w1 wh Lchih Lchi1)
open TDLean.Spectral.CRealChar (chz)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## Part A — generic -/

/-- ORACLE: spectral-theory/HyperbolaBridges.v : RS_abs_le. -/
theorem RS_abs_le (F G : ℕ → ℝ) (X : ℕ) (H : ∀ n, 1 ≤ n ∧ n ≤ X → |F n| ≤ G n) :
    |RS F X| ≤ RS G X := by
  rw [RS_eq_sum, RS_eq_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun n hn => H n (mem_Icc.1 hn))

/-- ORACLE: spectral-theory/HyperbolaBridges.v : INR_ge1. -/
theorem INR_ge1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (n : ℝ) := by exact_mod_cast hn

/-- ORACLE: spectral-theory/HyperbolaBridges.v : sqrt_INR_ge1. -/
theorem sqrt_INR_ge1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Real.sqrt n := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (INR_ge1 n hn)

/-- ORACLE: spectral-theory/HyperbolaBridges.v : RS_bh_bridge. `RS bh (M+1) = Sq M`. -/
theorem RS_bh_bridge (M : ℕ) : RS bh (M + 1) = Sq M := by
  rw [RS_eq_sum, SqrtSumAsym.Sq_eq_sum_Icc]; rfl

/-- ORACLE: spectral-theory/HyperbolaBridges.v : bh_asym.
`|Σ_{n=1}^{Y} 1/√n − 2√Y − Csq| ≤ 2/√Y` for `Y ≥ 1`. -/
theorem bh_asym (Y : ℕ) (hY : 1 ≤ Y) :
    |RS bh Y - 2 * Real.sqrt Y - Csq| ≤ 2 / Real.sqrt Y := by
  rw [RS_eq_sum]; exact SqrtSumAsym.sqrt_sum_asym' Y hY

/-- ORACLE: spectral-theory/HyperbolaBridges.v : bh_bounded. -/
theorem bh_bounded (Y : ℕ) (hY : 1 ≤ Y) : RS bh Y ≤ 2 * Real.sqrt Y + |Csq| + 2 := by
  have hs := sqrt_INR_ge1 Y hY
  have hd : 2 / Real.sqrt Y ≤ 2 := div_le_self (by norm_num) hs
  have h := bh_asym Y hY
  have h2 := le_abs_self (RS bh Y - 2 * Real.sqrt Y - Csq)
  have h3 := le_abs_self Csq
  linarith

/-! ## Part B — the character sequences -/

/-- ORACLE (definition): spectral-theory/HyperbolaBridges.v : w1s. `χ(d)/d`. -/
noncomputable def w1s (p g A d : ℕ) : ℝ := ((chz p g A d : ℤ) : ℝ) / d

/-- ORACLE: spectral-theory/HyperbolaBridges.v : RS_ach_bridge. -/
theorem RS_ach_bridge (p g A M : ℕ) :
    RS (ach p g A) (M + 1) = RAbelSum.sum_f_R0 (fun k => ca p g A k * wh k) M := by
  induction M with
  | zero =>
    simp [RS, RAbelSum.sum_f_R0, ach, ca, cr, wh, div_eq_mul_inv]
  | succ M ih =>
    rw [RS, ih, RAbelSum.sum_f_R0]
    simp only [ach, ca, cr, wh, div_eq_mul_inv]
    push_cast; ring

/-- ORACLE: spectral-theory/HyperbolaBridges.v : RS_w1s_bridge. -/
theorem RS_w1s_bridge (p g A M : ℕ) :
    RS (w1s p g A) (M + 1) = RAbelSum.sum_f_R0 (fun k => ca p g A k * w1 k) M := by
  induction M with
  | zero =>
    simp [RS, RAbelSum.sum_f_R0, w1s, ca, cr, w1, div_eq_mul_inv]
  | succ M ih =>
    rw [RS, ih, RAbelSum.sum_f_R0]
    simp only [w1s, ca, cr, w1, div_eq_mul_inv]
    push_cast; ring

section Bridges

variable {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)

include Hp Hg Hord HA Hreal

/-- ORACLE: spectral-theory/HyperbolaBridges.v : ach_tail.
`|Σ_{n=1}^{Y} χ(n)/√n − Lchih| ≤ 2p/√(Y+1)` for `Y ≥ 1`. -/
theorem ach_tail (Y : ℕ) (hY : 1 ≤ Y) :
    |RS (ach p g A) Y - Lchih p g A| ≤ 2 * p / Real.sqrt ((Y : ℝ) + 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hY
  rw [RS_ach_bridge, abs_sub_comm]
  have h := CharTailBound.Lchih_tail Hp Hg Hord HA Hreal M
  rw [wh] at h
  push_cast at h ⊢
  rwa [div_eq_mul_inv]

/-- ORACLE: spectral-theory/HyperbolaBridges.v : w1s_tail.
`|Σ_{n=1}^{Y} χ(n)/n − Lchi1| ≤ 2p/(Y+1)` for `Y ≥ 1`. -/
theorem w1s_tail (Y : ℕ) (hY : 1 ≤ Y) :
    |RS (w1s p g A) Y - Lchi1 p g A| ≤ 2 * p / ((Y : ℝ) + 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hY
  rw [RS_w1s_bridge, abs_sub_comm]
  have h := CharTailBound.Lchi1_tail Hp Hg Hord HA Hreal M
  rw [w1] at h
  push_cast at h ⊢
  rwa [div_eq_mul_inv]

/-- ORACLE: spectral-theory/HyperbolaBridges.v : ach_bounded. -/
theorem ach_bounded (Y : ℕ) (hY : 1 ≤ Y) :
    |RS (ach p g A) Y| ≤ |Lchih p g A| + 2 * p := by
  have hs : 1 ≤ Real.sqrt ((Y : ℝ) + 1) := by
    have := sqrt_INR_ge1 (Y + 1) (by omega); push_cast at this; exact this
  have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
  have hd : 2 * (p : ℝ) / Real.sqrt ((Y : ℝ) + 1) ≤ 2 * p := div_le_self hp0 hs
  have h := ach_tail Hp Hg Hord HA Hreal Y hY
  have ht := abs_sub_abs_le_abs_sub (RS (ach p g A) Y) (Lchih p g A)
  linarith

/-! ## Beyond Rocq: the honest Dirichlet-series partial sums -/

/-- `|Σ_{n ∈ [1, Y]} χ(n)/√n − Lchih| ≤ 2p/√(Y+1)`. -/
theorem ach_tail_Icc (Y : ℕ) (hY : 1 ≤ Y) :
    |∑ n ∈ Icc 1 Y, ((chz p g A n : ℤ) : ℝ) / Real.sqrt n - Lchih p g A|
      ≤ 2 * p / Real.sqrt ((Y : ℝ) + 1) := by
  have h := ach_tail Hp Hg Hord HA Hreal Y hY
  rwa [RS_eq_sum] at h

/-- `|Σ_{n ∈ [1, Y]} χ(n)/n − Lchi1| ≤ 2p/(Y+1)`. -/
theorem w1s_tail_Icc (Y : ℕ) (hY : 1 ≤ Y) :
    |∑ n ∈ Icc 1 Y, ((chz p g A n : ℤ) : ℝ) / n - Lchi1 p g A| ≤ 2 * p / ((Y : ℝ) + 1) := by
  have h := w1s_tail Hp Hg Hord HA Hreal Y hY
  rwa [RS_eq_sum] at h

end Bridges

end TDLean.Spectral.HyperbolaBridges

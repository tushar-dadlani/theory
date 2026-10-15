/-
  TDLean.Spectral.LFunOne

  ORACLE: spectral-theory/LFunOne.v

  WHAT THE ROCQ FILE PROVES. For `χ = dchar p g A` (`p` prime, `g` a primitive root,
  `0 < A < p − 1`, so `χ` non-principal):
  * Part A, helpers: `Cpsum_RtoC` (complex partial sums of a real sequence), `CUn_cv_RtoC`
    (real limits are complex limits), `RtoC_eq0`, `Csq_one_real` (`z² = 1 ⇒ z̄ = z`);
  * Part B, `χ` real: `Lterm_at_one` (`χ(n+1)(n+1)^{−1} = ca n · w1 n`), `LFun_at_one`
    (`L(1, χ) = Lchi1`, the hyperbola-method real limit), `LFun_one_nonzero_real`;
  * Part C: `degenerate_is_real` (`χ²` principal ⇒ `χ` real) and **`LFun_one_nonzero_all`:
    `L(1, χ) ≠ 0` for every non-principal `χ` mod `p`**.
  All nine results are ported with their names. `LFun` is `CLHolo1.LFun`; `Lchi1`, `ca`, `w1`
  are `CharTailBound`'s; `sum_f_R0` is `RAbelSum.sum_f_R0`; `Un_cv`/`CUn_cv` as in
  DICTIONARY; `C1`/`mkC 1 0` are `1`/`⟨1, 0⟩`; `Cconj` is `starRingEnd ℂ`.

  LINKS. The same content is already in `CLLineNonzero` (wave 43): `LFun_at_one` is
  `CLLineNonzero.LFun_one_eq_Lchi1`, `degenerate_is_real` is `CLLineNonzero.Hreal_of_sq`, and
  `LFun_one_nonzero_all` is the case `t = 0` of `CLLineNonzero.LFun_line_nonzero_all`
  (`L(1 + it, χ) ≠ 0` for all real `t`). Here it is the Rocq case split over
  `CLLineNonzero.LFun_one_nonzero` (`χ²` non-principal) and `LFun_one_nonzero_real`;
  `LFun_at_one_coq` also replays the Rocq route (`LFun_unique` on the real series).

  BEYOND ROCQ. `dirichletCharacter_one_ne_zero`: for every `χ : DirichletCharacter ℂ p`, `χ ≠ 1`,
  `p` prime, the partial sums of `Σ_{n ≥ 1} χ(n)/n` converge to a NONZERO limit (mathlib's
  `LSeries` is banned and not used). `Csq_one_iff`: `z * z = 1 ↔ z = 1 ∨ z = −1`.

  FINDINGS. All true as stated, none vacuous; the header is accurate. Only `s = 1`; with
  `CLLineNonzero` this gives no zero on `Re s ≥ 1`. Not by itself Dirichlet's theorem.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLLineNonzero
import TDLean.Spectral.CharTailBound
import TDLean.Spectral.CRealChar

namespace TDLean.Spectral.LFunOne

open Complex Filter Topology Finset
open TDLean.Spectral.CSeries (Cpsum CUn_cv CUn_cv_iff)
open TDLean.Spectral.RAbelSum (sum_f_R0)
open TDLean.Spectral.CLSeries (Lterm)
open TDLean.Spectral.CTwistedCoeff (Gchi)
open TDLean.Spectral.CLHolo1 (LFun)
open TDLean.Spectral.CharTailBound (ca w1 Lchi1)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## Part A — real sequences inside the complex series machinery -/

/-- ORACLE: spectral-theory/LFunOne.v : Cpsum_RtoC. -/
theorem Cpsum_RtoC (b : ℕ → ℝ) (N : ℕ) :
    Cpsum (fun n => (b n : ℂ)) N = ((sum_f_R0 b N : ℝ) : ℂ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Cpsum, ih, sum_f_R0, ofReal_add]

/-- ORACLE: spectral-theory/LFunOne.v : CUn_cv_RtoC. -/
theorem CUn_cv_RtoC (u : ℕ → ℝ) (L : ℝ) (H : Tendsto u atTop (𝓝 L)) :
    CUn_cv (fun N => (u N : ℂ)) (L : ℂ) :=
  (CUn_cv_iff _ _).2 ((continuous_ofReal.tendsto L).comp H)

/-- ORACLE: spectral-theory/LFunOne.v : RtoC_eq0. -/
theorem RtoC_eq0 (x : ℝ) (H : (x : ℂ) = 0) : x = 0 := ofReal_eq_zero.1 H

/-- `z * z = 1 ↔ z = ±1` in `ℂ`. -/
theorem Csq_one_iff (z : ℂ) : z * z = 1 ↔ z = 1 ∨ z = -1 := mul_self_eq_one_iff

/-- ORACLE: spectral-theory/LFunOne.v : Csq_one_real. `z * z = 1` forces `z` real. -/
theorem Csq_one_real (z : ℂ) (H : z * z = 1) : starRingEnd ℂ z = z := by
  rcases (Csq_one_iff z).1 H with rfl | rfl <;> simp

/-! ## Part B — `LFun` at `s = 1` for a real character -/

section AtOne

variable {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)

include Hreal in
/-- ORACLE: spectral-theory/LFunOne.v : Lterm_at_one. -/
theorem Lterm_at_one (n : ℕ) : Lterm p g A 1 n = ((ca p g A n * w1 n : ℝ) : ℂ) := by
  rw [Lterm, Gchi, ← CRealChar.chz_spec p g A Hreal (n + 1), ca, CharTailBound.cr, w1,
    cpow_neg_one]
  push_cast; ring

include Hp Hg Hord HA Hreal in
/-- ORACLE: spectral-theory/LFunOne.v : LFun_at_one.
The continued `L(1, χ)` is the hyperbola-method limit `Lchi1`
(`CLLineNonzero.LFun_one_eq_Lchi1`). -/
theorem LFun_at_one : LFun p g A 1 = (Lchi1 p g A : ℂ) := by
  rw [← CLLineNonzero.LFun_one_eq_Lchi1 Hp Hg Hord HA Hreal]
  congr 1

include Hp Hg Hord HA Hreal in
/-- The Rocq route for `LFun_at_one`: `LFun_unique` applied to the real series. -/
theorem LFun_at_one_coq : LFun p g A 1 = (Lchi1 p g A : ℂ) := by
  symm
  refine CLHolo1.LFun_unique Hp Hg Hord HA 1 _ (by simp) ?_
  have hc := CUn_cv_RtoC _ _ (CharTailBound.Lchi1_cv Hp Hg Hord HA Hreal)
  have e : Lterm p g A 1 = fun n => ((ca p g A n * w1 n : ℝ) : ℂ) :=
    funext (Lterm_at_one Hreal)
  rw [CSeries.Cseries_cv, e,
    show (Cpsum fun n => ((ca p g A n * w1 n : ℝ) : ℂ)) = fun N =>
      ((sum_f_R0 (fun k => ca p g A k * w1 k) N : ℝ) : ℂ) from funext (Cpsum_RtoC _)]
  exact hc

include Hp Hg Hord HA Hreal in
/-- ORACLE: spectral-theory/LFunOne.v : LFun_one_nonzero_real. `L(1, χ) ≠ 0`, `χ` real. -/
theorem LFun_one_nonzero_real : LFun p g A ⟨1, 0⟩ ≠ 0 := by
  rw [CLLineNonzero.LFun_one_eq_Lchi1 Hp Hg Hord HA Hreal]
  exact ofReal_ne_zero.2 (HyperbolaUpper.Lchi1_ne0 Hp Hg Hord HA Hreal)

end AtOne

/-! ## Part C — the case split closes -/

section AllChars

variable {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  (HA : 0 < A ∧ A < p - 1)

include Hp in
/-- ORACLE: spectral-theory/LFunOne.v : degenerate_is_real.
`χ²` principal (`2A ≡ 0 mod p − 1`) ⇒ `χ` real (`CLLineNonzero.Hreal_of_sq`). -/
theorem degenerate_is_real (Hdeg : 2 * A % (p - 1) = 0) :
    ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n :=
  CLLineNonzero.Hreal_of_sq p g A Hp Hdeg

include Hp Hg Hord HA in
/-- ORACLE: spectral-theory/LFunOne.v : LFun_one_nonzero_all.
**`L(1, χ) ≠ 0` for every non-principal `χ` mod a prime `p`.** -/
theorem LFun_one_nonzero_all : LFun p g A ⟨1, 0⟩ ≠ 0 := by
  by_cases Hdeg : 2 * A % (p - 1) = 0
  · exact LFun_one_nonzero_real Hp Hg Hord HA (degenerate_is_real Hp Hdeg)
  · have hp1 : 0 < p - 1 := by have := Hp.two_le; omega
    exact CLLineNonzero.LFun_one_nonzero p g A Hp Hg Hord HA
      ⟨Nat.pos_of_ne_zero Hdeg, Nat.mod_lt _ hp1⟩

end AllChars

/-! ## Beyond Rocq: mathlib's Dirichlet characters -/

/-- **For every non-trivial `χ : DirichletCharacter ℂ p` (`p` prime), the partial sums of
`Σ_{n ≥ 1} χ(n)/n` converge to a nonzero limit** (`L(1, χ) ≠ 0`). -/
theorem dirichletCharacter_one_ne_zero (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) :
    ∃ L, L ≠ 0 ∧ Tendsto (fun N => ∑ n ∈ range N,
      χ ((n + 1 : ℕ) : ZMod p) / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 L) := by
  obtain ⟨L, hL, hT⟩ := CLLineNonzero.exists_tendsto_ne_zero p hp χ hχ (s := 1) (by simp)
  refine ⟨L, hL, hT.congr fun N => sum_congr rfl fun n _ => ?_⟩
  rw [cpow_neg_one, div_eq_mul_inv]

end TDLean.Spectral.LFunOne

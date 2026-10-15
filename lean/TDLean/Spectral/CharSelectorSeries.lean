/-
  TDLean.Spectral.CharSelectorSeries

  ORACLE: spectral-theory/CharSelectorSeries.v

  WHAT IS PROVED. All 8 Rocq results and the definition `Ares`. Generic finite-sum algebra
  (`Cls_add`, `Cls_C0`, `Csum_scal_lr`, `Cls_Csum_swap`) and limits of finite sums
  (`CUn_cv_scal_l`, `CUn_cv_Csum`); then, for `p` prime, `g` a primitive root mod `p`,
  `χ_a = dchar p g a` and `Re s > 1`, with `Ares n = Λ(n) n^{−s}` if `n m ≡ 1 (mod p)`, else `0`:
  * `selector_pointwise`: `Σ_{a<p−1} χ_a(m) Λ(n) χ_a(n) n^{−s} = (p − 1) · Ares n`
    (`CharOrthogonality.char_orthogonality_pair`);
  * `selector_identity`: `Σ_{n ∈ seq 1 N} (p − 1) Ares n → Σ_{a<p−1} χ_a(m) Phi(s, χ_a)`.

  TRANSCRIPTION. `Csum F n` is `RootsOfUnity.Csum` (`= Σ_{k<n}`, `Csum_eq`) in the generic
  lemmas and a `Finset` sum in the selector; `CUn_cv` is `Tendsto`; `Phichi` has no proof
  arguments (`CVonMangoldtChi`); `seq 1 N` is `List.range' 1 N`; `INR (p − 1)` is
  `((p − 1 : ℕ) : ℂ)`. `Ares` is stated with mathlib's `Λ` and `cpow`; the literal Rocq form
  (`Lam`, `gC`, with Rocq's `Cpw 0 w = 1`) is `Ares_coq`, equal to `Ares` everywhere
  (`Ares_coq_eq`, since `Λ(0) = 0`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Ares_hasSum`: `Σ' Ares = (p − 1)⁻¹ Σ_a χ_a(m) Phi(s, χ_a)` as a genuine `HasSum`.
  * **`select_neg_logDeriv`**: for `p ∤ r`, `Re s > 1`,
    `Σ_{n ≡ r (mod p)} Λ(n) n^{−s} = (p − 1)⁻¹ Σ_{a<p−1} conj χ_a(r) · (−L'/L)(s, χ_a)`
    (`HasSum`), with `L = CLSeries.LC` and `Phi = −L'/L` (`CVonMangoldtLChi`); the residue
    class is selected by `CharOrthogonality.char_select`.

  FINDINGS. All true as stated, nothing vacuous. In the section, `Hs : 1 < Re s` is used only
  through `Phichi`'s convergence (`achi_cv`); `selector_pointwise` needs no `Hs`. The header's
  reading "taking m to be the inverse of r makes n m ≡ 1 the condition n ≡ r" is correct
  (`select_neg_logDeriv` states it directly with `conj χ_a(r)`). The analytic remainder of
  Dirichlet's theorem described in the header (pole of the `a = 0` term, boundedness of the
  others) is not in this file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CSeries
import TDLean.Spectral.CListSum
import TDLean.Spectral.CDirichlet
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.RootsOfUnity
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.DirichletModP
import TDLean.Spectral.CTwistedCoeff
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.CVonMangoldtChi
import TDLean.Spectral.CVonMangoldtLChi
import TDLean.Spectral.CharOrthogonality

namespace TDLean.Spectral.CharSelectorSeries

open Complex Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CListSum (Cls Cls_nil Cls_cons Cls_ext Cls_scal)
open TDLean.Spectral.RootsOfUnity (Csum Csum_eq)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.CTwistedCoeff (Gchi)
open TDLean.Spectral.CVonMangoldtChi (achi pchi Phichi)

/-! ## A. finite sums commute with list sums and limits -/

/-- ORACLE: spectral-theory/CharSelectorSeries.v : Cls_add. -/
theorem Cls_add (l : List ℕ) (f h : ℕ → ℂ) :
    Cls l (fun x => f x + h x) = Cls l f + Cls l h := by
  induction l with
  | nil => simp [Cls_nil]
  | cons y l ih => rw [Cls_cons, Cls_cons, Cls_cons, ih]; ring

/-- ORACLE: spectral-theory/CharSelectorSeries.v : Cls_C0. -/
theorem Cls_C0 (l : List ℕ) : Cls l (fun _ => (0 : ℂ)) = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [Cls_cons, ih, add_zero]

/-- ORACLE: spectral-theory/CharSelectorSeries.v : Csum_scal_lr. -/
theorem Csum_scal_lr (K1 K2 : ℂ) (F : ℕ → ℂ) (N : ℕ) :
    Csum (fun a => K1 * F a * K2) N = K1 * Csum F N * K2 := by
  rw [Csum_eq, Csum_eq, Finset.mul_sum, Finset.sum_mul]

/-- ORACLE: spectral-theory/CharSelectorSeries.v : Cls_Csum_swap. -/
theorem Cls_Csum_swap (F : ℕ → ℕ → ℂ) (l : List ℕ) (M : ℕ) :
    Cls l (fun n => Csum (fun a => F a n) M) = Csum (fun a => Cls l (F a)) M := by
  induction M with
  | zero => exact Cls_C0 l
  | succ M ih =>
    change Cls l (fun n => Csum (fun a => F a n) M + F M n) = Csum (fun a => Cls l (F a)) M
      + Cls l (F M)
    rw [Cls_add, ih]

/-- `Cls_Csum_swap` with `Finset` sums. -/
theorem Cls_sum_swap (F : ℕ → ℕ → ℂ) (l : List ℕ) (M : ℕ) :
    Cls l (fun n => ∑ a ∈ range M, F a n) = ∑ a ∈ range M, Cls l (F a) := by
  simpa only [Csum_eq] using Cls_Csum_swap F l M

/-- ORACLE: spectral-theory/CharSelectorSeries.v : CUn_cv_scal_l. -/
theorem CUn_cv_scal_l (u : ℕ → ℂ) (l c : ℂ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => c * u n) atTop (𝓝 (c * l)) :=
  h.const_mul c

/-- ORACLE: spectral-theory/CharSelectorSeries.v : CUn_cv_Csum. -/
theorem CUn_cv_Csum (u : ℕ → ℕ → ℂ) (L : ℕ → ℂ) (M : ℕ)
    (h : ∀ a, Tendsto (u a) atTop (𝓝 (L a))) :
    Tendsto (fun N => Csum (fun a => u a N) M) atTop (𝓝 (Csum L M)) := by
  simp only [Csum_eq]
  exact tendsto_finset_sum _ fun a _ => h a

/-! ## B. the selector -/

/-- ORACLE: spectral-theory/CharSelectorSeries.v : Ares.
`Λ(n) n^{−s}` on the class `n m ≡ 1 (mod p)`, `0` elsewhere. -/
noncomputable def Ares (p m : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  if n * m % p = 1 then (Λ n : ℂ) * (n : ℂ) ^ (-s) else 0

/-- The literal Rocq `Ares` (`Lam`, `gC s (INR n) = Cpw n (−s)`). -/
noncomputable def Ares_coq (p m : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  if n * m % p = 1 then (VonMangoldtGlobal.Lam n : ℂ) * CZetaTerm.gC s n else 0

/-- Bridge: `Ares_coq = Ares` for every `n` (at `n = 0` both are `0`, as `Λ(0) = 0`). -/
theorem Ares_coq_eq (p m : ℕ) (s : ℂ) (n : ℕ) : Ares_coq p m s n = Ares p m s n := by
  unfold Ares_coq Ares
  rw [VonMangoldtGlobal.Lam_eq_vonMangoldt]
  split_ifs
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [CZetaTerm.gC, CexpFull.Cpw_eq_cpow (by exact_mod_cast hn)]; rfl
  · rfl

section Selector

variable {p g : ℕ} (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ZmodOrder.ord p g = p - 1)
  (s : ℂ) (m : ℕ)
include hp hg hord

/-- ORACLE: spectral-theory/CharSelectorSeries.v : selector_pointwise.
`Σ_{a<p−1} χ_a(m) Λ(n) χ_a(n) n^{−s} = (p − 1) · Ares n` (no condition on `s`). -/
theorem selector_pointwise (n : ℕ) :
    ∑ a ∈ range (p - 1), dchar p g a m * achi p g a s n = ((p - 1 : ℕ) : ℂ) * Ares p m s n := by
  have e : ∀ a ∈ range (p - 1), dchar p g a m * achi p g a s n =
      (Λ n : ℂ) * (dchar p g a n * dchar p g a m) * (n : ℂ) ^ (-s) := fun a _ => by
    simp only [achi, Gchi]; ring
  rw [sum_congr rfl e, ← sum_mul, ← mul_sum,
    CharOrthogonality.char_orthogonality_pair p g n m hp hg hord, Ares]
  split_ifs <;> ring

/-- ORACLE: spectral-theory/CharSelectorSeries.v : selector_identity.
`Σ_{n ∈ seq 1 N} (p − 1) Ares n → Σ_{a<p−1} χ_a(m) Phi(s, χ_a)` for `Re s > 1`. -/
theorem selector_identity (hs : 1 < s.re) :
    Tendsto (fun N => Cls (List.range' 1 N) (fun n => ((p - 1 : ℕ) : ℂ) * Ares p m s n))
      atTop (𝓝 (∑ a ∈ range (p - 1), dchar p g a m * Phichi p g a s)) := by
  have e : ∀ N, ∑ a ∈ range (p - 1), dchar p g a m * Cls (List.range' 1 N) (achi p g a s) =
      Cls (List.range' 1 N) (fun n => ((p - 1 : ℕ) : ℂ) * Ares p m s n) := fun N => by
    simp only [Cls_scal]
    rw [← Cls_sum_swap]
    exact Cls_ext _ _ _ fun n _ => selector_pointwise hp hg hord s m n
  refine (tendsto_finset_sum _ fun a _ => ?_).congr e
  exact (CVonMangoldtLChi.achi_cv p g a s hs).const_mul _

/-! ## mathlib: genuine sums, and the residue-class selector for `−L'/L` -/

omit hp hg hord in
/-- `n ↦ Λ(n) χ(n) n^{−s}` has sum `Phi(s, χ)` (the `n = 0` term is `0`). -/
theorem achi_hasSum (a : ℕ) (hs : 1 < s.re) : HasSum (achi p g a s) (Phichi p g a s) := by
  have h := CVonMangoldtChi.Phichi_hasSum p g a s hs
  rw [← hasSum_nat_add_iff' 1]
  have h0 : ∑ i ∈ range 1, achi p g a s i = 0 := by simp [achi]
  rw [h0, sub_zero]
  exact h.congr_fun fun n => (CVonMangoldtChi.achi_S p g a s n).symm

omit hp hg hord in
/-- A finite combination of the `Λ χ_a n^{−s}` series that collapses pointwise to
`(p − 1)·[P n] Λ(n) n^{−s}` sums to the same combination of the `Phi(s, χ_a)`. -/
theorem hasSum_of_pointwise (hp2 : 2 ≤ p) (w : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P]
    (hpt : ∀ n, ∑ a ∈ range (p - 1), w a * achi p g a s n
      = ((p - 1 : ℕ) : ℂ) * (if P n then (Λ n : ℂ) * (n : ℂ) ^ (-s) else 0))
    (hs : 1 < s.re) :
    HasSum (fun n => if P n then (Λ n : ℂ) * (n : ℂ) ^ (-s) else 0)
      (((p - 1 : ℕ) : ℂ)⁻¹ * ∑ a ∈ range (p - 1), w a * Phichi p g a s) := by
  have hne : ((p - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have H : HasSum (fun n => ∑ a ∈ range (p - 1), w a * achi p g a s n)
      (∑ a ∈ range (p - 1), w a * Phichi p g a s) :=
    hasSum_sum fun a _ => (achi_hasSum s a hs).mul_left (w a)
  refine (H.mul_left ((p - 1 : ℕ) : ℂ)⁻¹).congr_fun fun n => ?_
  simp only [hpt n, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- `Σ' Ares = (p − 1)⁻¹ Σ_{a<p−1} χ_a(m) Phi(s, χ_a)` (a genuine `HasSum`). -/
theorem Ares_hasSum (hs : 1 < s.re) :
    HasSum (Ares p m s) (((p - 1 : ℕ) : ℂ)⁻¹ * ∑ a ∈ range (p - 1),
      dchar p g a m * Phichi p g a s) :=
  hasSum_of_pointwise s hp.two_le _ (fun n => n * m % p = 1)
    (fun n => selector_pointwise hp hg hord s m n) hs

/-- **The residue-class selector for `−L'/L`**: for `p ∤ r` and `Re s > 1`,
`Σ_{n ≡ r (mod p)} Λ(n) n^{−s} = (p − 1)⁻¹ Σ_{a<p−1} conj χ_a(r) · (−L'(s, χ_a)/L(s, χ_a))`. -/
theorem select_neg_logDeriv (r : ℕ) (hr : ¬ p ∣ r) (hs : 1 < s.re) :
    HasSum (fun n => if n % p = r % p then (Λ n : ℂ) * (n : ℂ) ^ (-s) else 0)
      (((p - 1 : ℕ) : ℂ)⁻¹ * ∑ a ∈ range (p - 1), starRingEnd ℂ (dchar p g a r) *
        (-deriv (fun w => CLSeries.LC p g a w) s / CLSeries.LC p g a s)) := by
  have hpt : ∀ n, ∑ a ∈ range (p - 1), starRingEnd ℂ (dchar p g a r) * achi p g a s n
      = ((p - 1 : ℕ) : ℂ) * (if n % p = r % p then (Λ n : ℂ) * (n : ℂ) ^ (-s) else 0) :=
    fun n => by
    have e : ∀ a ∈ range (p - 1), starRingEnd ℂ (dchar p g a r) * achi p g a s n =
        (Λ n : ℂ) * (starRingEnd ℂ (dchar p g a r) * dchar p g a n) * (n : ℂ) ^ (-s) :=
      fun a _ => by simp only [achi, Gchi]; ring
    rw [sum_congr rfl e, ← sum_mul, ← mul_sum,
      CharOrthogonality.char_select p g r n hp hg hord hr]
    split_ifs <;> ring
  have h := hasSum_of_pointwise s hp.two_le _ _ hpt hs
  have e : ∀ a ∈ range (p - 1), starRingEnd ℂ (dchar p g a r) * Phichi p g a s =
      starRingEnd ℂ (dchar p g a r) *
        (-deriv (fun w => CLSeries.LC p g a w) s / CLSeries.LC p g a s) := fun a _ => by
    rw [CVonMangoldtLChi.Phichi_eq_neg_logDeriv a s hp hg hord hs]
  rwa [sum_congr rfl e] at h

end Selector

end TDLean.Spectral.CharSelectorSeries

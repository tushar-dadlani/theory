/-
  TDLean.Spectral.ZetaClosureBridge

  ORACLE: spectral-theory/ZetaClosureBridge.v

  WHAT IS PROVED. Nothing about the Riemann zeta function: "zeta" here is wave 3's zeta
  transform on the chain `0 ≤ 1 ≤ 2 ≤ …`, `zeta_t f n = Σ_{j ≤ n} f j` over ℚ
  (`PosetMobiusFTC.zeta_t`). For a Boolean predicate `P`, with the 0/1 indicator `ind P` and the
  down-closure `dclose P n = ∃ d ≤ n, P d` (as `existsb` over `[0, n]`):
  * `0 < zeta_t (ind P) n ↔ dclose P n = true` (`zeta_pos_iff_dclose`, the "bridge"), from
    `0 < Σ ind P ↔ ∃ P` over any list (`qsum_ind_pos`) and `ind ≥ 0`;
  * `dclose` is extensive, monotone, idempotent (`dclose_extensive`, `dclose_monotone`,
    `dclose_idempotent`) and not injective (`dclose_first_at_1`, `dclose_lossy`: `P1 = [· = 1]`
    and `Q1 = [· ∈ {1, 3}]` have the same closure).
  All 10 Rocq results are ported with their names.

  MATHLIB IDENTIFICATIONS.
  * `dclose` is a closure operator on the lattice `ℕ → Bool` (`dcloseOp : ClosureOperator
    (ℕ → Bool)`, `ClosureOperator.mk'` from the three Rocq laws); on sets it is mathlib's
    `upperClosure`: `{n | dclose P n} = upperClosure {d | P d}` (`dclose_eq_upperClosure`).
  * `zeta_t` is a ℚ-linear bijection with inverse the Möbius transform: `zetaEquiv :
    (ℕ → ℚ) ≃ₗ[ℚ] (ℕ → ℚ)` (from wave 3's `ftc_1`, `ftc_2`); `dclose` is not injective
    (`dclose_not_injective`). This is the precise content of "Möbius inversion needs `+`, not
    `⋁`" in the Rocq header.

  FINDINGS. All true as stated; nothing vacuous. The Rocq file's slogans ("Möbius/zeta is the
  ring-linearized Galois closure") are commentary; the theorems are the elementary facts
  above. The closure here is the upper closure in `(ℕ, ≤)` — the set of `n` lying above some
  point of `P` — which the Rocq header calls the "down-set aggregate" because it aggregates
  over `{d ≤ n}`.
  Rocq "Closed under the global context"; Lean results report a subset of
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PosetMobiusFTC
import Mathlib.Order.Closure
import Mathlib.Order.UpperLower.Closure
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi

namespace TDLean.Spectral.ZetaClosureBridge

open TDLean.Spectral.PrimonGas TDLean.Spectral.PosetMobiusFTC

/-- Rocq `ind P d`: the indicator of a Boolean predicate, as a 0/1 rational. -/
def ind (P : ℕ → Bool) (d : ℕ) : ℚ := if P d then 1 else 0

/-- Rocq `dclose P n = existsb P (seq 0 (S n))`: some `d ≤ n` satisfies `P`. -/
def dclose (P : ℕ → Bool) (n : ℕ) : Bool := (List.range (n + 1)).any P

theorem dclose_iff (P : ℕ → Bool) (n : ℕ) : dclose P n = true ↔ ∃ d ≤ n, P d = true := by
  simp [dclose, List.any_eq_true]

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : ind_nonneg. -/
theorem ind_nonneg (P : ℕ → Bool) (d : ℕ) : 0 ≤ ind P d := by
  unfold ind; split <;> norm_num

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : ind_pos_iff. -/
theorem ind_pos_iff (P : ℕ → Bool) (d : ℕ) : 0 < ind P d ↔ P d = true := by
  unfold ind; split <;> simp_all

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : qsum_ind_nonneg. -/
theorem qsum_ind_nonneg (P : ℕ → Bool) (L : List ℕ) : 0 ≤ qsum (L.map (ind P)) := by
  induction L with
  | nil => simp [qsum]
  | cons a L ih => simp only [List.map_cons, qsum]; linarith [ind_nonneg P a]

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : qsum_ind_pos. -/
theorem qsum_ind_pos (P : ℕ → Bool) (L : List ℕ) :
    0 < qsum (L.map (ind P)) ↔ L.any P = true := by
  induction L with
  | nil => simp [qsum]
  | cons a L ih =>
    simp only [List.map_cons, qsum, List.any_cons, Bool.or_eq_true, ← ih, ← ind_pos_iff P a]
    have := ind_nonneg P a
    have := qsum_ind_nonneg P L
    constructor
    · intro h
      by_cases ha : 0 < ind P a
      · exact Or.inl ha
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> linarith

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : zeta_pos_iff_dclose.
The zeta transform of an indicator is positive iff the down-set `[0, n]` meets `P`. -/
theorem zeta_pos_iff_dclose (P : ℕ → Bool) (n : ℕ) :
    0 < zeta_t (ind P) n ↔ dclose P n = true :=
  qsum_ind_pos P (List.range (n + 1))

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : dclose_extensive. -/
theorem dclose_extensive (P : ℕ → Bool) (n : ℕ) (h : P n = true) : dclose P n = true :=
  (dclose_iff P n).mpr ⟨n, le_rfl, h⟩

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : dclose_monotone. -/
theorem dclose_monotone (P Q : ℕ → Bool) (n : ℕ) (hPQ : ∀ k, P k = true → Q k = true)
    (h : dclose P n = true) : dclose Q n = true := by
  obtain ⟨d, hd, hP⟩ := (dclose_iff P n).mp h
  exact (dclose_iff Q n).mpr ⟨d, hd, hPQ d hP⟩

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : dclose_idempotent. -/
theorem dclose_idempotent (P : ℕ → Bool) (n : ℕ) : dclose (dclose P) n = dclose P n := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨d, hd, hP⟩ := (dclose_iff _ n).mp h
    obtain ⟨e, he, hPe⟩ := (dclose_iff P d).mp hP
    exact (dclose_iff P n).mpr ⟨e, he.trans hd, hPe⟩
  · exact dclose_extensive _ n

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : dclose_first_at_1. -/
theorem dclose_first_at_1 (P : ℕ → Bool) (h0 : P 0 = false) (h1 : P 1 = true) (n : ℕ) :
    dclose P n = (1 ≤ n : Bool) := by
  apply Bool.eq_iff_iff.mpr
  rw [dclose_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨d, hd, hP⟩
    rcases d with _ | d
    · rw [h0] at hP; exact absurd hP Bool.false_ne_true
    · omega
  · intro hn; exact ⟨1, hn, h1⟩

/-- Rocq `P1 n = (n =? 1)`. -/
def P1 : ℕ → Bool := fun n => n == 1

/-- Rocq `Q1 n = (n =? 1) || (n =? 3)`. -/
def Q1 : ℕ → Bool := fun n => (n == 1) || (n == 3)

/-- ORACLE: spectral-theory/ZetaClosureBridge.v : dclose_lossy. -/
theorem dclose_lossy : P1 3 ≠ Q1 3 ∧ ∀ n, dclose P1 n = dclose Q1 n :=
  ⟨by decide, fun n => by
    rw [dclose_first_at_1 P1 rfl rfl, dclose_first_at_1 Q1 rfl rfl]⟩

/-! ## Mathlib identifications -/

/-- `dclose` as a bundled closure operator on the lattice `ℕ → Bool`. -/
def dcloseOp : ClosureOperator (ℕ → Bool) :=
  ClosureOperator.mk' dclose
    (fun P Q hPQ n => by
      have h : ∀ k, P k = true → Q k = true := fun k hk => by
        have := hPQ k; rw [hk] at this; exact top_le_iff.mp this
      cases hd : dclose P n
      · exact Bool.false_le _
      · rw [dclose_monotone P Q n h hd])
    (fun P n => by
      cases hP : P n
      · exact Bool.false_le _
      · rw [dclose_extensive P n hP])
    (fun P n => by rw [dclose_idempotent])

theorem dcloseOp_apply (P : ℕ → Bool) : dcloseOp P = dclose P := rfl

/-- On sets, `dclose` is mathlib's `upperClosure` in `(ℕ, ≤)`. -/
theorem dclose_eq_upperClosure (P : ℕ → Bool) :
    {n | dclose P n = true} = (upperClosure {d | P d = true} : Set ℕ) := by
  ext n
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, mem_upperClosure, dclose_iff]
  constructor
  · rintro ⟨d, hd, hP⟩; exact ⟨d, hP, hd⟩
  · rintro ⟨d, hP, hd⟩; exact ⟨d, hd, hP⟩

/-- The closure loses information: `dclose` is not injective. -/
theorem dclose_not_injective : ¬ Function.Injective dclose := fun h =>
  dclose_lossy.1 (congrFun (h (funext dclose_lossy.2)) 3)

/-- The zeta transform as a ℚ-linear map. -/
def zetaLin : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f := zeta_t f
  map_add' f g := by
    funext n; simp only [Pi.add_apply, zeta_t_eq_sum_Iic, Finset.sum_add_distrib]
  map_smul' c f := by
    funext n; simp only [Pi.smul_apply, zeta_t_eq_sum_Iic, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]

/-- `zeta_t` is invertible, with inverse the Möbius transform `mobius_t` (wave 3's FTC):
a ℚ-linear automorphism of `ℕ → ℚ`. -/
def zetaEquiv : (ℕ → ℚ) ≃ₗ[ℚ] (ℕ → ℚ) :=
  { zetaLin with
    invFun := mobius_t
    left_inv := fun f => funext (ftc_1 f)
    right_inv := fun g => funext (ftc_2 g) }

theorem zetaEquiv_apply (f : ℕ → ℚ) : zetaEquiv f = zeta_t f := rfl

theorem zetaEquiv_symm_apply (g : ℕ → ℚ) : zetaEquiv.symm g = mobius_t g := rfl

end TDLean.Spectral.ZetaClosureBridge

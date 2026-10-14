/-
  TDLean.Spectral.EigenSystem -- "formal systems with a spectrum", and the tower they sit on.

  ORACLE: spectral-theory/EigenSystem.v
  (and, transcribed here because both `EigenSystem.v` and `DiracDiagonal.v` `Require` it,
  the definitions `FormalSystem`, `tower_step`, `tower`, `tower_limit` of
  `packages/Stratum/TowerConstruction.v`; that file's own theorems are not ported here.)

  What the Rocq file proves. Five results, all about two small definitions:
  * `spectral_shift s p v` overwrites one value of a function `ℕ → ℕ`; `shift_resolves` /
    `shift_preserves` say the overwritten value is `v` and the others are unchanged.
  * `ricci_at kb ka := kb - ka` (truncated ℕ subtraction); `ricci_nonneg` says it is `≥ 0`,
    `ricci_zero_iff_stall` that it is `0` iff `ka = kb` when `ka ≤ kb`.
  * `SOLVER_IS_EIGEN_SYSTEM` conjoins those four with the two defining equations of `tower`.
  `spectral_termination` is a `Definition … : Prop` (formerly an `Axiom`), never proved.

  mathlib identification. `spectral_shift s p v = Function.update s p v`
  (`spectral_shift_eq_update`); `shift_resolves`/`shift_preserves` are `Function.update_self`
  / `Function.update_of_ne`.

  Findings.
  * `spectral_termination` is TRUE, and for a degenerate reason (`spectral_termination_holds`,
    witness `n = 0`): the two consistency fields of the `EigenSystem` record force
    `base.domain p` for EVERY `p` (`EigenSystem.domain_univ` — spectrum `0` puts `p` in the
    kernel, which lies in the domain; spectrum `> 0` puts it in the domain directly). So no
    `EigenSystem` has an unresolved proposition, and the "null space" is never outside the
    domain. The record is inhabited (`EigenSystem.example_nonvacuous`), so this is not
    vacuity, but the spectrum carries no information about resolution.
  * The tower itself is trivial: `tower_step` adds the kernel to the domain, but the kernel is
    already contained in the domain, so `(tower F0 n).domain = F0.domain` for all `n`
    (`tower_domain`), the kernel is empty from depth 1 on (`tower_kernel_succ`), and
    `tower_limit F0` has domain `F0.domain` (`tower_limit_domain`).
  * `shift_resolves` carries an unused hypothesis `v > 0` (`shift_resolves_honest` drops it).
  * `ricci_nonneg` is `x ≥ 0` on ℕ (its hypothesis is unused); the header's "Ric < 0:
    impossible" is an artifact of truncated subtraction. Without the hypothesis,
    `ricci_at kb ka = 0 ↔ kb ≤ ka` (`ricci_zero_iff_le`).
  * Nothing in the file mentions an operator, a Hilbert space, Laplace–Beltrami, Ricci
    curvature or a solver; `spectral_gap`, `null_dim`, `in_band`, `active_band`,
    `pred_eigenvalue` are defined and never used in a theorem.
  No `Admitted`.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic

namespace TDLean.Spectral.EigenSystem

-- `EigenSystem.EigenSystem` mirrors the Coq file and record names.
set_option linter.dupNamespace false

/-! ### `TowerConstruction.v` definitions (transcribed) -/

/-- `TowerConstruction.v : FormalSystem`. -/
structure FormalSystem where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  kernel_in_domain : ∀ p, kernel p → domain p

/-- `TowerConstruction.v : tower_step`: absorb the kernel into the domain. -/
def tower_step (F : FormalSystem) : FormalSystem where
  domain p := F.domain p ∨ F.kernel p
  kernel p := F.kernel p ∧ ¬ F.domain p
  kernel_in_domain _ h := Or.inr h.1

/-- `TowerConstruction.v : tower`. -/
def tower (F0 : FormalSystem) : ℕ → FormalSystem
  | 0 => F0
  | n + 1 => tower_step (tower F0 n)

/-- `TowerConstruction.v : tower_limit`. -/
def tower_limit (F0 : FormalSystem) : FormalSystem where
  domain p := ∃ n, (tower F0 n).domain p
  kernel _ := False
  kernel_in_domain _ h := h.elim

/-- The tower never grows: the kernel was already inside the domain. -/
theorem tower_domain (F0 : FormalSystem) (n : ℕ) (p : ℕ) :
    (tower F0 n).domain p ↔ F0.domain p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tower F0 n).domain p ∨ (tower F0 n).kernel p ↔ _
    exact ⟨fun h => h.elim ih.1 fun hk => ih.1 ((tower F0 n).kernel_in_domain p hk),
      fun h => Or.inl (ih.2 h)⟩

/-- From depth 1 on, the kernel is empty. -/
theorem tower_kernel_succ (F0 : FormalSystem) (n p : ℕ) : ¬ (tower F0 (n + 1)).kernel p :=
  fun h => h.2 ((tower F0 n).kernel_in_domain p h.1)

theorem tower_limit_domain (F0 : FormalSystem) (p : ℕ) :
    (tower_limit F0).domain p ↔ F0.domain p :=
  ⟨fun ⟨n, h⟩ => (tower_domain F0 n p).1 h, fun h => ⟨0, h⟩⟩

/-! ### The eigen formal system -/

/-- `Spectrum := nat -> nat`. -/
abbrev Spectrum := ℕ → ℕ

/-- `EigenSystem.v : EigenSystem`. -/
structure EigenSystem where
  base : FormalSystem
  spectrum : Spectrum
  eigen_zero_kernel : ∀ p, spectrum p = 0 → base.kernel p
  eigen_nonzero_domain : ∀ p, spectrum p > 0 → base.domain p

/-- `EigenSystem.v : spectral_gap`. -/
def spectral_gap (E : EigenSystem) (gap : ℕ) : Prop :=
  gap > 0 ∧ (∀ p, E.spectrum p > 0 → E.spectrum p ≥ gap) ∧ ∃ p, E.spectrum p = gap

/-- `EigenSystem.v : null_dim`. -/
def null_dim (E : EigenSystem) (bound : ℕ) : Prop := ∀ p, E.base.kernel p → p < bound

/-- **Finding.** The record's consistency fields force every proposition into the domain. -/
theorem EigenSystem.domain_univ (E : EigenSystem) (p : ℕ) : E.base.domain p := by
  rcases Nat.eq_zero_or_pos (E.spectrum p) with h | h
  · exact E.base.kernel_in_domain p (E.eigen_zero_kernel p h)
  · exact E.eigen_nonzero_domain p h

/-- The record is inhabited: spectrum `1`, everything resolved, empty kernel. -/
def EigenSystem.example_nonvacuous : EigenSystem where
  base := ⟨fun _ => True, fun _ => False, fun _ h => h.elim⟩
  spectrum _ := 1
  eigen_zero_kernel _ h := absurd h Nat.one_ne_zero
  eigen_nonzero_domain _ _ := trivial

/-! ### Spectral shift -/

/-- `EigenSystem.v : spectral_shift`. -/
def spectral_shift (s : Spectrum) (p_resolved new_value : ℕ) : Spectrum :=
  fun p => if p = p_resolved then new_value else s p

/-- **Identification.** `spectral_shift` is `Function.update`. -/
theorem spectral_shift_eq_update (s : Spectrum) (p v : ℕ) :
    spectral_shift s p v = Function.update s p v := by
  funext q
  simp [spectral_shift, Function.update_apply]

/-- ORACLE: spectral-theory/EigenSystem.v : shift_resolves. The hypothesis `v > 0` is unused;
    see `shift_resolves_honest`. -/
theorem shift_resolves (s : Spectrum) (p v : ℕ) (_hv : v > 0) : spectral_shift s p v p = v := by
  simp [spectral_shift]

/-- `shift_resolves` without the unused hypothesis: `Function.update_self`. -/
theorem shift_resolves_honest (s : Spectrum) (p v : ℕ) : spectral_shift s p v p = v := by
  rw [spectral_shift_eq_update]; exact Function.update_self p v s

/-- ORACLE: spectral-theory/EigenSystem.v : shift_preserves. `Function.update_of_ne`. -/
theorem shift_preserves (s : Spectrum) (p q v : ℕ) (h : p ≠ q) :
    spectral_shift s p v q = s q := by
  rw [spectral_shift_eq_update]; exact Function.update_of_ne (Ne.symm h) v s

/-- `EigenSystem.v : spectral_termination` (a `Definition … : Prop`, formerly an `Axiom`). -/
def spectral_termination : Prop :=
  ∀ (E : EigenSystem) (bound : ℕ), null_dim E bound →
    ∃ n, n ≤ bound ∧ ∀ p, p < bound → (tower E.base n).domain p

/-- ORACLE: spectral-theory/EigenSystem.v : spectral_termination. **TRUE**, degenerately:
    witness `n = 0`, because `EigenSystem.domain_univ` puts every `p` in the domain already. -/
theorem spectral_termination_holds : spectral_termination :=
  fun E _ _ => ⟨0, Nat.zero_le _, fun p _ => E.domain_univ p⟩

/-! ### Ricci -/

/-- `EigenSystem.v : ricci_at` (truncated subtraction). -/
def ricci_at (kernel_before kernel_after : ℕ) : ℕ := kernel_before - kernel_after

/-- ORACLE: spectral-theory/EigenSystem.v : ricci_nonneg. `x ≥ 0` on ℕ; hypothesis unused. -/
theorem ricci_nonneg (kb ka : ℕ) (_h : ka ≤ kb) : ricci_at kb ka ≥ 0 := Nat.zero_le _

/-- ORACLE: spectral-theory/EigenSystem.v : ricci_zero_iff_stall. -/
theorem ricci_zero_iff_stall (kb ka : ℕ) (h : ka ≤ kb) : ricci_at kb ka = 0 ↔ ka = kb := by
  unfold ricci_at; omega

/-- Without the hypothesis, the truncated difference vanishes exactly when `kb ≤ ka`. -/
theorem ricci_zero_iff_le (kb ka : ℕ) : ricci_at kb ka = 0 ↔ kb ≤ ka := by
  unfold ricci_at; omega

/-- ORACLE: spectral-theory/EigenSystem.v : SOLVER_IS_EIGEN_SYSTEM. A conjunction of
    `shift_resolves`, `shift_preserves`, `ricci_nonneg`, `ricci_zero_iff_stall` and the two
    defining equations of `tower`; it mentions no solver. -/
theorem SOLVER_IS_EIGEN_SYSTEM :
    (∀ s p v, v > 0 → spectral_shift s p v p = v) ∧
    (∀ s p q v, p ≠ q → spectral_shift s p v q = s q) ∧
    (∀ kb ka, ka ≤ kb → ricci_at kb ka ≥ 0) ∧
    (∀ kb ka, ka ≤ kb → (ricci_at kb ka = 0 ↔ ka = kb)) ∧
    (∀ F0, tower F0 0 = F0) ∧
    (∀ F0 n, tower F0 (n + 1) = tower_step (tower F0 n)) :=
  ⟨shift_resolves, shift_preserves, ricci_nonneg, ricci_zero_iff_stall,
    fun _ => rfl, fun _ _ => rfl⟩

end TDLean.Spectral.EigenSystem

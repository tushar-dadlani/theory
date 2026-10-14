/-
  TDLean.Spectral.DiracDiagonal -- "fixed-point diagonalization", as actually stated.

  ORACLE: spectral-theory/DiracDiagonal.v

  What the Rocq file proves. Eleven results about arithmetic on ℕ and one list predicate:
  * `dirac_dim` is a fixed table `1, 5, 9, 21, 30 + 9m`; it is strictly increasing.
  * `kernel_size n k := k - n` (truncated); it is antitone in `n` and `kernel_size k k = 0`.
  * `valid_chain` says a list of `MerkleNode`s has strictly decreasing `kernel_*` fields
    chained from `k` down to `0`.
  * `diagonal_progress` (formerly an `Axiom`): `k > 0 → ∃ r ≥ 1, k - r < k`.
  * `FIXED_POINT_DIAGONALIZATION` conjoins: `∃ n, k - n = 0`; `k - n > k - (n+1)` for `n < k`;
    `witness k ≤ k` with `witness k := k`; and "kernel at depth 0 ⇒ domain of the tower limit".
  The file's header claims a resolution of P vs NP; nothing of the kind is stated: no
  complexity class, machine, hash, operator or Hilbert space appears in any theorem.

  mathlib identification. `dirac_dim` is `StrictMono` (`dirac_dim_strictMono`); `kernel_size`
  is `Antitone` in the depth (`kernel_size_antitone`).

  Findings.
  * `merkle_verification_is_P` and `soundness_from_merkle` conclude `∃ x, x = 0`, true without
    their hypothesis. The honest content of a valid chain is `valid_chain_length_le` (a valid
    chain from `k` has at most `k` nodes — the "certificate is polynomial" claim) and
    `valid_chain_last` (the last node ends at kernel `0`).
  * `certificate_is_polynomial` is `k ≤ k`. `tower_termination_gives_certificate` returns its
    own hypothesis. `kernel_termination`, `dirac_tower_terminates`, `witness_polynomial` are
    `k - k = 0` / `witness k = k` by definition: the "kernel reduces by one per level" is the
    definition of `kernel_size`, not a property of any construction.
  * `meta_dirac_tower` is commented "NOT RIGHT"; it is in fact exactly `kernel_size`
    (`meta_dirac_tower_eq`).
  * Item 4 of `FIXED_POINT_DIAGONALIZATION` holds already at depth 0: the kernel of a
    `FormalSystem` lies in its domain, and the tower never changes the domain
    (`EigenSystem.tower_limit_domain`). No diagonalization is involved.
  * `diagonal_progress` was an `Axiom`; it is a trivial theorem (`r = 1`), as the Coq file
    itself now notes.
  No `Admitted`. The `FormalSystem`/`tower` definitions of `TowerConstruction.v` are shared
  with `TDLean.Spectral.EigenSystem`.
-/
import TDLean.Spectral.EigenSystem
import Mathlib.Order.Monotone.Basic

namespace TDLean.Spectral.DiracDiagonal

open TDLean.Spectral.EigenSystem

/-- `DiracDiagonal.v : dirac_dim`. -/
def dirac_dim : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 9
  | 3 => 21
  | m + 4 => 30 + 9 * m

/-- ORACLE: spectral-theory/DiracDiagonal.v : dirac_dim_increasing. -/
theorem dirac_dim_increasing (n : ℕ) : dirac_dim n < dirac_dim (n + 1) := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | m + 4 => simp only [dirac_dim]; omega

theorem dirac_dim_strictMono : StrictMono dirac_dim :=
  strictMono_nat_of_lt_succ dirac_dim_increasing

/-- `DiracDiagonal.v : kernel_size`. -/
def kernel_size (n initial_kernel : ℕ) : ℕ := initial_kernel - n

/-- ORACLE: spectral-theory/DiracDiagonal.v : kernel_monotone. -/
theorem kernel_monotone (n k : ℕ) : kernel_size (n + 1) k ≤ kernel_size n k := by
  unfold kernel_size; omega

theorem kernel_size_antitone (k : ℕ) : Antitone (fun n => kernel_size n k) :=
  antitone_nat_of_succ_le fun n => kernel_monotone n k

/-- ORACLE: spectral-theory/DiracDiagonal.v : kernel_termination. `k - k = 0`. -/
theorem kernel_termination (k : ℕ) : kernel_size k k = 0 := Nat.sub_self k

/-- `DiracDiagonal.v : MerkleNode`. -/
structure MerkleNode where
  node_hash : ℕ
  parent_hash : ℕ
  kernel_before : ℕ
  kernel_after : ℕ

/-- `DiracDiagonal.v : valid_step`. -/
def valid_step (node : MerkleNode) : Prop := node.kernel_after < node.kernel_before

/-- `DiracDiagonal.v : valid_chain`. -/
def valid_chain : List MerkleNode → ℕ → Prop
  | [], k => k = 0
  | n :: rest, k => n.kernel_before = k ∧ valid_step n ∧ valid_chain rest n.kernel_after

/-- ORACLE: spectral-theory/DiracDiagonal.v : merkle_verification_is_P. As stated the
    conclusion is `∃ x, x = 0`, true without the hypothesis; see `valid_chain_length_le`. -/
theorem merkle_verification_is_P (nodes : List MerkleNode) (k : ℕ)
    (_h : valid_chain nodes k) : ∃ final_kernel : ℕ, final_kernel = 0 := ⟨0, rfl⟩

/-- Honest content: a valid chain from `k` has at most `k` nodes. -/
theorem valid_chain_length_le :
    ∀ (nodes : List MerkleNode) (k : ℕ), valid_chain nodes k → nodes.length ≤ k
  | [], _, _ => Nat.zero_le _
  | n :: rest, k, ⟨hb, hs, hr⟩ => by
    have := valid_chain_length_le rest _ hr
    simp only [List.length_cons]
    unfold valid_step at hs
    omega

/-- Honest content: a nonempty valid chain ends at kernel `0`. -/
theorem valid_chain_last :
    ∀ (nodes : List MerkleNode) (k : ℕ) (h : nodes ≠ []), valid_chain nodes k →
      (nodes.getLast h).kernel_after = 0
  | [n], _, _, ⟨_, _, hr⟩ => hr
  | n :: m :: rest, _, _, ⟨_, _, hr⟩ => by
    rw [List.getLast_cons (List.cons_ne_nil m rest)]
    exact valid_chain_last (m :: rest) _ (List.cons_ne_nil m rest) hr

/-- ORACLE: spectral-theory/DiracDiagonal.v : tower_termination_gives_certificate. Returns its
    own hypothesis (with `n = k`). -/
theorem tower_termination_gives_certificate (k : ℕ) (h : kernel_size k k = 0) :
    ∃ n, n ≤ k ∧ kernel_size n k = 0 := ⟨k, le_rfl, h⟩

/-- ORACLE: spectral-theory/DiracDiagonal.v : certificate_is_polynomial. Literally `k ≤ k`;
    the honest polynomiality statement is `valid_chain_length_le`. -/
theorem certificate_is_polynomial (k : ℕ) : k ≤ k := le_rfl

/-- `DiracDiagonal.v : diagonal_step`. -/
def diagonal_step (current_kernel ambiguities_resolved : ℕ) : ℕ :=
  current_kernel - ambiguities_resolved

/-- ORACLE: spectral-theory/DiracDiagonal.v : diagonal_progress. (Formerly an `Axiom`.) -/
theorem diagonal_progress (k : ℕ) (hk : k > 0) : ∃ r, r ≥ 1 ∧ diagonal_step k r < k :=
  ⟨1, le_rfl, by unfold diagonal_step; omega⟩

/-- ORACLE: spectral-theory/DiracDiagonal.v : dirac_tower_terminates. `∃ n, k - n = 0`. -/
theorem dirac_tower_terminates (k : ℕ) : ∃ n, kernel_size n k = 0 := ⟨k, kernel_termination k⟩

/-- `DiracDiagonal.v : unsafe_justified`. -/
def unsafe_justified (chain : List MerkleNode) (k : ℕ) : Prop := valid_chain chain k

/-- ORACLE: spectral-theory/DiracDiagonal.v : soundness_from_merkle. Conclusion `∃ x, x = 0`,
    true without the hypothesis. -/
theorem soundness_from_merkle (chain : List MerkleNode) (k : ℕ) (h : unsafe_justified chain k) :
    ∃ final : ℕ, final = 0 := merkle_verification_is_P chain k h

/-- `DiracDiagonal.v : meta_dirac`. -/
def meta_dirac (level k : ℕ) : ℕ × ℕ := (level + 1, k - 1)

/-- `DiracDiagonal.v : meta_dirac_tower` (commented "NOT RIGHT" in Coq). -/
def meta_dirac_tower : ℕ → ℕ → ℕ
  | 0, k => k
  | m + 1, k => meta_dirac_tower m k - 1

/-- **Finding.** Contrary to its "NOT RIGHT" comment, `meta_dirac_tower` is `kernel_size`. -/
theorem meta_dirac_tower_eq (n k : ℕ) : meta_dirac_tower n k = kernel_size n k := by
  induction n with
  | zero => simp [meta_dirac_tower, kernel_size]
  | succ n ih => simp only [meta_dirac_tower, ih, kernel_size]; omega

/-- `DiracDiagonal.v : witness`. -/
def witness (initial_kernel : ℕ) : ℕ := initial_kernel

/-- ORACLE: spectral-theory/DiracDiagonal.v : witness_polynomial. By definition. -/
theorem witness_polynomial (k : ℕ) : witness k = k := rfl

/-- ORACLE: spectral-theory/DiracDiagonal.v : FIXED_POINT_DIAGONALIZATION. Items 1–3 are
    arithmetic of `k - n`; item 4 holds at depth 0 because the kernel lies in the domain
    (see `fixed_point_item4_trivial`). -/
theorem FIXED_POINT_DIAGONALIZATION (k : ℕ) :
    (∃ n, kernel_size n k = 0) ∧
    (∀ n, n < k → kernel_size n k > kernel_size (n + 1) k) ∧
    witness k ≤ k ∧
    (∀ F0 p, (tower F0 0).kernel p → (tower_limit F0).domain p) :=
  ⟨dirac_tower_terminates k, fun n hn => by unfold kernel_size; omega, le_rfl,
    fun F0 p hk => ⟨1, Or.inr hk⟩⟩

/-- Item 4 needs no tower: kernel ⊆ domain, and `tower_limit F0` has domain `F0.domain`. -/
theorem fixed_point_item4_trivial (F0 : FormalSystem) (p : ℕ) (hk : F0.kernel p) :
    (tower_limit F0).domain p :=
  (tower_limit_domain F0 p).2 (F0.kernel_in_domain p hk)

end TDLean.Spectral.DiracDiagonal

/-
  TDLean.Symbols.CoqCover34 -- the unnamed results of `03-symbol-triangle/three_proofs.v` and of
  its byte-identical copy `03-symbol-triangle/three_proofs_1.v` (26 + 26 results).

  Three blocks, transcribed and proved:
  * the formal-system tower (`FormalSystem`, `tower_step`, `tower_limit`) -- `tower_block`;
  * the `2r + i` encoding of the "infinite plane" -- `plane_block`;
  * the swap `T (y, x) = (x, y)`, its fixed diagonal, and `s = 1 − s ⇔ s = 1/2` in ℚ --
    `fixed_block`.

  Honest reading of the names. `simply_connected F` *is* the record field `kernel ⊆ domain`,
  so `every_fs_simply_connected` restates the definition, and "TOWER_VALIDATED_BY_PERELMAN"
  is the observation that `kernel ∖ domain = ∅` when `kernel ⊆ domain`: no manifold, no
  Ricci flow, no sphere. "INFINITE_PLANE" is `n < n + 1` and `n % 2 ∈ {0, 1}`.
  `UNIQUE_FIXED_POINT` is the linear equation `2s = 1`.

  Tier: L1.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TDLean.Symbols.CoqCover34

structure FormalSystem where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  kernel_in_domain : ∀ p, kernel p → domain p

def tower_step (F : FormalSystem) : FormalSystem :=
  ⟨fun p => F.domain p ∨ F.kernel p, fun p => F.kernel p ∧ ¬ F.domain p, fun _ h => Or.inr h.1⟩

def tower_limit (F0 : FormalSystem) : FormalSystem :=
  ⟨fun p => ∃ n, (Nat.iterate tower_step n F0).domain p, fun _ => False, fun _ h => h.elim⟩

def simply_connected (F : FormalSystem) : Prop := ∀ p, F.kernel p → F.domain p
def closed_manifold (F : FormalSystem) : Prop := ∀ p, F.domain p
def is_sphere (F : FormalSystem) : Prop := (∀ p, F.domain p) ∧ ∀ p, ¬ F.kernel p

/-- ORACLE: 03-symbol-triangle/three_proofs.v : sc_empties_kernel every_fs_simply_connected step_absorbs_kernel TOWER_VALIDATED_BY_PERELMAN
  ORACLE: 03-symbol-triangle/three_proofs_1.v : sc_empties_kernel every_fs_simply_connected step_absorbs_kernel TOWER_VALIDATED_BY_PERELMAN -/
theorem tower_block :
    (∀ F, simply_connected F → ∀ p, ¬ (tower_step F).kernel p) ∧
    (∀ F, simply_connected F) ∧
    (∀ (F : FormalSystem) p, F.kernel p → (tower_step F).domain p) ∧
    ((∀ F, simply_connected F) ∧ (∀ F, closed_manifold F → is_sphere (tower_step F)) ∧
      ∀ F0 p, ¬ (tower_limit F0).kernel p) :=
  ⟨fun _ hsc p h => h.2 (hsc p h.1), fun F => F.kernel_in_domain, fun _ _ h => Or.inr h,
   fun F => F.kernel_in_domain,
   fun F hc => ⟨fun p => Or.inl (hc p), fun p h => h.2 (F.kernel_in_domain p h.1)⟩,
   fun _ _ h => h⟩

def encode (r ib : ℕ) : ℕ := 2 * r + ib
def decode_rank (pos : ℕ) : ℕ := pos / 2
def decode_info (pos : ℕ) : ℕ := pos % 2
def axis_add (a b : ℕ) : ℕ := a + b

/-- ORACLE: 03-symbol-triangle/three_proofs.v : two_r_comm encode_decode_rank encode_decode_info plane_infinite ranks_unbounded plane_assoc plane_partition plane_disjoint integer_axis_infinite halfstep_axis_infinite INFINITE_PLANE
  ORACLE: 03-symbol-triangle/three_proofs_1.v : two_r_comm encode_decode_rank encode_decode_info plane_infinite ranks_unbounded plane_assoc plane_partition plane_disjoint integer_axis_infinite halfstep_axis_infinite INFINITE_PLANE -/
theorem plane_block :
    (∀ r : ℕ, 2 * r = r * 2) ∧
    (∀ r ib, ib < 2 → decode_rank (encode r ib) = r) ∧
    (∀ r ib, ib < 2 → decode_info (encode r ib) = ib) ∧
    (∀ r1 r2 ib1 ib2, ib1 < 2 → ib2 < 2 → encode r1 ib1 = encode r2 ib2 → r1 = r2 ∧ ib1 = ib2) ∧
    (∀ n : ℕ, ∃ m, m > n) ∧
    (∀ r, encode (r + 1) 0 > encode r 0) ∧
    (∀ a b c, axis_add (axis_add a b) c = axis_add a (axis_add b c)) ∧
    (∀ n, decode_info n = 0 ∨ decode_info n = 1) ∧
    (∀ n, ¬ (decode_info n = 0 ∧ decode_info n = 1)) ∧
    (∀ n, ∃ m, m > n ∧ decode_info m = 0) ∧
    (∀ n, ∃ m, m > n ∧ decode_info m = 1) := by
  simp only [encode, decode_rank, decode_info, axis_add]
  refine ⟨fun r => Nat.mul_comm 2 r, fun r ib h => by omega, fun r ib h => by omega,
    fun r1 r2 ib1 ib2 h1 h2 h => ⟨by omega, by omega⟩, fun n => ⟨n + 1, Nat.lt_succ_self n⟩,
    fun r => by omega, fun a b c => Nat.add_assoc a b c, fun n => Nat.mod_two_eq_zero_or_one n,
    fun n h => by omega, fun n => ⟨2 * (n + 1), by omega, by omega⟩,
    fun n => ⟨2 * (n + 1) + 1, by omega, by omega⟩⟩

structure TriadicPoint where
  y_coord : ℕ
  x_coord : ℕ

def T (p : TriadicPoint) : TriadicPoint := ⟨p.x_coord, p.y_coord⟩
def on_diagonal (p : TriadicPoint) : Prop := p.y_coord = p.x_coord
def on_rational_diagonal (p : TriadicPoint) (N M : ℕ) : Prop := p.y_coord * N = p.x_coord * M
def centre (N M : ℕ) : TriadicPoint := ⟨M / 2, N / 2⟩
def reflect (s : ℚ) : ℚ := 1 - s
def is_fixed (s : ℚ) : Prop := s = reflect s
def on_halfstep (n : ℕ) : Prop := n % 2 = 1

/-- ORACLE: 03-symbol-triangle/three_proofs.v : diagonal_eq_fixed_set off_diagonal_not_fixed origin_on_diagonal rational_eq_geometric centre_on_rational_diagonal UNIQUE_FIXED_POINT half_is_fixed non_half_moves info1_on_halfstep info0_not_halfstep FIXED_POINT_MASTER
  ORACLE: 03-symbol-triangle/three_proofs_1.v : diagonal_eq_fixed_set off_diagonal_not_fixed origin_on_diagonal rational_eq_geometric centre_on_rational_diagonal UNIQUE_FIXED_POINT half_is_fixed non_half_moves info1_on_halfstep info0_not_halfstep FIXED_POINT_MASTER -/
theorem fixed_block :
    (∀ p, T p = p ↔ on_diagonal p) ∧
    (∀ p, ¬ on_diagonal p → T p ≠ p) ∧
    on_diagonal ⟨0, 0⟩ ∧
    (∀ p (k : ℕ), k > 0 → (on_rational_diagonal p k k ↔ on_diagonal p)) ∧
    (∀ k : ℕ, on_rational_diagonal (centre (2 * k) (2 * k)) (2 * k) (2 * k)) ∧
    (∀ s : ℚ, s = 1 - s → s = 1 / 2) ∧
    is_fixed (1 / 2) ∧
    (∀ s : ℚ, s ≠ 1 / 2 → ¬ is_fixed s) ∧
    (∀ r, on_halfstep (encode r 1)) ∧
    (∀ r, ¬ on_halfstep (encode r 0)) ∧
    (∀ p, T (T p) = p) ∧
    (∀ s t : ℚ, is_fixed s → is_fixed t → s = t) := by
  have hdiag : ∀ p, T p = p ↔ on_diagonal p := by
    rintro ⟨y, x⟩
    simp only [T, on_diagonal, TriadicPoint.mk.injEq]
    exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩
  have hfix : ∀ s : ℚ, s = 1 - s → s = 1 / 2 := fun s h => by linarith
  refine ⟨hdiag, fun p h e => h ((hdiag p).1 e), rfl, fun p k hk => ?_, fun k => rfl, hfix,
    by simp only [is_fixed, reflect]; norm_num, fun s hs hf => hs (hfix s hf),
    fun r => by simp only [on_halfstep, encode]; omega,
    fun r => by simp only [on_halfstep, encode]; omega, fun _ => rfl,
    fun s t hs ht => by rw [hfix s hs, hfix t ht]⟩
  simp only [on_rational_diagonal, on_diagonal]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hk h, fun h => by rw [h]⟩

end TDLean.Symbols.CoqCover34

/-
  TDLean.NumberTheory.OddPadic

  ORACLE: number-theory/odd_padic.v

  WHAT THE FILE PROVES. Despite its title ("only an ODD number of p-adic rings can fully
  determine ℝ by CRT"), the file contains no p-adic numbers, no reals and no statement
  about any family of rings. Its content is:
  * parity of `2k + 1` (`crt_system_size k = odd_tower_level k = 2k + 1` is odd; an even
    number is not of that form; `2k` is even; `n` odd ↔ `∃ k, n = 2k + 1`);
  * numeral arithmetic (`3 + 3 = 6`, `3 + 1 + 3 = 7`, `6 < 7`, `3 + 4 = 7`,
    `2·1+1 = 3`, …);
  * `map_op` (swap of a pair of naturals) is an involution whose fixed points are the
    diagonal;
  * the Chinese remainder theorem for `6 = 2 · 3`: `n ↦ (n mod 3, n mod 2)` is inverted on
    `n < 6` by `bezout_reconstruct r3 r2 = (3·r2 + 4·r3) mod 6`.
  The title claim is not formalised anywhere; the "even fails" direction is just
  `Even n → ¬ Odd n`.

  MATHLIB IDENTIFICATIONS.
  * `has_diagonal n` is literally mathlib's `Odd n` (`has_diagonal_iff_odd`, by `Iff.rfl`);
    Coq's `Nat.odd n = true` / `Nat.even n = true` are rendered as `Odd n` / `Even n`.
  * `DiagPoint ≃ ℕ × ℕ` (`DiagPoint.equivProd`) with `map_op` ↦ `Prod.swap`.
  * `bezout_reconstruct` is the inverse of mathlib's CRT ring isomorphism
    `ZMod.chineseRemainder : ZMod (3 * 2) ≃+* ZMod 3 × ZMod 2`
    (`chineseRemainder_symm_eq_bezout_reconstruct`), and `3, 4` are the two orthogonal
    idempotents of `ZMod 6` summing to `1` (`bezout_idempotents`) -- which is the honest
    content behind "3 + 4 = 7": in `ZMod 6`, `3 + 4 = 1`.
  * Odd's `Sym3` (unused in every theorem) is `TDLean.NumberTheory.Sym3`.

  FINDINGS.
  * No `Admitted` in this file (the header's "ZERO Admitted" is accurate).
  * `bezout_sum_is_system_size`, `gap6_lt_7`, `level_0..4`, `without_map_incomplete`,
    `with_map_complete`, `gap_exists` are closed-numeral identities; their names carry the
    interpretation, not the content.
  * `without_map_domain_codomain_separate` is the definition of `on_diagonal` unfolded.
  * `crt_system_size` and `odd_tower_level` are the same function.
-/
import TDLean.NumberTheory.Symbols
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.ZMod.Basic

namespace TDLean.NumberTheory.OddPadic

/-! ## Part 1: `k + 1 + k` is odd -/

/-- ORACLE: odd_padic.v : crt_system_size. -/
def crt_system_size (k : ℕ) : ℕ := 2 * k + 1

/-- ORACLE: number-theory/odd_padic.v : crt_system_always_odd. -/
theorem crt_system_always_odd (k : ℕ) : Odd (crt_system_size k) := ⟨k, rfl⟩

/-- ORACLE: number-theory/odd_padic.v : even_system_not_valid. (`Even n → ¬ Odd n`.) -/
theorem even_system_not_valid (n : ℕ) (hn : Even n) : ¬ ∃ k, crt_system_size k = n := by
  rintro ⟨k, rfl⟩
  exact Nat.not_even_iff_odd.mpr (crt_system_always_odd k) hn

/-! ## Part 2: numerals -/

/-- ORACLE: odd_padic.v : domain_count. -/
def domain_count : ℕ := 3
/-- ORACLE: odd_padic.v : codomain_count. -/
def codomain_count : ℕ := 3
/-- ORACLE: odd_padic.v : map_count. -/
def map_count : ℕ := 1

/-- ORACLE: number-theory/odd_padic.v : without_map_incomplete. (`3 + 3 = 6`.) -/
theorem without_map_incomplete : domain_count + codomain_count = 6 := rfl

/-- ORACLE: number-theory/odd_padic.v : with_map_complete. (`3 + 1 + 3 = 7`.) -/
theorem with_map_complete : domain_count + map_count + codomain_count = 7 := rfl

/-- ORACLE: number-theory/odd_padic.v : gap_exists. (`6 < 7`.) -/
theorem gap_exists :
    domain_count + codomain_count < domain_count + map_count + codomain_count := by
  decide

/-- ORACLE: number-theory/odd_padic.v : gap6_lt_7. -/
theorem gap6_lt_7 : 6 < 7 := by decide

/-! ## Part 3: the swap map -/

/-- ORACLE: odd_padic.v : Sym3 (`I_s | N_s | F_s`). Unused by any theorem of the file. -/
abbrev Sym3 := TDLean.NumberTheory.Sym3

/-- ORACLE: odd_padic.v : DiagPoint (record `mkDP`). -/
structure DiagPoint where
  dp_dom : ℕ
  dp_cod : ℕ
  deriving DecidableEq, Repr

/-- ORACLE: odd_padic.v : map_op. -/
def map_op (p : DiagPoint) : DiagPoint := ⟨p.dp_cod, p.dp_dom⟩

/-- `DiagPoint` is `ℕ × ℕ`. -/
def DiagPoint.equivProd : DiagPoint ≃ ℕ × ℕ where
  toFun p := (p.dp_dom, p.dp_cod)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `map_op` is `Prod.swap`. -/
theorem map_op_eq_swap (p : DiagPoint) :
    DiagPoint.equivProd (map_op p) = (DiagPoint.equivProd p).swap := rfl

/-- ORACLE: number-theory/odd_padic.v : map_involution. -/
theorem map_involution (p : DiagPoint) : map_op (map_op p) = p := rfl

/-- ORACLE: odd_padic.v : on_diagonal. -/
def on_diagonal (p : DiagPoint) : Prop := p.dp_dom = p.dp_cod

/-- ORACLE: number-theory/odd_padic.v : map_fixed_iff_diagonal. -/
theorem map_fixed_iff_diagonal (p : DiagPoint) : map_op p = p ↔ on_diagonal p := by
  rcases p with ⟨d, c⟩
  simp only [map_op, on_diagonal, DiagPoint.mk.injEq]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

/-- ORACLE: number-theory/odd_padic.v : without_map_domain_codomain_separate.
  The definition of `on_diagonal`, unfolded. -/
theorem without_map_domain_codomain_separate (d c : ℕ) (h : d ≠ c) :
    ¬ on_diagonal ⟨d, c⟩ := h

/-! ## Part 4: CRT for 6 = 2 · 3 -/

/-- ORACLE: odd_padic.v : bezout_reconstruct. -/
def bezout_reconstruct (r3 r2 : ℕ) : ℕ := (3 * r2 + 4 * r3) % 6

/-- ORACLE: number-theory/odd_padic.v : bezout_sum_is_system_size. (`3 + 4 = 7` in ℕ;
  the meaningful fact is `bezout_idempotents`.) -/
theorem bezout_sum_is_system_size : 3 + 4 = 7 := rfl

/-- `3` and `4` are complementary orthogonal idempotents of `ZMod 6`
  (`3 ≡ (0 mod 3, 1 mod 2)`, `4 ≡ (1 mod 3, 0 mod 2)`), summing to `1`. -/
theorem bezout_idempotents :
    (3 : ZMod 6) * 3 = 3 ∧ (4 : ZMod 6) * 4 = 4 ∧ (3 : ZMod 6) * 4 = 0 ∧
      (3 : ZMod 6) + 4 = 1 := by
  decide

/-- ORACLE: number-theory/odd_padic.v : reconstruction_correct. -/
theorem reconstruction_correct (n : ℕ) (hn : n < 6) :
    bezout_reconstruct (n % 3) (n % 2) = n := by
  unfold bezout_reconstruct; omega

/-- `bezout_reconstruct` is a right inverse too: on `r3 < 3`, `r2 < 2` it hits the residues. -/
theorem bezout_reconstruct_mod (r3 r2 : ℕ) (h3 : r3 < 3) (h2 : r2 < 2) :
    bezout_reconstruct r3 r2 % 3 = r3 ∧ bezout_reconstruct r3 r2 % 2 = r2 := by
  unfold bezout_reconstruct; omega

/-- `bezout_reconstruct` is the inverse of mathlib's CRT ring isomorphism
  `ZMod (3 * 2) ≃+* ZMod 3 × ZMod 2`. -/
theorem chineseRemainder_symm_eq_bezout_reconstruct (a : ZMod 3) (b : ZMod 2) :
    (ZMod.chineseRemainder (by decide : Nat.Coprime 3 2)).symm (a, b) =
      (bezout_reconstruct a.val b.val : ZMod (3 * 2)) := by
  rw [RingEquiv.symm_apply_eq, map_natCast]
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  obtain ⟨h3, h2⟩ := bezout_reconstruct_mod a.val b.val ha hb
  refine Prod.ext ?_ ?_
  · change a = ((bezout_reconstruct a.val b.val : ℕ) : ZMod 3)
    rw [← ZMod.natCast_mod, h3, ZMod.natCast_zmod_val]
  · change b = ((bezout_reconstruct a.val b.val : ℕ) : ZMod 2)
    rw [← ZMod.natCast_mod, h2, ZMod.natCast_zmod_val]

/-! ## Part 5: the odd tower -/

/-- ORACLE: odd_padic.v : odd_tower_level. (Same function as `crt_system_size`.) -/
def odd_tower_level (k : ℕ) : ℕ := 2 * k + 1

/-- ORACLE: number-theory/odd_padic.v : level_0. -/
theorem level_0 : odd_tower_level 0 = 1 := rfl
/-- ORACLE: number-theory/odd_padic.v : level_1. -/
theorem level_1 : odd_tower_level 1 = 3 := rfl
/-- ORACLE: number-theory/odd_padic.v : level_2. -/
theorem level_2 : odd_tower_level 2 = 5 := rfl
/-- ORACLE: number-theory/odd_padic.v : level_3. -/
theorem level_3 : odd_tower_level 3 = 7 := rfl
/-- ORACLE: number-theory/odd_padic.v : level_4. -/
theorem level_4 : odd_tower_level 4 = 9 := rfl

/-- ORACLE: number-theory/odd_padic.v : tower_levels_odd. -/
theorem tower_levels_odd (k : ℕ) : Odd (odd_tower_level k) := ⟨k, rfl⟩

/-- ORACLE: number-theory/odd_padic.v : even_levels_are_gaps. (`2k` is even.) -/
theorem even_levels_are_gaps (k : ℕ) : Even (2 * k) := even_two_mul k

/-! ## Part 6: odd ↔ has a diagonal -/

/-- ORACLE: odd_padic.v : has_diagonal. -/
def has_diagonal (n : ℕ) : Prop := ∃ k : ℕ, n = 2 * k + 1

/-- `has_diagonal` is mathlib's `Odd`, by definition. -/
theorem has_diagonal_iff_odd (n : ℕ) : has_diagonal n ↔ Odd n := Iff.rfl

/-- ORACLE: number-theory/odd_padic.v : odd_iff_has_diagonal. -/
theorem odd_iff_has_diagonal (n : ℕ) : Odd n ↔ has_diagonal n := Iff.rfl

/-! ## Master theorem -/

/-- ORACLE: number-theory/odd_padic.v : ODD_PADIC_CRT.
  A conjunction of the parity facts and numeral identities above; it contains no p-adic or
  CRT-reconstruction statement (item 7 is `3 + 4 = 7`). -/
theorem ODD_PADIC_CRT :
    (∀ k, Odd (crt_system_size k)) ∧
      (∀ n, Even n → ¬ ∃ k, crt_system_size k = n) ∧
      crt_system_size 1 = 3 ∧
      domain_count + codomain_count = 6 ∧
      domain_count + map_count + codomain_count = 7 ∧
      6 < 7 ∧
      3 + 4 = 7 ∧
      (∀ k, Odd (odd_tower_level k)) ∧
      (∀ k, Even (2 * k)) :=
  ⟨crt_system_always_odd, even_system_not_valid, rfl, rfl, rfl, gap6_lt_7, rfl,
    tower_levels_odd, even_levels_are_gaps⟩

end TDLean.NumberTheory.OddPadic

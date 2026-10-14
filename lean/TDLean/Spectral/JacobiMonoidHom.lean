/-
  TDLean.Spectral.JacobiMonoidHom

  ORACLE: spectral-theory/JacobiMonoidHom.v

  WHAT IS PROVED. For a list `ps` of odd primes, `jacobi ps a = op_{p ∈ ps} leg_sym p a` (a fold
  of Legendre symbols in the sign monoid `{I, N, F}`):
  * `pw_base_mod`, `leg_sym_mod`: `leg_sym p a` depends only on `a mod p` (every `p`);
  * `leg_sym_mult_all`: `leg_sym p (a·b) = op (leg_sym p a) (leg_sym p b)` for all `a, b`;
  * `leg_sym_F_iff`: `leg_sym p a = F ↔ a mod p = 0` (every `p`);
  * `op_interchange`, `op_F_iff`: monoid facts about `{I, N, F}`;
  * `jacobi_val`: `val (jacobi ps a) = ∏ legendre p a`; `jacobi_mult`: complete multiplicativity
    in `a`; `jacobi_F_iff`: `jacobi ps a = F ↔ ∃ p ∈ ps, a mod p = 0` (every `ps`);
  * `jacobi_universal_quotient`: the conjunction.
  All 9 Rocq results and the definition `jacobi` are ported.

  TRANSCRIPTION. `prime (Z.of_nat p)` is `p.Prime`; `Forall` over a list is `∀ p ∈ ps`;
  `fold_right` is `List.foldr`; `Sym`, `op`, `val` are `INFMonoid`'s (`Sym3`), `leg_sym` is
  wave 7's `LegendreMonoidHom.leg_sym`, `legendre` is `LegendreSymbol.legendre`.

  MATHLIB IDENTIFICATIONS.
  * `val (jacobi ps a) = jacobiSym a (∏ ps)` — mathlib's Jacobi symbol at the product modulus
    (`jacobi_val_eq_jacobiSym`), via `legendreSym.to_jacobiSym` and `jacobiSym.mul_right'`.
  * Bundled: `jacobiHom ps : ℕ →* SignType` (`Sym3.mulEquiv ∘ jacobi ps`), with
    `SignType.castHom ∘ jacobiHom ps = jacobiSym · (∏ ps)` (`castHom_jacobiHom`).
  * Multiplicativity in the modulus: `jacobi (ps ++ qs) a = op (jacobi ps a) (jacobi qs a)`
    (`jacobi_append`; mathlib's `jacobiSym.mul_right`).
  * Vanishing: `jacobi ps a = F ↔ ¬ Nat.Coprime a (∏ ps)` (`jacobi_F_iff_not_coprime`, mathlib's
    `jacobiSym.eq_zero_iff`).

  FINDINGS. All true as stated. As in wave 7 (`LegendreMonoidHom`), the "universal quadratic
  quotient" of the header is not proved: what is proved is the value formula, complete
  multiplicativity and the zero set. Neither distinctness of `ps` (squarefreeness) nor any
  hypothesis in `jacobi_F_iff` is used; `leg_sym_mod`, `leg_sym_F_iff` hold for every `p`.
  Rocq "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.LegendreSymbol
import TDLean.Spectral.LegendreMonoidHom
import TDLean.Spectral.INFMonoid
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace TDLean.Spectral.JacobiMonoidHom

open TDLean.NumberTheory TDLean.MonoidAlgebra TDLean.Spectral.ZmodOrder
  TDLean.Spectral.LegendreSymbol TDLean.Spectral.INFMonoid TDLean.Spectral.LegendreMonoidHom
open Sym3 (I N F)

/-! ## `leg_sym` depends only on `a mod p` -/

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : pw_base_mod. -/
theorem pw_base_mod (p a k : ℕ) : pw p (a % p) k = pw p a k := by
  unfold pw; rw [← Nat.pow_mod]

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : leg_sym_mod. (Every `p`.) -/
theorem leg_sym_mod (p a : ℕ) : leg_sym p a = leg_sym p (a % p) := by
  unfold leg_sym; rw [Nat.mod_mod, pw_base_mod]

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : leg_sym_mult_all.
Complete multiplicativity of `leg_sym p` for an odd prime `p`. -/
theorem leg_sym_mult_all (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (a b : ℕ) :
    leg_sym p (a * b) = op (leg_sym p a) (leg_sym p b) := by
  have hpne : p ≠ 0 := hp.ne_zero
  rw [leg_sym_mod p (a * b), Nat.mul_mod,
    leg_sym_hom p hp hodd (a % p) (b % p) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
    ← leg_sym_mod p a, ← leg_sym_mod p b]

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : leg_sym_F_iff. (Every `p`.) -/
theorem leg_sym_F_iff (p a : ℕ) : leg_sym p a = F ↔ a % p = 0 := by
  unfold leg_sym
  split_ifs with h1 h2 <;> simp_all

/-! ## The Jacobi symbol as a fold of Legendre symbols -/

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : jacobi.
`jacobi ps a = op_{p ∈ ps} leg_sym p a`. -/
def jacobi (ps : List ℕ) (a : ℕ) : Sym :=
  ps.foldr (fun p acc => op (leg_sym p a) acc) I

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : op_interchange. -/
theorem op_interchange (a b c d : Sym) : op (op a b) (op c d) = op (op a c) (op b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : op_F_iff. -/
theorem op_F_iff (x y : Sym) : op x y = F ↔ x = F ∨ y = F := by
  cases x <;> cases y <;> decide

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : jacobi_val.
`val ∘ jacobi ps = ∏_{p ∈ ps} legendre p`. -/
theorem jacobi_val (ps : List ℕ) (a : ℕ) :
    val (jacobi ps a) = ps.foldr (fun p acc => legendre p a * acc) 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [jacobi, List.foldr_cons] at ih ⊢; rw [val_hom, leg_sym_val, ih]

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : jacobi_mult.
Complete multiplicativity in `a`, for a list of odd primes. -/
theorem jacobi_mult (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1) (a b : ℕ) :
    jacobi ps (a * b) = op (jacobi ps a) (jacobi ps b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hps p (by simp)
    simp only [jacobi, List.foldr_cons] at ih ⊢
    rw [leg_sym_mult_all p hp.1 hp.2, ih fun q hq => hps q (by simp [hq]), op_interchange]

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : jacobi_F_iff. (Every `ps`.) -/
theorem jacobi_F_iff (ps : List ℕ) (a : ℕ) : jacobi ps a = F ↔ ∃ p ∈ ps, a % p = 0 := by
  induction ps with
  | nil => simp [jacobi]
  | cons p ps ih =>
    simp only [jacobi, List.foldr_cons] at ih ⊢
    rw [op_F_iff, leg_sym_F_iff, ih]
    simp

/-- ORACLE: spectral-theory/JacobiMonoidHom.v : jacobi_universal_quotient.
The conjunction of `jacobi_val`, `jacobi_mult`, `jacobi_F_iff`. -/
theorem jacobi_universal_quotient (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1) :
    (∀ a, val (jacobi ps a) = ps.foldr (fun p acc => legendre p a * acc) 1) ∧
    (∀ a b, jacobi ps (a * b) = op (jacobi ps a) (jacobi ps b)) ∧
    (∀ a, jacobi ps a = F ↔ ∃ p ∈ ps, a % p = 0) :=
  ⟨jacobi_val ps, jacobi_mult ps hps, jacobi_F_iff ps⟩

/-! ## mathlib: `jacobiSym` -/

/-- Multiplicativity in the modulus: `jacobi (ps ++ qs) = op (jacobi ps) (jacobi qs)`. -/
theorem jacobi_append (ps qs : List ℕ) (a : ℕ) :
    jacobi (ps ++ qs) a = op (jacobi ps a) (jacobi qs a) := by
  induction ps with
  | nil => exact (op_id_l _).symm
  | cons p ps ih =>
    simp only [List.cons_append, jacobi, List.foldr_cons] at ih ⊢
    rw [ih, op_assoc]

/-- The bridge: `val (jacobi ps a) = jacobiSym a (∏ ps)` for a list of odd primes. -/
theorem jacobi_val_eq_jacobiSym (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1) (a : ℕ) :
    val (jacobi ps a) = jacobiSym a ps.prod := by
  induction ps with
  | nil => simp [jacobi, val, jacobiSym.one_right]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hrest : ∀ q ∈ ps, q.Prime ∧ q % 2 = 1 := fun q hq => hps q (by simp [hq])
    have hne : ps.prod ≠ 0 := List.prod_ne_zero fun h0 => (hrest 0 h0).1.ne_zero rfl
    haveI : Fact p.Prime := ⟨hp.1⟩
    have hp2 : p ≠ 2 := by have := hp.2; omega
    simp only [jacobi, List.foldr_cons, List.prod_cons] at ih ⊢
    rw [val_hom, ih hrest, leg_sym_val, jacobiSym.mul_right' _ hp.1.ne_zero hne,
      legendre_eq_legendreSym p hp2, jacobiSym.legendreSym.to_jacobiSym]

/-- `jacobi ps` as a bundled monoid hom `ℕ →* SignType` (odd primes). -/
def jacobiHom (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1) : ℕ →* SignType where
  toFun a := Sym3.mulEquiv (jacobi ps a)
  map_one' := by
    apply symVal_injective
    rw [← val_eq_symVal, jacobi_val_eq_jacobiSym ps hps, Nat.cast_one, jacobiSym.one_left]
    rfl
  map_mul' a b := by
    rw [jacobi_mult ps hps, op_eq, MulEquiv.apply_symm_apply]

/-- `SignType.castHom ∘ jacobiHom ps` is mathlib's `jacobiSym · (∏ ps)`. -/
theorem castHom_jacobiHom (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1) (a : ℕ) :
    SignType.castHom (jacobiHom ps hps a) = jacobiSym a ps.prod := by
  rw [← jacobi_val_eq_jacobiSym ps hps, val_eq_symVal]; rfl

/-- The zero set: `jacobi ps a = F ↔ gcd(a, ∏ ps) ≠ 1`, for a list of primes. -/
theorem jacobi_F_iff_not_coprime (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (a : ℕ) :
    jacobi ps a = F ↔ ¬ Nat.Coprime a ps.prod := by
  rw [jacobi_F_iff, Nat.coprime_list_prod_right_iff]
  simp only [not_forall, exists_prop]
  refine exists_congr fun p => and_congr_right fun hp => ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hps p hp), not_not,
    Nat.dvd_iff_mod_eq_zero]

end TDLean.Spectral.JacobiMonoidHom

/-
  TDLean.Spectral.ProfiniteInteger

  ORACLE: spectral-theory/ProfiniteInteger.v

  What is proved. The Coq file defines `Zhat` as coherent residue sequences over the
  factorial tower `M n = n!`: `a : ℕ → ℕ` with `a n = a (n+1) mod n!` (`redcohF`), with
  levelwise ring operations `radd`, `rmul`, `rone`, `rzero`, the "diagonal" `embW`, and a
  mediating map `Wmediate`. All 18 results are transcribed: tower facts (`M_nonzero`,
  `M_succ`, `nested_mod`, `cofinal`), closure of `redcohF` under the operations, the
  projections being levelwise `+`/`·` mod `n!`, and `profinite_integer` (the conjunction).

  Mathlib identification (the content the Coq file only describes):
    * `limSubring`: the subring of `∀ n, ZMod (n!)` of sequences compatible under the bonding
      maps `ZMod.castHom : ZMod ((n+1)!) →+* ZMod (n!)` — the inverse limit of the tower.
    * `zhatRingEquiv : Zhat ≃+* limSubring`, with `+`/`·` on `Zhat` being the Coq `Wadd`/`Wmul`.
      So the Coq digit-sequence object, with its own operations, *is* the inverse-limit ring
      `lim ZMod (n!)`; in particular `Wadd`/`Wmul` make it a commutative ring.
    * `diag : ℤ →+* limSubring` and `zhatRingEquiv_embW`: `embW` is the restriction of the
      diagonal ring hom to ℕ.

  Findings.
    * `embW` is advertised as "the diagonal embedding Z → Zhat" but is defined on `ℕ` only;
      the ℤ-version is `diag` here (e.g. `−1` has digits `n! − 1`).
    * `cofinal` (`k+1 ∣ (k+1)!`) is the only input for "this limit IS lim Z/nZ = Ẑ"; that
      identification itself (and `Ẑ ≅ ∏_p ℤ_p`) is not proved in Coq, nor here.
    * Everything stated is true; the projection lemmas (`projW_add`, …) are definitional.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Pi

namespace TDLean.Spectral.ProfiniteInteger

open Nat

/-- The factorial modulus tower. -/
def M (n : ℕ) : ℕ := n !

/-- ORACLE: spectral-theory/ProfiniteInteger.v : M_nonzero. -/
theorem M_nonzero (n : ℕ) : M n ≠ 0 := Nat.factorial_ne_zero n

instance (n : ℕ) : NeZero (M n) := ⟨M_nonzero n⟩

/-- ORACLE: spectral-theory/ProfiniteInteger.v : M_succ. -/
theorem M_succ (n : ℕ) : M (n + 1) = M n * (n + 1) := by
  simp [M, Nat.factorial_succ, mul_comm]

theorem M_dvd_succ (n : ℕ) : M n ∣ M (n + 1) := ⟨n + 1, M_succ n⟩

/-- ORACLE: spectral-theory/ProfiniteInteger.v : nested_mod. -/
theorem nested_mod (x n : ℕ) : x % M (n + 1) % M n = x % M n := by
  rw [M_succ, Nat.mod_mul_right_mod]

/-! ## 1. The object -/

/-- Coherence over the factorial tower. -/
def redcohF (a : ℕ → ℕ) : Prop := ∀ n, a n = a (n + 1) % M n

/-- Coherent residue sequences. -/
def Zhat : Type := { a : ℕ → ℕ // redcohF a }

def digitsW (X : Zhat) : ℕ → ℕ := X.1
def projW (n : ℕ) (X : Zhat) : ℕ := digitsW X n

/-- ORACLE: spectral-theory/ProfiniteInteger.v : projW_cone. -/
theorem projW_cone (X : Zhat) (n : ℕ) : projW n X = projW (n + 1) X % M n := X.2 n

/-! ## 2. Ring operations -/

def rzero : ℕ → ℕ := fun _ => 0
def rone : ℕ → ℕ := fun n => 1 % M n
def radd (a b : ℕ → ℕ) : ℕ → ℕ := fun n => (a n + b n) % M n
def rmul (a b : ℕ → ℕ) : ℕ → ℕ := fun n => (a n * b n) % M n

/-- ORACLE: spectral-theory/ProfiniteInteger.v : redcohF_zero. -/
theorem redcohF_zero : redcohF rzero := fun _ => by simp [rzero]

/-- ORACLE: spectral-theory/ProfiniteInteger.v : redcohF_one. -/
theorem redcohF_one : redcohF rone := fun n => by simp only [rone, nested_mod]

/-- ORACLE: spectral-theory/ProfiniteInteger.v : redcohF_add. -/
theorem redcohF_add (a b : ℕ → ℕ) (ha : redcohF a) (hb : redcohF b) : redcohF (radd a b) :=
  fun n => by simp only [radd, nested_mod]; rw [ha n, hb n, ← Nat.add_mod]

/-- ORACLE: spectral-theory/ProfiniteInteger.v : redcohF_mul. -/
theorem redcohF_mul (a b : ℕ → ℕ) (ha : redcohF a) (hb : redcohF b) : redcohF (rmul a b) :=
  fun n => by simp only [rmul, nested_mod]; rw [ha n, hb n, ← Nat.mul_mod]

def Wzero : Zhat := ⟨rzero, redcohF_zero⟩
def Wone : Zhat := ⟨rone, redcohF_one⟩
def Wadd (X Y : Zhat) : Zhat := ⟨radd X.1 Y.1, redcohF_add _ _ X.2 Y.2⟩
def Wmul (X Y : Zhat) : Zhat := ⟨rmul X.1 Y.1, redcohF_mul _ _ X.2 Y.2⟩

instance : Zero Zhat := ⟨Wzero⟩
instance : One Zhat := ⟨Wone⟩
instance : Add Zhat := ⟨Wadd⟩
instance : Mul Zhat := ⟨Wmul⟩

/-- ORACLE: spectral-theory/ProfiniteInteger.v : projW_add. -/
theorem projW_add (X Y : Zhat) (n : ℕ) :
    projW n (Wadd X Y) = (projW n X + projW n Y) % M n := rfl

/-- ORACLE: spectral-theory/ProfiniteInteger.v : projW_mul. -/
theorem projW_mul (X Y : Zhat) (n : ℕ) :
    projW n (Wmul X Y) = (projW n X * projW n Y) % M n := rfl

/-- ORACLE: spectral-theory/ProfiniteInteger.v : radd_comm. -/
theorem radd_comm (a b : ℕ → ℕ) (n : ℕ) : radd a b n = radd b a n := by
  simp [radd, Nat.add_comm]

/-- ORACLE: spectral-theory/ProfiniteInteger.v : rmul_comm. -/
theorem rmul_comm (a b : ℕ → ℕ) (n : ℕ) : rmul a b n = rmul b a n := by
  simp [rmul, Nat.mul_comm]

/-! ## 3. The (ℕ-)diagonal -/

def embW (z : ℕ) : Zhat := ⟨fun n => z % M n, fun n => (nested_mod z n).symm⟩

/-- ORACLE: spectral-theory/ProfiniteInteger.v : projW_emb. -/
theorem projW_emb (z n : ℕ) : projW n (embW z) = z % M n := rfl

/-- ORACLE: spectral-theory/ProfiniteInteger.v : embW_add. -/
theorem embW_add (x y n : ℕ) :
    projW n (embW (x + y)) = (projW n (embW x) + projW n (embW y)) % M n :=
  Nat.add_mod x y (M n)

/-- ORACLE: spectral-theory/ProfiniteInteger.v : embW_mul. -/
theorem embW_mul (x y n : ℕ) :
    projW n (embW (x * y)) = (projW n (embW x) * projW n (embW y)) % M n :=
  Nat.mul_mod x y (M n)

/-! ## 4. Universal property, cofinality -/

def Wmediate {A : Type*} (fam : ℕ → A → ℕ) (coh : ∀ z n, fam n z = fam (n + 1) z % M n)
    (z : A) : Zhat :=
  ⟨fun n => fam n z, coh z⟩

/-- ORACLE: spectral-theory/ProfiniteInteger.v : Wmediate_proj. -/
theorem Wmediate_proj {A : Type*} (fam : ℕ → A → ℕ) (coh : ∀ z n, fam n z = fam (n + 1) z % M n)
    (n : ℕ) (z : A) : projW n (Wmediate fam coh z) = fam n z := rfl

/-- ORACLE: spectral-theory/ProfiniteInteger.v : cofinal. -/
theorem cofinal (k : ℕ) : (k + 1) ∣ M (k + 1) :=
  Nat.dvd_factorial (Nat.succ_pos k) le_rfl

/-- ORACLE: spectral-theory/ProfiniteInteger.v : profinite_integer. Conjunction. -/
theorem profinite_integer :
    (∀ (X : Zhat) n, projW n X = projW (n + 1) X % M n) ∧
    redcohF rzero ∧ redcohF rone ∧
    (∀ a b, redcohF a → redcohF b → redcohF (radd a b)) ∧
    (∀ a b, redcohF a → redcohF b → redcohF (rmul a b)) ∧
    (∀ X Y n, projW n (Wadd X Y) = (projW n X + projW n Y) % M n) ∧
    (∀ X Y n, projW n (Wmul X Y) = (projW n X * projW n Y) % M n) ∧
    (∀ x y n, projW n (embW (x + y)) = (projW n (embW x) + projW n (embW y)) % M n) ∧
    (∀ x y n, projW n (embW (x * y)) = (projW n (embW x) * projW n (embW y)) % M n) ∧
    (∀ (A : Type) (fam : ℕ → A → ℕ) (coh : ∀ z n, fam n z = fam (n + 1) z % M n) n z,
      projW n (Wmediate fam coh z) = fam n z) ∧
    (∀ k, (k + 1) ∣ M (k + 1)) :=
  ⟨projW_cone, redcohF_zero, redcohF_one, redcohF_add, redcohF_mul, projW_add, projW_mul,
    embW_add, embW_mul, fun _ fam coh n z => Wmediate_proj fam coh n z, cofinal⟩

/-! ## Identification with the inverse limit `lim ZMod (n!)` -/

/-- Bonding map `ZMod ((n+1)!) →+* ZMod (n!)`. -/
def bond (n : ℕ) : ZMod (M (n + 1)) →+* ZMod (M n) := ZMod.castHom (M_dvd_succ n) _

/-- The inverse limit of the factorial tower, as a subring of the product. -/
def limSubring : Subring (∀ n, ZMod (M n)) where
  carrier := {x | ∀ n, bond n (x (n + 1)) = x n}
  mul_mem' {a b} ha hb n := by simp [map_mul, ha n, hb n]
  one_mem' n := by simp
  add_mem' {a b} ha hb n := by simp [map_add, ha n, hb n]
  zero_mem' n := by simp
  neg_mem' {a} ha n := by simp [map_neg, ha n]

theorem bond_natCast (n k : ℕ) : bond n (k : ZMod (M (n + 1))) = (k : ZMod (M n)) :=
  ZMod.cast_natCast (M_dvd_succ n) k

theorem digit_lt (X : Zhat) (n : ℕ) : X.1 n < M n := by
  rw [X.2 n]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (M_nonzero n))

/-- The digit sequence as an element of the product. -/
def toPi (X : Zhat) : ∀ n, ZMod (M n) := fun n => (X.1 n : ZMod (M n))

theorem toPi_mem (X : Zhat) : toPi X ∈ limSubring := fun n => by
  simp only [toPi, bond_natCast]
  rw [X.2 n, ← ZMod.natCast_mod]

/-- `Zhat ≃ lim ZMod (n!)`. -/
def zhatEquiv : Zhat ≃ limSubring where
  toFun X := ⟨toPi X, toPi_mem X⟩
  invFun x := ⟨fun n => (x.1 n).val, fun n => by
    have e : x.1 n = (((x.1 (n + 1)).val : ℕ) : ZMod (M n)) := by
      rw [← x.2 n]
      conv_lhs => rw [← ZMod.natCast_zmod_val (x.1 (n + 1))]
      exact bond_natCast _ _
    simp only
    rw [e, ZMod.val_natCast]⟩
  left_inv X := by
    apply Subtype.ext; funext n
    simpa [toPi] using Nat.mod_eq_of_lt (digit_lt X n)
  right_inv x := by
    apply Subtype.ext; funext n
    simp [toPi]

/-- **`Zhat` with the Coq operations `Wadd`, `Wmul` is ring-isomorphic to the inverse limit
  `lim ZMod (n!)`.** -/
def zhatRingEquiv : Zhat ≃+* limSubring :=
  { zhatEquiv with
    map_add' X Y := by
      apply Subtype.ext; funext n
      change ((((X.1 n + Y.1 n) % M n : ℕ)) : ZMod (M n)) = (X.1 n : ZMod (M n)) + Y.1 n
      rw [ZMod.natCast_mod]; push_cast; rfl
    map_mul' X Y := by
      apply Subtype.ext; funext n
      change ((((X.1 n * Y.1 n) % M n : ℕ)) : ZMod (M n)) = (X.1 n : ZMod (M n)) * Y.1 n
      rw [ZMod.natCast_mod]; push_cast; rfl }

theorem zhatRingEquiv_one : zhatRingEquiv 1 = 1 := by
  apply Subtype.ext; funext n
  change (((1 % M n : ℕ)) : ZMod (M n)) = 1
  rw [ZMod.natCast_mod]; simp

theorem zhatRingEquiv_zero : zhatRingEquiv 0 = 0 := by
  apply Subtype.ext; funext n
  change (((0 : ℕ)) : ZMod (M n)) = 0
  simp

/-- The diagonal `ℤ →+* lim ZMod (n!)`. -/
def diag : ℤ →+* limSubring :=
  (Pi.ringHom fun n => Int.castRingHom (ZMod (M n))).codRestrict limSubring
    (fun z n => by simp)

/-- `embW` is the diagonal restricted to `ℕ`. -/
theorem zhatRingEquiv_embW (z : ℕ) : zhatRingEquiv (embW z) = diag z := by
  apply Subtype.ext; funext n
  change (((z % M n : ℕ)) : ZMod (M n)) = ((z : ℤ) : ZMod (M n))
  rw [ZMod.natCast_mod]; simp

/-- Non-vacuity: `−1 ∈ lim ZMod (n!)` has digit `n! − 1` at every level, so it is a point
  of `Zhat` not in the image of `embW`. -/
theorem neg_one_digits (n : ℕ) : (zhatRingEquiv.symm (diag (-1))).1 n = M n - 1 := by
  change ((((-1 : ℤ)) : ZMod (M n))).val = M n - 1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (M_nonzero n)
  have key : ∀ m : ℕ, m = k.succ → ((-1 : ZMod m)).val = m - 1 := by
    rintro m rfl; simp [ZMod.val_neg_one]
  simpa using key _ hk

end TDLean.Spectral.ProfiniteInteger

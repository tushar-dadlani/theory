/-
  TDLean.Spectral.INFProduct

  ORACLE: spectral-theory/INFProduct.v

  WHAT IS PROVED. Lists of symbols `{I, N, F}` (`INFMonoid.Sym`) under the componentwise
  product `op_n` (truncated to the shorter list): `op_n` is commutative and associative with
  left identity `repeat I (length a)` (`op_n_comm`, `op_n_assoc`, `op_n_id_l`); the product
  sign `val_n l = ∏ val lᵢ` satisfies `val_n_cons`, is multiplicative for `op_n` on lists of
  equal length (`val_n_op`) and for concatenation (`val_n_app`), vanishes exactly when `F`
  occurs (`val_zero_iff`, `val_n_zero_iff`), and `val_n (map sym_of ks) = ∏ mu_pp kᵢ`
  (`val_n_mu`); `INF_many_observers` is the conjunction. All 10 results ported.

  MATHLIB IDENTIFICATIONS. `op_n = List.zipWith op` (`op_n_eq_zipWith`); `val_n l` is the
  list product `(l.map val).prod` (`val_n_eq_prod`), i.e. the monoid hom
  `FreeMonoid.lift val : FreeMonoid Sym →* ℤ` (`val_n_eq_lift`) — `val_n_app` is `map_mul`
  of that hom. `val` is `SignType.castHom` after `Sym ≃* SignType` (`INFMonoid.val_eq_symVal`).
  The Möbius reading the Rocq header claims, which `val_n_mu` states only as a product of
  `mu_pp` values, is `val_n_moebius`: for distinct primes `p₁, …, pₙ` and exponents
  `k₁, …, kₙ`, `val_n (map sym_of ks) = μ (∏ pᵢ^{kᵢ})` with mathlib's
  `ArithmeticFunction.moebius` (by `IsMultiplicative.map_mul_of_coprime`).

  FINDINGS. All true and correctly stated. `op_n` truncates to the shorter list, so the
  "n-fold monoid" is only a monoid on lists of a fixed length (the identity law `op_n_id_l`
  is stated with the matching length, as needed). Axioms: L1.
-/
import TDLean.Spectral.INFMonoid
import TDLean.Spectral.MobiusReciprocal
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace TDLean.Spectral.INFProduct

open TDLean.NumberTheory TDLean.Spectral.INFMonoid
open Sym3 (I N F)

/-! ## 1. the componentwise product -/

/-- ORACLE (definition): spectral-theory/INFProduct.v : op_n. -/
def op_n : List Sym → List Sym → List Sym
  | x :: a, y :: b => op x y :: op_n a b
  | _, _ => []

/-- `op_n` is `List.zipWith op`. -/
theorem op_n_eq_zipWith (a b : List Sym) : op_n a b = List.zipWith op a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih => cases b <;> simp [op_n, ih]

/-- ORACLE: spectral-theory/INFProduct.v : op_n_comm. -/
theorem op_n_comm (a b : List Sym) : op_n a b = op_n b a := by
  rw [op_n_eq_zipWith, op_n_eq_zipWith, List.zipWith_comm]
  congr 1; funext x y; exact op_comm y x

/-- ORACLE: spectral-theory/INFProduct.v : op_n_assoc. -/
theorem op_n_assoc (a b c : List Sym) : op_n (op_n a b) c = op_n a (op_n b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b => cases c with
      | nil => rfl
      | cons z c => simp only [op_n, op_assoc, ih]

/-- ORACLE: spectral-theory/INFProduct.v : op_n_id_l. -/
theorem op_n_id_l (a : List Sym) : op_n (List.replicate a.length I) a = a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.length_cons, List.replicate_succ, op_n, op_id_l, ih]

/-! ## 2. the product sign -/

/-- ORACLE (definition): spectral-theory/INFProduct.v : val_n. -/
def val_n (l : List Sym) : ℤ := (l.map val).foldr (· * ·) 1

/-- `val_n` is the list product of the signs. -/
theorem val_n_eq_prod (l : List Sym) : val_n l = (l.map val).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [val_n, List.map_cons, List.foldr_cons, List.prod_cons] at ih ⊢
    rw [ih]

/-- `val_n` is the monoid hom `FreeMonoid Sym →* ℤ` induced by `val`. -/
theorem val_n_eq_lift (l : List Sym) : val_n l = FreeMonoid.lift val (FreeMonoid.ofList l) := by
  rw [val_n_eq_prod, FreeMonoid.lift_ofList]

/-- ORACLE: spectral-theory/INFProduct.v : val_n_cons. -/
theorem val_n_cons (x : Sym) (l : List Sym) : val_n (x :: l) = val x * val_n l := rfl

/-- ORACLE: spectral-theory/INFProduct.v : val_n_op. -/
theorem val_n_op (a b : List Sym) (h : a.length = b.length) :
    val_n (op_n a b) = val_n a * val_n b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x a ih => cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons, add_left_inj] at h
      rw [op_n, val_n_cons, val_n_cons, val_n_cons, val_hom, ih b h]; ring

/-- ORACLE: spectral-theory/INFProduct.v : val_n_app. -/
theorem val_n_app (a b : List Sym) : val_n (a ++ b) = val_n a * val_n b := by
  simp only [val_n_eq_prod, List.map_append, List.prod_append]

/-! ## 3. the veto -/

/-- ORACLE: spectral-theory/INFProduct.v : val_zero_iff. -/
theorem val_zero_iff (x : Sym) : val x = 0 ↔ x = F := by
  cases x <;> simp [val]

/-- ORACLE: spectral-theory/INFProduct.v : val_n_zero_iff. -/
theorem val_n_zero_iff (l : List Sym) : val_n l = 0 ↔ F ∈ l := by
  induction l with
  | nil => simp [val_n]
  | cons x l ih =>
    rw [val_n_cons, mul_eq_zero, val_zero_iff, ih, List.mem_cons, eq_comm]

/-! ## 4. the Möbius bridge -/

/-- ORACLE: spectral-theory/INFProduct.v : val_n_mu. -/
theorem val_n_mu (ks : List ℕ) :
    val_n (ks.map sym_of) = (ks.map MobiusReciprocal.mu_pp).foldr (· * ·) 1 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, List.foldr_cons, val_n_cons, ih, sym_of_mu]

theorem coprime_zipWith_prod (p : ℕ) (hpp : p.Prime) (ps ks : List ℕ)
    (hp : ∀ q ∈ ps, q.Prime) (hn : p ∉ ps) :
    Nat.Coprime p (List.zipWith (· ^ ·) ps ks).prod := by
  induction ps generalizing ks with
  | nil => simp
  | cons q ps ih =>
    cases ks with
    | nil => simp
    | cons j ks =>
      rw [List.zipWith_cons_cons, List.prod_cons]
      have hne : p ≠ q := fun h => hn (h ▸ List.mem_cons_self ..)
      refine Nat.Coprime.mul_right (Nat.Coprime.pow_right _
        ((Nat.coprime_primes hpp (hp q (List.mem_cons_self ..))).2 hne)) ?_
      exact ih ks (fun r hr => hp r (List.mem_cons_of_mem _ hr))
        (fun h => hn (List.mem_cons_of_mem _ h))

/-- For distinct primes `ps` and exponents `ks`: `val_n (map sym_of ks) = μ (∏ pᵢ^{kᵢ})`. -/
theorem val_n_moebius (ps ks : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hlen : ps.length = ks.length) :
    val_n (ks.map sym_of) = ArithmeticFunction.moebius (List.zipWith (· ^ ·) ps ks).prod := by
  induction ps generalizing ks with
  | nil =>
    cases ks with
    | nil => simp [val_n]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.length_cons, add_left_inj] at hlen
      have hpp := hp p (List.mem_cons_self ..)
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, val_n_cons, ih ks (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        hnd.2 hlen, List.zipWith_cons_cons, List.prod_cons,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime, sym_of_moebius hpp]
      exact Nat.Coprime.pow_left _ (coprime_zipWith_prod p hpp ps ks
        (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hnd.1)

/-! ## master theorem -/

/-- ORACLE: spectral-theory/INFProduct.v : INF_many_observers. -/
theorem INF_many_observers :
    (∀ a b, op_n a b = op_n b a)
    ∧ (∀ a b c, op_n (op_n a b) c = op_n a (op_n b c))
    ∧ (∀ a : List Sym, op_n (List.replicate a.length I) a = a)
    ∧ (∀ a b : List Sym, a.length = b.length → val_n (op_n a b) = val_n a * val_n b)
    ∧ (∀ a b, val_n (a ++ b) = val_n a * val_n b)
    ∧ (∀ l, val_n l = 0 ↔ F ∈ l)
    ∧ (∀ ks : List ℕ, val_n (ks.map sym_of) = (ks.map MobiusReciprocal.mu_pp).foldr (· * ·) 1) :=
  ⟨op_n_comm, op_n_assoc, op_n_id_l, val_n_op, val_n_app, val_n_zero_iff, val_n_mu⟩

end TDLean.Spectral.INFProduct

/-
  TDLean.Spectral.ProductFormula

  ORACLE: spectral-theory/ProductFormula.v

  What is proved. Over a finite list `L` of "places" and ℤ-valued valuation vectors
  `f g : Idx → ℤ`, with `deg L f = Σ_{i ∈ L} f i` (transcribed as the Coq `fold_right`):

    * `deg_gcd_lcm`   : `deg (min f g) + deg (max f g) = deg f + deg g`;
    * `deg_reflection`: `deg (n − f) = deg n − deg f` for `n : Idx → ℕ`;
    * `deg_reflection_involutive`;
    * `product_formula`: the conjunction of the three.

  All three are linearity of a finite sum plus the pointwise identities
  `min a b + max a b = a + b` and `n − (n − a) = a`.

  Mathlib identifications.
    * `deg_eq_sum_map`: `deg L f = (L.map f).sum`.
    * `GVec` with `gmeet`/`gjoin` is the lattice `Idx → ℤ` with `⊓`/`⊔` (`gmeet_eq_inf`,
      `gjoin_eq_sup`), so `deg_gcd_lcm` is an instance of `min_add_max` summed.
    * `factorization_gcd_eq_gmeet` / `factorization_lcm_eq_gjoin`: for `a b ≠ 0`, the
      valuation vectors of `Nat.gcd a b` / `Nat.lcm a b` are `gmeet` / `gjoin` of those of
      `a`, `b` (mathlib's `Nat.factorization_gcd`, `Nat.factorization_lcm`). Hence
      `deg_gcd_lcm_nat`: the valuation form of `gcd a b * lcm a b = a * b`.

  Findings. The name is misleading: this is NOT the adelic product formula
  `∏_v |x|_v = 1` for `x ∈ ℚˣ` (that is `padicNorm` × `|·|`); it is the valuation form of
  `gcd · lcm = a · b`, as the Coq header itself says. All statements are true and say what
  they claim; nothing is vacuous.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace TDLean.Spectral.ProductFormula

variable {Idx : Type*}

/-- Valuation vectors. -/
abbrev GVec (Idx : Type*) := Idx → ℤ

/-- Pointwise min (the gcd). -/
def gmeet (f g : GVec Idx) : GVec Idx := fun i => min (f i) (g i)

/-- Pointwise max (the lcm). -/
def gjoin (f g : GVec Idx) : GVec Idx := fun i => max (f i) (g i)

/-- Complement `i ↦ nv i − f i`. -/
def GrefP (nv : Idx → ℕ) (f : GVec Idx) : GVec Idx := fun i => (nv i : ℤ) - f i

/-- Total valuation over a finite list of places, as the Coq `fold_right`. -/
def deg (L : List Idx) (f : GVec Idx) : ℤ := L.foldr (fun i acc => f i + acc) 0

theorem deg_eq_sum_map (L : List Idx) (f : GVec Idx) : deg L f = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [deg, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]

theorem gmeet_eq_inf (f g : GVec Idx) : gmeet f g = f ⊓ g := rfl
theorem gjoin_eq_sup (f g : GVec Idx) : gjoin f g = f ⊔ g := rfl

/-- ORACLE: spectral-theory/ProductFormula.v : deg_gcd_lcm.
  `deg (min f g) + deg (max f g) = deg f + deg g`. -/
theorem deg_gcd_lcm (L : List Idx) (f g : GVec Idx) :
    deg L (gmeet f g) + deg L (gjoin f g) = deg L f + deg L g := by
  induction L with
  | nil => simp [deg]
  | cons i L ih =>
    simp only [deg, List.foldr_cons] at ih ⊢
    have := min_add_max (f i) (g i)
    simp only [gmeet, gjoin] at ih ⊢
    omega

/-- ORACLE: spectral-theory/ProductFormula.v : deg_reflection. -/
theorem deg_reflection (L : List Idx) (nv : Idx → ℕ) (f : GVec Idx) :
    deg L (GrefP nv f) = deg L (fun i => (nv i : ℤ)) - deg L f := by
  induction L with
  | nil => simp [deg]
  | cons i L ih =>
    simp only [deg, List.foldr_cons, GrefP] at ih ⊢
    omega

/-- ORACLE: spectral-theory/ProductFormula.v : deg_reflection_involutive. -/
theorem deg_reflection_involutive (L : List Idx) (nv : Idx → ℕ) (f : GVec Idx) :
    deg L (GrefP nv (GrefP nv f)) = deg L f := by
  have : GrefP nv (GrefP nv f) = f := by funext i; simp [GrefP]
  rw [this]

/-- ORACLE: spectral-theory/ProductFormula.v : product_formula.
  Conjunction of the three results above (valuation form of `gcd · lcm = a · b`; not the
  adelic product formula). -/
theorem product_formula :
    (∀ (L : List Idx) (f g : GVec Idx),
        deg L (gmeet f g) + deg L (gjoin f g) = deg L f + deg L g) ∧
    (∀ (L : List Idx) (nv : Idx → ℕ) (f : GVec Idx),
        deg L (GrefP nv f) = deg L (fun i => (nv i : ℤ)) - deg L f) ∧
    (∀ (L : List Idx) (nv : Idx → ℕ) (f : GVec Idx),
        deg L (GrefP nv (GrefP nv f)) = deg L f) :=
  ⟨deg_gcd_lcm, deg_reflection, deg_reflection_involutive⟩

/-! ### Identification with prime factorizations -/

/-- The ℤ-valued valuation vector of a natural number. -/
def val (a : ℕ) : GVec ℕ := fun p => (a.factorization p : ℤ)

/-- The valuation vector of `gcd a b` is the pointwise min (`Nat.factorization_gcd`). -/
theorem factorization_gcd_eq_gmeet {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    val (Nat.gcd a b) = gmeet (val a) (val b) := by
  funext p
  simp [val, gmeet, Nat.factorization_gcd ha hb, Finsupp.inf_apply]
  omega

/-- The valuation vector of `lcm a b` is the pointwise max (`Nat.factorization_lcm`). -/
theorem factorization_lcm_eq_gjoin {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    val (Nat.lcm a b) = gjoin (val a) (val b) := by
  funext p
  simp [val, gjoin, Nat.factorization_lcm ha hb, Finsupp.sup_apply]
  omega

/-- `deg_gcd_lcm` specialised to genuine natural numbers: over any list of primes,
  `v(gcd a b) + v(lcm a b) = v(a) + v(b)` — the valuation form of `Nat.gcd_mul_lcm`. -/
theorem deg_gcd_lcm_nat (L : List ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    deg L (val (Nat.gcd a b)) + deg L (val (Nat.lcm a b)) = deg L (val a) + deg L (val b) := by
  rw [factorization_gcd_eq_gmeet ha hb, factorization_lcm_eq_gjoin ha hb]
  exact deg_gcd_lcm L _ _

/-- Non-vacuity: the valuation vectors `(2,1)` and `(1,2)` (those of `12` and `18` at the
  places `2, 3`) have `deg (min) = 2` and `deg (max) = 4`, summing to `3 + 3`. -/
theorem product_formula_nonvacuous :
    deg [0, 1] (gmeet (fun i => if i = 0 then 2 else 1) (fun i => if i = 0 then 1 else 2)) = 2 ∧
    deg [0, 1] (gjoin (fun i => if i = 0 then 2 else 1) (fun i => if i = 0 then 1 else 2)) = 4 := by
  decide

end TDLean.Spectral.ProductFormula

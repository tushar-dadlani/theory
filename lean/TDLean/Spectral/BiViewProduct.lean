/-
  TDLean.Spectral.BiViewProduct

  ORACLE: spectral-theory/BiViewProduct.v

  What is proved. For an arbitrary index type `Idx`, the componentwise lift of BiView's floor
  adjunction `ℤ ⇄ ℚ` is a Galois connection between `Idx → ℤ` and `Idx → ℚ` (pointwise
  order), both maps are monotone, `gammaP ∘ alphaP = id`; componentwise `min`/`max` are the
  greatest lower / least upper bound of the pointwise order; and for `0 < nv i` the density
  intertwines the two reflections componentwise.

  mathlib identifications.
  * `gle`, `lle` are the `Pi` order `≤` (`gle_iff_le`, `lle_iff_le`); `gmeet = ⊓`,
    `gjoin = ⊔` in the `Pi` lattice (`gmeet_eq_inf`, `gjoin_eq_sup`).
  * `galoisConnectionP : GaloisConnection alphaP gammaP`, bundled with its retract as
    `galoisCoinsertionP : GaloisCoinsertion alphaP gammaP`.
  * The "divisibility lattice" reading: for nonzero naturals, `Nat.factorization` turns `∣`
    into `≤`, `gcd` into `⊓` and `lcm` into `⊔` (`factorization_dvd_iff`,
    `factorization_gcd_eq_gmeet`, `factorization_lcm_eq_gjoin`).

  Findings.
  * The header's "`gle` IS the divisibility order" is true only for the exponent vectors of
    positive integers (finitely supported, `≥ 0`, indexed by primes). For general
    `Idx → ℤ` it is the order of the free abelian group (divisibility of positive
    rationals / fractional ideals). The honest version is proved via `Nat.factorization`.
  * Nothing uses primes: `Idx` is any type, and no finiteness is used.
  * `shared_reflection_product` needs `0 < nv i` exactly at the index `i` considered (as in
    BiView, it fails at `nv i = 0`); the Coq hypothesis asks for all indices.
  No `Admitted`. All 14 Coq results have counterparts below.
-/
import TDLean.Spectral.BiView
import Mathlib.Order.Lattice
import Mathlib.Data.Nat.Factorization.Basic

namespace TDLean.Spectral.BiViewProduct

open TDLean.Spectral.BiView

variable {Idx : Type*}

/-- Global valuation vectors. -/
abbrev GVec (Idx : Type*) := Idx → ℤ
/-- Local coordinate vectors. -/
abbrev LVec (Idx : Type*) := Idx → ℚ

/-- Componentwise order on global vectors. -/
def gle (f g : GVec Idx) : Prop := ∀ i, f i ≤ g i
/-- Componentwise order on local vectors. -/
def lle (f g : LVec Idx) : Prop := ∀ i, f i ≤ g i

theorem gle_iff_le (f g : GVec Idx) : gle f g ↔ f ≤ g := Iff.rfl
theorem lle_iff_le (f g : LVec Idx) : lle f g ↔ f ≤ g := Iff.rfl

/-- Componentwise cast. -/
def alphaP (f : GVec Idx) : LVec Idx := fun i => alpha (f i)
/-- Componentwise floor. -/
def gammaP (g : LVec Idx) : GVec Idx := fun i => gamma (g i)

/-- ORACLE: spectral-theory/BiViewProduct.v : galois_product. -/
theorem galois_product (f : GVec Idx) (g : LVec Idx) :
    gle f (gammaP g) ↔ lle (alphaP f) g :=
  forall_congr' fun i => galois_connection (f i) (g i)

/-- The bundled product Galois connection. -/
theorem galoisConnectionP : GaloisConnection (alphaP (Idx := Idx)) gammaP :=
  fun f g => (galois_product f g).symm

/-- ORACLE: spectral-theory/BiViewProduct.v : alphaP_monotone. -/
theorem alphaP_monotone {f f' : GVec Idx} (h : gle f f') : lle (alphaP f) (alphaP f') :=
  fun i => alpha_monotone (h i)

/-- ORACLE: spectral-theory/BiViewProduct.v : gammaP_monotone. -/
theorem gammaP_monotone {g g' : LVec Idx} (h : lle g g') : gle (gammaP g) (gammaP g') :=
  fun i => gamma_monotone (h i)

/-- ORACLE: spectral-theory/BiViewProduct.v : gammaP_alphaP. -/
theorem gammaP_alphaP (f : GVec Idx) (i : Idx) : gammaP (alphaP f) i = f i := gamma_alpha _

/-- The product connection with its retract, bundled. -/
def galoisCoinsertionP : GaloisCoinsertion (alphaP (Idx := Idx)) gammaP :=
  galoisConnectionP.toGaloisCoinsertion fun f i => (gammaP_alphaP f i).le

/-- ORACLE: spectral-theory/BiViewProduct.v : gle_refl. -/
theorem gle_refl (f : GVec Idx) : gle f f := fun _ => le_rfl

/-- ORACLE: spectral-theory/BiViewProduct.v : gle_trans. -/
theorem gle_trans {f g h : GVec Idx} (h1 : gle f g) (h2 : gle g h) : gle f h :=
  fun i => (h1 i).trans (h2 i)

/-- Componentwise minimum. -/
def gmeet (f g : GVec Idx) : GVec Idx := fun i => min (f i) (g i)
/-- Componentwise maximum. -/
def gjoin (f g : GVec Idx) : GVec Idx := fun i => max (f i) (g i)

theorem gmeet_eq_inf (f g : GVec Idx) : gmeet f g = f ⊓ g := rfl
theorem gjoin_eq_sup (f g : GVec Idx) : gjoin f g = f ⊔ g := rfl

/-- ORACLE: spectral-theory/BiViewProduct.v : gmeet_le_l. -/
theorem gmeet_le_l (f g : GVec Idx) : gle (gmeet f g) f := fun _ => min_le_left _ _

/-- ORACLE: spectral-theory/BiViewProduct.v : gmeet_le_r. -/
theorem gmeet_le_r (f g : GVec Idx) : gle (gmeet f g) g := fun _ => min_le_right _ _

/-- ORACLE: spectral-theory/BiViewProduct.v : gmeet_glb. -/
theorem gmeet_glb {f g h : GVec Idx} (hf : gle h f) (hg : gle h g) : gle h (gmeet f g) :=
  fun i => le_min (hf i) (hg i)

/-- ORACLE: spectral-theory/BiViewProduct.v : gjoin_le_l. -/
theorem gjoin_le_l (f g : GVec Idx) : gle f (gjoin f g) := fun _ => le_max_left _ _

/-- ORACLE: spectral-theory/BiViewProduct.v : gjoin_le_r. -/
theorem gjoin_le_r (f g : GVec Idx) : gle g (gjoin f g) := fun _ => le_max_right _ _

/-- ORACLE: spectral-theory/BiViewProduct.v : gjoin_lub. -/
theorem gjoin_lub {f g h : GVec Idx} (hf : gle f h) (hg : gle g h) : gle (gjoin f g) h :=
  fun i => max_le (hf i) (hg i)

/-- Componentwise local reflection. -/
def LrefP (q : LVec Idx) : LVec Idx := fun i => Lref (q i)
/-- Componentwise global reflection. -/
def GrefP (nv : Idx → ℕ) (f : GVec Idx) : GVec Idx := fun i => Gref (nv i) (f i)
/-- Componentwise density. -/
def densP (nv : Idx → ℕ) (f : GVec Idx) : LVec Idx := fun i => dens (nv i) (f i)

/-- ORACLE: spectral-theory/BiViewProduct.v : shared_reflection_product.
Only `0 < nv i` at the index considered is needed. -/
theorem shared_reflection_product (nv : Idx → ℕ) (f : GVec Idx) (i : Idx) (hi : 0 < nv i) :
    densP nv (GrefP nv f) i = LrefP (densP nv f) i :=
  shared_reflection hi (f i)

/-- ORACLE: spectral-theory/BiViewProduct.v : biview_product. -/
theorem biview_product :
    (∀ (f : GVec Idx) g, gle f (gammaP g) ↔ lle (alphaP f) g)
    ∧ (∀ f f' : GVec Idx, gle f f' → lle (alphaP f) (alphaP f'))
    ∧ (∀ g g' : LVec Idx, lle g g' → gle (gammaP g) (gammaP g'))
    ∧ (∀ (f : GVec Idx) i, gammaP (alphaP f) i = f i)
    ∧ (∀ f g h : GVec Idx, gle h f → gle h g → gle h (gmeet f g))
    ∧ (∀ f g h : GVec Idx, gle f h → gle g h → gle (gjoin f g) h)
    ∧ (∀ (nv : Idx → ℕ) (f : GVec Idx), (∀ i, 0 < nv i) →
        ∀ i, densP nv (GrefP nv f) i = LrefP (densP nv f) i) :=
  ⟨galois_product, fun _ _ => alphaP_monotone, fun _ _ => gammaP_monotone, gammaP_alphaP,
    fun _ _ _ => gmeet_glb, fun _ _ _ => gjoin_lub,
    fun nv f h i => shared_reflection_product nv f i (h i)⟩

/-! ### The divisibility reading, honestly (exponent vectors of positive integers) -/

/-- The exponent vector of a natural number, as a `GVec ℕ`. -/
def expVec (n : ℕ) : GVec ℕ := fun p => (n.factorization p : ℤ)

/-- For nonzero `a, b`: `a ∣ b` iff the exponent vectors are `gle`-ordered. -/
theorem factorization_dvd_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ↔ gle (expVec a) (expVec b) := by
  rw [← Nat.factorization_le_iff_dvd ha hb, Finsupp.le_def]
  simp [gle, expVec]

/-- `gcd` is `gmeet` on exponent vectors. -/
theorem factorization_gcd_eq_gmeet {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    expVec (Nat.gcd a b) = gmeet (expVec a) (expVec b) := by
  funext p
  simp [expVec, gmeet, Nat.factorization_gcd ha hb, Nat.cast_min]

/-- `lcm` is `gjoin` on exponent vectors. -/
theorem factorization_lcm_eq_gjoin {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    expVec (Nat.lcm a b) = gjoin (expVec a) (expVec b) := by
  funext p
  simp [expVec, gjoin, Nat.factorization_lcm ha hb, Nat.cast_max]

/-- Exponent vectors are nonnegative, so `gle` on all of `ℤ`-vectors is strictly larger than
divisibility: `-1` (constant) is below `0` but is no exponent vector. -/
theorem gle_not_only_divisibility : ¬ ∃ n : ℕ, expVec n = fun _ => (-1 : ℤ) := by
  rintro ⟨n, hn⟩
  have := congrFun hn 2
  simp [expVec] at this

end TDLean.Spectral.BiViewProduct

/-
  TDLean.Spectral.ZmodMultMonoid

  ORACLE: spectral-theory/ZmodMultMonoid.v

  WHAT IS PROVED. For a prime `p`, on the Rocq carriers `Rp = {x : ℕ // (x <? p) = true}`
  (residues, multiplication `rmul x y = x y mod p`) and
  `Up = {x : ℕ // is_unit_b x = true}`, `is_unit_b x = (0 <? x) && (x <? p)` (nonzero
  residues, multiplication `umul`), the map `phi : Rp → WithZero Up` (`0 ↦ 0`, `x ↦ ↑x`) is a
  bijection with inverse `psi` carrying `rmul` to the multiplication of the zero-adjunction
  (`zmod_prime_iso`). All twenty-one Rocq results are ported with their names, including the
  bookkeeping lemmas (`sig_eq_bool`, `Up_eq`, `unit_bounds`, `phi_eq_elt`, …). Rocq's
  `Adj Up` with `aop Up umul` is mathlib's `WithZero Up` with the `Mul` induced by `umul`
  (`MonoidAlgebraZero`); Rocq's `prime (Z.of_nat p)` is `Nat.Prime p` (`ZmodPStar`), taken
  here as `[Fact p.Prime]` since it is needed to define `umul`.

  MATHLIB IDENTIFICATIONS.
  * `rpEquiv : Rp p ≃* ZMod p` (`x ↦ (x : ZMod p)`), `upEquiv : Up p ≃* (ZMod p)ˣ`, and
    `wzEquiv : WithZero (Up p) ≃* WithZero (ZMod p)ˣ` induced by `upEquiv`.
  * `phiEquiv : Rp p ≃* WithZero (Up p)` bundles `zmod_prime_iso`, and
    `phiEquiv_eq_zmodPrimeEquiv`: `phiEquiv ≫ wzEquiv = rpEquiv ≫ zmodPrimeEquiv.symm`, so the
    Rocq iso is mathlib's `WithZero.withZeroUnitsEquiv` for the field `ZMod p` (the B6 brick
    `TDLean.MonoidAlgebra.zmodPrimeEquiv`) read through the carrier bridges.
  * `card_Up : Fintype.card (Up p) = p - 1` (`ZMod.card_units`).

  FINDINGS. All true as stated, none vacuous. `p_ge2`, `Rp_eq`, `rmul_ltb`, `psi_zero`,
  `psi_unit` and `phi_unit'` do not need primality (only `0 < p` or nothing); primality enters
  only in `umul_unit` (a product of nonzero residues is nonzero), as the Rocq header says.
  Boolean UIP (`sig_eq_bool`) is proof irrelevance in Lean. Lean: `[propext,
  Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.MonoidAlgebraZero
import TDLean.MonoidAlgebra.ZMod.PrimeIsWithZero

namespace TDLean.Spectral.ZmodMultMonoid

open TDLean.Spectral.ZmodPStar

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : sig_eq_bool. -/
theorem sig_eq_bool (P : ℕ → Bool) (a b : ℕ) (pa : P a = true) (pb : P b = true) (h : a = b) :
    (⟨a, pa⟩ : {x // P x = true}) = ⟨b, pb⟩ := by
  subst h; rfl

section ZmodPrime

set_option linter.unusedSectionVars false

variable (p : ℕ) [hp : Fact p.Prime]

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : p_ge2. -/
theorem p_ge2 : 2 ≤ p := hp.out.two_le

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : is_unit_b. -/
def is_unit_b (x : ℕ) : Bool := decide (0 < x) && decide (x < p)

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : Up. -/
def Up : Type := {x : ℕ // is_unit_b p x = true}

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : Rp. -/
def Rp : Type := {x : ℕ // decide (x < p) = true}

variable {p}

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : Up_eq. -/
theorem Up_eq (u v : Up p) (h : u.1 = v.1) : u = v := Subtype.ext h

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : Rp_eq. -/
theorem Rp_eq (u v : Rp p) (h : u.1 = v.1) : u = v := Subtype.ext h

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : AElt_cong. -/
theorem AElt_cong (u v : Up p) (h : u.1 = v.1) : (u : WithZero (Up p)) = v := by
  rw [Up_eq u v h]

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : unit_bounds. -/
theorem unit_bounds (a : ℕ) (h : is_unit_b p a = true) : 1 ≤ a ∧ a ≤ p - 1 := by
  simp only [is_unit_b, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : unit_of_bounds. -/
theorem unit_of_bounds (a : ℕ) (h : 1 ≤ a ∧ a ≤ p - 1) : is_unit_b p a = true := by
  have := p_ge2 p
  simp only [is_unit_b, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : unit_ndiv. -/
theorem unit_ndiv (a : ℕ) (h : is_unit_b p a = true) : ¬ p ∣ a :=
  unit_not_div p a (unit_bounds a h).1 (unit_bounds a h).2

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : umul_unit. The place where primality enters. -/
theorem umul_unit (u v : Up p) : is_unit_b p (u.1 * v.1 % p) = true :=
  unit_of_bounds _ (mulmod_in_units p _ _ hp.out (unit_ndiv _ u.2) (unit_ndiv _ v.2))

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : umul. -/
def umul (u v : Up p) : Up p := ⟨u.1 * v.1 % p, umul_unit u v⟩

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : rmul_ltb. -/
theorem rmul_ltb (x y : Rp p) : decide (x.1 * y.1 % p < p) = true :=
  decide_eq_true (Nat.mod_lt _ hp.out.pos)

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : rmul. -/
def rmul (x y : Rp p) : Rp p := ⟨x.1 * y.1 % p, rmul_ltb x y⟩

instance : Mul (Up p) := ⟨umul⟩
instance : Mul (Rp p) := ⟨rmul⟩

theorem Up_mul_val (u v : Up p) : (u * v).1 = u.1 * v.1 % p := rfl
theorem Rp_mul_val (x y : Rp p) : (x * y).1 = x.1 * y.1 % p := rfl

theorem Rp_lt (r : Rp p) : r.1 < p := of_decide_eq_true r.2

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : phi_unit'. -/
theorem phi_unit' (r : Rp p) (hne : r.1 ≠ 0) : is_unit_b p r.1 = true :=
  unit_of_bounds _ ⟨Nat.one_le_iff_ne_zero.mpr hne, by have := Rp_lt r; omega⟩

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : phi. -/
def phi (r : Rp p) : WithZero (Up p) :=
  if h : r.1 = 0 then 0 else WithZero.coe (α := Up p) ⟨r.1, phi_unit' r h⟩

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : psi_zero. -/
theorem psi_zero : decide (0 < p) = true := decide_eq_true hp.out.pos

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : psi_unit. -/
theorem psi_unit (u : Up p) : decide (u.1 < p) = true := by
  have := unit_bounds _ u.2; have := p_ge2 p; exact decide_eq_true (by omega)

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : psi. -/
def psi : WithZero (Up p) → Rp p :=
  WithZero.recZeroCoe ⟨0, psi_zero⟩ fun u => ⟨u.1, psi_unit u⟩

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : phi_eq_zero. -/
theorem phi_eq_zero (r : Rp p) (h : r.1 = 0) : phi r = 0 := by simp [phi, h]

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : phi_eq_elt. -/
theorem phi_eq_elt (r : Rp p) (h : is_unit_b p r.1 = true) (hne : r.1 ≠ 0) :
    phi r = WithZero.coe (α := Up p) ⟨r.1, h⟩ := by
  simp [phi, hne]

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : psi_phi. -/
theorem psi_phi (r : Rp p) : psi (phi r) = r := by
  by_cases h : r.1 = 0
  · rw [phi_eq_zero r h]; exact Rp_eq _ _ h.symm
  · rw [phi_eq_elt r (phi_unit' r h) h]; rfl

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : phi_psi. -/
theorem phi_psi (a : WithZero (Up p)) : phi (psi a) = a := by
  induction a using WithZero.recZeroCoe with
  | zero => exact phi_eq_zero _ rfl
  | coe u =>
    have hne : u.1 ≠ 0 := by have := unit_bounds _ u.2; omega
    exact (phi_eq_elt (psi (u : WithZero (Up p))) u.2 hne).trans (AElt_cong _ _ rfl)

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : phi_bijective. -/
theorem phi_bijective : Function.Bijective (phi (p := p)) :=
  Function.bijective_iff_has_inverse.mpr ⟨psi, psi_phi, phi_psi⟩

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : aop_zr. -/
theorem aop_zr (i : WithZero (Up p)) : i * 0 = 0 := mul_zero i

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : phi_hom. -/
theorem phi_hom (x y : Rp p) : phi (rmul x y) = phi x * phi y := by
  by_cases hx : x.1 = 0
  · rw [phi_eq_zero x hx, zero_mul]; apply phi_eq_zero
    change x.1 * y.1 % p = 0; rw [hx, zero_mul, Nat.zero_mod]
  by_cases hy : y.1 = 0
  · rw [phi_eq_zero y hy, mul_zero]; apply phi_eq_zero
    change x.1 * y.1 % p = 0; rw [hy, mul_zero, Nat.zero_mod]
  have hux := phi_unit' x hx
  have huy := phi_unit' y hy
  have habu : is_unit_b p (rmul x y).1 := umul_unit ⟨x.1, hux⟩ ⟨y.1, huy⟩
  have habn : (rmul x y).1 ≠ 0 := by have := unit_bounds _ habu; omega
  rw [phi_eq_elt x hux hx, phi_eq_elt y huy hy, phi_eq_elt _ habu habn, ← WithZero.coe_mul]
  exact AElt_cong _ _ rfl

/-- ORACLE: spectral-theory/ZmodMultMonoid.v : zmod_prime_iso. -/
theorem zmod_prime_iso :
    Function.Bijective (phi (p := p)) ∧ ∀ x y : Rp p, phi (rmul x y) = phi x * phi y :=
  ⟨phi_bijective, phi_hom⟩

/-! ## Bundled forms and the identification with `withZeroUnitsEquiv` -/

/-- `zmod_prime_iso` as a multiplicative equivalence. -/
def phiEquiv : Rp p ≃* WithZero (Up p) where
  toFun := phi
  invFun := psi
  left_inv := psi_phi
  right_inv := phi_psi
  map_mul' := phi_hom

/-- The residue carrier is `ZMod p`. -/
def rpEquiv : Rp p ≃* ZMod p where
  toFun r := (r.1 : ZMod p)
  invFun z := ⟨z.val, decide_eq_true (ZMod.val_lt z)⟩
  left_inv r := Rp_eq _ _ (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Rp_lt r)])
  right_inv z := by simp
  map_mul' x y := by simp [Rp_mul_val]

theorem rpEquiv_apply (r : Rp p) : rpEquiv r = (r.1 : ZMod p) := rfl

theorem Up_cast_ne_zero (u : Up p) : (u.1 : ZMod p) ≠ 0 := natCast_ne_zero (unit_ndiv _ u.2)

/-- The unit carrier is `(ZMod p)ˣ`. -/
def upEquiv : Up p ≃* (ZMod p)ˣ where
  toFun u := Units.mk0 (u.1 : ZMod p) (Up_cast_ne_zero u)
  invFun v := ⟨(v : ZMod p).val, unit_of_bounds _ (by
    have h1 : (v : ZMod p).val ≠ 0 := by rw [Ne, ZMod.val_eq_zero]; exact v.ne_zero
    have h2 := ZMod.val_lt (v : ZMod p)
    omega)⟩
  left_inv u := Up_eq _ _ (by
    have := unit_bounds _ u.2
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (show u.1 < p by omega)])
  right_inv v := Units.ext (by simp)
  map_mul' u v := Units.ext (by simp [Up_mul_val])

theorem upEquiv_val (u : Up p) : ((upEquiv u : (ZMod p)ˣ) : ZMod p) = (u.1 : ZMod p) := rfl

/-- The map on zero-adjunctions induced by `upEquiv`. -/
def wzEquiv : WithZero (Up p) ≃* WithZero (ZMod p)ˣ where
  toFun := WithZero.recZeroCoe 0 fun u => ((upEquiv u : (ZMod p)ˣ) : WithZero (ZMod p)ˣ)
  invFun := WithZero.recZeroCoe 0 fun v => ((upEquiv.symm v : Up p) : WithZero (Up p))
  left_inv a := by induction a using WithZero.recZeroCoe <;> simp
  right_inv a := by induction a using WithZero.recZeroCoe <;> simp
  map_mul' a b := by
    induction a using WithZero.recZeroCoe <;> induction b using WithZero.recZeroCoe <;>
      simp [← WithZero.coe_mul]

/-- The Rocq isomorphism is mathlib's `withZeroUnitsEquiv` (`zmodPrimeEquiv`, brick B6), read
through the carrier bridges `rpEquiv`, `wzEquiv`. -/
theorem phiEquiv_eq_zmodPrimeEquiv :
    phiEquiv.trans wzEquiv = rpEquiv.trans (TDLean.MonoidAlgebra.zmodPrimeEquiv p).symm := by
  ext r : 1
  apply (TDLean.MonoidAlgebra.zmodPrimeEquiv p).injective
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, rpEquiv_apply]
  by_cases h : r.1 = 0
  · rw [show phiEquiv r = phi r from rfl, phi_eq_zero r h, h]
    simp [wzEquiv, TDLean.MonoidAlgebra.zmodPrimeEquiv, WithZero.withZeroUnitsEquiv]
  · rw [show phiEquiv r = phi r from rfl, phi_eq_elt r (phi_unit' r h) h]
    simp [wzEquiv, TDLean.MonoidAlgebra.zmodPrimeEquiv, WithZero.withZeroUnitsEquiv,
      upEquiv_val]

instance : Fintype (Up p) := Fintype.ofEquiv _ upEquiv.toEquiv.symm

/-- `|Up| = p − 1`. -/
theorem card_Up : Fintype.card (Up p) = p - 1 := by
  rw [Fintype.card_congr upEquiv.toEquiv, ZMod.card_units]

end ZmodPrime

end TDLean.Spectral.ZmodMultMonoid

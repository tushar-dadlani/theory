/-
  TDLean.Spectral.ZmodUnitsCyclic

  ORACLE: spectral-theory/ZmodUnitsCyclic.v

  WHAT IS PROVED. For a prime `p` and a primitive root `g` (`1 ≤ g ≤ p − 1`,
  `ord p g = p − 1`), the discrete exponential `expg k = g^k mod p` (`ZmodOrder.pw`) satisfies
  the four isomorphism properties: `expg ((i + j) mod (p−1)) = expg i · expg j mod p`
  (`expg_hom`), `1 ≤ expg i ≤ p − 1` (`expg_unit`), injective on `[0, p−2]` (`expg_inj`),
  onto `[1, p−1]` (`expg_surj`); bundled as `units_cyclic_iso_g`, and with wave 4's
  primitive root `PrimitiveRoot.units_cyclic` as `zmod_units_cyclic`. All 9 Rocq results
  (`p_ge2`, `g_pow_ord`, `pw_mod`, the four properties, the two masters) are ported.

  MATHLIB IDENTIFICATIONS.
  * The four properties ARE a group isomorphism: `expgEquiv : Multiplicative (ZMod (p − 1))
    ≃* (ZMod p)ˣ`, `ofAdd i ↦ g^i`, with `expgEquiv_val`: the residue of
    `expgEquiv (ofAdd k)` is `expg k`. It is built from `ZMod.lift` (well defined because
    `g^(p−1) = 1`) and is bijective by `expg_surj` and `|(ZMod p)ˣ| = p − 1`.
  * Hence `(ZMod p)ˣ` is cyclic (`isCyclic_units`) — the same statement as mathlib's instance
    (finite subgroups of a field's units) and as `ZmodPStar.units_isCyclic`, here reached
    through the repository's from-scratch primitive root; mathlib's abstract iso is
    `zmodCyclicMulEquiv`.
  * `zmod_units_cyclic_mathlib`: there is `g ∈ [1, p−1]` with `IsPrimitiveRoot (g : ZMod p)
    (p − 1)` and the iso `ofAdd i ↦ g^i`.

  FINDINGS. All true as stated; nothing vacuous. `pw_mod` and `expg_hom` need neither the
  primality of `p` beyond `p ≥ 2` nor `Hg` — only `g^(p−1) ≡ 1`. The section hypotheses
  `Hp`, `Hg`, `Hord` are rendered as explicit arguments.
  Rocq "Closed under the global context"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimitiveRoot
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace TDLean.Spectral.ZmodUnitsCyclic

open TDLean.Spectral.ZmodOrder
open TDLean.Spectral.PrimitiveRoot (units_cyclic pw_unit root_is_power cast_pw
  ord_eq_iff_isPrimitiveRoot)

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : p_ge2. -/
theorem p_ge2 (p : ℕ) (hp : p.Prime) : 2 ≤ p := hp.two_le

/-- Rocq `expg k = pw p g k = g^k mod p`. -/
def expg (p g k : ℕ) : ℕ := pw p g k

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : g_pow_ord. -/
theorem g_pow_ord (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1) :
    pw p g (p - 1) = 1 := by
  rw [← hord]; exact ord_period p g hp hg

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : pw_mod. -/
theorem pw_mod (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (k : ℕ) : pw p g k = pw p g (k % (p - 1)) := by
  have hp2 := hp.two_le
  conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
  rw [pw_add, pw_pow_ord_mul p g _ _ hp2 (g_pow_ord p g hp hg hord), one_mul, pw, Nat.mod_mod]

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : expg_hom. -/
theorem expg_hom (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (i j : ℕ) : expg p g ((i + j) % (p - 1)) = expg p g i * expg p g j % p := by
  unfold expg; rw [← pw_mod p g hp hg hord, pw_add]

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : expg_unit. -/
theorem expg_unit (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (i : ℕ) :
    1 ≤ expg p g i ∧ expg p g i ≤ p - 1 := pw_unit p g i hp hg

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : expg_inj. -/
theorem expg_inj (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (i j : ℕ) (hi : i < p - 1) (hj : j < p - 1) (heq : expg p g i = expg p g j) : i = j :=
  pow_inj_below p g i j hp hg (by rw [hord]; exact hi) (by rw [hord]; exact hj) heq

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : expg_surj. -/
theorem expg_surj (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (b : ℕ) (hb : 1 ≤ b ∧ b ≤ p - 1) : ∃ i, i < p - 1 ∧ expg p g i = b :=
  root_is_power p g (p - 1) b hp hg hord hb (TDLean.Spectral.ZmodPStar.fermat p b hp hb.1 hb.2)

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : units_cyclic_iso_g. -/
theorem units_cyclic_iso_g (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    (∀ i j, expg p g ((i + j) % (p - 1)) = expg p g i * expg p g j % p)
    ∧ (∀ i, 1 ≤ expg p g i ∧ expg p g i ≤ p - 1)
    ∧ (∀ i j, i < p - 1 → j < p - 1 → expg p g i = expg p g j → i = j)
    ∧ (∀ b, 1 ≤ b ∧ b ≤ p - 1 → ∃ i, i < p - 1 ∧ expg p g i = b) :=
  ⟨expg_hom p g hp hg hord, expg_unit p g hp hg, expg_inj p g hp hg hord,
    expg_surj p g hp hg hord⟩

/-- ORACLE: spectral-theory/ZmodUnitsCyclic.v : zmod_units_cyclic. -/
theorem zmod_units_cyclic (p : ℕ) (hp : p.Prime) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧
      (∀ i j, pw p g ((i + j) % (p - 1)) = pw p g i * pw p g j % p)
      ∧ (∀ i, 1 ≤ pw p g i ∧ pw p g i ≤ p - 1)
      ∧ (∀ i j, i < p - 1 → j < p - 1 → pw p g i = pw p g j → i = j)
      ∧ (∀ b, 1 ≤ b ∧ b ≤ p - 1 → ∃ i, i < p - 1 ∧ pw p g i = b) := by
  obtain ⟨g, hg, hord⟩ := units_cyclic p hp
  exact ⟨g, hg, units_cyclic_iso_g p g hp hg hord⟩

/-! ## The bundled isomorphism `Multiplicative (ZMod (p−1)) ≃* (ZMod p)ˣ` -/

/-- The unit `g` of `ZMod p`, for `1 ≤ g ≤ p − 1`. -/
noncomputable def gUnit (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) : (ZMod p)ˣ :=
  haveI := Fact.mk hp
  Units.mk0 (g : ZMod p)
    (TDLean.Spectral.ZmodPStar.natCast_ne_zero
      (TDLean.Spectral.ZmodPStar.unit_not_div p g hg.1 hg.2))

theorem gUnit_val (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) :
    ((gUnit p g hp hg : (ZMod p)ˣ) : ZMod p) = g := rfl

theorem gUnit_pow_eq_one (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : gUnit p g hp hg ^ (p - 1) = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, gUnit_val, Units.val_one,
    ← pw_eq_one_iff p g _ hp.two_le]
  exact g_pow_ord p g hp hg hord

/-- The discrete exponential as a hom `Multiplicative (ZMod (p−1)) →* (ZMod p)ˣ`,
`ofAdd (k : ZMod (p−1)) ↦ g^k` (well defined since `g^(p−1) = 1`). -/
noncomputable def expgHom (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : Multiplicative (ZMod (p - 1)) →* (ZMod p)ˣ :=
  AddMonoidHom.toMultiplicativeLeft <|
    ZMod.lift (p - 1) ⟨zmultiplesHom (Additive (ZMod p)ˣ) (Additive.ofMul (gUnit p g hp hg)),
      by
        rw [zmultiplesHom_apply, natCast_zsmul]
        change Additive.ofMul (gUnit p g hp hg ^ (p - 1)) = 0
        rw [gUnit_pow_eq_one p g hp hg hord]; rfl⟩

theorem expgHom_natCast (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (k : ℕ) :
    expgHom p g hp hg hord (Multiplicative.ofAdd (k : ZMod (p - 1))) = gUnit p g hp hg ^ k := by
  have hk : ((k : ℕ) : ZMod (p - 1)) = ((k : ℤ) : ZMod (p - 1)) := by simp
  rw [hk]
  simp only [expgHom, AddMonoidHom.toMultiplicativeLeft, Equiv.coe_fn_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ZMod.lift_coe, zmultiplesHom_apply,
    natCast_zsmul]
  rfl

/-- The residue of `expgHom (ofAdd k)` is Rocq's `expg k`. -/
theorem expgHom_val (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (k : ℕ) :
    ((expgHom p g hp hg hord (Multiplicative.ofAdd (k : ZMod (p - 1))) : ZMod p)).val
      = expg p g k := by
  haveI := Fact.mk hp
  rw [expgHom_natCast, Units.val_pow_eq_pow_val, gUnit_val, ← cast_pw, ZMod.val_natCast]
  unfold expg pw; exact Nat.mod_mod _ _

theorem expgHom_surjective (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : Function.Surjective (expgHom p g hp hg hord) := by
  haveI := Fact.mk hp
  intro u
  have hu0 : (u : ZMod p) ≠ 0 := u.ne_zero
  have hlt := ZMod.val_lt (u : ZMod p)
  have hv0 : (u : ZMod p).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  obtain ⟨i, -, hi⟩ := expg_surj p g hp hg hord (u : ZMod p).val ⟨by omega, by omega⟩
  refine ⟨Multiplicative.ofAdd (i : ZMod (p - 1)), Units.ext ?_⟩
  apply ZMod.val_injective
  rw [expgHom_val, hi]

theorem expgHom_bijective (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : Function.Bijective (expgHom p g hp hg hord) := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  haveI : NeZero (p - 1) := ⟨by omega⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨expgHom_surjective p g hp hg hord, ?_⟩
  rw [Fintype.card_multiplicative, ZMod.card, ZMod.card_units]

/-- `(ZMod (p−1), +) ≃ ((ZMod p)ˣ, ·)` through the primitive root `g`: `ofAdd i ↦ g^i`. -/
noncomputable def expgEquiv (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ :=
  MulEquiv.ofBijective (expgHom p g hp hg hord) (expgHom_bijective p g hp hg hord)

/-- The bundled iso reads, on residues, as Rocq's `expg`. -/
theorem expgEquiv_val (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (k : ℕ) :
    ((expgEquiv p g hp hg hord (Multiplicative.ofAdd (k : ZMod (p - 1))) : ZMod p)).val
      = expg p g k := expgHom_val p g hp hg hord k

/-- `(ZMod p)ˣ` is cyclic, via the from-scratch primitive root (`PrimitiveRoot.units_cyclic`)
and the explicit iso. -/
theorem isCyclic_units (p : ℕ) (hp : p.Prime) : IsCyclic (ZMod p)ˣ := by
  obtain ⟨g, hg, hord⟩ := units_cyclic p hp
  have hp2 := hp.two_le
  haveI : NeZero (p - 1) := ⟨by omega⟩
  exact isCyclic_of_surjective (expgEquiv p g hp hg hord).toMonoidHom
    (expgEquiv p g hp hg hord).surjective

/-- `zmod_units_cyclic` in mathlib's language: a primitive `(p−1)`-th root of unity `g` and the
group isomorphism `Multiplicative (ZMod (p−1)) ≃* (ZMod p)ˣ`, `ofAdd i ↦ g^i`. -/
theorem zmod_units_cyclic_mathlib (p : ℕ) (hp : p.Prime) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) ∧
      ∃ e : Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ,
        ∀ k : ℕ, (e (Multiplicative.ofAdd (k : ZMod (p - 1))) : ZMod p) = (g : ZMod p) ^ k := by
  obtain ⟨g, hg, hord⟩ := units_cyclic p hp
  refine ⟨g, hg, (ord_eq_iff_isPrimitiveRoot p g hp hg).mp hord,
    expgEquiv p g hp hg hord, fun k => ?_⟩
  change ((expgHom p g hp hg hord (Multiplicative.ofAdd (k : ZMod (p - 1))) : ZMod p)) = _
  rw [expgHom_natCast, Units.val_pow_eq_pow_val, gUnit_val]

end TDLean.Spectral.ZmodUnitsCyclic

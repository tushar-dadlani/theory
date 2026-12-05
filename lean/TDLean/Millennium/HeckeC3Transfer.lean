import TDLean.Constructive.CxC1b
import TDLean.Constructive.CxDistLabel
import TDLean.Millennium.BSDpBirch
import TDLean.Millennium.HeckeC5Birch

/-!
# Route C: transport from `Cx` (setoid) to `CxQ = Cx/≈`

The analytic results of the route-C tower (`kg_c1b`, `dist_Dp`, `dist_Dpb`) are `Cx.Eqv` statements about
`Cx.esum`, `Cx.ofZ`, `Cx.I`, `Cx.eQ`, `MCx.gZ41`. The conditional theorem `HeckeC5Birch.sixteen_dvd_birch` is
stated in the commutative ring `CxQ` with `rsum`, integer casts, `CxQ.i`, `ζ ^ n`, `kc`. This file is the
dictionary:

* `CxQ.mk` respects `+`, `·`, `−`, `0`, `1`, integer and natural casts, `I ↦ CxQ.i` (`mk_add`, `mk_mul`,
  `mk_sub'`, `mk_ofZ`, `mk_natZ`, `mk_I`, all definitional) and finite sums: **`mk_esum`**
  (`mk (esum f n) = rsum (mk ∘ f) n`); `Eqv` becomes equality (`CxQ.mk_eq_mk`);
* **`mk_gZ41`**: `mk (gZ41 κ(4a/p)) = kc p a` (`kc` of `HeckeC5Birch`);
* **`zeta q := mk (eQ q 1) = e(1/p)`** (`p = q + 1`), **`zeta_pow`**: `ζ ^ n = mk (eQ q n)`,
  **`zeta_pow_p`**: `ζ ^ p = 1`, **`mk_phC`**: `mk (phC q a u v) = ζ ^ (a (u² + v²))`
  (the weight of `kg_c1b`, so `ζ` matches `hK` exactly);
* **`kappa_zero`**: `κ(0) = K41.kappa 0 p = 1`, `kc_zero`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3Transfer

open TDLean.Constructive
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_mul_left)
open TDLean.Millennium.BSD

/-! ## 1. Ring operations -/

theorem mk_zero : CxQ.mk (Cx.ofR (R.ofQ 0)) = 0 := rfl
theorem mk_one : CxQ.mk (Cx.ofR (R.ofQ 1)) = 1 := rfl
theorem mk_ofZ (z : ℤ) : CxQ.mk (Cx.ofZ z) = (z : CxQ) := rfl
theorem mk_natZ (n : ℕ) : CxQ.mk (Cx.ofZ (n : ℤ)) = (n : CxQ) := rfl
theorem mk_I : CxQ.mk Cx.I = CxQ.i := rfl
theorem mk_add' (z w : Cx) : CxQ.mk (z + w) = CxQ.mk z + CxQ.mk w := rfl
theorem mk_mul' (z w : Cx) : CxQ.mk (z * w) = CxQ.mk z * CxQ.mk w := rfl
theorem mk_neg' (z : Cx) : CxQ.mk (-z) = -CxQ.mk z := rfl
theorem mk_sub' (z w : Cx) : CxQ.mk (z + -w) = CxQ.mk z - CxQ.mk w := by
  rw [sub_eq_add_neg]; rfl

/-- **Finite sums**: `mk (Σ_{j<n} f j) = Σ_{j<n} mk (f j)`. -/
theorem mk_esum (f : ℕ → Cx) : ∀ n, CxQ.mk (Cx.esum f n) = rsum (fun j => CxQ.mk (f j)) n
  | 0 => rfl
  | n + 1 => by
    rw [rsum_succ, ← mk_esum f n]
    rfl

/-- Double finite sums. -/
theorem mk_esum2 (f : ℕ → ℕ → Cx) (m n : ℕ) :
    CxQ.mk (Cx.esum (fun u => Cx.esum (fun v => f u v) n) m)
      = rsum (fun u => rsum (fun v => CxQ.mk (f u v)) n) m := by
  rw [mk_esum]
  exact rsum_congr m fun u _ => mk_esum _ n

/-- `Eqv` in `Cx` is equality in `CxQ`. -/
theorem eq_of_eqv {z w : Cx} (h : Cx.Eqv z w) : CxQ.mk z = CxQ.mk w := CxQ.mk_eq_mk h

/-! ## 2. Gaussian integers and `κ` -/

/-- **`mk (gZ41 κ(4a/p)) = kc p a`.** -/
theorem mk_gZ41_kc (p a : ℕ) : CxQ.mk (MCx.gZ41 (K41.kappa a p)) = HeckeC5Birch.kc p a :=
  CxQ.mk_eq_mk (MCx.gZ41_eq _)

theorem rnd_zero (q : ℕ) : K41.rnd (4 * ((0 : ℕ) : ℤ)) ((q + 1 : ℕ) : ℤ) = 0 := by
  unfold K41.rnd
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- **`κ(0) = 1`.** -/
theorem kappa_zero (q : ℕ) : K41.kappa 0 (q + 1) = (1, 0) := by
  unfold K41.kappa
  rw [show q + 1 + 2 = (q + 2) + 1 from rfl]
  unfold K41.kapO
  simp only [rnd_zero]
  rw [if_pos (by omega)]
  rfl

theorem kc_zero (q : ℕ) : HeckeC5Birch.kc (q + 1) 0 = 1 := by
  unfold HeckeC5Birch.kc
  rw [kappa_zero]
  change ((1 : ℤ) : CxQ) + ((0 : ℤ) : CxQ) * CxQ.i = 1
  rw [Int.cast_one, Int.cast_zero, zero_mul, add_zero]

/-! ## 3. The root of unity `ζ = e(1/p)` -/

/-- `ζ = e(1/p)`, `p = q + 1`. -/
def zeta (q : ℕ) : CxQ := CxQ.mk (Cx.eQ q 1)

/-- `ζ ^ n = e(n/p)`. -/
theorem zeta_pow (q : ℕ) : ∀ n, zeta q ^ n = CxQ.mk (Cx.eQ q n)
  | 0 => by rw [pow_zero]; exact (CxQ.mk_eq_mk (Cx.eQ_zero41 q)).symm
  | n + 1 => by
    rw [pow_succ, zeta_pow q n]
    exact CxQ.mk_eq_mk (Cx.eQ_mul41 q n 1)

/-- **`ζ ^ p = 1`.** -/
theorem zeta_pow_p (q : ℕ) : zeta q ^ (q + 1) = 1 := by
  rw [zeta_pow]
  refine (CxQ.mk_eq_mk (Cx.eQ_mod q (q + 1))).trans ?_
  rw [Nat.mod_self]
  exact CxQ.mk_eq_mk (Cx.eQ_zero41 q)

/-- **The weight of `kg_c1b` is `ζ ^ (a (u² + v²))`.** -/
theorem mk_phC (q a u v : ℕ) : CxQ.mk (MCx.phC q a u v) = zeta q ^ (a * (u * u + v * v)) :=
  (zeta_pow q _).symm

end TDLean.Millennium.HeckeC3Transfer

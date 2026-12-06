import TDLean.Millennium.HeckeC3GaussSq
import TDLean.Millennium.HeckeC3Comb
import TDLean.Millennium.HeckeC3Delta

/-!
# Route C+: `S_p ≡ 16 (mod 32)` and `S_p ≠ 0` from `PlaceAt2` alone (on the family)

`HeckeC3Place.birch_mod32_of_placeAt2` / `S_ne_of_placeAt2` take four named inputs: `PlaceAt2 p`,
`GaussSq p`, `RouteCComb p r` (for every `r² ≡ −1`) and `Delta1 p`. The last three are now theorems
on route C's family (`p` prime, `p ≡ 1 (mod 8)`, `∀ x y, p ≠ x² + 32y²`):

* `GaussSq p`: `HeckeC3GaussSq.gaussSq_of` (any prime `p ≡ 1 mod 4`);
* `RouteCComb p r`: `HeckeC3Comb.routeCComb_all` (any prime `p ≡ 1 mod 8`);
* `Delta1 p`: `HeckeC3Delta.delta1_of_family` (needs `p ≠ x² + 32y²`; false at `p = 41`).

So **`birch_mod32_of_placeAt2'`** and **`S_ne_of_placeAt2'`** assume only `PlaceAt2 p` beyond the family
and route C's global data. Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3PlaceFinal

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD
open TDLean.Millennium.HeckeC3Place (PlaceAt2)

/-- **`PlaceAt2 ⟹ Re S_p ≡ 16 (mod 32)`, `Im S_p = 0`** on the family `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`. -/
theorem birch_mod32_of_placeAt2' {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hPl : PlaceAt2 p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    (K41.S p).1 % 32 = 16 ∧ (K41.S p).2 = 0 :=
  HeckeC3Place.birch_mod32_of_placeAt2 hp h8 (HeckeC3GaussSq.gaussSq_of hp (by omega))
    (HeckeC3Comb.routeCComb_all hp h8) (HeckeC3Delta.delta1_of_family hp h8 hne) hPl hsum hb2 hprim
    hrp hr hc

/-- **`PlaceAt2 ⟹ S_p ≠ 0`** on the family `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`. -/
theorem S_ne_of_placeAt2' {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hPl : PlaceAt2 p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    K41.S p ≠ (0, 0) :=
  HeckeC3Place.S_ne_of_placeAt2 hp h8 (HeckeC3GaussSq.gaussSq_of hp (by omega))
    (HeckeC3Comb.routeCComb_all hp h8) (HeckeC3Delta.delta1_of_family hp h8 hne) hPl hsum hb2 hprim
    hrp hr hc

end TDLean.Millennium.HeckeC3PlaceFinal

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3PlaceFinal.birch_mod32_of_placeAt2'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PlaceFinal.birch_mod32_of_placeAt2'

/-- info: 'TDLean.Millennium.HeckeC3PlaceFinal.S_ne_of_placeAt2'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PlaceFinal.S_ne_of_placeAt2'

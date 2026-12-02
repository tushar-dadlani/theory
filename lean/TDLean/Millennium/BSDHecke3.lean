/-
  TDLean.Millennium.BSDHecke3 -- **the pq lifting identities in reciprocity form**, choice-free.

  `BSDHecke2.QN_eq` / `BSDHecke2.Cpp_eq` carry both symbols `(q/p) = chiP p q` and `(p/q) = chiP q p`.
  With quadratic reciprocity for `p ≡ q ≡ 3 (mod 4)` (`BSDkRecip.CF.legP_recip3`, transported to `Cx.chiP`
  via `BSDpRecip.CF.leg_chiP`):

  * **`chiP_recip3`**: `chiP q p = −chiP p q`, i.e. `(p/q) = −(q/p)`, for distinct primes `p, q ≡ 3 (mod 4)`;
  * **`QN_eq'`**: `S_{pq} = Q_{pq} − 4 + 2(q/p)(S_p − S_q)`;
  * **`Cpp_eq'`**: `4C₊₊ = 4 − 2(q/p)(S_p − S_q) + S_{pq}`.

  `S_p = K41.S p`, `S_{pq} = KN.SN p q`, `Q_{pq} = QNH p q`, `C₊₊ = CppH p q`; `S_p − S_q` is written
  `gaddH (K41.S p) (smulH (-1) (K41.S q))`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDHecke2
import TDLean.Millennium.BSDkRecip

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

/-- `chiP p (r mod p) = chiP p r`. -/
theorem chiP_mod3 (p r : Nat) : chiP p (r % p) = chiP p r := by
  unfold chiP; rw [Nat.mod_mod]

/-- **Quadratic reciprocity for `p ≡ q ≡ 3 (mod 4)`** in the `Cx.chiP` form: `(p/q) = −(q/p)`. -/
theorem chiP_recip3 {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3p : p % 4 = 3) (h3q : q % 4 = 3)
    (hpq : p ≠ q) : chiP q p = -chiP p q := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hq3 : 3 ≤ q := by have := hq.1; omega
  have h := CF.legP_recip3 hp hq h3p h3q hpq
  rw [CF.leg_chiP hp hp3, CF.leg_chiP hq hq3, chiP_mod3, chiP_mod3] at h
  rw [h, Int.neg_neg]

/-- **`S_{pq} = Q_{pq} − 4 + 2(q/p)(S_p − S_q)`** for distinct primes `p, q ≡ 3 (mod 4)`. -/
theorem QN_eq' {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3p : p % 4 = 3) (h3q : q % 4 = 3) (hpq : p ≠ q) :
    KN.SN p q = gaddH (gaddH (QNH p q) (-4, 0))
      (smulH (2 * chiP p q) (gaddH (K41.S p) (smulH (-1) (K41.S q)))) := by
  have h := QN_eq hp hq h3p h3q hpq
  rw [chiP_recip3 hp hq h3p h3q hpq] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold gaddH smulH at h1 h2 ⊢
  exact Prod.ext (by dsimp only at h1 ⊢; linear_combination -h1) (by dsimp only at h2 ⊢; linear_combination -h2)

/-- **`4 C₊₊ = 4 − 2(q/p)(S_p − S_q) + S_{pq}`** for distinct primes `p, q ≡ 3 (mod 4)`. -/
theorem Cpp_eq' {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3p : p % 4 = 3) (h3q : q % 4 = 3) (hpq : p ≠ q) :
    smulH 4 (CppH p q) = gaddH (gaddH (4, 0)
      (smulH (-2 * chiP p q) (gaddH (K41.S p) (smulH (-1) (K41.S q))))) (KN.SN p q) := by
  have h := Cpp_eq hp hq h3p h3q hpq
  rw [chiP_recip3 hp hq h3p h3q hpq] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold gaddH smulH at h1 h2 ⊢
  exact Prod.ext (by dsimp only at h1 ⊢; linear_combination h1) (by dsimp only at h2 ⊢; linear_combination h2)

end TDLean.Millennium.BSD.MCx

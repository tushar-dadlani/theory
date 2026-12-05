import TDLean.Constructive.CxQ
import TDLean.Constructive.CxLchChar
import TDLean.Millennium.LemniscateIntegralMu4

/-!
# Route C, step C3-8 (part 1): the generic `Cx → CxQ` transfer layer and `InvOrbitCx`

The C3 results (theta functions, `X = (θ₃/θ₁)²(π·)`, doubling, CM) are `Cx.Eqv` statements; the conditional
theorem `HeckeC3Norm.sixteen_dvd_birch_analytic` is stated in the commutative ring `CxQ = Cx/≈`. This file
extends the dictionary of `HeckeC3Transfer` (without importing it: this file must stay importable next to
`CxEllCM`, which clashes with the `HeckeC3Transfer` chain on `Cx.cmW`):

* **`mk_eq_iff`**: `mk z = mk w ↔ z ≈ w`; **`eqv_of_eq`** reflects a `CxQ` equality to `Cx.Eqv`, so `Cx`
  identities can be proved by `ring`/`linear_combination` in `CxQ` (`CxQ` is a `CommRing`);
* rationals: **`mk_cq_eq`** (`Q.Eqv a b → mk a = mk b`), **`mk_cq_mul_den`** (`mk q · den q = num q`),
  **`mk_cq_mul`** (`mk a · mk b = mk (a b)`), and the inverse of an integer **`mk_qinv`**;
* inverses: **`mk_inv`** `x·y ≈ 1 → mk x · mk y = 1`;
* **`InvOrbitCx`**: the `Cx` (setoid) version of `LemniscateIntegral.InvOrbit` (doubling step, period, inverses
  of `x` and `x² − 1`, all up to `≈`), with the `step` field in exactly the shape of `Cx.ellX_step_v`;
  **`InvOrbitCx.toQ : InvOrbitCx → InvOrbit CxQ`** with `(O.toQ).xs j = mk (O.xs j)` (`toQ_xs`, `rfl`).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Millennium.LemniscateIntegral (InvOrbit)

/-! ## 1. `Eqv` and equality -/

/-- `Eqv` in `Cx` is equality in `CxQ`, both ways. -/
theorem mk_eq_iff {z w : Cx} : CxQ.mk z = CxQ.mk w ↔ Cx.Eqv z w :=
  ⟨CxQ.eqv_of_mk_eq, CxQ.mk_eq_mk⟩

/-- **Reflection**: a `CxQ` equality between classes is an `Eqv` in `Cx`. -/
theorem eqv_of_eq {z w : Cx} (h : CxQ.mk z = CxQ.mk w) : Cx.Eqv z w := CxQ.eqv_of_mk_eq h

theorem mk_one' : CxQ.mk (Cx.ofR (R.ofQ 1)) = 1 := rfl
theorem mk_cI : CxQ.mk Cx.cI = CxQ.i := rfl
theorem mk_ofZ' (z : ℤ) : CxQ.mk (Cx.ofR (R.ofQ (Q.ofInt z))) = (z : CxQ) := rfl

/-- **Inverses transfer**: `x·y ≈ 1 ⇒ mk x · mk y = 1`. -/
theorem mk_inv {x y : Cx} (h : Cx.Eqv (x * y) (Cx.ofR (R.ofQ 1))) : CxQ.mk x * CxQ.mk y = 1 :=
  CxQ.mk_eq_mk h

/-- And back: `mk x · mk y = 1 ⇒ x·y ≈ 1`. -/
theorem inv_of_mk {x y : Cx} (h : CxQ.mk x * CxQ.mk y = 1) : Cx.Eqv (x * y) (Cx.ofR (R.ofQ 1)) :=
  CxQ.eqv_of_mk_eq h

/-! ## 2. Rational constants -/

/-- Equal rationals give equal classes. -/
theorem mk_cq_eq {a b : Q} (h : Q.Eqv a b) : CxQ.mk (CxQ.cq a) = CxQ.mk (CxQ.cq b) :=
  CxQ.mk_eq_mk ⟨RE.eqv [] (e1 := .const a) (e2 := .const b) fun _ => h, R.eqv_refl _⟩

/-- `mk q · den q = num q`. -/
theorem mk_cq_mul_den (q : Q) : CxQ.mk (CxQ.cq q) * ((q.den : ℤ) : CxQ) = (q.num : CxQ) := by
  refine Quotient.sound ⟨?_, ?_⟩
  · exact RE.eqv [] (e1 := Cx.reE (.const q, .const 0) (.const (Q.ofInt (q.den : ℤ)), .const 0))
      (e2 := .const (Q.ofInt q.num)) fun _ => by
      simp only [Cx.reE, RE.ev]; unfold Q.Eqv
      simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, Q.mul_num, Q.mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (Q.ofInt (q.den : ℤ)).num = (q.den : ℤ) from rfl,
        show (Q.ofInt (q.den : ℤ)).den = 1 from rfl,
        show (Q.ofInt q.num).num = q.num from rfl, show (Q.ofInt q.num).den = 1 from rfl]
      push_cast; ring
  · exact RE.eqv [] (e1 := Cx.imE (.const q, .const 0) (.const (Q.ofInt (q.den : ℤ)), .const 0))
      (e2 := .const 0) fun _ => by
      simp only [Cx.imE, RE.ev]; unfold Q.Eqv
      simp only [Q.add_num, Q.add_den, Q.mul_num, Q.mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      ring

/-- `mk a · mk b = mk (a·b)`. -/
theorem mk_cq_mul (a b : Q) : CxQ.mk (CxQ.cq a) * CxQ.mk (CxQ.cq b) = CxQ.mk (CxQ.cq (a * b)) := by
  refine Quotient.sound ⟨?_, ?_⟩
  · exact RE.eqv [] (e1 := Cx.reE (.const a, .const 0) (.const b, .const 0))
      (e2 := .const (a * b)) fun _ => by
      simp only [Cx.reE, RE.ev]; unfold Q.Eqv
      simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, Q.mul_num, Q.mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; ring
  · exact RE.eqv [] (e1 := Cx.imE (.const a, .const 0) (.const b, .const 0))
      (e2 := .const 0) fun _ => by
      simp only [Cx.imE, RE.ev]; unfold Q.Eqv
      simp only [Q.add_num, Q.add_den, Q.mul_num, Q.mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      ring

/-- The inverse of a nonzero integer: `d · mk (1/d) = 1`. -/
theorem mk_qinv {d : ℤ} (hd : d ≠ 0) : (d : CxQ) * CxQ.mk (CxQ.cq (CxQ.qinv d)) = 1 :=
  CxQ.intCast_mul_invInt hd

/-! ## 3. Orbits in `Cx` -/

/-- **A doubling orbit in `Cx`, up to `≈`**: `x_{j+1}·4x_j(x_j² − 1) ≈ (x_j² + 1)²` (the shape of
`Cx.ellX_step_v`), `x_k ≈ x_0`, and inverses of `x_j` and `x_j² − 1`. -/
structure InvOrbitCx where
  xs : ℕ → Cx
  k : ℕ
  hk : 1 ≤ k
  step : ∀ j, Cx.Eqv (xs (j + 1) * (Cx.ofZ 4 * xs j * (xs j * xs j + -Cx.ofR (R.ofQ 1))))
    ((xs j * xs j + Cx.ofR (R.ofQ 1)) * (xs j * xs j + Cx.ofR (R.ofQ 1)))
  per : Cx.Eqv (xs k) (xs 0)
  xinv : ℕ → Cx
  minv : ℕ → Cx
  hx : ∀ j, Cx.Eqv (xs j * xinv j) (Cx.ofR (R.ofQ 1))
  hm : ∀ j, Cx.Eqv ((xs j * xs j + -Cx.ofR (R.ofQ 1)) * minv j) (Cx.ofR (R.ofQ 1))

namespace InvOrbitCx

theorem step_q (O : InvOrbitCx) (j : ℕ) :
    CxQ.mk (O.xs (j + 1)) * (4 * CxQ.mk (O.xs j) * (CxQ.mk (O.xs j) ^ 2 - 1))
      = (CxQ.mk (O.xs j) ^ 2 + 1) ^ 2 := by
  have h := CxQ.mk_eq_mk (O.step j)
  have e4 : CxQ.mk (Cx.ofZ 4) = 4 := by
    change ((4 : ℤ) : CxQ) = 4
    norm_num
  change CxQ.mk (O.xs (j + 1)) * (CxQ.mk (Cx.ofZ 4) * CxQ.mk (O.xs j)
      * (CxQ.mk (O.xs j) * CxQ.mk (O.xs j) + -1))
    = (CxQ.mk (O.xs j) * CxQ.mk (O.xs j) + 1) * (CxQ.mk (O.xs j) * CxQ.mk (O.xs j) + 1) at h
  rw [e4] at h
  linear_combination h

theorem hm_q (O : InvOrbitCx) (j : ℕ) :
    (CxQ.mk (O.xs j) ^ 2 - 1) * CxQ.mk (O.minv j) = 1 := by
  have h := CxQ.mk_eq_mk (O.hm j)
  change (CxQ.mk (O.xs j) * CxQ.mk (O.xs j) + -1) * CxQ.mk (O.minv j) = 1 at h
  linear_combination h

/-- **Transfer of an orbit**: `InvOrbitCx → InvOrbit CxQ`. -/
def toQ (O : InvOrbitCx) : InvOrbit CxQ where
  xs j := CxQ.mk (O.xs j)
  k := O.k
  hk := O.hk
  step := O.step_q
  per := CxQ.mk_eq_mk O.per
  xinv j := CxQ.mk (O.xinv j)
  minv j := CxQ.mk (O.minv j)
  hx j := CxQ.mk_eq_mk (O.hx j)
  hm := O.hm_q

theorem toQ_xs (O : InvOrbitCx) (j : ℕ) : O.toQ.xs j = CxQ.mk (O.xs j) := rfl
theorem toQ_k (O : InvOrbitCx) : O.toQ.k = O.k := rfl

end InvOrbitCx

end TDLean.Millennium.HeckeC3Cx

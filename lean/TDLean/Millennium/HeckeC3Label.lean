import TDLean.Millennium.HeckeC3CxMul
import TDLean.Millennium.HeckeC3Digit

/-!
# Route C+ (R): the label action on route C's orbit units through `R_β` (M3 of the `R_β` plan)

`docs/placeat2_scoping.md` §5.1–5.2: the torsor algebra `A = K[T]/F_off` needs every route C value
`w_{(x', y')}` written as **one fixed `K`-rational function of the value at a base label**. Labels are CRT
coordinates `(x, y) ∈ 𝔽_p²` of `β ∈ 𝒪/p` (`x = β mod π`, `y = β mod π̄`; `dlU`, `dlV` give `β = u + vi`), and
route C's torsion points are `wB(x, y) = (A + Bi)/p` with `A + Bi ≡ conj(β)(1 − i)/4 (mod p)`.

Relabelling by `g = (g₁, g₂)` (`(x, y) ↦ (g₁x mod p, g₂y mod p)`, as in `HeckeC5Relabel`) is multiplication
by `γ = dlU(g₁, g₂) + dlV(g₁, g₂)·i` on `β`, hence by `conj γ` on `wB`:

    wB(g₁x mod p, g₂y mod p) = (a + bi)·wB(x, y) + (m + ni),   a ≡ dlU(g), b ≡ −dlV(g) (mod p)

(`wb_relabel`, `wB_mul_rel`; pure label arithmetic, using `r² ≡ −1`). With `HeckeC3CxMul.xmul_tors` this
gives, for an **off-axis** source label (`x, y ≠ 0`: then `p ∤ A² + B²`, `offaxis_ndvd`):

* **`xs_relabel`** (any orbit data with `TorDataB`): `X(wB(g₁x, g₂y))·Ψ = Φ` with `(Φ, Ψ) = emMul i (X(wB(x, y)), 1) a b`
  and `Ψ` invertible;
* **`wlab_relabel`** (route C's orbits `obB`, the `CxQ` values `wlab cxqHalfI (obB …)` that enter `W`,
  `HeckeC5Relabel.Wg`): with `x₀ = (obB … x y).xs 0` and `(Φ, Ψ) = emMul i (x₀, 1) a b`,

      (obB … (g₁x mod p) (g₂y mod p)).xs 0 · Ψ = Φ,   Ψ invertible,
      wlab (g₁x mod p) (g₂y mod p) · (Φ² + Ψ²) = (1 + i)(Φ² − Ψ²).

  So `w^{(g)}` at every label is the explicit `ℤ[i]`-rational function `(1+i)(Φ_γ̄² − Ψ_γ̄²)/(Φ_γ̄² + Ψ_γ̄²)`
  of the base value `x₀`, the same function for every source label (it depends only on `(a, b)`).
  The target label may be on an axis (`γ` need not be a unit): that is how the axis values are expressed
  through an off-axis base.
* **`ab_exists`**: representatives `0 ≤ a, b < p` of `dlU(g)`, `−dlV(g)` always exist.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Label

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul
open TDLean.EllMul
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab)
open TDLean.Millennium.HeckeC3Digit (obB tP)

/-! ## 1. Label arithmetic: relabelling is multiplication by `γ` -/

/-- The ring identity behind `dlU_relabel`. -/
theorem relU_alg {p h r g1 g2 x y X' Y' U' Ug Ux Vg Vx : ℤ} (hh : 2 * h = p + 1) (hr : p ∣ r * r + 1)
    (e1 : p ∣ U' - (X' + Y') * h) (e2 : p ∣ X' - g1 * x) (e3 : p ∣ Y' - g2 * y)
    (e4 : p ∣ Ug - (g1 + g2) * h) (e5 : p ∣ Ux - (x + y) * h) (e6 : p ∣ Vg - (g2 - g1) * r * h)
    (e7 : p ∣ Vx - (y - x) * r * h) : p ∣ U' - (Ug * Ux - Vg * Vx) :=
  Cx.dvd_of_eq_lin _
    (Int.dvd_add (Int.dvd_add (Int.dvd_sub (Int.dvd_sub (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add
      e1 (Dvd.dvd.mul_left e2 h)) (Dvd.dvd.mul_left e3 h)) (Dvd.dvd.mul_left hr (h ^ 2 * (g2 - g1) * (y - x))))
      (Int.dvd_mul_right p (-((g1 * x + g2 * y) * h)))) (Dvd.dvd.mul_left e5 Ug))
      (Dvd.dvd.mul_left e4 ((x + y) * h))) (Dvd.dvd.mul_left e7 Vg)) (Dvd.dvd.mul_left e6 ((y - x) * r * h)))
    (by linear_combination (-(h * (g1 * x + g2 * y))) * hh)

/-- The ring identity behind `dlV_relabel`. -/
theorem relV_alg {p h r g1 g2 x y X' Y' V' Ug Ux Vg Vx : ℤ} (hh : 2 * h = p + 1)
    (e1 : p ∣ V' - (Y' - X') * r * h) (e2 : p ∣ X' - g1 * x) (e3 : p ∣ Y' - g2 * y)
    (e4 : p ∣ Ug - (g1 + g2) * h) (e5 : p ∣ Ux - (x + y) * h) (e6 : p ∣ Vg - (g2 - g1) * r * h)
    (e7 : p ∣ Vx - (y - x) * r * h) : p ∣ V' - (Ug * Vx + Vg * Ux) :=
  Cx.dvd_of_eq_lin _
    (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (Int.dvd_add (Int.dvd_sub (Int.dvd_add
      e1 (Dvd.dvd.mul_left e3 (r * h))) (Dvd.dvd.mul_left e2 (r * h)))
      (Int.dvd_mul_right p (-(r * h * (g2 * y - g1 * x))))) (Dvd.dvd.mul_left e7 Ug))
      (Dvd.dvd.mul_left e4 ((y - x) * r * h))) (Dvd.dvd.mul_left e5 Vg))
      (Dvd.dvd.mul_left e6 ((x + y) * h)))
    (by linear_combination (-(r * h * (g2 * y - g1 * x))) * hh)

theorem hh_cast (P : ℕ) : 2 * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) = ((2 * P + 1 : ℕ) : ℤ) + 1 := by
  have : (2 * P + 1 + 1) / 2 = P + 1 := by omega
  rw [this]; push_cast; ring

/-- **`u` of a relabelled label**: `dlU(g₁x, g₂y) ≡ dlU(g)·dlU(x, y) − dlV(g)·dlV(x, y) (mod p)`. -/
theorem dlU_relabel (P r g1 g2 x y : ℕ) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) :
    ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlU (2 * P + 1) (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))
      - (Cx.dlU (2 * P + 1) g1 g2 * Cx.dlU (2 * P + 1) x y
        - Cx.dlV (2 * P + 1) r g1 g2 * Cx.dlV (2 * P + 1) r x y) := by
  unfold Cx.dlU Cx.dlV
  exact relU_alg (hh_cast P) hr (Cx.emod_dvd_sub _ _) (natmod_dvd_mul g1 x _) (natmod_dvd_mul g2 y _)
    (Cx.emod_dvd_sub _ _) (Cx.emod_dvd_sub _ _) (Cx.emod_dvd_sub _ _) (Cx.emod_dvd_sub _ _)

/-- **`v` of a relabelled label**: `dlV(g₁x, g₂y) ≡ dlU(g)·dlV(x, y) + dlV(g)·dlU(x, y) (mod p)`. -/
theorem dlV_relabel (P r g1 g2 x y : ℕ) :
    ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlV (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))
      - (Cx.dlU (2 * P + 1) g1 g2 * Cx.dlV (2 * P + 1) r x y
        + Cx.dlV (2 * P + 1) r g1 g2 * Cx.dlU (2 * P + 1) x y) := by
  unfold Cx.dlU Cx.dlV
  exact relV_alg (hh_cast P) (Cx.emod_dvd_sub _ _) (natmod_dvd_mul g1 x _) (natmod_dvd_mul g2 y _)
    (Cx.emod_dvd_sub _ _) (Cx.emod_dvd_sub _ _) (Cx.emod_dvd_sub _ _) (Cx.emod_dvd_sub _ _)

/-- **Relabelling multiplies `wB` by `conj γ`**, on numerators: for `a ≡ dlU(g)`, `b ≡ −dlV(g)`,
`A' ≡ aA − bB`, `B' ≡ aB + bA (mod p)`. -/
theorem wb_relabel {P r : ℕ} {m : ℤ} (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1)
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (g1 g2 x y a b : ℕ)
    (ha : ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) - Cx.dlU (2 * P + 1) g1 g2)
    (hb : ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) + Cx.dlV (2 * P + 1) r g1 g2) :
    ((2 * P + 1 : ℕ) : ℤ) ∣ wbA (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))
        - ((a : ℤ) * wbA (2 * P + 1) r x y - (b : ℤ) * wbB (2 * P + 1) r x y) ∧
      ((2 * P + 1 : ℕ) : ℤ) ∣ wbB (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))
        - ((a : ℤ) * wbB (2 * P + 1) r x y + (b : ℤ) * wbA (2 * P + 1) r x y) := by
  have hA' := wbA_mod hm r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))
  have hB' := wbB_mod hm r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))
  have hA := wbA_mod hm r x y
  have hB := wbB_mod hm r x y
  have hU := dlU_relabel P r g1 g2 x y hr
  have hV := dlV_relabel P r g1 g2 x y
  generalize wbA (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1)) = A' at *
  generalize wbB (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1)) = B' at *
  generalize wbA (2 * P + 1) r x y = A at *
  generalize wbB (2 * P + 1) r x y = B at *
  generalize Cx.dlU (2 * P + 1) (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1)) = U' at *
  generalize Cx.dlV (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1)) = V' at *
  generalize Cx.dlU (2 * P + 1) x y = Ux at *
  generalize Cx.dlV (2 * P + 1) r x y = Vx at *
  generalize Cx.dlU (2 * P + 1) g1 g2 = Ug at *
  generalize Cx.dlV (2 * P + 1) r g1 g2 = Vg at *
  generalize ((2 * P + 1 : ℕ) : ℤ) = p at *
  constructor
  · refine dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub (Int.dvd_add (Int.dvd_sub
      (Int.dvd_sub (Int.dvd_add hA' hU) hV) (Dvd.dvd.mul_left hA (a : ℤ))) (Dvd.dvd.mul_left hB (b : ℤ)))
      (Dvd.dvd.mul_left ha (Ux - Vx))) (Dvd.dvd.mul_left hb (Ux + Vx))) (by ring))
  · refine dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add (Int.dvd_sub (Int.dvd_sub
      (Int.dvd_sub (Int.dvd_sub hB' hU) hV) (Dvd.dvd.mul_left hB (a : ℤ))) (Dvd.dvd.mul_left hA (b : ℤ)))
      (Dvd.dvd.mul_left ha (Ux + Vx))) (Dvd.dvd.mul_left hb (Ux - Vx))) (by ring))

/-- **`wB(g₁x, g₂y) = (a + bi)·wB(x, y) + (m + ni)`** from the numerator congruences. -/
theorem wB_mul_rel {p r x y x' y' a b : ℕ} (hp : 0 < p) {m n : ℤ}
    (hA : wbA p r x' y' - ((a : ℤ) * wbA p r x y - (b : ℤ) * wbB p r x y) = (p : ℤ) * m)
    (hB : wbB p r x' y' - ((a : ℤ) * wbB p r x y + (b : ℤ) * wbA p r x y) = (p : ℤ) * n) :
    Cx.Eqv (wB p r x' y') (bz a b (wB p r x y) + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  apply eqv_of_eq
  rw [← CxQ.mk_add, mk_bz]
  change (((wbA p r x' y' : ℤ) : CxQ) + CxQ.i * ((wbB p r x' y' : ℤ) : CxQ)) * CxQ.mk (CxQ.cq (CxQ.qinv (p : ℤ)))
    = ((a : CxQ) + CxQ.i * (b : CxQ)) * ((((wbA p r x y : ℤ) : CxQ) + CxQ.i * ((wbB p r x y : ℤ) : CxQ))
      * CxQ.mk (CxQ.cq (CxQ.qinv (p : ℤ)))) + (((m : ℤ) : CxQ) + CxQ.i * ((n : ℤ) : CxQ))
  have hA' := congrArg (fun t : ℤ => (t : CxQ)) hA
  have hB' := congrArg (fun t : ℤ => (t : CxQ)) hB
  have hq := mk_qinv (d := (p : ℤ)) (by omega)
  have hi := CxQ.i_sq
  generalize CxQ.mk (CxQ.cq (CxQ.qinv (p : ℤ))) = ip at hq ⊢
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast] at hA' hB' hq ⊢
  linear_combination ip * hA' + CxQ.i * ip * hB' + ((m : CxQ) + CxQ.i * (n : CxQ)) * hq
    - ip * (b : CxQ) * ((wbB p r x y : ℤ) : CxQ) * hi

/-! ## 2. Off-axis labels are units of `𝒪/p` -/

/-- The ring identity behind `offaxis_ndvd`: `16(A² + B²) ≡ 2xy (mod p)`. -/
theorem offaxis_alg {p h r x y u v A B : ℤ} (hh : 2 * h = p + 1) (hr : p ∣ r * r + 1)
    (hu : p ∣ u - (x + y) * h) (hv : p ∣ v - (y - x) * r * h) (hA : p ∣ 4 * A - (u - v))
    (hB : p ∣ 4 * B + (u + v)) : p ∣ 16 * (A ^ 2 + B ^ 2) - 2 * x * y :=
  Cx.dvd_of_eq_lin _
    (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add
      (Dvd.dvd.mul_left hA (4 * A + (u - v))) (Dvd.dvd.mul_left hB (4 * B - (u + v))))
      (Dvd.dvd.mul_left hu (2 * (u + (x + y) * h)))) (Dvd.dvd.mul_left hv (2 * (v + (y - x) * r * h))))
      (Dvd.dvd.mul_left hr (2 * h ^ 2 * (y - x) ^ 2))) (Int.dvd_mul_right p (2 * x * y * (2 * h + 1))))
    (by linear_combination (2 * x * y * (2 * h + 1)) * hh)

theorem p_le_two_false {P : ℕ} (hP : 1 ≤ P) (h : ((2 * P + 1 : ℕ) : ℤ) ≤ 2) : False := by omega

theorem ne_zero_of_lt {x p : ℕ} (hx0 : x ≠ 0) (hx : x < p) (h : (p : ℤ) ∣ (x : ℤ)) : False :=
  hx0 (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h) hx)

/-- **Off-axis labels give unit torsion points**: for `x, y ≠ 0`, `p ∤ A² + B²`. -/
theorem offaxis_ndvd {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {m : ℤ}
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ¬ (((2 * P : ℕ) : ℤ) + 1) ∣ wbA (2 * P + 1) r x y ^ 2 + wbB (2 * P + 1) r x y ^ 2 := by
  intro h
  rw [ep_cast] at h
  have hu := Cx.emod_dvd_sub (((x : ℤ) + y) * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ)) ((2 * P + 1 : ℕ) : ℤ)
  have hv := Cx.emod_dvd_sub (((y : ℤ) - x) * r * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ)) ((2 * P + 1 : ℕ) : ℤ)
  have hA := wbA_mod hm r x y
  have hB := wbB_mod hm r x y
  unfold Cx.dlU Cx.dlV at hA hB
  have k := offaxis_alg (hh_cast P) hr hu hv hA hB
  have h2 : ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * (x : ℤ) * y :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left h 16) k) (by ring)
  rcases zdvd_mulP hp _ _ h2 with h3 | h3
  · rcases zdvd_mulP hp _ _ h3 with h4 | h4
    · exact p_le_two_false hP (Int.le_of_dvd (by decide) h4)
    · exact ne_zero_of_lt hx0 hx h4
  · exact ne_zero_of_lt hy0 hy h3

/-! ## 3. The label action on values -/

/-- **M3 for any orbit data with `TorDataB`.** `p = 2P + 1 = 4m + 1` prime, `r² ≡ −1`, an off-axis label
`(x, y)`, any `(g₁, g₂)` with nonzero target label, and `a, b < p` (not both `0`) with `a ≡ dlU(g)`,
`b ≡ −dlV(g)`: with `x₀ = X(wB(x, y))` and `(Φ, Ψ) = emMul i (x₀, 1) a b`, `Ψ` is invertible and
`X(wB(g₁x mod p, g₂y mod p))·Ψ = Φ`. -/
theorem xs_relabel {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {m : ℤ}
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    {Ob : ℕ → ℕ → InvOrbitCx} {dX : ℕ → ℕ → Cx} (hT : TorDataB (2 * P + 1) r Ob dX)
    {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    {g1 g2 a b : ℕ} (ha : a < 2 * P + 1) (hb : b < 2 * P + 1) (hab : a ≠ 0 ∨ b ≠ 0)
    (hca : ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) - Cx.dlU (2 * P + 1) g1 g2)
    (hcb : ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) + Cx.dlV (2 * P + 1) r g1 g2)
    (hne : g1 * x % (2 * P + 1) ≠ 0 ∨ g2 * y % (2 * P + 1) ≠ 0) :
    QUnit (emMul CxQ.i (CxQ.mk ((Ob x y).xs 0), 1) a b).2 ∧
      CxQ.mk ((Ob (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))).xs 0)
          * (emMul CxQ.i (CxQ.mk ((Ob x y).xs 0), 1) a b).2
        = (emMul CxQ.i (CxQ.mk ((Ob x y).xs 0), 1) a b).1 := by
  have hp0 : 0 < 2 * P + 1 := by omega
  have hx' : g1 * x % (2 * P + 1) < 2 * P + 1 := Nat.mod_lt _ hp0
  have hy' : g2 * y % (2 * P + 1) < 2 * P + 1 := Nat.mod_lt _ hp0
  have hS := hT x y hx hy (Or.inl hx0)
  have hS' := hT _ _ hx' hy' hne
  have ez := wB_apz P r x y
  have hAB := offaxis_ndvd hp hP hm hr hx hy hx0 hy0
  -- source value at `z = (A + Bi)/p`
  have hxz : xn (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P))
      = CxQ.mk ((Ob x y).xs 0) * xd (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)) := by
    have e1 : xn (wB (2 * P + 1) r x y) = xn (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)) :=
      CxQ.mk_eq_mk (Cx.ellXN_congr ez)
    have e2 : xd (wB (2 * P + 1) r x y) = xd (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)) :=
      CxQ.mk_eq_mk (Cx.ellXD_congr ez)
    rw [← e1, ← e2]
    exact CxQ.mk_eq_mk hS.1
  -- target value
  have hyw : xn (wB (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1)))
      = CxQ.mk ((Ob (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))).xs 0)
        * xd (wB (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))) :=
    CxQ.mk_eq_mk hS'.1
  -- the target point is `(a + bi)·z` up to the lattice
  obtain ⟨hdA, hdB⟩ := wb_relabel hm hr g1 g2 x y a b hca hcb
  obtain ⟨mm, hmm⟩ := hdA
  obtain ⟨nn, hnn⟩ := hdB
  have hw0 := wB_mul_rel hp0 hmm hnn
  have hbz : Cx.Eqv (bz a b (wB (2 * P + 1) r x y))
      (bz a b (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P))) :=
    Cx.mul_respects (Cx.eqv_refl _) ez
  have hw : Cx.ellXEq (wB (2 * P + 1) r (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1)))
      (bz a b (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P))) :=
    Cx.ellXEq_trans (Cx.ellXEq_of_eqv hw0) (Cx.ellXEq_trans (Cx.ellXEq_lat _ mm nn) (Cx.ellXEq_of_eqv hbz))
  exact xmul_tors hp hAB ha hb hab hw hxz hyw

/-- **M3 for route C's orbit units** (`obB`, the orbits of `HeckeC3Digit.zW` / `HeckeC5Relabel.Wg`).
With `x₀ = (obB … x y).xs 0` at an off-axis label and `(Φ, Ψ) = emMul i (x₀, 1) a b`
(`a ≡ dlU(g₁, g₂)`, `b ≡ −dlV(g₁, g₂)`, `0 ≤ a, b < p`, not both `0`), at the relabelled label:
`Ψ` is invertible, `x₀' · Ψ = Φ`, and **`wlab(g₁x, g₂y)·(Φ² + Ψ²) = (1 + i)(Φ² − Ψ²)`**. -/
theorem wlab_relabel {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P))
    {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    {g1 g2 a b : ℕ} (ha : a < 2 * P + 1) (hb : b < 2 * P + 1) (hab : a ≠ 0 ∨ b ≠ 0)
    (hca : ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) - Cx.dlU (2 * P + 1) g1 g2)
    (hcb : ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) + Cx.dlV (2 * P + 1) r g1 g2)
    (hne : g1 * x % (2 * P + 1) ≠ 0 ∨ g2 * y % (2 * P + 1) ≠ 0) :
    QUnit (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).2 ∧
      (obB P r hP hm hr' h2k (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))).xs 0
          * (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).2
        = (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).1 ∧
      wlab cxqHalfI (obB P r hP hm hr' h2k) (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))
          * ((emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).1 ^ 2
            + (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).2 ^ 2)
        = (1 + CxQ.i) * ((emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).1 ^ 2
            - (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).2 ^ 2) := by
  have hT := torDataB P r hP ((P / 2 : ℕ) : ℤ) hm hr' P hP (tP P) h2k
  have k := xs_relabel hp hP hm hr' hT hx hy hx0 hy0 ha hb hab hca hcb hne
  have hp' := (obB P r hP hm hr' h2k (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))).hp cxqHalfI 0
  change QUnit (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).2 ∧
      (obB P r hP hm hr' h2k (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))).xs 0
          * (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).2
        = (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).1 at k
  refine ⟨k.1, k.2, ?_⟩
  unfold wlab
  have hyΦ := k.2
  generalize (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).1 = Φ at hyΦ ⊢
  generalize (emMul CxQ.i ((obB P r hP hm hr' h2k x y).xs 0, 1) a b).2 = Ψ at hyΦ ⊢
  generalize (obB P r hP hm hr' h2k (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))).pinv cxqHalfI 0 = pv at hp' ⊢
  generalize (obB P r hP hm hr' h2k (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1))).xs 0 = y0 at hp' hyΦ ⊢
  change (1 + CxQ.i) * (y0 ^ 2 - 1) * pv * (Φ ^ 2 + Ψ ^ 2) = (1 + CxQ.i) * (Φ ^ 2 - Ψ ^ 2)
  linear_combination (1 + CxQ.i) * (y0 ^ 2 - 1) * Ψ ^ 2 * hp'
    - (1 + CxQ.i) * ((y0 ^ 2 - 1) * pv - 1) * (Φ + y0 * Ψ) * hyΦ

theorem toNat_lt' {t : ℤ} {n : ℕ} (h0 : 0 ≤ t) (h : t < (n : ℤ)) : t.toNat < n := by omega

/-- **Representatives exist**: `0 ≤ a, b < p` with `a ≡ dlU(g)`, `b ≡ −dlV(g) (mod p)`. -/
theorem ab_exists (P r g1 g2 : ℕ) :
    ∃ a b : ℕ, a < 2 * P + 1 ∧ b < 2 * P + 1 ∧
      ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) - Cx.dlU (2 * P + 1) g1 g2 ∧
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) + Cx.dlV (2 * P + 1) r g1 g2 := by
  have hp : (0 : ℤ) < ((2 * P + 1 : ℕ) : ℤ) := by omega
  have hU0 : 0 ≤ Cx.dlU (2 * P + 1) g1 g2 := Int.emod_nonneg _ (by omega)
  have hU1 : Cx.dlU (2 * P + 1) g1 g2 < ((2 * P + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hp
  have hV0 : 0 ≤ (-Cx.dlV (2 * P + 1) r g1 g2) % ((2 * P + 1 : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
  have hV1 : (-Cx.dlV (2 * P + 1) r g1 g2) % ((2 * P + 1 : ℕ) : ℤ) < ((2 * P + 1 : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ hp
  have eV := Cx.emod_dvd_sub (-Cx.dlV (2 * P + 1) r g1 g2) ((2 * P + 1 : ℕ) : ℤ)
  refine ⟨(Cx.dlU (2 * P + 1) g1 g2).toNat, ((-Cx.dlV (2 * P + 1) r g1 g2) % ((2 * P + 1 : ℕ) : ℤ)).toNat,
    ?_, ?_, ?_, ?_⟩
  · exact toNat_lt' hU0 hU1
  · exact toNat_lt' hV0 hV1
  · rw [Int.toNat_of_nonneg hU0]; exact Cx.dvd_of_eq_lin _ (Int.dvd_zero _) (by ring)
  · rw [Int.toNat_of_nonneg hV0]
    exact Cx.dvd_of_eq_lin _ eV (by ring)

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3Label.wb_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wb_relabel

/-- info: 'TDLean.Millennium.HeckeC3Label.wB_mul_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB_mul_rel

/-- info: 'TDLean.Millennium.HeckeC3Label.offaxis_ndvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms offaxis_ndvd

/-- info: 'TDLean.Millennium.HeckeC3Label.xs_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xs_relabel

/-- info: 'TDLean.Millennium.HeckeC3Label.wlab_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wlab_relabel

/-- info: 'TDLean.Millennium.HeckeC3Label.ab_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ab_exists

end TDLean.Millennium.HeckeC3Label

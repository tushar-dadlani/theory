import TDLean.Millennium.HeckeC3CxTor

/-!
# Route C, step C3-8 / heH′ step S5 (part 1): the corrected torsion points `w′_v = wB`

`docs/heH_scoping.md` §2 (L5), §5 (S5). The literal identification `e(v) = H(z₂ + wpt v)/ϖ` is false; the
correct one (heH′) is `eT(v) = Hs(conj(β_v)/g)·ϖ⁻¹ = Hs(z₂ + w′_v)·ϖ⁻¹`, with `β_v = b₁ + b₂i` the `eLab` lift
(`Cx.dlB1`, `Cx.dlB2`), `g = (2+2i)p` and

    w′_v = wB p r x y := (A + Bi)/p,   A = (b₁ − b₂ − p)/4,   B = (p − b₁ − b₂)/4   (exact divisions).

This file is import-neutral (it imports only `HeckeC3CxTor`):

* **`wbA_mul`**, **`wbB_mul`**: `4A = b₁ − b₂ − p`, `4B = p − b₁ − b₂` (for `p ≡ 1 mod 4`; `b₁ ≡ 1`, `b₂ ≡ 0 mod 4`);
* **`wbA_mod`**, **`wbB_mod`**: `4A ≡ u − v`, `4B ≡ −(u + v) (mod p)` with `u = dlU`, `v = dlV`;
* **`wB_sig`**, **`wB_sig2`**, **`wB_sig3`**: `wB(σʲv) ≈ (−i)ʲ·wB(v) + (m + ni)`: **`σ` acts by `−i`** on `wB`
  (by `+i` on `wpt`);
* **`wB_sig'`**: `wB(v) ≈ i·wB(σv) + (m + ni)` (the form consumed by `ellX_sig_v`).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. The numerators -/

/-- `A = (b₁ − b₂ − p)/4`. -/
def wbA (p r x y : ℕ) : ℤ := ((Cx.dlB1 p x y : ℤ) - (Cx.dlB2 p r x y : ℤ) - (p : ℤ)) / 4

/-- `B = (p − b₁ − b₂)/4`. -/
def wbB (p r x y : ℕ) : ℤ := ((p : ℤ) - (Cx.dlB1 p x y : ℤ) - (Cx.dlB2 p r x y : ℤ)) / 4

/-- **The corrected torsion point** `w′_v = (A + Bi)/p`; `z₂ + w′_v = conj(β_v)/((2+2i)p)` (`wB_conj`). -/
def wB (p r x y : ℕ) : Cx :=
  (Cx.ofZ (wbA p r x y) + Cx.cI * Cx.ofZ (wbB p r x y)) * CxQ.cq (CxQ.qinv (p : ℤ))

theorem dlB1_eq {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    ((Cx.dlB1 p x y : ℕ) : ℤ) = Cx.dlU p x y + (p : ℤ) * ((1 - Cx.dlU p x y) % 4) :=
  Int.toNat_of_nonneg (Cx.lift_nonneg hp _ _ rfl _)

theorem dlB2_eq {p : ℕ} (hp : 0 < p) (r x y : ℕ) :
    ((Cx.dlB2 p r x y : ℕ) : ℤ) = Cx.dlV p r x y + (p : ℤ) * ((0 - Cx.dlV p r x y) % 4) :=
  Int.toNat_of_nonneg (Cx.lift_nonneg hp _ _ rfl _)

theorem p_pos_of4 {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) : 0 < p := by omega

theorem wbA_dvd {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    (4 : ℤ) ∣ (Cx.dlB1 p x y : ℤ) - (Cx.dlB2 p r x y : ℤ) - (p : ℤ) := by
  have hp := p_pos_of4 hm
  rw [dlB1_eq hp, dlB2_eq hp]
  have m1 := Cx.lift_mod4 hm (Cx.dlU p x y) 1
  have m2 := Cx.lift_mod4 hm (Cx.dlV p r x y) 0
  exact Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub m1 m2) (Int.dvd_mul_right 4 m)) (by rw [hm]; ring)

theorem wbB_dvd {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    (4 : ℤ) ∣ (p : ℤ) - (Cx.dlB1 p x y : ℤ) - (Cx.dlB2 p r x y : ℤ) := by
  have hp := p_pos_of4 hm
  rw [dlB1_eq hp, dlB2_eq hp]
  have m1 := Cx.lift_mod4 hm (Cx.dlU p x y) 1
  have m2 := Cx.lift_mod4 hm (Cx.dlV p r x y) 0
  exact Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub (Int.dvd_mul_right 4 m) m1) m2) (by rw [hm]; ring)

/-- `4A = b₁ − b₂ − p`. -/
theorem wbA_mul {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    4 * wbA p r x y = (Cx.dlB1 p x y : ℤ) - (Cx.dlB2 p r x y : ℤ) - (p : ℤ) :=
  Int.mul_ediv_cancel' (wbA_dvd hm r x y)

/-- `4B = p − b₁ − b₂`. -/
theorem wbB_mul {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    4 * wbB p r x y = (p : ℤ) - (Cx.dlB1 p x y : ℤ) - (Cx.dlB2 p r x y : ℤ) :=
  Int.mul_ediv_cancel' (wbB_dvd hm r x y)

/-- `4A ≡ u − v (mod p)`. -/
theorem wbA_mod {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    (p : ℤ) ∣ 4 * wbA p r x y - (Cx.dlU p x y - Cx.dlV p r x y) := by
  have hp := p_pos_of4 hm
  rw [wbA_mul hm, dlB1_eq hp, dlB2_eq hp]
  exact ⟨(1 - Cx.dlU p x y) % 4 - (0 - Cx.dlV p r x y) % 4 - 1, by ring⟩

/-- `4B ≡ −(u + v) (mod p)`. -/
theorem wbB_mod {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    (p : ℤ) ∣ 4 * wbB p r x y + (Cx.dlU p x y + Cx.dlV p r x y) := by
  have hp := p_pos_of4 hm
  rw [wbB_mul hm, dlB1_eq hp, dlB2_eq hp]
  exact ⟨1 - (1 - Cx.dlU p x y) % 4 - (0 - Cx.dlV p r x y) % 4, by ring⟩

/-- `p ∣ 4c ⇒ p ∣ c` for `p = 4m + 1`. -/
theorem dvd_of_dvd_four {p : ℤ} {m : ℤ} (hm : p = 4 * m + 1) {c : ℤ} (h : p ∣ 4 * c) : p ∣ c :=
  Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_mul_right p c) (Dvd.dvd.mul_left h m))
    (by linear_combination (-c) * hm)

/-! ## 2. The `[i]`-action: `σ` is `−i` on `wB` -/

/-- **`σ` is `w ↦ −iw` on `wB`, modulo `ℤ[i]`.** -/
theorem wB_sig {p r : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1)
    (x y : ℕ) :
    ∃ a b : ℤ, Cx.Eqv (wB p r (r * x % p) ((p - r) * y % p))
      (-(Cx.cI * wB p r x y) + (Cx.ofZ a + Cx.cI * Cx.ofZ b)) := by
  have hp := p_pos_of4 hm
  have hA' := wbA_mod hm r (r * x % p) ((p - r) * y % p)
  have hB' := wbB_mod hm r (r * x % p) ((p - r) * y % p)
  have hA := wbA_mod hm r x y
  have hB := wbB_mod hm r x y
  have hU := dlU_sig hrp x y
  have hV := dlV_sig hrp hr x y
  have d1 : (p : ℤ) ∣ wbA p r (r * x % p) ((p - r) * y % p) - wbB p r x y :=
    dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add (Int.dvd_sub hA' hB) hU) hV) (by ring))
  have d2 : (p : ℤ) ∣ wbB p r (r * x % p) ((p - r) * y % p) + wbA p r x y :=
    dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub (Int.dvd_add hB' hA) hU) hV) (by ring))
  obtain ⟨a, ha⟩ := d1
  obtain ⟨b, hb⟩ := d2
  exact ⟨a, b, wq_negI (by omega) ha hb⟩

/-- **`σ²` is `w ↦ −w` on `wB`.** -/
theorem wB_sig2 {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    ∃ a b : ℤ, Cx.Eqv (wB p r ((p - 1) * x % p) ((p - 1) * y % p))
      (-wB p r x y + (Cx.ofZ a + Cx.cI * Cx.ofZ b)) := by
  have hp := p_pos_of4 hm
  have hA' := wbA_mod hm r ((p - 1) * x % p) ((p - 1) * y % p)
  have hB' := wbB_mod hm r ((p - 1) * x % p) ((p - 1) * y % p)
  have hA := wbA_mod hm r x y
  have hB := wbB_mod hm r x y
  have hU := dlU_sig2 hp x y
  have hV := dlV_sig2 (r := r) hp x y
  have d1 : (p : ℤ) ∣ wbA p r ((p - 1) * x % p) ((p - 1) * y % p) + wbA p r x y :=
    dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add (Int.dvd_add hA' hA) hU) hV) (by ring))
  have d2 : (p : ℤ) ∣ wbB p r ((p - 1) * x % p) ((p - 1) * y % p) + wbB p r x y :=
    dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub (Int.dvd_add hB' hB) hU) hV) (by ring))
  obtain ⟨a, ha⟩ := d1
  obtain ⟨b, hb⟩ := d2
  exact ⟨a, b, wq_neg (by omega) ha hb⟩

/-- **`σ³` is `w ↦ iw` on `wB`.** -/
theorem wB_sig3 {p r : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1)
    (x y : ℕ) :
    ∃ a b : ℤ, Cx.Eqv (wB p r ((p - r) * x % p) (r * y % p))
      (Cx.cI * wB p r x y + (Cx.ofZ a + Cx.cI * Cx.ofZ b)) := by
  have hp := p_pos_of4 hm
  have hA' := wbA_mod hm r ((p - r) * x % p) (r * y % p)
  have hB' := wbB_mod hm r ((p - r) * x % p) (r * y % p)
  have hA := wbA_mod hm r x y
  have hB := wbB_mod hm r x y
  have hU := dlU_sig3 hrp x y
  have hV := dlV_sig3 hrp hr x y
  have d1 : (p : ℤ) ∣ wbA p r ((p - r) * x % p) (r * y % p) + wbB p r x y :=
    dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add (Int.dvd_add hA' hB) hU) hV) (by ring))
  have d2 : (p : ℤ) ∣ wbB p r ((p - r) * x % p) (r * y % p) - wbA p r x y :=
    dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub hB' hA) hU) hV) (by ring))
  obtain ⟨a, ha⟩ := d1
  obtain ⟨b, hb⟩ := d2
  exact ⟨a, b, wq_sig (by omega) ha hb⟩

/-- `w' ≈ −iw + (a + bi)` ⇒ `w ≈ i·w' + (b − ai)`. -/
theorem eqv_mulI_of_negI {w w' : Cx} {a b : ℤ} (h : Cx.Eqv w' (-(Cx.cI * w) + (Cx.ofZ a + Cx.cI * Cx.ofZ b))) :
    Cx.Eqv w (Cx.cI * w' + (Cx.ofZ b + Cx.cI * Cx.ofZ (-a))) := by
  apply eqv_of_eq
  have q := CxQ.mk_eq_mk h
  change CxQ.mk w' = -(CxQ.i * CxQ.mk w) + ((a : CxQ) + CxQ.i * (b : CxQ)) at q
  change CxQ.mk w = CxQ.i * CxQ.mk w' + ((b : CxQ) + CxQ.i * (((-a : ℤ)) : CxQ))
  have hi := CxQ.i_sq
  push_cast
  linear_combination (-CxQ.i) * q + (CxQ.mk w - (b : CxQ)) * hi

/-- **`wB(v) ≈ i·wB(σv) + (m + ni)`.** -/
theorem wB_sig' {p r : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1)
    (x y : ℕ) :
    ∃ a b : ℤ, Cx.Eqv (wB p r x y)
      (Cx.cI * wB p r (r * x % p) ((p - r) * y % p) + (Cx.ofZ a + Cx.cI * Cx.ofZ b)) := by
  obtain ⟨a, b, h⟩ := wB_sig hm hrp hr x y
  exact ⟨b, -a, eqv_mulI_of_negI h⟩

end TDLean.Millennium.HeckeC3Cx

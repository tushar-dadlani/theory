import TDLean.Millennium.HeckeC3LocalPC

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# Route C+ (T1, part): the off-axis base values are pairwise apart

For the Vandermonde transport (`HeckeC3LocalPC.RootPoly`) the roots must have invertible differences.
Here this is proved for the natural transversal of the off-axis values modulo `±1`:

    lab j = (j / 2P + 1, j % 2P + 1),   j < 2P²,   i.e. labels (x, y) with 1 ≤ x ≤ P, 1 ≤ y ≤ 2P,

`2P² = (p − 1)²/2` values, the expected degree of the off-axis factor of the `p`-division polynomial
in `x`.

* **`lab_lin`** (label arithmetic): if `p ∣ A + sA'` and `p ∣ B + sB'` for the numerators of
  `wB(x, y) = (A + Bi)/p`, `wB(x', y') = (A' + B'i)/p` (any `s ∈ ℤ`), then `p ∣ x + sx'` and `p ∣ y + sy'`.
* **`xv_apart`**: for distinct labels of the transversal, `x(x, y) − x(x', y')` is invertible in `CxQ`.
  Proof: the addition law `θ₃(0)⁴·XD(z+w)XD(z−w) = (XD(z)XN(w) − XN(z)XD(w))²`
  (`HeckeC3CxMul.xadd_D`) at `z = wB(x, y)`, `w = wB(x', y')`; `z ± w` are `p`-torsion points off the
  lattice (`lab_lin` with `s = ±1`: `p ∤ x + x'` as `2 ≤ x + x' ≤ 2P`, and `x ≡ x'`, `y ≡ y'` forces equal
  labels), so `XD(z ± w)` are invertible (`uu_apz`), and the right side is `(XD(z)XD(w))²(x' − x)²`.
* **`rootPoly_of_vanish`**: hence `RootPoly P f lc (2P² − 1)` follows from the single analytic statement
  "`F` vanishes at every transversal value". This leaves, of T1, only an explicit `F` of degree `2P²`
  with these roots.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3TorsorApart

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul (QUnit xn xd t0 t0_inv xadd_D uu_apz zdvd_mulP ep_cast)
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3TorsorRoots
open TDLean.Millennium.HeckeC3LocalPC (RootPoly)
open TDLean.TorsorAlg (Fev)

/-! ## 1. Label arithmetic -/

/-- **Linear label relations**: `p ∣ A + sA'`, `p ∣ B + sB'` ⟹ `p ∣ x + sx'`, `p ∣ y + sy'`. -/
theorem lab_lin {P r x y x' y' : ℕ} (s : ℤ) (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (hA : ((2 * P + 1 : ℕ) : ℤ) ∣ wbA (2 * P + 1) r x y + s * wbA (2 * P + 1) r x' y')
    (hB : ((2 * P + 1 : ℕ) : ℤ) ∣ wbB (2 * P + 1) r x y + s * wbB (2 * P + 1) r x' y') :
    ((2 * P + 1 : ℕ) : ℤ) ∣ (x : ℤ) + s * x' ∧ ((2 * P + 1 : ℕ) : ℤ) ∣ (y : ℤ) + s * y' := by
  have mA := wbA_mod hm r x y
  have mA' := wbA_mod hm r x' y'
  have mB := wbB_mod hm r x y
  have mB' := wbB_mod hm r x' y'
  generalize wbA (2 * P + 1) r x y = A at *
  generalize wbA (2 * P + 1) r x' y' = A' at *
  generalize wbB (2 * P + 1) r x y = B at *
  generalize wbB (2 * P + 1) r x' y' = B' at *
  have s1 : ((2 * P + 1 : ℕ) : ℤ) ∣ (Cx.dlU (2 * P + 1) x y + s * Cx.dlU (2 * P + 1) x' y')
      - (Cx.dlV (2 * P + 1) r x y + s * Cx.dlV (2 * P + 1) r x' y') :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub (Dvd.dvd.mul_left hA 4) mA) (Dvd.dvd.mul_left mA' s)) (by ring)
  have s2 : ((2 * P + 1 : ℕ) : ℤ) ∣ (Cx.dlU (2 * P + 1) x y + s * Cx.dlU (2 * P + 1) x' y')
      + (Cx.dlV (2 * P + 1) r x y + s * Cx.dlV (2 * P + 1) r x' y') :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add mB (Dvd.dvd.mul_left mB' s)) (Dvd.dvd.mul_left hB 4)) (by ring)
  have hU := dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Dvd.dvd.mul_left (Int.dvd_add s1 s2) 2)
    (by ring : 4 * (Cx.dlU (2 * P + 1) x y + s * Cx.dlU (2 * P + 1) x' y') = _))
  have hV := dvd_of_dvd_four hm (Cx.dvd_of_eq_lin _ (Dvd.dvd.mul_left (Int.dvd_sub s2 s1) 2)
    (by ring : 4 * (Cx.dlV (2 * P + 1) r x y + s * Cx.dlV (2 * P + 1) r x' y') = _))
  have hu : ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlU (2 * P + 1) x y - ((x : ℤ) + y) * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) :=
    Cx.emod_dvd_sub _ _
  have hu' : ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlU (2 * P + 1) x' y' - ((x' : ℤ) + y') * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) :=
    Cx.emod_dvd_sub _ _
  have hv : ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlV (2 * P + 1) r x y - ((y : ℤ) - x) * r * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) :=
    Cx.emod_dvd_sub _ _
  have hv' : ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlV (2 * P + 1) r x' y' - ((y' : ℤ) - x') * r * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) :=
    Cx.emod_dvd_sub _ _
  have hH : ((2 * P + 1 : ℕ) : ℤ) ∣ (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) → False := p_ndvd_half hP
  generalize (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) = H at *
  have d1 : ((2 * P + 1 : ℕ) : ℤ) ∣ (((x : ℤ) + s * x') + ((y : ℤ) + s * y')) * H :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub hU hu) (Dvd.dvd.mul_left hu' s)) (by ring)
  have d2 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((((y : ℤ) + s * y') - ((x : ℤ) + s * x')) * r) * H :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub hV hv) (Dvd.dvd.mul_left hv' s)) (by ring)
  have e1 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((x : ℤ) + s * x') + ((y : ℤ) + s * y') := by
    rcases zdvd_mulP hp _ _ d1 with h | h
    · exact h
    · exact (hH h).elim
  have e2 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((y : ℤ) + s * y') - ((x : ℤ) + s * x') := by
    rcases zdvd_mulP hp _ _ d2 with h | h
    · rcases zdvd_mulP hp _ _ h with h' | h'
      · exact h'
      · exact (HeckeC3Cx.not_dvd_r hp hr' (Int.ofNat_dvd.mp h')).elim
    · exact (hH h).elim
  have ex : ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * ((x : ℤ) + s * x') := Cx.dvd_of_eq_lin _ (Int.dvd_sub e1 e2) (by ring)
  have ey : ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * ((y : ℤ) + s * y') := Cx.dvd_of_eq_lin _ (Int.dvd_add e1 e2) (by ring)
  constructor
  · rcases zdvd_mulP hp _ _ ex with h | h
    · exact (p_ndvd_two hP h).elim
    · exact h
  · rcases zdvd_mulP hp _ _ ey with h | h
    · exact (p_ndvd_two hP h).elim
    · exact h

theorem aux_sum {P x x' : ℕ} (hx1 : 1 ≤ x) (hxP : x ≤ P) (hx1' : 1 ≤ x') (hxP' : x' ≤ P)
    (h : ((2 * P + 1 : ℕ) : ℤ) ∣ (x : ℤ) + 1 * x') : False := by
  rw [one_mul] at h
  have h0 : (0 : ℤ) < (x : ℤ) + x' := by omega
  have := Int.le_of_dvd h0 h
  omega

theorem aux_diff {p x x' : ℕ} (hx : x < p) (hx' : x' < p) (h : (p : ℤ) ∣ (x : ℤ) + (-1) * x') : x = x' := by
  rcases Nat.le_total x' x with hle | hle
  · have e : (((x - x' : ℕ) : ℤ)) = (x : ℤ) + (-1) * x' := by rw [Nat.cast_sub hle]; ring
    rw [← e] at h
    have := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h) (by omega)
    omega
  · have e : (((x' - x : ℕ) : ℤ)) = -((x : ℤ) + (-1) * x') := by rw [Nat.cast_sub hle]; ring
    have h' : (p : ℤ) ∣ ((x' - x : ℕ) : ℤ) := by rw [e]; exact dvd_neg.mpr h
    have := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h') (by omega)
    omega

/-! ## 2. Sums and differences of torsion points -/

theorem wB_add (P r x y x' y' : ℕ) :
    Cx.Eqv (wB (2 * P + 1) r x y + wB (2 * P + 1) r x' y')
      (Cx.apz (wbA (2 * P + 1) r x y + 1 * wbA (2 * P + 1) r x' y') (wbB (2 * P + 1) r x y + 1 * wbB (2 * P + 1) r x' y') (2 * P)) := by
  apply eqv_of_eq
  rw [← CxQ.mk_add]
  change ((wbA (2 * P + 1) r x y : CxQ) + CxQ.i * (wbB (2 * P + 1) r x y : CxQ))
      * CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P + 1 : ℕ) : ℤ))))
      + ((wbA (2 * P + 1) r x' y' : CxQ) + CxQ.i * (wbB (2 * P + 1) r x' y' : CxQ))
      * CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P + 1 : ℕ) : ℤ))))
    = CxQ.mk (CxQ.cq (Cx.apq (wbA (2 * P + 1) r x y + 1 * wbA (2 * P + 1) r x' y') (2 * P)))
      + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq (wbB (2 * P + 1) r x y + 1 * wbB (2 * P + 1) r x' y') (2 * P)))
  rw [mk_apq, mk_apq]
  have e : (((2 * P + 1 : ℕ) : ℤ)) = ((2 * P : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e]
  push_cast
  ring

theorem wB_sub (P r x y x' y' : ℕ) :
    Cx.Eqv (wB (2 * P + 1) r x y + -wB (2 * P + 1) r x' y')
      (Cx.apz (wbA (2 * P + 1) r x y + (-1) * wbA (2 * P + 1) r x' y') (wbB (2 * P + 1) r x y + (-1) * wbB (2 * P + 1) r x' y') (2 * P)) := by
  apply eqv_of_eq
  rw [← CxQ.mk_add, ← CxQ.mk_neg]
  change ((wbA (2 * P + 1) r x y : CxQ) + CxQ.i * (wbB (2 * P + 1) r x y : CxQ))
      * CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P + 1 : ℕ) : ℤ))))
      + -(((wbA (2 * P + 1) r x' y' : CxQ) + CxQ.i * (wbB (2 * P + 1) r x' y' : CxQ))
      * CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P + 1 : ℕ) : ℤ)))))
    = CxQ.mk (CxQ.cq (Cx.apq (wbA (2 * P + 1) r x y + (-1) * wbA (2 * P + 1) r x' y') (2 * P)))
      + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq (wbB (2 * P + 1) r x y + (-1) * wbB (2 * P + 1) r x' y') (2 * P)))
  rw [mk_apq, mk_apq]
  have e : (((2 * P + 1 : ℕ) : ℤ)) = ((2 * P : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e]
  push_cast
  ring

/-! ## 3. Apartness -/

/-- **Distinct transversal labels have apart base values.** For `1 ≤ x, x' ≤ P`, `1 ≤ y, y' ≤ 2P`,
`(x, y) ≠ (x', y')`: `x(x, y) − x(x', y')` is invertible in `CxQ`. -/
theorem xv_apart {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) {x y x' y' : ℕ} (hx1 : 1 ≤ x) (hxP : x ≤ P) (hy1 : 1 ≤ y) (hyP : y ≤ 2 * P)
    (hx1' : 1 ≤ x') (hxP' : x' ≤ P) (hy1' : 1 ≤ y') (hyP' : y' ≤ 2 * P) (hne : x ≠ x' ∨ y ≠ y') :
    ∃ u, (xv P r hP hm hr' h2k (x, y) - xv P r hP hm hr' h2k (x', y')) * u = 1 := by
  have hT := torDataB P r hP ((P / 2 : ℕ) : ℤ) hm hr' P hP (tP P) h2k
  have hx : x < 2 * P + 1 := by omega
  have hy : y < 2 * P + 1 := by omega
  have hx' : x' < 2 * P + 1 := by omega
  have hy' : y' < 2 * P + 1 := by omega
  have hS := hT x y hx hy (Or.inl (Nat.pos_iff_ne_zero.mp hx1))
  have hS' := hT x' y' hx' hy' (Or.inl (Nat.pos_iff_ne_zero.mp hx1'))
  have hz : xn (wB (2 * P + 1) r x y) = xv P r hP hm hr' h2k (x, y) * xd (wB (2 * P + 1) r x y) :=
    CxQ.mk_eq_mk hS.1
  have hw : xn (wB (2 * P + 1) r x' y') = xv P r hP hm hr' h2k (x', y') * xd (wB (2 * P + 1) r x' y') :=
    CxQ.mk_eq_mk hS'.1
  have hadd := xadd_D (wB (2 * P + 1) r x y) (wB (2 * P + 1) r x' y')
  have hnp : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ wbA (2 * P + 1) r x y + 1 * wbA (2 * P + 1) r x' y' ∧
      (((2 * P : ℕ) : ℤ) + 1) ∣ wbB (2 * P + 1) r x y + 1 * wbB (2 * P + 1) r x' y') := by
    rintro ⟨h1, h2⟩
    rw [ep_cast] at h1 h2
    exact aux_sum hx1 hxP hx1' hxP' (lab_lin 1 hp hP hm hr' h1 h2).1
  have hnm : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ wbA (2 * P + 1) r x y + (-1) * wbA (2 * P + 1) r x' y' ∧
      (((2 * P : ℕ) : ℤ) + 1) ∣ wbB (2 * P + 1) r x y + (-1) * wbB (2 * P + 1) r x' y') := by
    rintro ⟨h1, h2⟩
    rw [ep_cast] at h1 h2
    have k := lab_lin (-1) hp hP hm hr' h1 h2
    rcases hne with h | h
    · exact h (aux_diff hx hx' k.1)
    · exact h (aux_diff hy hy' k.2)
  obtain ⟨ip, hip⟩ := (uu_apz hnp (wB_add P r x y x' y')).2
  obtain ⟨im, him⟩ := (uu_apz hnm (wB_sub P r x y x' y')).2
  have hit := t0_inv
  generalize xd (wB (2 * P + 1) r x y + wB (2 * P + 1) r x' y') = Xp at hadd hip
  generalize xd (wB (2 * P + 1) r x y + -wB (2 * P + 1) r x' y') = Xm at hadd him
  generalize CxQ.mk Cx.dT' = it at hit
  rw [hz, hw] at hadd
  generalize xv P r hP hm hr' h2k (x, y) = a at hadd ⊢
  generalize xv P r hP hm hr' h2k (x', y') = b at hadd ⊢
  generalize xd (wB (2 * P + 1) r x y) = dz at hadd ⊢
  generalize xd (wB (2 * P + 1) r x' y') = dw at hadd ⊢
  have h1 : (dz * (b * dw) - a * dz * dw) ^ 2 * (it ^ 4 * ip * im) = 1 := by
    rw [← hadd]
    linear_combination (t0 * it) ^ 4 * (Xp * ip) * him + (t0 * it) ^ 4 * hip
      + ((t0 * it) ^ 3 + (t0 * it) ^ 2 + t0 * it + 1) * hit
  exact ⟨-(dz * dw * (dz * dw * (b - a)) * (it ^ 4 * ip * im)), by linear_combination h1⟩

/-! ## 4. The root datum from vanishing -/

/-- The transversal `lab j = (j / 2P + 1, j % 2P + 1)`. -/
def labT (P j : ℕ) : ℕ × ℕ := (j / (2 * P) + 1, j % (2 * P) + 1)

theorem labT_bd {P j : ℕ} (hP : 1 ≤ P) (hj : j < 2 * P * P) :
    1 ≤ (labT P j).1 ∧ (labT P j).1 ≤ P ∧ 1 ≤ (labT P j).2 ∧ (labT P j).2 ≤ 2 * P := by
  have h2P : 0 < 2 * P := by omega
  have hd : j / (2 * P) < P := (Nat.div_lt_iff_lt_mul h2P).2 (by rw [Nat.mul_comm P]; exact hj)
  have hmod : j % (2 * P) < 2 * P := Nat.mod_lt _ h2P
  unfold labT
  exact ⟨Nat.succ_pos _, hd, Nat.succ_pos _, hmod⟩

theorem labT_ne {P j k : ℕ} (hjk : j ≠ k) : (labT P j).1 ≠ (labT P k).1 ∨ (labT P j).2 ≠ (labT P k).2 := by
  by_cases h1 : (labT P j).1 = (labT P k).1
  · refine Or.inr fun h2 => hjk ?_
    unfold labT at h1 h2
    have e1 : j / (2 * P) = k / (2 * P) := Nat.succ.inj h1
    have e2 : j % (2 * P) = k % (2 * P) := Nat.succ.inj h2
    rw [← Nat.div_add_mod j (2 * P), ← Nat.div_add_mod k (2 * P), e1, e2]
  · exact Or.inl h1

/-- **The root datum from vanishing at the transversal** (`m + 1 = 2P²`): apartness is
`xv_apart`, so `RootPoly` needs only `F(x(lab j)) = 0`. -/
theorem rootPoly_of_vanish {P : ℕ} (hp : IsPrime (2 * P + 1)) {f : ℕ → GaussianInt} {lc : GaussianInt}
    {m : ℕ} (hmP : m + 1 = 2 * P * P)
    (hV : ∀ (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
      (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)), r < 2 * P + 1 →
      ∀ g1 g2 : ℕ, 1 ≤ g1 → g1 ≤ P → 1 ≤ g2 → g2 ≤ 2 * P →
        Fev (gi CxQ.i CxQ.i_sq) f lc (m + 1) (xv P r hP hm hr' h2k (g1, g2)) = 0) :
    RootPoly P f lc m := by
  intro r hP hm hr' h2k hrp
  refine ⟨labT P, fun j hj => ?_, fun j k hj hk hjk => ?_, fun j hj => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := labT_bd hP (hmP ▸ hj)
    exact ⟨Nat.pos_iff_ne_zero.mp b1, by omega, Nat.pos_iff_ne_zero.mp b3, by omega⟩
  · obtain ⟨b1, b2, b3, b4⟩ := labT_bd hP (hmP ▸ hj)
    obtain ⟨c1, c2, c3, c4⟩ := labT_bd hP (hmP ▸ hk)
    exact xv_apart hp hP hm hr' h2k b1 b2 b3 b4 c1 c2 c3 c4 (labT_ne hjk)
  · obtain ⟨b1, b2, b3, b4⟩ := labT_bd hP (hmP ▸ hj)
    exact hV r hP hm hr' h2k hrp _ _ b1 b2 b3 b4

end TDLean.Millennium.HeckeC3TorsorApart

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3TorsorApart.lab_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorApart.lab_lin

/-- info: 'TDLean.Millennium.HeckeC3TorsorApart.xv_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorApart.xv_apart

/-- info: 'TDLean.Millennium.HeckeC3TorsorApart.rootPoly_of_vanish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorApart.rootPoly_of_vanish

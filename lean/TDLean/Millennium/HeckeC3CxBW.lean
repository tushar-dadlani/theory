import TDLean.Millennium.HeckeC3CxB
import TDLean.Millennium.HeckeC3CxEll
import TDLean.Millennium.HeckeC3CxW
import TDLean.Constructive.CxEllOrbTors

/-!
# Route C, step C3-8 / heH′ step S5 (part 2): `wB` in C3-6/C3-7 form, `TorDataB`, `hXσ`, `OrbShape`

`docs/heH_scoping.md` §5, S5. With `p = 2P + 1 = 4m + 1` and the corrected torsion points
`wB v = (A_v + B_v i)/p` (`HeckeC3CxB`):

* **`wB_conj`**: `(2+2i)p·(z₂ + wB v) ≈ b₁ − b₂i`, i.e. **`z₂ + wB v = conj(β_v)/g`** exactly (`g = (2+2i)p`);
* **`wB_apz`**: `wB v ≈ apz A_v B_v (2P)` (C3-7's point `(A + Bi)/p`);
* **`wB_ndvd`**: a nonzero label has `¬(p ∣ A_v ∧ p ∣ B_v)` (from `lab_ndvd`);
* **`TorDataB`**, **`torOrbitB`**, **`torDXB`**, **`torDataB`**: C3-7's doubling orbits at `wB v`
  (`Cx.apOrbit`), with `x₀(v) = X(wB v)` and the inverses of `XD(wB v)`, unconditionally;
* **`hXsigB_of_tor`**, **`hXsig_torOrbitB`**: `X(σv) = −X(v)` for these orbits (`σ` acts by `−i` on `wB`, and
  `X(−iw) = −X(w)`);
* **`HvB`**, **`viB`**, **`orbShapeB_W`**: `OrbShape p r (torOrbitB …) (HvB P r) viB` with
  `HvB v = Hs(z₂ + apz A_v B_v (2P))` (`≈ Hs(z₂ + wB v)`, `HvB_wB`) and `viB = (1+i)·h⁻¹·½` (`h⁻¹ = id4h_inv`),
  at every nonzero label, **with no remaining hypotheses** beyond the label arithmetic and the period
  `2^k ≡ ±1 (mod p)` of the orbits: from `Cx.ell_ORB_tors` (C3-7) and `Hs_lat`. The σ- and σ³-terms swap
  roles relative to `orbShape_W` (`σ ↦ −i`).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. `z₂ + wB = conj(β)/g` and the C3-7 form -/

theorem mk_quarter : CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3))) * 4 = 1 := by
  have h := mk_cq_mul_den (Q.invSucc 3)
  change CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3))) * ((4 : ℤ) : CxQ) = ((1 : ℤ) : CxQ) at h
  push_cast at h
  exact h

/-- **`z₂ + wB v = conj(β_v)/g`**, in the inverse-free form `(2p + 2p·i)·(z₂ + wB v) ≈ b₁ − b₂·i`. -/
theorem wB_conj {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    Cx.Eqv ((Cx.ofZ (2 * p) + Cx.cI * Cx.ofZ (2 * p)) * (Cx.ellZ2 + wB p r x y))
      (Cx.ofZ (Cx.dlB1 p x y) + -(Cx.cI * Cx.ofZ (Cx.dlB2 p r x y))) := by
  have hp := p_pos_of4 hm
  have hA := wbA_mul hm r x y
  have hB := wbB_mul hm r x y
  have hb1 : (Cx.dlB1 p x y : ℤ) = (p : ℤ) + 2 * wbA p r x y - 2 * wbB p r x y := by omega
  have hb2 : (Cx.dlB2 p r x y : ℤ) = -(2 * wbA p r x y) - 2 * wbB p r x y := by omega
  apply eqv_of_eq
  change ((((2 * p : ℤ)) : CxQ) + CxQ.i * (((2 * p : ℤ)) : CxQ))
      * ((CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3))) + -(CxQ.i * CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3)))))
        + (((wbA p r x y : ℤ) : CxQ) + CxQ.i * ((wbB p r x y : ℤ) : CxQ)) * CxQ.mk (CxQ.cq (CxQ.qinv (p : ℤ))))
    = (((Cx.dlB1 p x y : ℕ) : ℤ) : CxQ) + -(CxQ.i * (((Cx.dlB2 p r x y : ℕ) : ℤ) : CxQ))
  rw [hb1, hb2]
  have hf := mk_quarter
  have hip := mk_qinv (d := (p : ℤ)) (by omega)
  have hi := CxQ.i_sq
  generalize CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3))) = f at hf ⊢
  generalize CxQ.mk (CxQ.cq (CxQ.qinv (p : ℤ))) = ip at hip ⊢
  push_cast
  linear_combination ((p : ℤ) : CxQ) * hf
    + 2 * (1 + CxQ.i) * (((wbA p r x y : ℤ) : CxQ) + CxQ.i * ((wbB p r x y : ℤ) : CxQ)) * hip
    + (2 * ((wbB p r x y : ℤ) : CxQ) - 2 * ((p : ℤ) : CxQ) * f) * hi

/-- **`wB` is C3-7's torsion point**: `wB p r x y ≈ apz A B (2P)` for `p = 2P + 1`. -/
theorem wB_apz (P r x y : ℕ) :
    Cx.Eqv (wB (2 * P + 1) r x y) (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)) := by
  apply eqv_of_eq
  change ((wbA (2 * P + 1) r x y : CxQ) + CxQ.i * (wbB (2 * P + 1) r x y : CxQ))
      * CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P + 1 : ℕ) : ℤ))))
    = CxQ.mk (CxQ.cq (Cx.apq (wbA (2 * P + 1) r x y) (2 * P)))
      + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq (wbB (2 * P + 1) r x y) (2 * P)))
  rw [mk_apq, mk_apq]
  have e : (((2 * P + 1 : ℕ) : ℤ)) = ((2 * P : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e]
  ring

/-- **Nonzero labels give `wB` off the lattice**: `¬(p ∣ A ∧ p ∣ B)`. -/
theorem wB_ndvd {P r x y : ℕ} {m : ℤ} (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1)
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ wbA (2 * P + 1) r x y ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ wbB (2 * P + 1) r x y) := by
  intro ⟨hA, hB⟩
  apply lab_ndvd hr hx hy hne
  have ep : (((2 * P : ℕ) : ℤ) + 1) = ((2 * P + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [ep] at hA hB ⊢
  have mA := wbA_mod hm r x y
  have mB := wbB_mod hm r x y
  have s1 : ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlU (2 * P + 1) x y - Cx.dlV (2 * P + 1) r x y :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left hA 4) mA) (by ring)
  have s2 : ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlU (2 * P + 1) x y + Cx.dlV (2 * P + 1) r x y :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub mB (Dvd.dvd.mul_left hB 4)) (by ring)
  have hU : ((2 * P + 1 : ℕ) : ℤ) ∣ 4 * Cx.dlU (2 * P + 1) x y :=
    Cx.dvd_of_eq_lin _ (Dvd.dvd.mul_left (Int.dvd_add s1 s2) 2) (by ring)
  have hV : ((2 * P + 1 : ℕ) : ℤ) ∣ 4 * Cx.dlV (2 * P + 1) r x y :=
    Cx.dvd_of_eq_lin _ (Dvd.dvd.mul_left (Int.dvd_sub s2 s1) 2) (by ring)
  exact ⟨dvd_of_dvd_four hm hU, dvd_of_dvd_four hm hV⟩

/-! ## 2. C3-7's orbits at `wB` -/

/-- **Torsion data at `wB`**: `(Ob v).xs 0 = X(wB v)` in value form and an inverse `dX v` of `XD(wB v)`. -/
def TorDataB (p r : ℕ) (Ob : ℕ → ℕ → InvOrbitCx) (dX : ℕ → ℕ → Cx) : Prop :=
  ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    Cx.Eqv (Cx.ellXN (wB p r x y)) ((Ob x y).xs 0 * Cx.ellXD (wB p r x y)) ∧
      Cx.Eqv (Cx.ellXD (wB p r x y) * dX x y) (Cx.ofR (R.ofQ 1))

/-- **C3-7's doubling orbits at the corrected torsion points** (`p = 2P + 1 = 4m + 1`), `x₀(v) = X(wB v)`. -/
def torOrbitB (P r : ℕ) (hP : 1 ≤ P) (m : ℤ) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1)
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (k : ℕ) (hk : 1 ≤ k) (t : ℤ) (h2k : Per2 P k t) (x y : ℕ) : InvOrbitCx :=
  if h : x < 2 * P + 1 ∧ y < 2 * P + 1 ∧ (x ≠ 0 ∨ y ≠ 0) then
    ofCxInv (Cx.apOrbit P (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (wB_ndvd hm hr h.1 h.2.1 h.2.2)
      k hk t h2k)
  else ofCxInv (Cx.apOrbit P 1 0 (ndvd_one P hP) k hk t h2k)

/-- The inverses of `XD(wB v)` (C3-7's `ap_XD_inv`). -/
def torDXB (P r : ℕ) (m : ℤ) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1)
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (x y : ℕ) : Cx :=
  if h : x < 2 * P + 1 ∧ y < 2 * P + 1 ∧ (x ≠ 0 ∨ y ≠ 0) then
    (Cx.ap_XD_inv (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)
      (Cx.ap_pos_of (wB_ndvd hm hr h.1 h.2.1 h.2.2))).v
  else Cx.ofR (R.ofQ 1)

theorem torOrbitB_eq {P r : ℕ} {hP : 1 ≤ P} {m : ℤ} {hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1}
    {hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1} {k : ℕ} {hk : 1 ≤ k} {t : ℤ} {h2k : Per2 P k t} {x y : ℕ}
    (h : x < 2 * P + 1 ∧ y < 2 * P + 1 ∧ (x ≠ 0 ∨ y ≠ 0)) :
    torOrbitB P r hP m hm hr k hk t h2k x y
      = ofCxInv (Cx.apOrbit P (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (wB_ndvd hm hr h.1 h.2.1 h.2.2)
          k hk t h2k) := by
  unfold torOrbitB
  rw [dif_pos h]

/-- **`TorDataB` for C3-7's orbits**, unconditionally. -/
theorem torDataB (P r : ℕ) (hP : 1 ≤ P) (m : ℤ) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1)
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (k : ℕ) (hk : 1 ≤ k) (t : ℤ) (h2k : Per2 P k t) :
    TorDataB (2 * P + 1) r (torOrbitB P r hP m hm hr k hk t h2k) (torDXB P r m hm hr) := by
  intro x y hx hy hne
  have h : x < 2 * P + 1 ∧ y < 2 * P + 1 ∧ (x ≠ 0 ∨ y ≠ 0) := ⟨hx, hy, hne⟩
  have ew := wB_apz P r x y
  unfold torOrbitB torDXB
  rw [dif_pos h, dif_pos h, ofCxInv_xs]
  have h0 := Cx.apOrbit_xs0 P _ _ (wB_ndvd hm hr h.1 h.2.1 h.2.2) k hk t h2k
  have hs := Cx.apXv_spec (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P
    (Cx.ap_pos_of (wB_ndvd hm hr h.1 h.2.1 h.2.2))
  have hd := (Cx.ap_XD_inv (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)
      (Cx.ap_pos_of (wB_ndvd hm hr h.1 h.2.1 h.2.2))).spec
  refine ⟨?_, ?_⟩
  · exact Cx.eqv_trans (Cx.ellXN_congr ew) (Cx.eqv_trans hs
      (Cx.mul_respects (Cx.eqv_symm h0) (Cx.ellXD_congr (Cx.eqv_symm ew))))
  · exact Cx.eqv_trans (Cx.mul_respects (Cx.ellXD_congr ew) (Cx.eqv_refl _)) hd

/-- **`hXσ` from torsion data at `wB`**: `X(wB σv) = −X(wB v)` (`σ` is `−i` on `wB`; `ID2` across a lattice
shift). Exactly the `hXσ` hypothesis of `sixteen_dvd_birch_analytic` for `fun x y => (Ob x y).toQ`. -/
theorem hXsigB_of_tor {p r : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (hp : IsPrime p) (hrp : r < p)
    (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    {Ob : ℕ → ℕ → InvOrbitCx} {dX : ℕ → ℕ → Cx} (hT : TorDataB p r Ob dX) :
    ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob (r * x % p) ((p - r) * y % p)).toQ).xs 0 = -((Ob x y).toQ).xs 0 := by
  intro x y hx hy hne
  have hr' : (p : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1
  have hx' : r * x % p < p := Nat.mod_lt _ hp0
  have hy' : (p - r) * y % p < p := Nat.mod_lt _ hp0
  have hne' := sig_ne hp (Nat.le_of_lt hrp) hr' hx hy hne
  obtain ⟨a, b, hw⟩ := wB_sig' hm (Nat.le_of_lt hrp) hr' x y
  have h := CxQ.mk_eq_mk (ellX_sig_v_uncond hw (hT _ _ hx' hy' hne').1 (hT x y hx hy hne).1
    (hT x y hx hy hne).2)
  rw [InvOrbitCx.toQ_xs, InvOrbitCx.toQ_xs]
  change CxQ.mk ((Ob x y).xs 0) = -CxQ.mk ((Ob (r * x % p) ((p - r) * y % p)).xs 0) at h
  linear_combination h

/-- **`hXσ` for C3-7's orbits at `wB`, unconditional** (given the period `2^k ≡ ±1 (mod p)`). -/
theorem hXsig_torOrbitB (P r : ℕ) (hP : 1 ≤ P) (hp : IsPrime (2 * P + 1)) (hrp : r < 2 * P + 1)
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1) (m : ℤ) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1)
    (k : ℕ) (hk : 1 ≤ k) (t : ℤ) (h2k : Per2 P k t) :
    ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) →
      ((torOrbitB P r hP m hm (by rw [← pow_two]; exact hr) k hk t h2k (r * x % (2 * P + 1))
        ((2 * P + 1 - r) * y % (2 * P + 1))).toQ).xs 0
        = -((torOrbitB P r hP m hm (by rw [← pow_two]; exact hr) k hk t h2k x y).toQ).xs 0 :=
  hXsigB_of_tor hm hp hrp hr (torDataB P r hP m hm _ k hk t h2k)

/-! ## 3. `OrbShape` at `wB` -/

/-- `ϖ⁻¹ = (1+i)·h⁻¹·½`, with C3-7's inverse of `h = id4h`. -/
def viB : Cx := viW Cx.id4h_inv.v

/-- `Hv v = H(z₂ + wB v)`, in C3-7's form `Hs(z₂ + apz A B (2P))` (rate `8P + 3`, `Cx.la_zp`). -/
def HvB (P r x y : ℕ) : Cx :=
  Cx.Hs (8 * P + 3) (Cx.ellZ2 + Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P))
    (Cx.la_zp _ _ P)

/-- `HvB v ≈ Hs(z₂ + wB v)` for any rate and any `LA` proof. -/
theorem HvB_wB (P r x y : ℕ) {k : ℕ} (hz : Cx.LA k (Cx.ellZ2 + wB (2 * P + 1) r x y)) :
    Cx.Eqv (Cx.Hs k (Cx.ellZ2 + wB (2 * P + 1) r x y) hz) (HvB P r x y) := by
  unfold HvB
  refine Hs_lat (m := 0) (n := 0) _ hz (eqv_of_eq ?_)
  have q := CxQ.mk_eq_mk (wB_apz P r x y)
  simp only [mkA, mkM, mkZ, q, mk_cI]
  push_cast
  ring

/-- `w' ≈ u + γ`, `w ≈ v` (for `w`, `u`, `v` related as below) ⇒ `z₂ + w'_apz ≈ (z₂ + f(v)) + γ`. -/
theorem z2_lat_of {a w a' w' u : Cx} {m n : ℤ} (ha : Cx.Eqv w a) (ha' : Cx.Eqv w' a')
    (e : Cx.Eqv w' (u + (Cx.ofZ m + Cx.cI * Cx.ofZ n))) (f : CxQ → CxQ) (hu : CxQ.mk u = f (CxQ.mk w))
    (z : Cx) (hz : CxQ.mk z = f (CxQ.mk a)) :
    Cx.Eqv (Cx.ellZ2 + a') ((Cx.ellZ2 + z) + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  apply eqv_of_eq
  have q := CxQ.mk_eq_mk e
  have qa := CxQ.mk_eq_mk ha
  have qa' := CxQ.mk_eq_mk ha'
  simp only [mkA, mkM, mkZ, mk_cI] at q ⊢
  rw [← qa', q, hu, hz, qa]
  ring

/-- **`OrbShape` at the corrected torsion points, unconditional**: for `p = 2P + 1 = 4m + 1` prime,
`r² ≡ −1`, and the period `2^k = ±1 + pt`, C3-6's (ORB) holds at every nonzero label with
`Hv = HvB P r` (`H(z₂ + wB v)`), `vi = viB` (`ϖ⁻¹`) and C3-7's orbits `torOrbitB` (`x₀(v) = X(wB v)`). -/
theorem orbShapeB_W (P r : ℕ) (hP : 1 ≤ P) (hp : IsPrime (2 * P + 1)) (hrp : r < 2 * P + 1)
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (m : ℤ) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1)
    (k : ℕ) (hk : 1 ≤ k) (t : ℤ) (h2k : Per2 P k t) :
    OrbShape (2 * P + 1) r (torOrbitB P r hP m hm hr k hk t h2k) (HvB P r) viB := by
  intro x y hx hy hne s hs
  have h : x < 2 * P + 1 ∧ y < 2 * P + 1 ∧ (x ≠ 0 ∨ y ≠ 0) := ⟨hx, hy, hne⟩
  have hab := wB_ndvd hm hr hx hy hne
  have hO := CxQ.mk_eq_mk (Cx.ell_ORB_tors (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P hab)
  -- the three rotated labels
  obtain ⟨m1, n1, e1⟩ := wB_sig hm hrp.le hr x y
  obtain ⟨m2, n2, e2⟩ := wB_sig2 hm r x y
  obtain ⟨m3, n3, e3⟩ := wB_sig3 hm hrp.le hr x y
  have w0 := wB_apz P r x y
  have H1 := Hs_lat (Cx.la_zmi (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P)
    (Cx.la_zp (wbA (2 * P + 1) r (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1)))
      (wbB (2 * P + 1) r (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1))) P)
    (z2_lat_of w0 (wB_apz P r _ _) e1 (fun z => -(CxQ.i * z)) rfl _ rfl)
  have H2 := Hs_lat (Cx.la_zm (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P)
    (Cx.la_zp (wbA (2 * P + 1) r ((2 * P + 1 - 1) * x % (2 * P + 1)) ((2 * P + 1 - 1) * y % (2 * P + 1)))
      (wbB (2 * P + 1) r ((2 * P + 1 - 1) * x % (2 * P + 1)) ((2 * P + 1 - 1) * y % (2 * P + 1))) P)
    (z2_lat_of w0 (wB_apz P r _ _) e2 (fun z => -z) rfl _ rfl)
  have H3 := Hs_lat (Cx.la_zpi (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P)
    (Cx.la_zp (wbA (2 * P + 1) r ((2 * P + 1 - r) * x % (2 * P + 1)) (r * y % (2 * P + 1)))
      (wbB (2 * P + 1) r ((2 * P + 1 - r) * x % (2 * P + 1)) (r * y % (2 * P + 1))) P)
    (z2_lat_of w0 (wB_apz P r _ _) e3 (fun z => CxQ.i * z) rfl _ rfl)
  have q1 := CxQ.mk_eq_mk H1
  have q2 := CxQ.mk_eq_mk H2
  have q3 := CxQ.mk_eq_mk H3
  -- the orbit value is C3-7's `apXv4`
  have hab' := Cx.a4_red_pos hab
  have hx0 := Cx.apOrbit_xs0 P _ _ hab k hk t h2k
  have hs0 := Cx.apXv_spec (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P (Cx.ap_pos_of hab)
  have hs4 := Cx.apXv4_spec (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P hab'
  have hd := (Cx.ap_XD_inv (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P) (Cx.ap_pos_of hab)).spec
  have hsp := (Cx.apXp_inv (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P hab').spec
  rw [torOrbitB_eq h, ofCxInv_xs] at hs ⊢
  have qx0 := CxQ.mk_eq_mk hx0
  have qs0 := CxQ.mk_eq_mk hs0
  have qs4 := CxQ.mk_eq_mk hs4
  have qd := CxQ.mk_eq_mk hd
  have qsp := CxQ.mk_eq_mk hsp
  have qs := CxQ.mk_eq_mk hs
  apply eqv_of_eq
  unfold HvB viB viW
  simp only [mkA, mkM, mkN, mk_cI, mk_one'] at hO q1 q2 q3 qs0 qs4 qd qsp qs ⊢
  generalize CxQ.mk (Cx.ellXN (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P))) = XN
    at qs0 qs4
  generalize CxQ.mk (Cx.ellXD (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P))) = XD
    at qs0 qs4 qd
  generalize CxQ.mk (Cx.apXv (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P (Cx.ap_pos_of hab)) = xa
    at qx0 qs0
  generalize CxQ.mk (Cx.apXv4 (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P hab') = x4
    at qs4 qsp hO
  generalize CxQ.mk ((Cx.apOrbit P (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) hab k hk t h2k).xs 0) = x0
    at qx0 qs ⊢
  generalize CxQ.mk (Cx.ap_XD_inv (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)
    (Cx.ap_pos_of hab)).v = d at qd
  generalize CxQ.mk (Cx.apXp_inv (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P hab').v = s0 at qsp hO
  generalize CxQ.mk s = s1 at qs ⊢
  -- `x0 = x4`, `s1 = s0`
  have ex : x0 = x4 := by
    rw [qx0]
    linear_combination d * qs4 - d * qs0 - (xa - x4) * qd
  subst ex
  have es : s1 = s0 := by linear_combination s0 * qs - s1 * qsp
  subst es
  rw [q1, q2, q3]
  linear_combination hO

end TDLean.Millennium.HeckeC3Cx

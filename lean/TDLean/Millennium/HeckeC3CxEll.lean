import TDLean.Millennium.HeckeC3CxTor
import TDLean.Constructive.CxEllOrbit

/-!
# Route C, step C3-8 (part 4, world O): C3-7's orbits at the torsion labels, `TorData`, `hXσ`

Uses C3-7 (`CxEllOrbit`, `CxEllApart2/3`) and the CM law `Cx.ellCM`:

* **`ellX_sig_v_uncond`**, **`hXsig_of_tor_uncond`**: `HeckeC3CxTor` with `hCM := Cx.ellCM`;
* **`ofCxInv : Cx.CxInvOrbit → InvOrbitCx`** (the same fields), so `(ofCxInv O).toQ : InvOrbit CxQ` with
  `xs j = mk (O.xs j)` (`ofCxInv_toQ_xs`);
* **`wpt_apz`**: for `p = 2P + 1`, `wpt p r x y ≈ apz (dlU) (dlV) (2P)` (C3-7's point `(a + bi)/p`);
* **`lab_ndvd`**: a nonzero label `(x, y)` has `¬(p ∣ dlU ∧ p ∣ dlV)` (`r² ≡ −1`, `p` odd);
* **`torOrbit`**: the family `v ↦ ofCxInv (apOrbit P (dlU v) (dlV v) _ k hk t h2k)` (any fixed orbit at the zero
  label), for one `k ≥ 1`, `2^k = ±1 + pt`;
* **`torData`**: `TorData p r (torOrbit …) (torDX …)`, unconditionally (values `apOrbit_xs0`, `apXv_spec`;
  inverses `ap_XD_inv`);
* **`hXsig_torOrbit`**: **`hXσ` for these orbits, unconditional** (modulo the period `2^k ≡ ±1 (mod p)`).

World O imports `CxEllDup` (via C3-7) and `CxEllCM`, so it can be imported neither next to `HeckeC3Norm` nor
next to `CxEllID4b`; its outputs cross over as the `Prop`s `TorData` and `hXσ` (stated in the base files).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Unconditional `X(σv) = −X(v)` -/

/-- **ID2 across a lattice shift, value form, unconditional.** -/
theorem ellX_sig_v_uncond {w w' x x' d' : Cx} {m n : ℤ}
    (hw : Cx.Eqv w' (Cx.cI * w + (Cx.ofZ m + Cx.cI * Cx.ofZ n)))
    (hx : Cx.Eqv (Cx.ellXN w) (x * Cx.ellXD w)) (hx' : Cx.Eqv (Cx.ellXN w') (x' * Cx.ellXD w'))
    (hd' : Cx.Eqv (Cx.ellXD w' * d') (Cx.ofR (R.ofQ 1))) : Cx.Eqv x' (-x) :=
  ellX_sig_v Cx.ellCM hw hx hx' hd'

/-- **`hXσ` from torsion data, unconditional.** -/
theorem hXsig_of_tor_uncond {p r : ℕ} (hp : IsPrime p) (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    {Ob : ℕ → ℕ → InvOrbitCx} {dX : ℕ → ℕ → Cx} (hT : TorData p r Ob dX) :
    ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob (r * x % p) ((p - r) * y % p)).toQ).xs 0 = -((Ob x y).toQ).xs 0 :=
  hXsig_of_tor Cx.ellCM hp hrp hr hT

/-! ## 2. C3-7's orbits -/

/-- **Adapter**: C3-7's `Cx.CxInvOrbit` is an `InvOrbitCx` (identical fields). -/
def ofCxInv (O : Cx.CxInvOrbit) : InvOrbitCx where
  xs := O.xs
  k := O.k
  hk := O.hk
  step := O.step
  per := O.per
  xinv := O.xinv
  minv := O.minv
  hx := O.hx
  hm := O.hm

theorem ofCxInv_xs (O : Cx.CxInvOrbit) (j : ℕ) : (ofCxInv O).xs j = O.xs j := rfl

/-- **`Cx.CxInvOrbit → InvOrbit CxQ`.** -/
theorem ofCxInv_toQ_xs (O : Cx.CxInvOrbit) (j : ℕ) : (ofCxInv O).toQ.xs j = CxQ.mk (O.xs j) := rfl

/-- `mk (A/(N+1)) = A·mk(1/(N+1))`. -/
theorem mk_apq (A : ℤ) (N : ℕ) :
    CxQ.mk (CxQ.cq (Cx.apq A N)) = (A : CxQ) * CxQ.mk (CxQ.cq (CxQ.qinv ((N : ℤ) + 1))) := by
  have h1 := mk_cq_mul_den (Cx.apq A N)
  have h2 := mk_qinv (d := (N : ℤ) + 1) (by omega)
  change CxQ.mk (CxQ.cq (Cx.apq A N)) * (((N + 1 : ℕ) : ℤ) : CxQ) = (A : CxQ) at h1
  have e : (((N + 1 : ℕ) : ℤ) : CxQ) = (((N : ℤ) + 1 : ℤ) : CxQ) := by push_cast; ring
  rw [e] at h1
  generalize CxQ.mk (CxQ.cq (CxQ.qinv ((N : ℤ) + 1))) = ip at h2 ⊢
  linear_combination ip * h1 - CxQ.mk (CxQ.cq (Cx.apq A N)) * h2

/-- **`wpt` is C3-7's torsion point**: `wpt p r x y ≈ apz (dlU) (dlV) (2P)` for `p = 2P + 1`. -/
theorem wpt_apz (P r x y : ℕ) :
    Cx.Eqv (wpt (2 * P + 1) r x y) (Cx.apz (Cx.dlU (2 * P + 1) x y) (Cx.dlV (2 * P + 1) r x y) (2 * P)) := by
  apply eqv_of_eq
  change ((Cx.dlU (2 * P + 1) x y : CxQ) + CxQ.i * (Cx.dlV (2 * P + 1) r x y : CxQ))
      * CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P + 1 : ℕ) : ℤ))))
    = CxQ.mk (CxQ.cq (Cx.apq (Cx.dlU (2 * P + 1) x y) (2 * P)))
      + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq (Cx.dlV (2 * P + 1) r x y) (2 * P)))
  rw [mk_apq, mk_apq]
  have e : (((2 * P + 1 : ℕ) : ℤ)) = ((2 * P : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e]
  ring

/-- **Nonzero labels give points off the lattice**: `¬(p ∣ dlU ∧ p ∣ dlV)`. -/
theorem lab_ndvd {P r x y : ℕ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ Cx.dlU (2 * P + 1) x y ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ Cx.dlV (2 * P + 1) r x y) := by
  intro ⟨hU, hV⟩
  have ep : (((2 * P : ℕ) : ℤ) + 1) = ((2 * P + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [ep] at hU hV
  have hh : (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) = (P : ℤ) + 1 := by
    have : (2 * P + 1 + 1) / 2 = P + 1 := by omega
    rw [this]; push_cast; ring
  unfold Cx.dlU at hU
  unfold Cx.dlV at hV
  have e1 := Cx.emod_dvd_sub (((x : ℤ) + y) * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ)) ((2 * P + 1 : ℕ) : ℤ)
  have e2 := Cx.emod_dvd_sub (((y : ℤ) - x) * r * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ)) ((2 * P + 1 : ℕ) : ℤ)
  rw [hh] at e1 e2 hU hV
  have a1 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((x : ℤ) + y) * ((P : ℤ) + 1) :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub hU e1) (by ring)
  have a2 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((y : ℤ) - x) * r * ((P : ℤ) + 1) :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub hV e2) (by ring)
  have b1 : ((2 * P + 1 : ℕ) : ℤ) ∣ (x : ℤ) + y :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left a1 2) (Int.dvd_mul_right _ ((x : ℤ) + y))) (by push_cast; ring)
  have b2 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((y : ℤ) - x) * r :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left a2 2) (Int.dvd_mul_right _ (((y : ℤ) - x) * r))) (by push_cast; ring)
  have b3 : ((2 * P + 1 : ℕ) : ℤ) ∣ (y : ℤ) - x :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left hr ((y : ℤ) - x)) (Dvd.dvd.mul_left b2 (r : ℤ))) (by ring)
  have b4 : ((2 * P + 1 : ℕ) : ℤ) ∣ (y : ℤ) :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left (Int.dvd_add b1 b3) ((P : ℤ) + 1))
      (Int.dvd_mul_right _ (y : ℤ))) (by push_cast; ring)
  have b5 : ((2 * P + 1 : ℕ) : ℤ) ∣ (x : ℤ) := Cx.dvd_of_eq_lin _ (Int.dvd_sub b1 b4) (by ring)
  have hy0 : y = 0 := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp b4) hy
  have hx0 : x = 0 := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp b5) hx
  rcases hne with h | h
  · exact h hx0
  · exact h hy0

/-- `p ∤ 1`, for the orbit at the zero label. -/
theorem ndvd_one (P : ℕ) (hP : 1 ≤ P) :
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ (1 : ℤ) ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ (0 : ℤ)) := by
  intro ⟨h, _⟩
  have := Int.le_of_dvd (by decide) h
  omega

/-- The period hypothesis of C3-7: `2^k = ±1 + pt`. -/
abbrev Per2 (P k : ℕ) (t : ℤ) : Prop :=
  (2 : Int) ^ k = 1 + (((2 * P : Nat) : Int) + 1) * t ∨ (2 : Int) ^ k = -1 + (((2 * P : Nat) : Int) + 1) * t

/-- **C3-7's doubling orbits at the torsion labels** (`p = 2P + 1`), `x₀(v) = X(wpt v)`. -/
def torOrbit (P r : ℕ) (hP : 1 ≤ P) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (k : ℕ) (hk : 1 ≤ k) (t : ℤ) (h2k : Per2 P k t) (x y : ℕ) : InvOrbitCx :=
  if h : x < 2 * P + 1 ∧ y < 2 * P + 1 ∧ (x ≠ 0 ∨ y ≠ 0) then
    ofCxInv (Cx.apOrbit P (Cx.dlU (2 * P + 1) x y) (Cx.dlV (2 * P + 1) r x y) (lab_ndvd hr h.1 h.2.1 h.2.2)
      k hk t h2k)
  else ofCxInv (Cx.apOrbit P 1 0 (ndvd_one P hP) k hk t h2k)

/-- The inverses of `XD(wpt v)` (C3-7's `ap_XD_inv`). -/
def torDX (P r : ℕ) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (x y : ℕ) : Cx :=
  if h : x < 2 * P + 1 ∧ y < 2 * P + 1 ∧ (x ≠ 0 ∨ y ≠ 0) then
    (Cx.ap_XD_inv (Cx.dlU (2 * P + 1) x y) (Cx.dlV (2 * P + 1) r x y) (2 * P)
      (Cx.ap_pos_of (lab_ndvd hr h.1 h.2.1 h.2.2))).v
  else Cx.ofR (R.ofQ 1)

/-- **`TorData` for C3-7's orbits**, unconditionally. -/
theorem torData (P r : ℕ) (hP : 1 ≤ P) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (k : ℕ) (hk : 1 ≤ k) (t : ℤ) (h2k : Per2 P k t) :
    TorData (2 * P + 1) r (torOrbit P r hP hr k hk t h2k) (torDX P r hr) := by
  intro x y hx hy hne
  have h : x < 2 * P + 1 ∧ y < 2 * P + 1 ∧ (x ≠ 0 ∨ y ≠ 0) := ⟨hx, hy, hne⟩
  have ew := wpt_apz P r x y
  unfold torOrbit torDX
  rw [dif_pos h, dif_pos h, ofCxInv_xs]
  have h0 := Cx.apOrbit_xs0 P _ _ (lab_ndvd hr h.1 h.2.1 h.2.2) k hk t h2k
  have hs := Cx.apXv_spec (Cx.dlU (2 * P + 1) x y) (Cx.dlV (2 * P + 1) r x y) P
    (Cx.ap_pos_of (lab_ndvd hr h.1 h.2.1 h.2.2))
  have hd := (Cx.ap_XD_inv (Cx.dlU (2 * P + 1) x y) (Cx.dlV (2 * P + 1) r x y) (2 * P)
      (Cx.ap_pos_of (lab_ndvd hr h.1 h.2.1 h.2.2))).spec
  refine ⟨?_, ?_⟩
  · exact Cx.eqv_trans (Cx.ellXN_congr ew) (Cx.eqv_trans hs
      (Cx.mul_respects (Cx.eqv_symm h0) (Cx.ellXD_congr (Cx.eqv_symm ew))))
  · exact Cx.eqv_trans (Cx.mul_respects (Cx.ellXD_congr ew) (Cx.eqv_refl _)) hd

/-- **`hXσ` for C3-7's orbits at the torsion labels, unconditional** (given the period `2^k ≡ ±1 (mod p)`):
exactly the `hXσ` hypothesis of `sixteen_dvd_birch_analytic` for `fun x y => (torOrbit … x y).toQ`. -/
theorem hXsig_torOrbit (P r : ℕ) (hP : 1 ≤ P) (hp : IsPrime (2 * P + 1)) (hrp : r < 2 * P + 1)
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    (k : ℕ) (hk : 1 ≤ k) (t : ℤ) (h2k : Per2 P k t) :
    ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) →
      ((torOrbit P r hP (by rw [← pow_two]; exact hr) k hk t h2k (r * x % (2 * P + 1))
        ((2 * P + 1 - r) * y % (2 * P + 1))).toQ).xs 0
        = -((torOrbit P r hP (by rw [← pow_two]; exact hr) k hk t h2k x y).toQ).xs 0 :=
  hXsig_of_tor_uncond hp hrp hr (torData P r hP _ k hk t h2k)

end TDLean.Millennium.HeckeC3Cx

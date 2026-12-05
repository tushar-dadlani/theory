import TDLean.Millennium.HeckeC3Cx
import TDLean.Constructive.CxDistLabel
import TDLean.Constructive.CxEllX3
import TDLean.Factor.PureUnique

/-!
# Route C, step C3-8 (part 2): torsion indexing, the `[i]`-action, and `X(σv) = −X(v)`

Import-neutral base for the C3-8 bridge: it imports only `CxEllX3` of the elliptic tower, so it can be
imported next to `HeckeC3Norm`/`HeckeC5Assembly` (world N), next to `CxEllOrbit` (world O, C3-7, which imports
`CxEllDup`) and next to `CxEllID4b` (world W, C3-6, which imports `CxEllWr`). These three worlds are pairwise
incompatible (`Cx.cmW`: `CxEllThInt` vs `CxWeilEdgeLow`; `Cx.ellHD`: `CxEllDup` vs `CxEllWr`), so the results
pass between them as `Prop`s stated here (`TorData`, `OrbShape`) or as hypotheses (`hCM : Cx.EllCM`).

* **Torsion indexing.** CRT coordinates (c5 §1.0): `β = a + bi ↦ (x, y) = (a + br, a − br) mod p`, inverted by
  `a ≡ (x + y)/2`, `b ≡ r(y − x)/2` (`Cx.dlU`, `Cx.dlV`, the labels of `Cx.eLab`). The `p`-torsion point is
  **`wpt p r x y = (dlU + i·dlV)/p`**, i.e. `β/p ∈ (1/p)ℤ[i]/ℤ[i]`.
  - The naive `(x + yi)/p` does **not** work: under `σ` it goes to `r·conj(w)`, not `±iw`.
  - **`dlU_sig`, `dlV_sig`**: with `σ(x, y) = (rx mod p, (p − r)y mod p)` and `r² ≡ −1`:
    `dlU(σv) ≡ −dlV(v)`, `dlV(σv) ≡ dlU(v) (mod p)`: `σ` is multiplication of `β` by `+i`.
    Likewise `σ²v = ((p−1)x, (p−1)y)` is `β ↦ −β` (`dlU_sig2`, `dlV_sig2`) and `σ³v = ((p−r)x, ry)` is
    `β ↦ −iβ` (`dlU_sig3`, `dlV_sig3`).
  - **`wpt_sig`, `wpt_sig2`, `wpt_sig3`**: `wpt(σʲv) ≈ iʲ·wpt(v) + (m + ni)` for integers `m, n`.
* **`ellX_sig_v`** (given `hCM : Cx.EllCM`): `w' ≈ iw + (m + ni)`, `XN(w) ≈ x·XD(w)`, `XN(w') ≈ x'·XD(w')`,
  `XD(w')·d' ≈ 1` ⇒ `x' ≈ −x`.
* **`TorData p r Ob dX`**: `(Ob v).xs 0 = X(wpt v)` in value form and `XD(wpt v)·dX v ≈ 1` at every nonzero
  label. **`hXsig_of_tor`**: `TorData ⇒` the `hXσ` hypothesis of `sixteen_dvd_birch_analytic` for the
  transferred orbits.
* **`OrbShape p r Ob Hv vi`**: the shape of `Cx.ell_ORB` at every nonzero label `v`, with `Hv(σʲv)` in the
  roles of `H(z₂ + iʲw)` and `vi` in the role of `ϖ⁻¹`.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
/-! ## 2. CRT coordinates and the `[i]`-action -/

/-- `p ∣ (a·b mod p) − a·b`, in `ℤ`. -/
theorem natmod_dvd_mul (a b p : ℕ) : (p : ℤ) ∣ ((a * b % p : ℕ) : ℤ) - (a : ℤ) * (b : ℤ) := by
  refine ⟨-((a * b / p : ℕ) : ℤ), ?_⟩
  have h := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod (a * b) p)
  simp only [Nat.cast_add, Nat.cast_mul] at h
  linear_combination h

/-- **`σ` on the first coordinate**: `dlU(σv) ≡ −dlV(v) (mod p)`. -/
theorem dlU_sig {p r : ℕ} (hrp : r ≤ p) (x y : ℕ) :
    (p : ℤ) ∣ Cx.dlU p (r * x % p) ((p - r) * y % p) + Cx.dlV p r x y := by
  unfold Cx.dlU Cx.dlV
  have e1 := Cx.emod_dvd_sub ((((r * x % p : ℕ) : ℤ) + ((p - r) * y % p : ℕ)) * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e2 := Cx.emod_dvd_sub (((y : ℤ) - x) * r * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e3 := natmod_dvd_mul r x p
  have e4 := natmod_dvd_mul (p - r) y p
  have hpr : (((p - r : ℕ)) : ℤ) = (p : ℤ) - r := by omega
  rw [hpr] at e4
  generalize (((p + 1) / 2 : ℕ) : ℤ) = h at e1 e2 ⊢
  generalize ((r * x % p : ℕ) : ℤ) = X' at e1 e3 ⊢
  generalize (((p - r) * y % p : ℕ) : ℤ) = Y' at e1 e4 ⊢
  exact Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add e1 e2)
    (Dvd.dvd.mul_left e3 h)) (Dvd.dvd.mul_left e4 h)) (Int.dvd_mul_right (p : ℤ) ((y : ℤ) * h)))
    (by ring)

/-- **`σ` on the second coordinate**: `dlV(σv) ≡ dlU(v) (mod p)` (uses `r² ≡ −1`). -/
theorem dlV_sig {p r : ℕ} (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1) (x y : ℕ) :
    (p : ℤ) ∣ Cx.dlV p r (r * x % p) ((p - r) * y % p) - Cx.dlU p x y := by
  unfold Cx.dlU Cx.dlV
  have e1 := Cx.emod_dvd_sub ((((((p - r) * y % p : ℕ) : ℤ) - ((r * x % p : ℕ) : ℤ)) * r)
    * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e2 := Cx.emod_dvd_sub (((x : ℤ) + y) * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e3 := natmod_dvd_mul r x p
  have e4 := natmod_dvd_mul (p - r) y p
  have hpr : (((p - r : ℕ)) : ℤ) = (p : ℤ) - r := by omega
  rw [hpr] at e4
  generalize (((p + 1) / 2 : ℕ) : ℤ) = h at e1 e2 ⊢
  generalize ((r * x % p : ℕ) : ℤ) = X' at e1 e3 ⊢
  generalize (((p - r) * y % p : ℕ) : ℤ) = Y' at e1 e4 ⊢
  exact Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add (Int.dvd_sub (Int.dvd_add (Int.dvd_sub e1 e2)
    (Dvd.dvd.mul_left e4 (r * h))) (Dvd.dvd.mul_left e3 (r * h)))
    (Int.dvd_mul_right (p : ℤ) ((r : ℤ) * h * y))) (Dvd.dvd.mul_left hr (((x : ℤ) + y) * h)))
    (by ring)

/-- **The `p`-torsion point of the label `(x, y)`**: `β/p` with `β = dlU + i·dlV`. -/
def wpt (p r x y : ℕ) : Cx :=
  (Cx.ofZ (Cx.dlU p x y) + Cx.cI * Cx.ofZ (Cx.dlV p r x y)) * CxQ.cq (CxQ.qinv (p : ℤ))

/-- The ring identity behind `wpt_sig`. -/
theorem wq_sig {p U V U' V' m n : ℤ} (hp : p ≠ 0) (hm : U' + V = p * m) (hn : V' - U = p * n) :
    Cx.Eqv ((Cx.ofZ U' + Cx.cI * Cx.ofZ V') * CxQ.cq (CxQ.qinv p))
      (Cx.cI * ((Cx.ofZ U + Cx.cI * Cx.ofZ V) * CxQ.cq (CxQ.qinv p)) + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  apply eqv_of_eq
  change ((U' : CxQ) + CxQ.i * (V' : CxQ)) * CxQ.mk (CxQ.cq (CxQ.qinv p))
    = CxQ.i * (((U : CxQ) + CxQ.i * (V : CxQ)) * CxQ.mk (CxQ.cq (CxQ.qinv p))) + ((m : CxQ) + CxQ.i * (n : CxQ))
  have hip := mk_qinv hp
  have hm' := congrArg (Int.cast : ℤ → CxQ) hm
  have hn' := congrArg (Int.cast : ℤ → CxQ) hn
  simp only [Int.cast_add, Int.cast_mul] at hm'
  simp only [Int.cast_sub, Int.cast_mul] at hn'
  have hi := CxQ.i_sq
  generalize CxQ.mk (CxQ.cq (CxQ.qinv p)) = ip at hip ⊢
  linear_combination ip * hm' + CxQ.i * ip * hn' + ((m : CxQ) + CxQ.i * (n : CxQ)) * hip - (V : CxQ) * ip * hi

/-- **`σ` is multiplication by `i` on torsion points, modulo `ℤ[i]`**:
`wpt(rx mod p, (p − r)y mod p) ≈ i·wpt(x, y) + (m + ni)`. -/
theorem wpt_sig {p r : ℕ} (hp0 : 0 < p) (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1) (x y : ℕ) :
    ∃ m n : ℤ, Cx.Eqv (wpt p r (r * x % p) ((p - r) * y % p))
      (Cx.cI * wpt p r x y + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  obtain ⟨m, hm⟩ := dlU_sig hrp x y
  obtain ⟨n, hn⟩ := dlV_sig hrp hr x y
  exact ⟨m, n, wq_sig (by omega) hm hn⟩

/-! ## 3. `X(σv) = −X(v)` -/

/-- **ID2 across a lattice shift, value form**: `w' ≈ iw + (m + ni)` ⇒ `X(w') = −X(w)`. -/
theorem ellX_sig_v (hCM : Cx.EllCM) {w w' x x' d' : Cx} {m n : ℤ}
    (hw : Cx.Eqv w' (Cx.cI * w + (Cx.ofZ m + Cx.cI * Cx.ofZ n)))
    (hx : Cx.Eqv (Cx.ellXN w) (x * Cx.ellXD w)) (hx' : Cx.Eqv (Cx.ellXN w') (x' * Cx.ellXD w'))
    (hd' : Cx.Eqv (Cx.ellXD w' * d') (Cx.ofR (R.ofQ 1))) : Cx.Eqv x' (-x) := by
  obtain ⟨μ, ν, hμν, hN, hD⟩ := Cx.ellXEq_trans (Cx.ellXEq_of_eqv hw) (Cx.ellXEq_lat (Cx.cI * w) m n)
  have qμν : CxQ.mk μ * CxQ.mk ν = 1 := CxQ.mk_eq_mk hμν
  have qN : CxQ.mk (Cx.ellXN w') = CxQ.mk μ * CxQ.mk (Cx.ellXN (Cx.cI * w)) := CxQ.mk_eq_mk hN
  have qD : CxQ.mk (Cx.ellXD w') = CxQ.mk μ * CxQ.mk (Cx.ellXD (Cx.cI * w)) := CxQ.mk_eq_mk hD
  have qx' : CxQ.mk (Cx.ellXN w') = CxQ.mk x' * CxQ.mk (Cx.ellXD w') := CxQ.mk_eq_mk hx'
  have qd' : CxQ.mk (Cx.ellXD w') * CxQ.mk d' = 1 := CxQ.mk_eq_mk hd'
  refine Cx.ellX_ID2v hCM (y := x') (d := μ * d') hx ?_ ?_
  · apply eqv_of_eq
    change CxQ.mk (Cx.ellXN (Cx.cI * w)) = CxQ.mk x' * CxQ.mk (Cx.ellXD (Cx.cI * w))
    linear_combination (CxQ.mk x' * CxQ.mk (Cx.ellXD (Cx.cI * w)) - CxQ.mk (Cx.ellXN (Cx.cI * w))) * qμν
      - CxQ.mk ν * qN + CxQ.mk ν * qx' + CxQ.mk ν * CxQ.mk x' * qD
  · apply eqv_of_eq
    change CxQ.mk (Cx.ellXD (Cx.cI * w)) * (CxQ.mk μ * CxQ.mk d') = 1
    linear_combination -(CxQ.mk d') * qD + qd'

/-- `p ∤ r` when `p ∣ r² + 1`, `p ≥ 2`. -/
theorem not_dvd_r {p r : ℕ} (hp : IsPrime p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1) : ¬ p ∣ r := by
  intro h
  obtain ⟨c, hc⟩ := h
  have h1 : (p : ℤ) ∣ (r : ℤ) * r := ⟨(c : ℤ) * r, by rw [hc]; push_cast; ring⟩
  have h2 : (p : ℤ) ∣ 1 := (Int.dvd_add_right h1).mp hr
  have h3 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h2
  have := hp.1
  omega

/-- `p ∤ (p − r)` likewise (`r ≤ p`). -/
theorem not_dvd_pr {p r : ℕ} (hp : IsPrime p) (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1) :
    ¬ p ∣ p - r := by
  intro h
  have h' : p ∣ p - (p - r) := Nat.dvd_sub (Nat.dvd_refl p) h
  rw [Nat.sub_sub_self hrp] at h'
  exact not_dvd_r hp hr h'

/-- `a·x mod p ≠ 0` for `0 < x < p`, `p ∤ a`. -/
theorem mulmod_ne {p a x : ℕ} (hp : IsPrime p) (ha : ¬ p ∣ a) (hx : x < p) (hx0 : x ≠ 0) : a * x % p ≠ 0 := by
  intro h0
  rcases TDLean.Factor.Pure.euclid_lemma hp a x (Nat.dvd_of_mod_eq_zero h0) with h | h
  · exact ha h
  · exact Nat.not_le.mpr hx (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) h)

/-- **`σ` preserves "not both zero"**. -/
theorem sig_ne {p r x y : ℕ} (hp : IsPrime p) (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1)
    (hx : x < p) (hy : y < p) (h : x ≠ 0 ∨ y ≠ 0) : r * x % p ≠ 0 ∨ (p - r) * y % p ≠ 0 := by
  rcases h with h | h
  · exact Or.inl (mulmod_ne hp (not_dvd_r hp hr) hx h)
  · exact Or.inr (mulmod_ne hp (not_dvd_pr hp hrp hr) hy h)

/-- **`hXσ` for orbits built from `X`-values at the torsion points `wpt`**, modulo the inverses of
`XD(wpt) = θ₁(π·wpt)²`: exactly the `hXσ` hypothesis of `sixteen_dvd_birch_analytic` for
`fun x y => (Ob x y).toQ`. -/
theorem hXsig_of_ell (hCM : Cx.EllCM) {p r : ℕ} (hp : IsPrime p) (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    (Ob : ℕ → ℕ → InvOrbitCx) (dX : ℕ → ℕ → Cx)
    (hX0 : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Cx.ellXN (wpt p r x y)) ((Ob x y).xs 0 * Cx.ellXD (wpt p r x y)))
    (hdX : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Cx.ellXD (wpt p r x y) * dX x y) (Cx.ofR (R.ofQ 1))) :
    ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob (r * x % p) ((p - r) * y % p)).toQ).xs 0 = -((Ob x y).toQ).xs 0 := by
  intro x y hx hy hne
  have hr' : (p : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1
  have hx' : r * x % p < p := Nat.mod_lt _ hp0
  have hy' : (p - r) * y % p < p := Nat.mod_lt _ hp0
  have hne' := sig_ne hp (Nat.le_of_lt hrp) hr' hx hy hne
  obtain ⟨m, n, hw⟩ := wpt_sig hp0 (Nat.le_of_lt hrp) hr' x y
  exact CxQ.mk_eq_mk (ellX_sig_v hCM hw (hX0 x y hx hy hne) (hX0 _ _ hx' hy' hne') (hdX _ _ hx' hy' hne'))

/-! ## 4. `σ²` and `σ³` -/

/-- `σ²` on the first coordinate: `dlU(σ²v) ≡ −dlU(v)`. -/
theorem dlU_sig2 {p : ℕ} (hp1 : 1 ≤ p) (x y : ℕ) :
    (p : ℤ) ∣ Cx.dlU p ((p - 1) * x % p) ((p - 1) * y % p) + Cx.dlU p x y := by
  unfold Cx.dlU
  have e1 := Cx.emod_dvd_sub (((((p - 1) * x % p : ℕ) : ℤ) + ((p - 1) * y % p : ℕ)) * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e2 := Cx.emod_dvd_sub (((x : ℤ) + y) * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e3 := natmod_dvd_mul (p - 1) x p
  have e4 := natmod_dvd_mul (p - 1) y p
  have hpr : (((p - 1 : ℕ)) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hpr] at e3 e4
  generalize (((p + 1) / 2 : ℕ) : ℤ) = h at e1 e2 ⊢
  generalize (((p - 1) * x % p : ℕ) : ℤ) = X' at e1 e3 ⊢
  generalize (((p - 1) * y % p : ℕ) : ℤ) = Y' at e1 e4 ⊢
  exact Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add e1 e2)
    (Dvd.dvd.mul_left e3 h)) (Dvd.dvd.mul_left e4 h)) (Int.dvd_mul_right (p : ℤ) (((x : ℤ) + y) * h)))
    (by ring)

/-- `σ²` on the second coordinate: `dlV(σ²v) ≡ −dlV(v)`. -/
theorem dlV_sig2 {p r : ℕ} (hp1 : 1 ≤ p) (x y : ℕ) :
    (p : ℤ) ∣ Cx.dlV p r ((p - 1) * x % p) ((p - 1) * y % p) + Cx.dlV p r x y := by
  unfold Cx.dlV
  have e1 := Cx.emod_dvd_sub ((((((p - 1) * y % p : ℕ) : ℤ) - (((p - 1) * x % p : ℕ) : ℤ)) * r)
    * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e2 := Cx.emod_dvd_sub (((y : ℤ) - x) * r * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e3 := natmod_dvd_mul (p - 1) x p
  have e4 := natmod_dvd_mul (p - 1) y p
  have hpr : (((p - 1 : ℕ)) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hpr] at e3 e4
  generalize (((p + 1) / 2 : ℕ) : ℤ) = h at e1 e2 ⊢
  generalize (((p - 1) * x % p : ℕ) : ℤ) = X' at e1 e3 ⊢
  generalize (((p - 1) * y % p : ℕ) : ℤ) = Y' at e1 e4 ⊢
  exact Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub (Int.dvd_add (Int.dvd_add e1 e2)
    (Dvd.dvd.mul_left e4 ((r : ℤ) * h))) (Dvd.dvd.mul_left e3 ((r : ℤ) * h)))
    (Int.dvd_mul_right (p : ℤ) (((y : ℤ) - x) * r * h)))
    (by ring)

/-- `σ³` on the first coordinate: `dlU(σ³v) ≡ dlV(v)`. -/
theorem dlU_sig3 {p r : ℕ} (hrp : r ≤ p) (x y : ℕ) :
    (p : ℤ) ∣ Cx.dlU p ((p - r) * x % p) (r * y % p) - Cx.dlV p r x y := by
  unfold Cx.dlU Cx.dlV
  have e1 := Cx.emod_dvd_sub (((((p - r) * x % p : ℕ) : ℤ) + ((r * y % p : ℕ) : ℤ)) * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e2 := Cx.emod_dvd_sub (((y : ℤ) - x) * r * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e3 := natmod_dvd_mul (p - r) x p
  have e4 := natmod_dvd_mul r y p
  have hpr : (((p - r : ℕ)) : ℤ) = (p : ℤ) - r := by omega
  rw [hpr] at e3
  generalize (((p + 1) / 2 : ℕ) : ℤ) = h at e1 e2 ⊢
  generalize (((p - r) * x % p : ℕ) : ℤ) = X' at e1 e3 ⊢
  generalize ((r * y % p : ℕ) : ℤ) = Y' at e1 e4 ⊢
  exact Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_sub e1 e2)
    (Dvd.dvd.mul_left e3 h)) (Dvd.dvd.mul_left e4 h)) (Int.dvd_mul_right (p : ℤ) ((x : ℤ) * h)))
    (by ring)

/-- `σ³` on the second coordinate: `dlV(σ³v) ≡ −dlU(v)`. -/
theorem dlV_sig3 {p r : ℕ} (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1) (x y : ℕ) :
    (p : ℤ) ∣ Cx.dlV p r ((p - r) * x % p) (r * y % p) + Cx.dlU p x y := by
  unfold Cx.dlU Cx.dlV
  have e1 := Cx.emod_dvd_sub (((((r * y % p : ℕ) : ℤ) - (((p - r) * x % p : ℕ) : ℤ)) * r)
    * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e2 := Cx.emod_dvd_sub (((x : ℤ) + y) * (((p + 1) / 2 : ℕ) : ℤ)) p
  have e3 := natmod_dvd_mul (p - r) x p
  have e4 := natmod_dvd_mul r y p
  have hpr : (((p - r : ℕ)) : ℤ) = (p : ℤ) - r := by omega
  rw [hpr] at e3
  generalize (((p + 1) / 2 : ℕ) : ℤ) = h at e1 e2 ⊢
  generalize (((p - r) * x % p : ℕ) : ℤ) = X' at e1 e3 ⊢
  generalize ((r * y % p : ℕ) : ℤ) = Y' at e1 e4 ⊢
  exact Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub (Int.dvd_sub (Int.dvd_add (Int.dvd_add e1 e2)
    (Dvd.dvd.mul_left e4 ((r : ℤ) * h))) (Dvd.dvd.mul_left e3 ((r : ℤ) * h)))
    (Int.dvd_mul_right (p : ℤ) ((r : ℤ) * x * h))) (Dvd.dvd.mul_left hr (((x : ℤ) + y) * h)))
    (by ring)

/-- The ring identity behind `wpt_sig2`. -/
theorem wq_neg {p U V U' V' m n : ℤ} (hp : p ≠ 0) (hm : U' + U = p * m) (hn : V' + V = p * n) :
    Cx.Eqv ((Cx.ofZ U' + Cx.cI * Cx.ofZ V') * CxQ.cq (CxQ.qinv p))
      (-((Cx.ofZ U + Cx.cI * Cx.ofZ V) * CxQ.cq (CxQ.qinv p)) + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  apply eqv_of_eq
  change ((U' : CxQ) + CxQ.i * (V' : CxQ)) * CxQ.mk (CxQ.cq (CxQ.qinv p))
    = -(((U : CxQ) + CxQ.i * (V : CxQ)) * CxQ.mk (CxQ.cq (CxQ.qinv p))) + ((m : CxQ) + CxQ.i * (n : CxQ))
  have hip := mk_qinv hp
  have hm' := congrArg (Int.cast : ℤ → CxQ) hm
  have hn' := congrArg (Int.cast : ℤ → CxQ) hn
  simp only [Int.cast_add, Int.cast_mul] at hm' hn'
  generalize CxQ.mk (CxQ.cq (CxQ.qinv p)) = ip at hip ⊢
  linear_combination ip * hm' + CxQ.i * ip * hn' + ((m : CxQ) + CxQ.i * (n : CxQ)) * hip

/-- The ring identity behind `wpt_sig3`. -/
theorem wq_negI {p U V U' V' m n : ℤ} (hp : p ≠ 0) (hm : U' - V = p * m) (hn : V' + U = p * n) :
    Cx.Eqv ((Cx.ofZ U' + Cx.cI * Cx.ofZ V') * CxQ.cq (CxQ.qinv p))
      (-(Cx.cI * ((Cx.ofZ U + Cx.cI * Cx.ofZ V) * CxQ.cq (CxQ.qinv p))) + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  apply eqv_of_eq
  change ((U' : CxQ) + CxQ.i * (V' : CxQ)) * CxQ.mk (CxQ.cq (CxQ.qinv p))
    = -(CxQ.i * (((U : CxQ) + CxQ.i * (V : CxQ)) * CxQ.mk (CxQ.cq (CxQ.qinv p)))) + ((m : CxQ) + CxQ.i * (n : CxQ))
  have hip := mk_qinv hp
  have hm' := congrArg (Int.cast : ℤ → CxQ) hm
  have hn' := congrArg (Int.cast : ℤ → CxQ) hn
  simp only [Int.cast_sub, Int.cast_mul] at hm'
  simp only [Int.cast_add, Int.cast_mul] at hn'
  have hi := CxQ.i_sq
  generalize CxQ.mk (CxQ.cq (CxQ.qinv p)) = ip at hip ⊢
  linear_combination ip * hm' + CxQ.i * ip * hn' + ((m : CxQ) + CxQ.i * (n : CxQ)) * hip + (V : CxQ) * ip * hi

/-- **`σ²` is `w ↦ −w` modulo `ℤ[i]`.** -/
theorem wpt_sig2 {p : ℕ} (hp0 : 0 < p) (r x y : ℕ) :
    ∃ m n : ℤ, Cx.Eqv (wpt p r ((p - 1) * x % p) ((p - 1) * y % p))
      (-wpt p r x y + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  obtain ⟨m, hm⟩ := dlU_sig2 hp0 x y
  obtain ⟨n, hn⟩ := dlV_sig2 (r := r) hp0 x y
  exact ⟨m, n, wq_neg (by omega) hm hn⟩

/-- **`σ³` is `w ↦ −iw` modulo `ℤ[i]`.** -/
theorem wpt_sig3 {p r : ℕ} (hp0 : 0 < p) (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1) (x y : ℕ) :
    ∃ m n : ℤ, Cx.Eqv (wpt p r ((p - r) * x % p) (r * y % p))
      (-(Cx.cI * wpt p r x y) + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  obtain ⟨m, hm⟩ := dlU_sig3 hrp x y
  obtain ⟨n, hn⟩ := dlV_sig3 hrp hr x y
  exact ⟨m, n, wq_negI (by omega) hm hn⟩

theorem not_dvd_pm1 {p : ℕ} (hp : IsPrime p) : ¬ p ∣ p - 1 := by
  intro h
  have h2 := hp.1
  have := Nat.le_of_dvd (by omega) h
  omega

/-- `σ²v` is a nonzero label. -/
theorem sig2_ne {p x y : ℕ} (hp : IsPrime p) (hx : x < p) (hy : y < p) (h : x ≠ 0 ∨ y ≠ 0) :
    (p - 1) * x % p ≠ 0 ∨ (p - 1) * y % p ≠ 0 := by
  rcases h with h | h
  · exact Or.inl (mulmod_ne hp (not_dvd_pm1 hp) hx h)
  · exact Or.inr (mulmod_ne hp (not_dvd_pm1 hp) hy h)

/-- `σ³v` is a nonzero label. -/
theorem sig3_ne {p r x y : ℕ} (hp : IsPrime p) (hrp : r ≤ p) (hr : (p : ℤ) ∣ (r : ℤ) * r + 1)
    (hx : x < p) (hy : y < p) (h : x ≠ 0 ∨ y ≠ 0) : (p - r) * x % p ≠ 0 ∨ r * y % p ≠ 0 := by
  rcases h with h | h
  · exact Or.inl (mulmod_ne hp (not_dvd_pr hp hrp hr) hx h)
  · exact Or.inr (mulmod_ne hp (not_dvd_r hp hr) hy h)

/-! ## 5. The bridge propositions -/

/-- **Torsion data**: `(Ob v).xs 0 = X(wpt v)` in value form and an inverse `dX v` of `XD(wpt v)`, at every
nonzero label (C3-7 supplies both: `Cx.apOrbit_xs0`, `Cx.apXv_spec`, `Cx.ap_XD_inv`; see `HeckeC3CxEll`). -/
def TorData (p r : ℕ) (Ob : ℕ → ℕ → InvOrbitCx) (dX : ℕ → ℕ → Cx) : Prop :=
  ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    Cx.Eqv (Cx.ellXN (wpt p r x y)) ((Ob x y).xs 0 * Cx.ellXD (wpt p r x y)) ∧
      Cx.Eqv (Cx.ellXD (wpt p r x y) * dX x y) (Cx.ofR (R.ofQ 1))

/-- **`hXσ` from torsion data** (given the CM law). -/
theorem hXsig_of_tor (hCM : Cx.EllCM) {p r : ℕ} (hp : IsPrime p) (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    {Ob : ℕ → ℕ → InvOrbitCx} {dX : ℕ → ℕ → Cx} (hT : TorData p r Ob dX) :
    ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob (r * x % p) ((p - r) * y % p)).toQ).xs 0 = -((Ob x y).toQ).xs 0 :=
  hXsig_of_ell hCM hp hrp hr Ob dX (fun x y hx hy hne => (hT x y hx hy hne).1)
    (fun x y hx hy hne => (hT x y hx hy hne).2)

/-- **The shape of `Cx.ell_ORB` at every nonzero label** `v = (x, y)`, with `x₀ = (Ob v).xs 0`: for every
inverse `s` of `x₀² + 1`, `(Hv v + Hv σ²v + (Hv σv + Hv σ³v))·vi ≈ 2·((1+i)(x₀² − 1)·s)`. -/
def OrbShape (p r : ℕ) (Ob : ℕ → ℕ → InvOrbitCx) (Hv : ℕ → ℕ → Cx) (vi : Cx) : Prop :=
  ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → ∀ s : Cx,
    Cx.Eqv (((Ob x y).xs 0 * (Ob x y).xs 0 + Cx.ofR (R.ofQ 1)) * s) (Cx.ofR (R.ofQ 1)) →
    Cx.Eqv ((Hv x y + Hv ((p - 1) * x % p) ((p - 1) * y % p)
        + (Hv (r * x % p) ((p - r) * y % p) + Hv ((p - r) * x % p) (r * y % p))) * vi)
      (Cx.ofR (R.ofQ 2) * ((Cx.ofR (R.ofQ 1) + Cx.cI)
        * ((Ob x y).xs 0 * (Ob x y).xs 0 + -Cx.ofR (R.ofQ 1)) * s))

end TDLean.Millennium.HeckeC3Cx

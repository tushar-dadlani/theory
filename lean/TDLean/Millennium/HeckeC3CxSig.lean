import TDLean.Millennium.HeckeC3Cx
import TDLean.Constructive.CxDistLabel
import TDLean.Constructive.CxEllX3
import TDLean.Constructive.CxEllDup
import TDLean.Factor.PureUnique

/-!
# Route C, step C3-8 (part 2): orbits from `X`-values, torsion indexing, and `X(σv) = −X(v)`

This file is parametric in the CM law `hCM : Cx.EllCM` (`θ₁(ix) = igθ₁(x)`, `θ₃(ix) = gθ₃(x)`), which is
the theorem `Cx.ellCM` of `CxEllCM`. `CxEllCM` cannot be imported next to `HeckeC3Norm` (both define
`Cx.cmW`), so the assembly `HeckeC3CxBirch` imports this file and takes `hCM`; the unconditional versions
(`hCM := Cx.ellCM`) are in `HeckeC3CxEll`.

* **`orbitOfEll`**: an `InvOrbitCx` from value data along a doubling orbit `w, 2w, 4w, …`
  (`XN(2ʲw) ≈ xⱼ·XD(2ʲw)`, inverses `dⱼ` of `XD(2ʲw)`, closure `X(2ᵏw) = X(w)` projectively, inverses of
  `xⱼ` and `xⱼ² − 1`): `step` is `Cx.ellX_step_v`, `per` is `Cx.ellX_per_v`. `(orbitOfEll …).xs = x`.
* **Torsion indexing.** CRT coordinates (c5 §1.0): `β = a + bi ↦ (x, y) = (a + br, a − br) mod p`, inverted by
  `a ≡ (x + y)/2`, `b ≡ r(y − x)/2` (`Cx.dlU`, `Cx.dlV`, the labels of `Cx.eLab`). The `p`-torsion point is
  **`wpt p r x y = (dlU + i·dlV)/p`**, i.e. `β/p ∈ (1/p)ℤ[i]/ℤ[i]`.
  - Note: the naive `(x + yi)/p` does **not** work: under `σ` it goes to `r·conj(w)`, not `±iw`.
  - **`dlU_sig`, `dlV_sig`**: with `σ(x, y) = (rx mod p, (p − r)y mod p)` and `r² ≡ −1`:
    `dlU(σv) ≡ −dlV(v)` and `dlV(σv) ≡ dlU(v) (mod p)`, i.e. `σ` is multiplication of `β` by `+i`.
  - **`wpt_sig`**: `wpt(σv) ≈ i·wpt(v) + (m + ni)` for integers `m, n` (the lattice shift).
* **`ellX_sig_v`**: if `w' ≈ iw + (m + ni)`, `XN(w) ≈ x·XD(w)`, `XN(w') ≈ x'·XD(w')` and `XD(w')` has an
  inverse, then `x' ≈ −x` (`ellXEq_lat` + `ellX_ID2v hCM`).
* **`hXsig_of_ell`**: for orbits `Ob x y : InvOrbitCx` whose first point is `X(wpt p r x y)` (value form, with
  inverses of `XD(wpt)`), the transferred orbits satisfy the `hXσ` hypothesis of
  `HeckeC3Norm.sixteen_dvd_birch_analytic` exactly. The only remaining input is the inverse of
  `XD(wpt) = θ₁(π·wpt)²` (apartness at nonzero `p`-torsion).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LemniscateIntegral (InvOrbit)

/-! ## 1. Orbits from `X`-values -/

/-- **An `InvOrbitCx` from `X`-values along the doubling orbit of `w`.** -/
def orbitOfEll (w : Cx) (k : ℕ) (hk : 1 ≤ k) (x d xinv minv : ℕ → Cx)
    (hx : ∀ j, Cx.Eqv (Cx.ellXN (Cx.ellD2 j w)) (x j * Cx.ellXD (Cx.ellD2 j w)))
    (hd : ∀ j, Cx.Eqv (Cx.ellXD (Cx.ellD2 j w) * d j) (Cx.ofR (R.ofQ 1)))
    (hcl : Cx.ellXEq (Cx.ellD2 k w) w)
    (hxi : ∀ j, Cx.Eqv (x j * xinv j) (Cx.ofR (R.ofQ 1)))
    (hmi : ∀ j, Cx.Eqv ((x j * x j + -Cx.ofR (R.ofQ 1)) * minv j) (Cx.ofR (R.ofQ 1))) : InvOrbitCx where
  xs := x
  k := k
  hk := hk
  step j := Cx.ellX_step_v (hx j) (hx (j + 1)) (hd j)
  per := Cx.ellX_per_v hcl (hx 0) (hx k) (hd k)
  xinv := xinv
  minv := minv
  hx := hxi
  hm := hmi

theorem orbitOfEll_xs (w : Cx) (k : ℕ) (hk : 1 ≤ k) (x d xinv minv : ℕ → Cx) (hx hd hcl hxi hmi) (j : ℕ) :
    (orbitOfEll w k hk x d xinv minv hx hd hcl hxi hmi).xs j = x j := rfl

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

end TDLean.Millennium.HeckeC3Cx

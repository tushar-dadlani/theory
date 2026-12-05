import TDLean.Millennium.HeckeC3CxBirch

/-!
# Route C, step C3-8 (part 5): `16 ∣ S_p` through (ORB) (`HeckeC5Assembly.sixteen_dvd_Sp_of_orb`)

The C3-6 output `Cx.ell_ORB` (`CxEllID4b`) is the `Cx` form of C5's (ORB):
`(H(z₂+w) + H(z₂−w) + (H(z₂+iw) + H(z₂−iw)))·ϖ⁻¹ ≈ 2·((1+i)(x² − 1)·s)` with `x = X(w)`, `s = (x²+1)⁻¹`.
This file consumes it in the abstract shape (values `Hv v` standing for `H(z₂ + wpt v)` and a constant `vi`
standing for `ϖ⁻¹ = (1+i)h⁻¹/2`), because `CxEllID4b` imports `CxEllCM`, which cannot be imported next to
`HeckeC3Norm`/`HeckeC5Assembly` (`Cx.cmW` clash); the concrete instance (`OrbShape` for `Hv v = Hs(z₂ + wpt v)`) is proved in `HeckeC3CxW`.

* **`sixteen_dvd_birch_orb`** (`CxQ`): for the concrete table `e = eT p r`, (ORB) `OrbHyp p r (eT p r)
  (wlab cxqHalfI Ob)` alone gives `16 ∣ Re S_p`, `Im S_p = 0` ((K′), (Dist), `2e(0,0) = 1+i` are discharged in
  `HeckeC3Norm`; no cocycle, no `Ev`/`Y`).
* **`orbHyp_of_cx`**: (ORB) in `CxQ` from the `Cx`-level data: `eTc v ≈ Hv v · vi` at nonzero labels (the
  identification `e(v) = H(z₂ + w_v)/ϖ`) and the `ell_ORB` shape at each nonzero label, with the four orbit
  labels `v, σv, σ²v, σ³v` (`σ²v = ((p−1)x, (p−1)y)`, `σ³v = ((p−r)x, ry)` mod `p`) in the roles of
  `z₂ + w, z₂ + iw, z₂ − w, z₂ − iw`. The inverse `s` of `x² + 1` is supplied from the orbit data.
* **`sixteen_dvd_birch_orb_cx`**: the assembly.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LemniscateIntegral (InvOrbit HalfI)
open TDLean.Millennium.BSD
open TDLean.Millennium.HeckeC5Orbit (OrbHyp)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab sixteen_dvd_Sp_of_orb)
open TDLean.Millennium.HeckeC3Norm (eT hK_eT hDpb_eT hDp_eT h2e_eT zeta_pow_p')
open TDLean.Millennium.HeckeC3Transfer (zeta)

/-! ## 1. `CxQ`: (ORB) for the concrete table -/

theorem sixteen_dvd_birch_orb_signed {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (hA : (p : ℤ) ∣ a₀ - b₀ * r) (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hO : OrbHyp p r (eT p r) (wlab cxqHalfI Ob)) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 := by
  have h4 : p % 4 = 1 := by omega
  exact ⟨sixteen_dvd_Sp_of_orb hp h8 hsum hb2 hprim hrp hr hc (zeta_pow_p' (by have := hp.1; omega))
    (HeckeC5Birch.kc p) (K41.S p).1 (eT p r) Ob (HeckeC5Birch.birch_hS hp h4) (fun a _ => hK_eT h8 hrp hr a)
    (hDpb_eT hp h8 hsum hb2 hprim hrp hr hA hc) (hDp_eT hp h8 hsum hb2 hprim hr hA hc)
    (h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc) hO, V5Assembly.S_im_zero p hp h4⟩

/-- **`16 ∣ S_p` from (ORB) for the concrete table** `eT p r` (no cocycle, no `Ev`, `Y`, no `hXσ`). -/
theorem sixteen_dvd_birch_orb {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (Ob : ℕ → ℕ → InvOrbit CxQ) (hO : OrbHyp p r (eT p r) (wlab cxqHalfI Ob)) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 := by
  have hsum' : (p : ℤ) = a₀ * a₀ + b₀ * b₀ := by rw [hsum]; ring
  have hr' : (p : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  rcases Cx.sign_choice hp hsum' hr' with hA | hA
  · exact sixteen_dvd_birch_orb_signed hp h8 hsum hb2 hprim hrp hr hc hA Ob hO
  · refine sixteen_dvd_birch_orb_signed hp h8 (b₀ := -b₀) (by rw [hsum]; ring) (by omega) (by omega)
      hrp hr hc ?_ Ob hO
    exact Cx.dvd_of_eq_lin _ hA (by ring)

/-! ## 2. (ORB) from `Cx`-level data -/

theorem toQ_xinv (O : InvOrbitCx) (j : ℕ) : O.toQ.xinv j = CxQ.mk (O.xinv j) := rfl
theorem toQ_minv (O : InvOrbitCx) (j : ℕ) : O.toQ.minv j = CxQ.mk (O.minv j) := rfl
theorem cxqHalfI_h : cxqHalfI.h = CxQ.mk (CxQ.cq (CxQ.qinv 2)) := rfl
theorem cxqHalfI_i : cxqHalfI.i = CxQ.i := rfl

/-- The `Cx` form of `pinv 0 = (x₀² + 1)⁻¹` of an orbit. -/
def sInv (O : InvOrbitCx) : Cx :=
  (O.xs 0 * O.xs 0 + Cx.ofR (R.ofQ 1)) * O.xinv 1 * (CxQ.cq (CxQ.qinv 2) * CxQ.cq (CxQ.qinv 2))
    * O.xinv 0 * O.minv 0

theorem mk_sInv (O : InvOrbitCx) : CxQ.mk (sInv O) = O.toQ.pinv cxqHalfI 0 := by
  unfold InvOrbit.pinv
  rw [InvOrbitCx.toQ_xs, toQ_xinv, toQ_xinv, toQ_minv, cxqHalfI_h]
  change (CxQ.mk (O.xs 0) * CxQ.mk (O.xs 0) + 1) * CxQ.mk (O.xinv 1)
    * (CxQ.mk (CxQ.cq (CxQ.qinv 2)) * CxQ.mk (CxQ.cq (CxQ.qinv 2))) * CxQ.mk (O.xinv 0) * CxQ.mk (O.minv 0) = _
  ring

theorem sInv_spec (O : InvOrbitCx) :
    Cx.Eqv ((O.xs 0 * O.xs 0 + Cx.ofR (R.ofQ 1)) * sInv O) (Cx.ofR (R.ofQ 1)) := by
  apply eqv_of_eq
  have h := O.toQ.hp cxqHalfI 0
  rw [InvOrbitCx.toQ_xs, ← mk_sInv] at h
  change (CxQ.mk (O.xs 0) * CxQ.mk (O.xs 0) + 1) * CxQ.mk (sInv O) = 1
  linear_combination h

theorem mk_two : CxQ.mk (Cx.ofR (R.ofQ 2)) = 2 := by
  have : CxQ.mk (CxQ.cq 2) = CxQ.mk (CxQ.cq (Q.ofInt 2)) := mk_cq_eq (by decide)
  exact this

/-- **(ORB) in `CxQ` from `Cx`-level data.** -/
theorem orbHyp_of_cx {p r : ℕ} (hp : IsPrime p) (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    (Ob : ℕ → ℕ → InvOrbitCx) (Hv : ℕ → ℕ → Cx) (vi : Cx)
    (heH : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → Cx.Eqv (eTc p r x y) (Hv x y * vi))
    (hORB : OrbShape p r Ob Hv vi) :
    OrbHyp p r (eT p r) (wlab cxqHalfI (fun x y => (Ob x y).toQ)) := by
  intro x y hx hy hne
  have hr' : (p : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1
  have e0 := CxQ.mk_eq_mk (heH x y hx hy hne)
  have e1 := CxQ.mk_eq_mk (heH _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (sig_ne hp hrp.le hr' hx hy hne))
  have e2 := CxQ.mk_eq_mk (heH _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (sig2_ne hp hx hy hne))
  have e3 := CxQ.mk_eq_mk (heH _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (sig3_ne hp hrp.le hr' hx hy hne))
  have hO := CxQ.mk_eq_mk (hORB x y hx hy hne _ (sInv_spec (Ob x y)))
  rw [mk_eTc] at e0 e1 e2 e3
  change (CxQ.mk (Hv x y) + CxQ.mk (Hv ((p - 1) * x % p) ((p - 1) * y % p))
      + (CxQ.mk (Hv (r * x % p) ((p - r) * y % p)) + CxQ.mk (Hv ((p - r) * x % p) (r * y % p)))) * CxQ.mk vi
    = CxQ.mk (Cx.ofR (R.ofQ 2)) * ((1 + CxQ.i)
      * (CxQ.mk ((Ob x y).xs 0) * CxQ.mk ((Ob x y).xs 0) + -1) * CxQ.mk (sInv (Ob x y))) at hO
  change eT p r x y = CxQ.mk (Hv x y) * CxQ.mk vi at e0
  change eT p r _ _ = CxQ.mk (Hv (r * x % p) ((p - r) * y % p)) * CxQ.mk vi at e1
  change eT p r _ _ = CxQ.mk (Hv ((p - 1) * x % p) ((p - 1) * y % p)) * CxQ.mk vi at e2
  change eT p r _ _ = CxQ.mk (Hv ((p - r) * x % p) (r * y % p)) * CxQ.mk vi at e3
  rw [mk_two, mk_sInv] at hO
  unfold wlab
  rw [cxqHalfI_i, InvOrbitCx.toQ_xs]
  rw [e0, e1, e2, e3]
  linear_combination hO

/-! ## 3. The assembly -/

/-- **`16 ∣ S_p` through (ORB), from `Cx`-level data.** For a prime `p ≡ 1 (mod 8)`, `p = a₀² + b₀²`
(`b₀` even, `a₀ + b₀ ≡ 1 mod 4`), `r² ≡ −1`, `c ≡ 2a₀ (mod p)`: given orbits `Ob v : InvOrbitCx`, values
`Hv v` (for `H(z₂ + w_v)`), `vi` (for `ϖ⁻¹`), the identification `eTc v ≈ Hv v·vi` and the `ell_ORB` law at
every nonzero label, **`16 ∣ Re S_p`** and `Im S_p = 0`. -/
theorem sixteen_dvd_birch_orb_cx {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (Ob : ℕ → ℕ → InvOrbitCx) (Hv : ℕ → ℕ → Cx) (vi : Cx)
    (heH : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → Cx.Eqv (eTc p r x y) (Hv x y * vi))
    (hORB : OrbShape p r Ob Hv vi) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 :=
  sixteen_dvd_birch_orb hp h8 hsum hb2 hprim hrp hr hc _ (orbHyp_of_cx hp hrp hr Ob Hv vi heH hORB)

end TDLean.Millennium.HeckeC3Cx

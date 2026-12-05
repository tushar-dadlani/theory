import TDLean.Millennium.HeckeC3Transfer

/-!
# Route C: the normalised table `e(x, y)` in `CxQ`, and (K′), (Dist), `2e(0,0) = 1 + i`

Setting: `p` prime, `p ≡ 1 (mod 8)`, `p ∣ r² + 1`, `r < p`.

* **Normalisation.** `Φ̂ = PhZ41` (the Fricke constant of `32a2`) is apart from `0`: `‖Φ̂‖ ≥ Re Φ̂ ≥ 1/4`
  (`BSDpBirch.PhZ41_re`), so `Φ̂⁻¹ = Cx.inv Φ̂ phAp` exists as data (no field inverse). The constant
  `cN p = p (1 + i)/(2 Φ̂) = p/((1 − i) Φ̂)` satisfies `(1 − i)·cN p·Φ̂ = p` (`cN_spec`).
* **The table** `eT p r x y = cN p · L_g(β(x, y))` (`L_g(β) = Cx.eLab p r x y`, the level-`g = (2+2i)p`
  class limit at the CRT label `(x, y)`), and `ζ = e(1/p)` (`HeckeC3Transfer.zeta`).
* **`hK_eT`** ((K′), from `kg_c1b`): `p·κ(4a/p) = (1 − i)·Σ_{u,v<p} ζ^{a(u²+v²)}·e(φ(u, v))`, every `a`.
* **`hDp_eT`**, **`hDpb_eT`** ((Dist), from `dist_Dp`, `dist_Dpb`; the constant passes through):
  `Σ_x e(x, y) = (a₀ + b₀ i)·e(0, cy)`, `Σ_y e(x, y) = (a₀ − b₀ i)·e(cx, 0)`, for the sign of `b₀` with
  `p ∣ a₀ − b₀ r`.
* **`h2e_of`** (generic, any `ζ`, `e` in `CxQ`): `2e(0,0) = 1 + i` follows from (K′) at `a = 0`
  (`κ(0) = 1`), (Dpb), (Dp) and the CRT bijection: `p = (1 − i)·Σ_{x,y} e(x,y) = (1 − i)·π̄π·e(0,0)
  = (1 − i)·p·e(0,0)`, and `p` is invertible (`CxQ.invInt`). So `E(u₂) = (1+i)/2` needs no extra analysis.
  **`h2e_eT`**: for the concrete table. Corollary **`p_mul_L00`**: `p·L_g(β(0,0)) = Φ̂` (the scaling relation
  at the zero label, obtained here without a lattice reindexing).
* **`sixteen_dvd_birch_analytic`**: `HeckeC5Birch.sixteen_dvd_birch` with `ζ`, `κ`, `e` concrete and
  (K′), (Dist), `2e(0,0) = 1 + i` discharged; the sign of `b₀` is chosen inside (`Cx.sign_choice`; `hsum`,
  `hb2`, `hprim`, `hc` are invariant under `b₀ ↦ −b₀`). Remaining hypotheses: the cocycle at `u₂` (`hcoc`),
  the `[i]`-action on `E`, `X`, `Y` (`hEσ`, `hXσ`, `hYσ`) and the `InvOrbit` data `Ob` — C3-5..C3-8.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3Norm

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_mul_left)
open TDLean.Millennium.HeckeC5CRT (φ1 φ2)
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.BSD
open TDLean.Millennium.HeckeC3Transfer

/-! ## 1. The normalising constant -/

/-- **`Φ̂` is apart from `0`**: `‖Φ̂‖ ≥ Re Φ̂ ≥ 1/4`. -/
def phAp : Cx.Apart0 MCx.PhZ41 :=
  ⟨3, R.le_trans MCx.PhZ41_re.1 (R.le_trans (R.le_abs_self' _) (Cx.abs_re_le _))⟩

/-- `Φ̂` in `CxQ`. -/
def Phi : CxQ := CxQ.mk MCx.PhZ41

/-- `Φ̂⁻¹` in `CxQ`, from the apartness data. -/
def PhiInv : CxQ := CxQ.mk (Cx.inv MCx.PhZ41 phAp)

theorem Phi_mul_inv : Phi * PhiInv = 1 := CxQ.mk_eq_mk (Cx.mul_inv _ _)

/-- **The normalising constant** `c = p(1 + i)/(2Φ̂) = p/((1 − i)Φ̂)`. -/
def cN (p : ℕ) : CxQ := (p : CxQ) * PhiInv * (1 + CxQ.i) * CxQ.invInt 2

theorem cN_spec (p : ℕ) : (1 - CxQ.i) * cN p * Phi = p := by
  unfold cN
  have h1 := Phi_mul_inv
  have h2 := V5Assembly.cxq_two_mul_half
  have hi := CxQ.i_sq
  linear_combination ((p : CxQ) * CxQ.invInt 2 * (1 - CxQ.i * CxQ.i)) * h1
    - ((p : CxQ) * CxQ.invInt 2) * hi + (p : CxQ) * h2

/-- **The C3 table** `e(x, y) = c·L_g(β(x, y))`. -/
def eT (p r x y : ℕ) : CxQ := cN p * CxQ.mk (Cx.eLab p r x y)

/-! ## 2. (K′) -/

theorem rsum2_const {A : Type*} [CommRing A] (C : A) (F : ℕ → ℕ → A) (m n : ℕ) :
    rsum (fun u => rsum (fun v => C * F u v) n) m = C * rsum (fun u => rsum (fun v => F u v) n) m := by
  rw [← rsum_mul_left]
  exact rsum_congr m fun u _ => rsum_mul_left C _ n

/-- **(K′) for the concrete table**: `p·κ(4a/p) = (1 − i)·Σ_{u,v<p} ζ^{a(u²+v²)}·e(φ(u,v))`. -/
theorem hK_eT {p r : ℕ} (h8 : p % 8 = 1) (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (a : ℕ) :
    (p : CxQ) * HeckeC5Birch.kc p a = (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
      zeta (p - 1) ^ (a * (u * u + v * v)) * eT p r (φ1 p r u v) (φ2 p r u v)) p) p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hm : ((q + 1 : ℕ) : ℤ) = 4 * (((q + 1) / 4 : ℕ) : ℤ) + 1 := by omega
  have hr' : ((q + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have K := eq_of_eqv (MCx.kg_c1b hm hr' hrp.le a)
  rw [mk_mul', mk_gZ41_kc, mk_esum2] at K
  rw [show CxQ.mk MCx.PhZ41 = Phi from rfl] at K
  have e1 : rsum (fun u => rsum (fun v => zeta q ^ (a * (u * u + v * v)) *
      eT (q + 1) r (φ1 (q + 1) r u v) (φ2 (q + 1) r u v)) (q + 1)) (q + 1)
      = rsum (fun u => rsum (fun v => cN (q + 1) * CxQ.mk (MCx.phC q a u v *
        Cx.eLab (q + 1) r ((u + r * v) % (q + 1)) ((u + (q + 1 - r) * v) % (q + 1)))) (q + 1)) (q + 1) := by
    refine rsum_congr _ fun u _ => rsum_congr _ fun v _ => ?_
    rw [mk_mul', mk_phC]
    unfold eT φ1 φ2
    ring
  rw [e1, rsum2_const, ← K]
  linear_combination (-HeckeC5Birch.kc (q + 1) a) * cN_spec (q + 1)

/-! ## 3. (Dist) -/

/-- **(Dp) for the concrete table** (`p ∣ a₀ − b₀ r`). -/
theorem hDp_eT {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : ℤ}
    (hsum : (p : ℤ) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {r c : ℕ} (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hA : (p : ℤ) ∣ a0 - b0 * r)
    (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a0) :
    ∀ y, y < p → rsum (fun x => eT p r x y) p = ((a0 : CxQ) + b0 * CxQ.i) * eT p r 0 (c * y % p) := by
  intro y hy
  have D := eq_of_eqv (Cx.dist_Dp hp h8 hsum hb2 hprim hr hA hc y hy)
  rw [mk_esum, mk_mul', mk_add', mk_mul', mk_ofZ, mk_ofZ, mk_I] at D
  unfold eT
  rw [rsum_mul_left (cN p) (fun x => CxQ.mk (Cx.eLab p r x y)), D]
  ring

/-- **(Dpb) for the concrete table** (`p ∣ a₀ − b₀ r`). -/
theorem hDpb_eT {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : ℤ}
    (hsum : (p : ℤ) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hA : (p : ℤ) ∣ a0 - b0 * r)
    (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a0) :
    ∀ x, x < p → rsum (fun y => eT p r x y) p = ((a0 : CxQ) - b0 * CxQ.i) * eT p r (c * x % p) 0 := by
  intro x hx
  have D := eq_of_eqv (Cx.dist_Dpb hp h8 hsum hb2 hprim hrp hr hA hc x hx)
  rw [mk_esum, mk_mul', mk_add', mk_mul', mk_ofZ, mk_ofZ, mk_I, Int.cast_neg] at D
  unfold eT
  rw [rsum_mul_left (cN p) (fun y => CxQ.mk (Cx.eLab p r x y)), D]
  ring

/-! ## 4. `2e(0,0) = 1 + i` from (K′) at `a = 0` and (Dist) -/

/-- **`2e(0,0) = 1 + i`**, generic: from (K′) at `a = 0` (with `κ(0) = 1`), (Dpb), (Dp), the CRT bijection,
`p = a₀² + b₀²` and `p ∤ c`. -/
theorem h2e_of {p r c : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) (hrp : r < p)
    (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : ¬ (p : ℤ) ∣ (c : ℤ)) {a0 b0 : ℤ}
    (hsum : (p : ℤ) = a0 ^ 2 + b0 ^ 2) {ζ : CxQ} {e : ℕ → ℕ → CxQ}
    (hK0 : (p : CxQ) * 1 = (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
      ζ ^ (0 * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a0 : CxQ) - b0 * CxQ.i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a0 : CxQ) + b0 * CxQ.i) * e 0 (c * y % p)) :
    2 * e 0 0 = 1 + CxQ.i := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hh : 2 * ((p + 1) / 2) = p + 1 := by omega
  have S : rsum (fun u => rsum (fun v => ζ ^ (0 * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p
      = ((a0 : CxQ) - b0 * CxQ.i) * (((a0 : CxQ) + b0 * CxQ.i) * e 0 0) := by
    rw [rsum_congr p (h := fun u => rsum (fun v => e (φ1 p r u v) (φ2 p r u v)) p) fun u _ =>
      rsum_congr p fun v _ => by rw [Nat.zero_mul, pow_zero, one_mul]]
    rw [HeckeC5CRT.rsum_crt hp0 hrp hr hh e, rsum_congr p hDpb, rsum_mul_left,
      HeckeC5Split.rsum_mulc hp hc (fun z => e z 0), hDp 0 hp0, Nat.mul_zero, Nat.zero_mod]
  rw [S] at hK0
  have hs : (p : CxQ) = (a0 : CxQ) ^ 2 + (b0 : CxQ) ^ 2 := by
    have := congrArg (Int.cast : ℤ → CxQ) hsum
    rwa [Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_pow] at this
  have hi := CxQ.i_sq
  have hpp : ((a0 : CxQ) - b0 * CxQ.i) * ((a0 : CxQ) + b0 * CxQ.i) = p := by
    linear_combination (-1 : CxQ) * hs - (b0 : CxQ) ^ 2 * hi
  -- `p·(2e(0,0)) = p·(1 + i)`
  have E : (p : CxQ) * (2 * e 0 0) = (p : CxQ) * (1 + CxQ.i) := by
    linear_combination (-(1 + CxQ.i)) * hK0 - (2 * e 0 0) * hpp
      + (((a0 : CxQ) - b0 * CxQ.i) * ((a0 : CxQ) + b0 * CxQ.i) * e 0 0) * hi
  have hP : (p : CxQ) * CxQ.invInt (p : ℤ) = 1 := by
    have := CxQ.intCast_mul_invInt (d := (p : ℤ)) (by omega)
    rwa [Int.cast_natCast] at this
  linear_combination (CxQ.invInt (p : ℤ)) * E - (2 * e 0 0 - (1 + CxQ.i)) * hP

/-- `p ∤ c` for `c ≡ 2a₀ (mod p)` (`(c/p) = 1`). -/
theorem c_ndvd {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : ℤ}
    (hsum : (p : ℤ) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {c : ℕ} (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a0) : ¬ (p : ℤ) ∣ (c : ℤ) :=
  HeckeC5NT.not_dvd_of_leg_one hp (HeckeC5NT.leg_c hp h8 hsum hb2 hprim hc)

/-- **`2e(0,0) = 1 + i` for the concrete table.** -/
theorem h2e_eT {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : ℤ}
    (hsum : (p : ℤ) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hA : (p : ℤ) ∣ a0 - b0 * r)
    (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a0) :
    2 * eT p r 0 0 = 1 + CxQ.i := by
  have hK0 := hK_eT h8 hrp hr 0
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [kc_zero] at hK0
  exact h2e_of hp (by omega) hrp hr (c_ndvd hp h8 hsum hb2 hprim hc) hsum hK0
    (hDpb_eT hp h8 hsum hb2 hprim hrp hr hA hc) (hDp_eT hp h8 hsum hb2 hprim hr hA hc)

/-- **The scaling relation at the zero label**, a corollary: `p·L_g(β(0,0)) = Φ̂` (in `CxQ`), i.e. the level-`g`
class limit at `β ≡ 0 (mod p)` is `Φ̂/p`. -/
theorem p_mul_L00 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : ℤ}
    (hsum : (p : ℤ) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hA : (p : ℤ) ∣ a0 - b0 * r)
    (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a0) :
    (p : CxQ) * CxQ.mk (Cx.eLab p r 0 0) = Phi := by
  have H := h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc
  unfold eT cN at H
  have h1 := Phi_mul_inv
  have h2 := V5Assembly.cxq_two_mul_half
  have hi := CxQ.i_sq
  generalize CxQ.mk (Cx.eLab p r 0 0) = L at H ⊢
  generalize CxQ.invInt 2 = h at H h2
  linear_combination ((1 - CxQ.i) * Phi * h) * H - ((p : CxQ) * L) * h1
    + (Phi - (p : CxQ) * L * (2 * h + 1) * Phi * PhiInv) * h2
    + (2 * (p : CxQ) * h ^ 2 * Phi * PhiInv * L - Phi * h) * hi

/-! ## 5. The packaged theorem -/

/-- `ζ = e(1/p)` has `ζ ^ p = 1`. -/
theorem zeta_pow_p' {p : ℕ} (hp0 : 0 < p) : zeta (p - 1) ^ p = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact zeta_pow_p q

/-- The packaged statement for one sign of `b₀` (`p ∣ a₀ − b₀ r`). -/
theorem sixteen_dvd_birch_signed {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (hA : (p : ℤ) ∣ a₀ - b₀ * r)
    (Ev Y : ℕ → ℕ → CxQ) (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hcoc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob x y).xs 0 - CxQ.i) * (eT p r x y - eT p r 0 0 - Ev x y) = Y x y - (1 - CxQ.i))
    (hEσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Ev (r * x % p) ((p - r) * y % p) = -CxQ.i * Ev x y)
    (hXσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      (Ob (r * x % p) ((p - r) * y % p)).xs 0 = -(Ob x y).xs 0)
    (hYσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Y (r * x % p) ((p - r) * y % p) = CxQ.i * Y x y) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 :=
  HeckeC5Birch.sixteen_dvd_birch hp h8 hsum hb2 hprim hrp hr hc (zeta_pow_p' (by have := hp.1; omega))
    (eT p r) Ev Y Ob (fun a _ => hK_eT h8 hrp hr a) (hDpb_eT hp h8 hsum hb2 hprim hrp hr hA hc)
    (hDp_eT hp h8 hsum hb2 hprim hr hA hc) (h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc) hcoc hEσ hXσ hYσ

/-- **C5 ⇒ V5 for Birch's sum, with the analytic inputs (K′), (Dist), `E(u₂) = (1+i)/2` discharged.**
For a prime `p ≡ 1 (mod 8)`, `p = a₀² + b₀²` (`b₀` even, `a₀ + b₀ ≡ 1 mod 4`), `r² ≡ −1`, `c ≡ 2a₀ (mod p)`,
with `ζ = e(1/p)`, `κ(a) = κ(4a/p)` and the concrete table `e = eT p r = cN p · L_g(β(·,·))`: from the
cocycle at `u₂` and the `[i]`-action for `e` (the C3 data `Ev`, `Y`, `Ob`), **`16 ∣ Re S_p`** and
`Im S_p = 0`. -/
theorem sixteen_dvd_birch_analytic {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (Ev Y : ℕ → ℕ → CxQ) (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hcoc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob x y).xs 0 - CxQ.i) * (eT p r x y - eT p r 0 0 - Ev x y) = Y x y - (1 - CxQ.i))
    (hEσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Ev (r * x % p) ((p - r) * y % p) = -CxQ.i * Ev x y)
    (hXσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      (Ob (r * x % p) ((p - r) * y % p)).xs 0 = -(Ob x y).xs 0)
    (hYσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Y (r * x % p) ((p - r) * y % p) = CxQ.i * Y x y) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 := by
  have hsum' : (p : ℤ) = a₀ * a₀ + b₀ * b₀ := by rw [hsum]; ring
  have hr' : (p : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  rcases Cx.sign_choice hp hsum' hr' with hA | hA
  · exact sixteen_dvd_birch_signed hp h8 hsum hb2 hprim hrp hr hc hA Ev Y Ob hcoc hEσ hXσ hYσ
  · refine sixteen_dvd_birch_signed hp h8 (b₀ := -b₀) (by rw [hsum]; ring) (by omega) (by omega)
      hrp hr hc ?_ Ev Y Ob hcoc hEσ hXσ hYσ
    exact Cx.dvd_of_eq_lin _ hA (by ring)

end TDLean.Millennium.HeckeC3Norm

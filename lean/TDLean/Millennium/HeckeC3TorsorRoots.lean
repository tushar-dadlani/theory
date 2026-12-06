import TDLean.Millennium.HeckeC3Label
import TDLean.Millennium.HeckeC3Conj
import TDLean.Millennium.HeckeC5Relabel
import TDLean.Millennium.HeckeC3TorsorAlg
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# Route C+ (T3): route C's identity as one polynomial identity in the base value `x₀`

`docs/placeat2_scoping.md` §5.2. The torsor algebra is built on the off-axis base value
`x₀ = X(z_{(1,1)})` itself (`HeckeC3Label`'s recommendation: no parity step). Every orbit unit is one
fixed `ℤ[i]`-rational function of it (`HeckeC3Label.wlab_relabel`):

    w_h = N_h(x₀)/D_h(x₀),   N_h = (1+i)(Φ_h² − Ψ_h²),  D_h = Φ_h² + Ψ_h²,  (Φ_h, Ψ_h) = emMul i (x₀, 1) a_h b_h,

with `a_h ≡ dlU(h)`, `b_h ≡ −dlV(h) (mod p)` explicit representatives (`aR`, `bR`; `h = (0, 0)` gets
`N = 0`, `D = 1`). All of this is **ring-generic** (`Nn`, `Dd`: any commutative ring, any `j`, any point
`t`), natural under ring maps (`Nn_map`, `Dd_map`).

## The cleared identity

`Den = ∏_{h} D_h`, `ĥ_h = N_h·∏_{h' ≠ h} D_{h'}`, `Wlin` the linear part of route C's `Wtot`, and

    Eform = (p·S)²·Den² − (1+i)¹⁴·p·(Wlin(ĥ) − (q₁² + q₂²)(1+i)·Den)².

* **`eform_of`** (pure algebra, any ring): if `a_h·D_h = N_h` at every nonzero label then
  `Eform = Den²·((p·S)² − (1+i)¹⁴·p·Wtot(a)²)`.
* **`eform_root`**: at **every unit root** `t = x(g) = (obB … g₁ g₂).xs 0` (`1 ≤ g₁, g₂ < p`),
  `Eform(CxQ, i, t) = 0`. Proof: `wlab_relabel` at the source label `g` gives `a_h·D_h = N_h` for
  `a_h = w(h·g)`, and `HeckeC5Relabel.zW_relabel_sq` is the identity for `W^g`.
* **`sigP_root`**: the σ-invariance polynomial `N_{σh}D_h − N_hD_{σh}` vanishes at every unit root
  (`HeckeC3Conj.wlab_sig` at `h·g`; `σh·g = σ(h·g)`).
* `Eform_map`, `sigP_map`: naturality, so both can be computed in `TorsorAlg.PS` at the generic point
  and transported (`HeckeC3LocalPC`).
* `ab_ne`: nonzero labels have nonzero representatives; `gi` / `gi_inj`: `ℤ[i] → CxQ` is injective.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3TorsorRoots

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul (QUnit zdvd_mulP)
open TDLean.EllMul
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab Wtot)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_mul_left)
open TDLean.Millennium.HeckeC5Orbit (WH Wpi Wpib ind_zero)
open TDLean.Millennium.HeckeC5Split (chi)
open TDLean.Millennium.HeckeC5Relabel (Wg zW_relabel_sq)
open TDLean.Millennium.HeckeC3Conj (wlab_sig)
open TDLean.Millennium.BSD

/-! ## 1. `ℤ[i]` and its maps -/

section gi

variable {S : Type*} [CommRing S]

/-- The ring map `ℤ[i] → S`, `a + bi ↦ a + b·j`, for `j² = −1`. -/
def gi (j : S) (hj : j * j = -1) : GaussianInt →+* S where
  toFun z := (z.re : S) + (z.im : S) * j
  map_one' := by
    simp only [Zsqrtd.re_one, Zsqrtd.im_one, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
  map_mul' z w := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
    linear_combination (-((z.im : S) * (w.im : S))) * hj
  map_zero' := by
    simp only [Zsqrtd.re_zero, Zsqrtd.im_zero, Int.cast_zero, zero_mul, add_zero]
  map_add' z w := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
    ring

/-- `i ∈ ℤ[i]`. -/
def gI : GaussianInt := ⟨0, 1⟩

theorem gi_I (j : S) (hj : j * j = -1) : gi j hj gI = j := by
  change ((0 : ℤ) : S) + ((1 : ℤ) : S) * j = j
  rw [Int.cast_zero, Int.cast_one, zero_add, one_mul]

theorem gi_apply (j : S) (hj : j * j = -1) (z : GaussianInt) : gi j hj z = (z.re : S) + (z.im : S) * j := rfl

/-- `ℤ[i] → CxQ` has trivial kernel. -/
theorem gi_inj (z : GaussianInt) (h : gi CxQ.i CxQ.i_sq z = 0) : z = 0 := by
  rw [gi_apply] at h
  have hc := congrArg HeckeC3Conj.cjQ h
  rw [HeckeC3Conj.cjQ_add, HeckeC3Conj.cjQ_mul, HeckeC3Conj.cjQ_intCast, HeckeC3Conj.cjQ_intCast,
    HeckeC3Conj.cjQ_i, HeckeC3Conj.cjQ_zero] at hc
  have hi := CxQ.i_sq
  have h1 : (((2 * z.re : ℤ)) : CxQ) = ((0 : ℤ) : CxQ) := by
    push_cast; linear_combination h + hc
  have h2 : (((2 * z.im : ℤ)) : CxQ) = ((0 : ℤ) : CxQ) := by
    push_cast; linear_combination (-CxQ.i) * h + CxQ.i * hc + 2 * (z.im : CxQ) * hi
  have e1 := CxQ.intCast_inj h1
  have e2 := CxQ.intCast_inj h2
  have r0 : z.re = 0 := by omega
  have i0 : z.im = 0 := by omega
  exact Zsqrtd.ext (by rw [r0]; rfl) (by rw [i0]; rfl)

end gi

/-! ## 2. Naturality helpers -/

section nat

variable {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S')

theorem rh_nat (n : ℕ) : φ (n : S) = n := map_natCast φ n

theorem rh_int : ∀ n : ℤ, φ (n : S) = n
  | Int.ofNat k => by rw [Int.ofNat_eq_coe, Int.cast_natCast, Int.cast_natCast, rh_nat]
  | Int.negSucc k => by
    rw [Int.cast_negSucc, Int.cast_negSucc, φ.map_neg, rh_nat]

theorem rh_sub (a b : S) : φ (a - b) = φ a - φ b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, φ.map_add, φ.map_neg]

theorem rsum_map (g : ℕ → S) : ∀ m, φ (rsum g m) = rsum (fun k => φ (g k)) m
  | 0 => φ.map_zero
  | m + 1 => by rw [rsum_succ, rsum_succ, φ.map_add, rsum_map g m]

theorem rh_ite (c : Prop) [Decidable c] (a b : S) : φ (if c then a else b) = if c then φ a else φ b := by
  by_cases h : c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem sm_map (p v : ℕ) : φ (HeckeC5Orbit.sm p v : S) = HeckeC5Orbit.sm p v := by
  unfold HeckeC5Orbit.sm
  rw [rh_ite, rh_ite, φ.map_zero, φ.map_one]

theorem ind_map (p r x : ℕ) : φ (HeckeC5Orbit.ind p r x : S) = HeckeC5Orbit.ind p r x := by
  unfold HeckeC5Orbit.ind; rw [φ.map_mul, sm_map, sm_map]

theorem chi_map (p x : ℕ) : φ (chi p x : S) = chi p x := by
  unfold chi; exact rh_int φ _

theorem qr_map (p x : ℕ) : φ (HeckeC5Split.qr p x : S) = HeckeC5Split.qr p x := by
  unfold HeckeC5Split.qr
  rw [rh_ite, φ.map_zero, φ.map_one]

end nat

/-! ## 3. The per-label rational functions -/

/-- Representative `a ≡ dlU(x, y) (mod p)`, `0 ≤ a < p`. -/
def aR (p x y : ℕ) : ℕ := (Cx.dlU p x y).toNat

/-- Representative `b ≡ −dlV(x, y) (mod p)`, `0 ≤ b < p`. -/
def bR (p r x y : ℕ) : ℕ := ((-Cx.dlV p r x y) % (p : ℤ)).toNat

theorem toNat_lt'' {t : ℤ} {n : ℕ} (h0 : 0 ≤ t) (h : t < (n : ℤ)) : t.toNat < n := by omega

theorem aR_spec (P x y : ℕ) :
    aR (2 * P + 1) x y < 2 * P + 1 ∧ ((2 * P + 1 : ℕ) : ℤ) ∣ (aR (2 * P + 1) x y : ℤ) - Cx.dlU (2 * P + 1) x y := by
  have hp : (0 : ℤ) < ((2 * P + 1 : ℕ) : ℤ) := by omega
  have hU0 : 0 ≤ Cx.dlU (2 * P + 1) x y := Int.emod_nonneg _ (by omega)
  have hU1 : Cx.dlU (2 * P + 1) x y < ((2 * P + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hp
  refine ⟨toNat_lt'' hU0 hU1, ?_⟩
  unfold aR
  rw [Int.toNat_of_nonneg hU0]; exact Cx.dvd_of_eq_lin _ (Int.dvd_zero _) (by ring)

theorem bR_spec (P r x y : ℕ) :
    bR (2 * P + 1) r x y < 2 * P + 1 ∧ ((2 * P + 1 : ℕ) : ℤ) ∣ (bR (2 * P + 1) r x y : ℤ) + Cx.dlV (2 * P + 1) r x y := by
  have hp : (0 : ℤ) < ((2 * P + 1 : ℕ) : ℤ) := by omega
  have hV0 : 0 ≤ (-Cx.dlV (2 * P + 1) r x y) % ((2 * P + 1 : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
  have hV1 : (-Cx.dlV (2 * P + 1) r x y) % ((2 * P + 1 : ℕ) : ℤ) < ((2 * P + 1 : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ hp
  have eV := Cx.emod_dvd_sub (-Cx.dlV (2 * P + 1) r x y) ((2 * P + 1 : ℕ) : ℤ)
  refine ⟨toNat_lt'' hV0 hV1, ?_⟩
  unfold bR
  rw [Int.toNat_of_nonneg hV0]
  exact Cx.dvd_of_eq_lin _ eV (by ring)

theorem p_ndvd_half {P : ℕ} (hP : 1 ≤ P) (h : ((2 * P + 1 : ℕ) : ℤ) ∣ (((2 * P + 1 + 1) / 2 : ℕ) : ℤ)) : False := by
  have e : (2 * P + 1 + 1) / 2 = P + 1 := by omega
  rw [e] at h
  have h2 : ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * (((P + 1 : ℕ) : ℤ)) - ((2 * P + 1 : ℕ) : ℤ) :=
    Int.dvd_sub (Dvd.dvd.mul_left h 2) (Int.dvd_refl _)
  have e2 : 2 * (((P + 1 : ℕ) : ℤ)) - ((2 * P + 1 : ℕ) : ℤ) = 1 := by push_cast; ring
  rw [e2] at h2
  have := Int.le_of_dvd (by decide) h2
  omega

theorem lt_dvd_zero {x p : ℕ} (hx : x < p) (h : (p : ℤ) ∣ (x : ℤ)) : x = 0 :=
  Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h) hx

theorem p_ndvd_two {P : ℕ} (hP : 1 ≤ P) (h : ((2 * P + 1 : ℕ) : ℤ) ∣ 2) : False := by
  have := Int.le_of_dvd (by decide) h
  omega

/-- **Nonzero labels have nonzero representatives** (`p` prime, `r² ≡ −1`). -/
theorem ab_ne {P r x y : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (hx : x < 2 * P + 1) (hy : y < 2 * P + 1)
    (hne : x ≠ 0 ∨ y ≠ 0) : aR (2 * P + 1) x y ≠ 0 ∨ bR (2 * P + 1) r x y ≠ 0 := by
  by_cases ha : aR (2 * P + 1) x y = 0
  · refine Or.inr fun hb => ?_
    have hA := (aR_spec P x y).2
    have hB := (bR_spec P r x y).2
    rw [ha] at hA
    rw [hb] at hB
    have hu := Cx.emod_dvd_sub (((x : ℤ) + y) * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ)) ((2 * P + 1 : ℕ) : ℤ)
    have hv := Cx.emod_dvd_sub (((y : ℤ) - x) * r * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ)) ((2 * P + 1 : ℕ) : ℤ)
    unfold Cx.dlU at hA
    unfold Cx.dlV at hB
    have d1 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((x : ℤ) + y) * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) :=
      Cx.dvd_of_eq_lin _ (dvd_neg.mpr (Int.dvd_add hA hu)) (by push_cast; ring)
    have d2 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((y : ℤ) - x) * r * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) :=
      Cx.dvd_of_eq_lin _ (Int.dvd_sub hB hv) (by push_cast; ring)
    have hxy : ((2 * P + 1 : ℕ) : ℤ) ∣ (x : ℤ) + y := by
      rcases zdvd_mulP hp _ _ d1 with h | h
      · exact h
      · exact (p_ndvd_half hP h).elim
    have hyx : ((2 * P + 1 : ℕ) : ℤ) ∣ (y : ℤ) - x := by
      rcases zdvd_mulP hp _ _ d2 with h | h
      · rcases zdvd_mulP hp _ _ h with h' | h'
        · exact h'
        · exact (HeckeC3Cx.not_dvd_r hp hr' (Int.ofNat_dvd.mp h')).elim
      · exact (p_ndvd_half hP h).elim
    have h2y : ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * (y : ℤ) := Cx.dvd_of_eq_lin _ (Int.dvd_add hxy hyx) (by ring)
    have hy0 : y = 0 := by
      rcases zdvd_mulP hp _ _ h2y with h | h
      · exact (p_ndvd_two hP h).elim
      · exact lt_dvd_zero hy h
    have hx0 : x = 0 := by
      rw [hy0, Nat.cast_zero, add_zero] at hxy
      exact lt_dvd_zero hx hxy
    rcases hne with h | h
    · exact h hx0
    · exact h hy0
  · exact Or.inl ha

section forms

variable {A : Type*} [CommRing A]

/-- `(Φ_h, Ψ_h) = emMul j (t, 1) a_h b_h`. -/
def PP (j t : A) (p r x y : ℕ) : A × A := emMul j (t, 1) (aR p x y) (bR p r x y)

/-- `N_h = (1 + j)(Φ_h² − Ψ_h²)` (`0` at `h = (0, 0)`). -/
def Nn (j t : A) (p r x y : ℕ) : A :=
  if x = 0 ∧ y = 0 then 0 else (1 + j) * ((PP j t p r x y).1 ^ 2 - (PP j t p r x y).2 ^ 2)

/-- `D_h = Φ_h² + Ψ_h²` (`1` at `h = (0, 0)`). -/
def Dd (j t : A) (p r x y : ℕ) : A :=
  if x = 0 ∧ y = 0 then 1 else (PP j t p r x y).1 ^ 2 + (PP j t p r x y).2 ^ 2

/-- Finite products. -/
def vprod (g : ℕ → A) : ℕ → A
  | 0 => 1
  | m + 1 => vprod g m * g m

/-- `Den = ∏_{x, y < p} D_{(x, y)}`. -/
def Den (j t : A) (p r : ℕ) : A := vprod (fun x => vprod (fun y => Dd j t p r x y) p) p

/-- `∏_{h' ≠ (x, y)} D_{h'}`. -/
def DenEx (j t : A) (p r x y : ℕ) : A :=
  vprod (fun x' => vprod (fun y' => if x' = x ∧ y' = y then 1 else Dd j t p r x' y') p) p

/-- `ĥ_h = N_h·∏_{h' ≠ h} D_{h'}`. -/
def ahat (j t : A) (p r : ℕ) (x y : ℕ) : A := Nn j t p r x y * DenEx j t p r x y

/-- The linear part of route C's `Wtot`. -/
def Wlin (j : A) (p r : ℕ) (q₁ q₂ : ℤ) (a : ℕ → ℕ → A) : A :=
  WH p r a - ((q₁ : A) - q₂ * j) * Wpi p r a - ((q₁ : A) + q₂ * j) * Wpib p r a

/-- **The cleared identity polynomial** (evaluated at `t`). -/
def Eform (j t : A) (p r : ℕ) (q₁ q₂ S : ℤ) : A :=
  ((p : A) * (S : A)) ^ 2 * Den j t p r ^ 2
    - (1 + j) ^ 14 * (p : A) * (Wlin j p r q₁ q₂ (ahat j t p r) - ((q₁ ^ 2 + q₂ ^ 2 : ℤ) : A) * (1 + j) * Den j t p r) ^ 2

/-- `σ(x, y) = (r x mod p, (p − r) y mod p)`. -/
def sgx (p r x : ℕ) : ℕ := r * x % p

def sgy (p r y : ℕ) : ℕ := (p - r) * y % p

/-- **The σ-invariance polynomial** `N_{σh}D_h − N_hD_{σh}`. -/
def sigPoly (j t : A) (p r x y : ℕ) : A :=
  Nn j t p r (sgx p r x) (sgy p r y) * Dd j t p r x y - Nn j t p r x y * Dd j t p r (sgx p r x) (sgy p r y)

theorem Wtot_eq (j : A) (p r : ℕ) (q₁ q₂ : ℤ) (a : ℕ → ℕ → A) :
    Wtot j p r q₁ q₂ a = Wlin j p r q₁ q₂ a - ((q₁ ^ 2 + q₂ ^ 2 : ℤ) : A) * (1 + j) := by
  unfold Wtot Wlin; ring

/-! ### Products -/

theorem vprod_congr {g h : ℕ → A} : ∀ n, (∀ k, k < n → g k = h k) → vprod g n = vprod h n
  | 0, _ => rfl
  | n + 1, H => by
    rw [vprod, vprod, vprod_congr n fun k hk => H k (Nat.lt_succ_of_lt hk), H n (Nat.lt_succ_self n)]

theorem vprod_split (g h : ℕ → A) (c : A) {k0 : ℕ} :
    ∀ n, k0 < n → (∀ k, k < n → k ≠ k0 → g k = h k) → g k0 = c * h k0 → vprod g n = c * vprod h n
  | 0, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, hk, hgh, h0 => by
    rw [vprod, vprod]
    by_cases e : k0 = n
    · rw [vprod_congr n (fun k hk' => hgh k (Nat.lt_succ_of_lt hk') (fun hh => Nat.ne_of_lt hk' (hh.trans e))),
        ← e, h0]
      ring
    · rw [vprod_split g h c n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) e)
        (fun k hk' hne => hgh k (Nat.lt_succ_of_lt hk') hne) h0, hgh n (Nat.lt_succ_self n) (fun h' => e h'.symm)]
      ring

theorem den_split (j t : A) (p r x y : ℕ) (hx : x < p) (hy : y < p) :
    Den j t p r = Dd j t p r x y * DenEx j t p r x y := by
  unfold Den DenEx
  refine vprod_split _ _ _ p hx (fun k _ hk => ?_) ?_
  · exact vprod_congr p fun y' _ => by rw [if_neg (fun h => hk h.1)]
  · exact vprod_split _ _ _ p hy (fun k _ hk => by rw [if_neg (fun h => hk h.2)])
      (by rw [if_pos ⟨rfl, rfl⟩, mul_one])

/-! ### Linearity of `Wlin` -/

theorem Wlin_congr (j : A) {p r : ℕ} (q₁ q₂ : ℤ) {a b : ℕ → ℕ → A}
    (h : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → a x y = b x y) :
    Wlin j p r q₁ q₂ a = Wlin j p r q₁ q₂ b := by
  unfold Wlin WH Wpi Wpib
  have h1 : rsum (fun x => rsum (fun y => (HeckeC5Orbit.ind p r x : A) * (HeckeC5Split.qr p x * (HeckeC5Split.qr p y * a x y))) p) p
      = rsum (fun x => rsum (fun y => (HeckeC5Orbit.ind p r x : A) * (HeckeC5Split.qr p x * (HeckeC5Split.qr p y * b x y))) p) p := by
    refine rsum_congr p fun x hx => rsum_congr p fun y hy => ?_
    by_cases hx0 : x = 0
    · subst hx0; rw [ind_zero, zero_mul, zero_mul]
    · rw [h x y hx hy (Or.inl hx0)]
  have h2 : rsum (fun x => (HeckeC5Orbit.ind p r x : A) * (chi p x * a x 0)) p = rsum (fun x => (HeckeC5Orbit.ind p r x : A) * (chi p x * b x 0)) p := by
    refine rsum_congr p fun x hx => ?_
    by_cases hx0 : x = 0
    · subst hx0; rw [ind_zero, zero_mul, zero_mul]
    · rw [h x 0 hx (by omega) (Or.inl hx0)]
  have h3 : rsum (fun y => (HeckeC5Orbit.ind p (p - r) y : A) * (chi p y * a 0 y)) p = rsum (fun y => (HeckeC5Orbit.ind p (p - r) y : A) * (chi p y * b 0 y)) p := by
    refine rsum_congr p fun y hy => ?_
    by_cases hy0 : y = 0
    · subst hy0; rw [ind_zero, zero_mul, zero_mul]
    · rw [h 0 y (by omega) hy (Or.inr hy0)]
  rw [h1, h2, h3]

theorem Wlin_smul (j : A) (p r : ℕ) (q₁ q₂ : ℤ) (c : A) (a : ℕ → ℕ → A) :
    Wlin j p r q₁ q₂ (fun x y => c * a x y) = c * Wlin j p r q₁ q₂ a := by
  unfold Wlin WH Wpi Wpib
  have h1 : rsum (fun x => rsum (fun y => (HeckeC5Orbit.ind p r x : A) * (HeckeC5Split.qr p x * (HeckeC5Split.qr p y * (c * a x y)))) p) p
      = c * rsum (fun x => rsum (fun y => (HeckeC5Orbit.ind p r x : A) * (HeckeC5Split.qr p x * (HeckeC5Split.qr p y * a x y))) p) p := by
    rw [← rsum_mul_left]
    refine rsum_congr p fun x _ => ?_
    rw [← rsum_mul_left]
    exact rsum_congr p fun y _ => by ring
  have h2 : rsum (fun x => (HeckeC5Orbit.ind p r x : A) * (chi p x * (c * a x 0))) p = c * rsum (fun x => (HeckeC5Orbit.ind p r x : A) * (chi p x * a x 0)) p := by
    rw [← rsum_mul_left]; exact rsum_congr p fun x _ => by ring
  have h3 : rsum (fun y => (HeckeC5Orbit.ind p (p - r) y : A) * (chi p y * (c * a 0 y))) p = c * rsum (fun y => (HeckeC5Orbit.ind p (p - r) y : A) * (chi p y * a 0 y)) p := by
    rw [← rsum_mul_left]; exact rsum_congr p fun y _ => by ring
  rw [h1, h2, h3]; ring

/-- **The cleared identity, algebraically** (any ring): if `a_h·D_h = N_h` at every nonzero label `h`
(`x, y < p`), then `Eform = Den²·((p·S)² − (1+i)¹⁴·p·Wtot(a)²)`. -/
theorem eform_of (j t : A) (p r : ℕ) (q₁ q₂ S : ℤ) (a : ℕ → ℕ → A)
    (ha : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → a x y * Dd j t p r x y = Nn j t p r x y) :
    Eform j t p r q₁ q₂ S = Den j t p r ^ 2
      * (((p : A) * (S : A)) ^ 2 - (1 + j) ^ 14 * (p : A) * Wtot j p r q₁ q₂ a ^ 2) := by
  have hW : Wlin j p r q₁ q₂ (ahat j t p r) = Den j t p r * Wlin j p r q₁ q₂ a := by
    rw [← Wlin_smul]
    refine Wlin_congr j q₁ q₂ fun x y hx hy hne => ?_
    unfold ahat
    rw [den_split j t p r x y hx hy, ← ha x y hx hy hne]
    ring
  unfold Eform
  rw [hW, Wtot_eq]
  ring

/-- **σ-invariance, algebraically**: if `a_h D_h = N_h` and `a_{σh}D_{σh} = N_{σh}` and `a_{σh} = a_h`
then `sigPoly = 0`. -/
theorem sigP_of (j t : A) (p r x y : ℕ) (w : A) (h1 : w * Dd j t p r x y = Nn j t p r x y)
    (h2 : w * Dd j t p r (sgx p r x) (sgy p r y) = Nn j t p r (sgx p r x) (sgy p r y)) :
    sigPoly j t p r x y = 0 := by
  unfold sigPoly; rw [← h1, ← h2]; ring

end forms

/-! ## 4. Naturality -/

section naturality

variable {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A')

theorem PP_map (j t : A) (p r x y : ℕ) :
    (φ (PP j t p r x y).1, φ (PP j t p r x y).2) = PP (φ j) (φ t) p r x y := by
  unfold PP
  have e := emMul_map φ j (t, 1) (aR p x y) (bR p r x y)
  unfold emMap at e
  simp only [φ.map_one] at e
  exact e

theorem PP1_map (j t : A) (p r x y : ℕ) : φ (PP j t p r x y).1 = (PP (φ j) (φ t) p r x y).1 :=
  congrArg Prod.fst (PP_map φ j t p r x y)

theorem PP2_map (j t : A) (p r x y : ℕ) : φ (PP j t p r x y).2 = (PP (φ j) (φ t) p r x y).2 :=
  congrArg Prod.snd (PP_map φ j t p r x y)

theorem Nn_map (j t : A) (p r x y : ℕ) : φ (Nn j t p r x y) = Nn (φ j) (φ t) p r x y := by
  unfold Nn
  rw [rh_ite, φ.map_zero, φ.map_mul, rh_sub, φ.map_add, φ.map_one, φ.map_pow, φ.map_pow, PP1_map, PP2_map]

theorem Dd_map (j t : A) (p r x y : ℕ) : φ (Dd j t p r x y) = Dd (φ j) (φ t) p r x y := by
  unfold Dd
  rw [rh_ite, φ.map_one, φ.map_add, φ.map_pow, φ.map_pow, PP1_map, PP2_map]

theorem vprod_map (g : ℕ → A) : ∀ m, φ (vprod g m) = vprod (fun k => φ (g k)) m
  | 0 => φ.map_one
  | m + 1 => by rw [vprod, vprod, φ.map_mul, vprod_map g m]

theorem Den_map (j t : A) (p r : ℕ) : φ (Den j t p r) = Den (φ j) (φ t) p r := by
  unfold Den
  rw [vprod_map]
  exact vprod_congr p fun x _ => by rw [vprod_map]; exact vprod_congr p fun y _ => Dd_map φ j t p r x y

theorem DenEx_map (j t : A) (p r x y : ℕ) : φ (DenEx j t p r x y) = DenEx (φ j) (φ t) p r x y := by
  unfold DenEx
  rw [vprod_map]
  refine vprod_congr p fun x' _ => ?_
  rw [vprod_map]
  refine vprod_congr p fun y' _ => ?_
  rw [rh_ite, φ.map_one, Dd_map]

theorem ahat_map (j t : A) (p r x y : ℕ) : φ (ahat j t p r x y) = ahat (φ j) (φ t) p r x y := by
  unfold ahat; rw [φ.map_mul, Nn_map, DenEx_map]

theorem Wlin_map (j : A) (p r : ℕ) (q₁ q₂ : ℤ) (a : ℕ → ℕ → A) :
    φ (Wlin j p r q₁ q₂ a) = Wlin (φ j) p r q₁ q₂ (fun x y => φ (a x y)) := by
  unfold Wlin WH Wpi Wpib
  simp only [rh_sub, φ.map_add, φ.map_mul, rh_int, rsum_map, ind_map, qr_map, chi_map]

theorem Eform_map (j t : A) (p r : ℕ) (q₁ q₂ S : ℤ) :
    φ (Eform j t p r q₁ q₂ S) = Eform (φ j) (φ t) p r q₁ q₂ S := by
  unfold Eform
  simp only [rh_sub, φ.map_mul, φ.map_pow, φ.map_add, φ.map_one, rh_nat, rh_int, Den_map, Wlin_map, ahat_map]

theorem sigP_map (j t : A) (p r x y : ℕ) : φ (sigPoly j t p r x y) = sigPoly (φ j) (φ t) p r x y := by
  unfold sigPoly
  rw [rh_sub, φ.map_mul, φ.map_mul, Nn_map, Nn_map, Dd_map, Dd_map]

end naturality

/-! ## 5. The identities at every unit root -/

section root

variable {P r : ℕ} {a₀ b₀ : ℤ} (hp : IsPrime (2 * P + 1)) (h8 : (2 * P + 1) % 8 = 1)
  (hsum : ((2 * P + 1 : ℕ) : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0) (hprim : (a₀ + b₀) % 4 = 1)
  (hrp : r < 2 * P + 1) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1)
  (hA : ((2 * P + 1 : ℕ) : ℤ) ∣ a₀ - b₀ * r)
  (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
  (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P))

/-- The base value at a label: `x(g) = (obB … g₁ g₂).xs 0`. -/
def xv (P r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)) (g : ℕ × ℕ) : CxQ :=
  (obB P r hP hm hr' h2k g.1 g.2).xs 0

theorem ndvd_of_pos {g p : ℕ} (h0 : g ≠ 0) (hg : g < p) : ¬ (p : ℤ) ∣ (g : ℤ) := fun h =>
  h0 (lt_dvd_zero hg h)

include hp hP hr' in
/-- `wlab_relabel` in the `Nn`/`Dd` notation: at the unit source label `g`, `a_h = w(h·g)`. -/
theorem wl_rel {g1 g2 : ℕ} (hg1 : g1 < 2 * P + 1) (hg2 : g2 < 2 * P + 1) (hg10 : g1 ≠ 0) (hg20 : g2 ≠ 0)
    {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    wlab cxqHalfI (obB P r hP hm hr' h2k) (x * g1 % (2 * P + 1)) (y * g2 % (2 * P + 1))
        * Dd CxQ.i (xv P r hP hm hr' h2k (g1, g2)) (2 * P + 1) r x y
      = Nn CxQ.i (xv P r hP hm hr' h2k (g1, g2)) (2 * P + 1) r x y := by
  have hn : ¬ (x = 0 ∧ y = 0) := fun h => by
    rcases hne with h' | h'
    · exact h' h.1
    · exact h' h.2
  unfold Dd Nn PP
  rw [if_neg hn, if_neg hn]
  have hne' : x * g1 % (2 * P + 1) ≠ 0 ∨ y * g2 % (2 * P + 1) ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (by rw [Nat.mul_comm]; exact HeckeC5NT.mul_mod_ne_zero hp (ndvd_of_pos hg10 hg1) h hx)
    · exact Or.inr (by rw [Nat.mul_comm]; exact HeckeC5NT.mul_mod_ne_zero hp (ndvd_of_pos hg20 hg2) h hy)
  have k := HeckeC3Label.wlab_relabel hp hP hm hr' h2k hg1 hg2 hg10 hg20 (g1 := x) (g2 := y)
    (aR_spec P x y).1 (bR_spec P r x y).1 (ab_ne hp hP hr' hx hy hne) (aR_spec P x y).2 (bR_spec P r x y).2 hne'
  exact k.2.2

include hp h8 hsum hb2 hprim hrp hr hA hP hr' in
/-- **Route C's identity at every unit root**: `Eform(CxQ, i, x(g)) = 0` for `1 ≤ g₁, g₂ < p`. -/
theorem eform_root {g1 g2 : ℕ} (hg1 : g1 < 2 * P + 1) (hg2 : g2 < 2 * P + 1) (hg10 : g1 ≠ 0)
    (hg20 : g2 ≠ 0) :
    Eform CxQ.i (xv P r hP hm hr' h2k (g1, g2)) (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4)
      (K41.S (2 * P + 1)).1 = 0 := by
  rw [eform_of CxQ.i _ _ r _ _ _ (fun x y => wlab cxqHalfI (obB P r hP hm hr' h2k) (x * g1 % (2 * P + 1)) (y * g2 % (2 * P + 1)))
    (fun x y hx hy hne => wl_rel hp hP hm hr' h2k hg1 hg2 hg10 hg20 hx hy hne)]
  have hid := zW_relabel_sq hp h8 hsum hb2 hprim hrp hr hA hP hm hr' h2k (ndvd_of_pos hg10 hg1) (ndvd_of_pos hg20 hg2)
  unfold Wg at hid
  have e : (fun x y => wlab cxqHalfI (obB P r hP hm hr' h2k) (g1 * x % (2 * P + 1)) (g2 * y % (2 * P + 1)))
      = (fun x y => wlab cxqHalfI (obB P r hP hm hr' h2k) (x * g1 % (2 * P + 1)) (y * g2 % (2 * P + 1))) := by
    funext x y; rw [Nat.mul_comm g1 x, Nat.mul_comm g2 y]
  rw [e] at hid
  rw [hid]; ring

theorem mod_mul_mod' (a b c p : ℕ) : a * b % p * c % p = a * (b * c % p) % p := by
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

include hp hrp hP hr' in
/-- **σ-invariance at every unit root**: `sigPoly(CxQ, i, x(g), h) = 0` for nonzero labels `h`. -/
theorem sigP_root {g1 g2 : ℕ} (hg1 : g1 < 2 * P + 1) (hg2 : g2 < 2 * P + 1) (hg10 : g1 ≠ 0)
    (hg20 : g2 ≠ 0) {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    sigPoly CxQ.i (xv P r hP hm hr' h2k (g1, g2)) (2 * P + 1) r x y = 0 := by
  have hp0 : 0 < 2 * P + 1 := Nat.succ_pos _
  have hsne := HeckeC3Cx.sig_ne hp hrp.le hr' hx hy hne
  have h1 := wl_rel hp hP hm hr' h2k hg1 hg2 hg10 hg20 hx hy hne
  have h2 := wl_rel hp hP hm hr' h2k hg1 hg2 hg10 hg20 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hsne
  -- `σh·g = σ(h·g)`
  have e1 : r * x % (2 * P + 1) * g1 % (2 * P + 1) = r * (x * g1 % (2 * P + 1)) % (2 * P + 1) :=
    mod_mul_mod' r x g1 _
  have e2 : (2 * P + 1 - r) * y % (2 * P + 1) * g2 % (2 * P + 1)
      = (2 * P + 1 - r) * (y * g2 % (2 * P + 1)) % (2 * P + 1) := mod_mul_mod' _ y g2 _
  have hne' : x * g1 % (2 * P + 1) ≠ 0 ∨ y * g2 % (2 * P + 1) ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (by rw [Nat.mul_comm]; exact HeckeC5NT.mul_mod_ne_zero hp (ndvd_of_pos hg10 hg1) h hx)
    · exact Or.inr (by rw [Nat.mul_comm]; exact HeckeC5NT.mul_mod_ne_zero hp (ndvd_of_pos hg20 hg2) h hy)
  have hs := wlab_sig hP hp hrp hm hr' h2k (Nat.mod_lt (x * g1) hp0) (Nat.mod_lt (y * g2) hp0) hne'
  change wlab cxqHalfI (obB P r hP hm hr' h2k) (r * x % (2 * P + 1) * g1 % (2 * P + 1))
      ((2 * P + 1 - r) * y % (2 * P + 1) * g2 % (2 * P + 1)) * _ = _ at h2
  rw [e1, e2, hs] at h2
  exact sigP_of _ _ _ _ x y _ h1 h2

end root

end TDLean.Millennium.HeckeC3TorsorRoots

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3TorsorRoots.gi_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorRoots.gi_inj

/-- info: 'TDLean.Millennium.HeckeC3TorsorRoots.ab_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorRoots.ab_ne

/-- info: 'TDLean.Millennium.HeckeC3TorsorRoots.eform_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorRoots.eform_of

/-- info: 'TDLean.Millennium.HeckeC3TorsorRoots.Eform_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorRoots.Eform_map

/-- info: 'TDLean.Millennium.HeckeC3TorsorRoots.sigP_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorRoots.sigP_map

/-- info: 'TDLean.Millennium.HeckeC3TorsorRoots.eform_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorRoots.eform_root

/-- info: 'TDLean.Millennium.HeckeC3TorsorRoots.sigP_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorsorRoots.sigP_root

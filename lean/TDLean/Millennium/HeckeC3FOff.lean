import TDLean.Millennium.HeckeC3PolyU
import TDLean.Millennium.HeckeC3PseudoDiv
import TDLean.Millennium.HeckeC3OddLoc

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L2.3: the off-axis factor `F_off` and `RootPoly` from the EDS

`docs/paircong_consolidation.md` §5 steps 2–3, §7, §8 row L2.3.

The full `u`-polynomial is the descended good-model EDS `ψ_p(u) = psiU i u p` over `ℤ[i]`
(`HeckeC3EDS`), of degree `P² + P` with leading coefficient `p` (`HeckeC3PolyU.deg_psiU_p`), and it
vanishes at every route C transversal value `u_O = (1 − D x₀(O)²)/4` (`HeckeC3EDS.psiU_root`, from
`edsRoot`).

**The one named input: `AxisU P`**, the axis factor `Z_u` in `u`:
* a list `zl` over `ℤ[i]` of degree `P` with leading coefficient `p` (`Z_u = p·∏_axis (u − u_a)`);
* `P` pairwise apart values in `CxQ` that are roots of both `Z_u` and `ψ_p(u)` (the axis `u`-values);
* `Z_u(u_O)` invertible at every transversal label (off axis).
(Intended: `Z_u` is the descent of `φ_aψ_b² + φ_bψ_a² − iψ_a²ψ_b²` in the good coordinate, `p = a² + b²`;
see the report.)

From it, **with no further input**:
* `div_axis`: `p^L·ψ_p(u) = Z_u(u)·H(u)` over `ℤ[i]` (pseudo-division, remainder `0` by Vandermonde at the
  axis values), `H` of degree `P²` with leading coefficient `p^L` (`deg_div`);
* `root_axis`: `H(u_O) = 0` at every transversal label;
* **`FOffData P`** (the export for L3.1): numerators `num : ℕ → ℤ[i]`, an odd denominator `den` and
  `Fev gi num den (P²) (u_O) = 0`; `FOffData.fo : ℕ → OL` (coefficients `num k / den` below the top, the
  top coefficient `1` implicit) with **`FOffData.fo_root`**: `F_off(u_O) = 0` for the monic `F_off` of
  degree `P²` over `OL = ℤ₍₂₎[i]`;
* the `x₀`-level data `fx D`, `lcx D = den·(−D)^{P²}` (odd): the coefficients of
  `den·4^{P²}·F_off((1 − Dx²)/4)`, and **`rootPoly_of_foff`** / **`rootPoly_of_eds`**: `RootPoly` for them.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3FOff

open TDLean.TorsorAlg
open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3Digit (tP)
open TDLean.Millennium.HeckeC3TorsorRoots
open TDLean.Millennium.HeckeC3TorsorApart (rootPoly_of_vanish)
open TDLean.Millennium.HeckeC3LocalPC (RootPoly)
open TDLean.Millennium.HeckeC3EDS (psiU psiU_map psiU_root uO four_uO)
open TDLean.Millennium.HeckeC3PolyU
open TDLean.Constructive.EllGoodModel (Dt)

/-! ## 1. Generic lemmas -/

section gen

variable {R : Type} [CommRing R]

/-- a list of degree `≤ d` evaluates as `Fev` with its own top coefficient -/
theorem ev_Fev {S : Type} [CommRing S] (κ : R →+* S) (t : S) (L : List R) (d : ℕ)
    (htop : ∀ k, d < k → gc L k = 0) : ev κ t L = Fev κ (gc L) (gc L d) d t := by
  rw [ev_vev κ t L (d + 1 + L.length) (Nat.le_add_left _ _)]
  unfold vev Fev
  rw [vsum_ext_zero _ (d + 1) (fun k hk => by rw [htop k (by omega), κ.map_zero, zero_mul]) _, vsum_succ]

theorem lift_ev {S : Type} [CommRing S] (κ : R →+* S) (t : S) (q : PU R) :
    ∀ L : List R, lift κ t (ev C q L) = ev κ (lift κ t q) L
  | [] => by rw [ev_nil, ev_nil, map_zero]
  | c :: L => by rw [ev_cons, ev_cons, map_add, map_mul, lift_C, lift_ev κ t q L]

/-- Horner on lists -/
def hornerL (q : List R) : (ℕ → R) → ℕ → List R
  | _, 0 => []
  | v, n + 1 => ladd [v 0] (lmul q (hornerL q (fun k => v (k + 1)) n))

theorem mk_hornerL (q : List R) : ∀ (v : ℕ → R) (n : ℕ), mk (hornerL q v n) = ev C (mk q) (tl v n)
  | _, 0 => rfl
  | v, n + 1 => by
    rw [hornerL, ← mk_add, ← mk_mul, mk_hornerL q _ n, tl, ev_cons]
    rfl

end gen

/-! ## 2. The axis datum and the exact division -/

/-- `p = 2P + 1` in `ℤ[i]` -/
def pN (P : ℕ) : GaussianInt := ((2 * P + 1 : ℕ) : GaussianInt)

theorem pN_can (P : ℕ) (z : GaussianInt) (h : pN P * z = 0) : z = 0 := by
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  unfold pN at h1 h2
  rw [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_zero] at h1
  rw [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.im_zero] at h2
  have h1' : ((2 * P + 1 : ℕ) : ℤ) * z.re = 0 := by linear_combination h1
  have h2' : ((2 * P + 1 : ℕ) : ℤ) * z.im = 0 := by linear_combination h2
  have hp : ((2 * P + 1 : ℕ) : ℤ) ≠ 0 := fun e => by omega
  exact Zsqrtd.ext (Int.eq_of_mul_eq_mul_left hp (by rw [h1', Zsqrtd.re_zero, mul_zero]))
    (Int.eq_of_mul_eq_mul_left hp (by rw [h2', Zsqrtd.im_zero, mul_zero]))

/-- `gi = ℤ[i] → CxQ` -/
abbrev gC : GaussianInt →+* CxQ := gi CxQ.i CxQ.i_sq

theorem psiU_eval (t : CxQ) (n : ℕ) : lift gC t (psiU iP (X : PU GaussianInt) n) = psiU CxQ.i t n := by
  rw [psiU_map, lift_X]
  congr 1
  exact (lift_C gC t gI).trans (gi_I CxQ.i CxQ.i_sq)

/-- **the axis datum** (the one named hypothesis of this file) -/
structure AxisU (P : ℕ) where
  /-- `Z_u = Σ zl_k u^k` -/
  zl : List GaussianInt
  top : ∀ k, P < k → gc zl k = 0
  lc : gc zl P = pN P
  /-- the axis `u`-values: `P` apart common roots of `Z_u` and `ψ_p(u)` -/
  axis : ∃ ρ : ℕ → CxQ, (∀ j k, j < P → k < P → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1) ∧
    ∀ j, j < P → ev gC (ρ j) zl = 0 ∧ psiU CxQ.i (ρ j) (2 * P + 1) = 0
  /-- `Z_u` is invertible at every transversal `u_O` -/
  off : ∀ (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)), r < 2 * P + 1 →
    ∀ g1 g2 : ℕ, 1 ≤ g1 → g1 ≤ P → 1 ≤ g2 → g2 ≤ 2 * P →
      ∃ v, ev gC (uO (xv P r hP hm hr' h2k (g1, g2))) zl * v = 1

/-- **exact division** `p^L·ψ_p(u) = Z_u·H`, `H` of degree `P²` with leading coefficient `p^L` -/
theorem div_axis {P : ℕ} (hP : 1 ≤ P) (A : AxisU P) : ∃ (H : List GaussianInt) (L : ℕ),
    C (pN P ^ L) * psiU iP (X : PU GaussianInt) (2 * P + 1) = mk A.zl * mk H ∧ Deg (mk H) (P * P) (pN P ^ L) := by
  obtain ⟨d, hd⟩ : ∃ d, P = d + 1 := ⟨P - 1, by omega⟩
  obtain ⟨Lψ, hL⟩ := exists_mk (psiU iP (X : PU GaussianInt) (2 * P + 1))
  obtain ⟨H, hH⟩ := HeckeC3PseudoDiv.pdiv (gc A.zl) (pN P) d Lψ
  have hF : ∀ (S : Type) [CommRing S] (κ : GaussianInt →+* S) (t : S),
      Fev κ (gc A.zl) (pN P) (d + 1) t = ev κ t A.zl := fun S _ κ t => by
    rw [ev_Fev κ t A.zl P A.top, A.lc, ← hd]
  obtain ⟨ρ, hap, hρ⟩ := A.axis
  have hz : AllZ (tl (fun k => gC (red (gc A.zl) (pN P) d Lψ k)) (d + 1)) := by
    refine lagrange ρ (d + 1) (fun j k hj hk hjk => hap j k (by omega) (by omega) hjk) _ (by rw [tl_length])
      fun j hj => ?_
    rw [lev_tl]
    have e := hH CxQ gC (ρ j)
    have e0 : ev gC (ρ j) Lψ = 0 := by
      rw [← lift_mk, hL, psiU_eval]; exact (hρ j (by omega)).2
    rw [hF, (hρ j (by omega)).1, zero_mul, zero_add, e0, mul_zero] at e
    unfold vev at e
    exact e.symm
  have h0 := allZ_tl _ _ hz
  have hid : ∀ (S : Type) [CommRing S] (κ : GaussianInt →+* S) (t : S),
      κ (pN P ^ Lψ.length) * ev κ t Lψ = ev κ t A.zl * ev κ t H := fun S _ κ t => by
    have e := hH S κ t
    have hv : vev κ t (red (gc A.zl) (pN P) d Lψ) (d + 1) = 0 := by
      unfold vev
      exact vsum_eq_zero _ fun k hk => by rw [gi_inj _ (h0 k hk), κ.map_zero, zero_mul]
    rw [hv, add_zero, hF] at e
    rw [κ.map_pow]; exact e
  have hmul : C (pN P ^ Lψ.length) * psiU iP (X : PU GaussianInt) (2 * P + 1) = mk A.zl * mk H := by
    rw [← hL]
    exact sound fun S _ κ t => by
      rw [ev_lmul, ev_lmul, ev_const]; exact hid S κ t
  refine ⟨H, Lψ.length, hmul, ?_⟩
  have hgh := deg_mul (deg_C (pN P ^ Lψ.length)) (deg_psiU_p P)
  rw [hmul] at hgh
  exact deg_div faithG ⟨A.zl, rfl, A.top, A.lc⟩ (pN_can P)
    (deg_congr hgh (by ring) (by unfold pN; ring))

/-- **`H` vanishes at every transversal `u_O`** -/
theorem root_axis {P : ℕ} (hp : IsPrime (2 * P + 1)) (A : AxisU P) {H : List GaussianInt} {L : ℕ}
    (hH : C (pN P ^ L) * psiU iP (X : PU GaussianInt) (2 * P + 1) = mk A.zl * mk H)
    (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)) (hr : r < 2 * P + 1)
    {g1 g2 : ℕ} (hg1 : 1 ≤ g1) (hg1P : g1 ≤ P) (hg2 : 1 ≤ g2) (hg2P : g2 ≤ 2 * P) :
    ev gC (uO (xv P r hP hm hr' h2k (g1, g2))) H = 0 := by
  have e := congrArg (lift gC (uO (xv P r hP hm hr' h2k (g1, g2)))) hH
  rw [map_mul, map_mul, lift_C, psiU_eval, psiU_root hp r hP hm hr' h2k hr hg1 hg1P hg2 hg2P, mul_zero,
    lift_mk, lift_mk] at e
  obtain ⟨v, hv⟩ := A.off r hP hm hr' h2k hr g1 g2 hg1 hg1P hg2 hg2P
  linear_combination -v * e - ev gC (uO (xv P r hP hm hr' h2k (g1, g2))) H * hv

/-! ## 3. `F_off`: the export -/

/-- **`F_off`** (for L3.1): `den·F_off(u) = Σ_{k<P²} num_k u^k + den·u^{P²}`, `den` odd, vanishing at every
transversal `u_O = (1 − D x₀(O)²)/4`. -/
structure FOffData (P : ℕ) where
  num : ℕ → GaussianInt
  den : ℤ
  hden : den % 2 = 1
  root : ∀ (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)), r < 2 * P + 1 →
    ∀ g1 g2 : ℕ, 1 ≤ g1 → g1 ≤ P → 1 ≤ g2 → g2 ≤ 2 * P →
      Fev gC num (den : GaussianInt) (P * P) (uO (xv P r hP hm hr' h2k (g1, g2))) = 0

open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3OddLoc.OL (toCxQ)

/-- the coefficients of the monic `F_off` over `OL = ℤ₍₂₎[i]` (below the top; the top coefficient is `1`) -/
def FOffData.fo {P : ℕ} (D : FOffData P) : ℕ → OL := fun k => TDLean.Millennium.HeckeC3OddLoc.OL.mk ⟨D.num k, D.den, D.hden⟩

/-- **`F_off(u_O) = 0`** for the monic `F_off` of degree `P²` over `OL` -/
theorem FOffData.fo_root {P : ℕ} (D : FOffData P) (r : ℕ) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) (hr : r < 2 * P + 1) {g1 g2 : ℕ} (hg1 : 1 ≤ g1) (hg1P : g1 ≤ P) (hg2 : 1 ≤ g2)
    (hg2P : g2 ≤ 2 * P) :
    Fev toCxQ D.fo 1 (P * P) (uO (xv P r hP hm hr' h2k (g1, g2))) = 0 := by
  have e := D.root r hP hm hr' h2k hr g1 g2 hg1 hg1P hg2 hg2P
  have hd := CxQ.intCast_mul_invInt (TDLean.Millennium.HeckeC3OddLoc.odd_ne_zero D.hden)
  have hgd : gC (D.den : GaussianInt) = (D.den : CxQ) := by
    rw [gi_apply, Zsqrtd.re_intCast, Zsqrtd.im_intCast, Int.cast_zero, zero_mul, add_zero]
  unfold Fev at e ⊢
  rw [hgd] at e
  have hv : vsum (fun k => toCxQ (D.fo k) * uO (xv P r hP hm hr' h2k (g1, g2)) ^ k) (P * P)
      = CxQ.invInt D.den * vsum (fun k => gC (D.num k) * uO (xv P r hP hm hr' h2k (g1, g2)) ^ k) (P * P) := by
    rw [← vsum_mul_left]
    exact vsum_congr _ fun k _ => by
      change gC (D.num k) * CxQ.invInt D.den * _ = _
      ring
  rw [hv, map_one]
  linear_combination CxQ.invInt D.den * e - uO (xv P r hP hm hr' h2k (g1, g2)) ^ (P * P) * hd

theorem odd_pow (a : ℤ) (ha : a % 2 = 1) : ∀ n : ℕ, (a ^ n) % 2 = 1
  | 0 => by rw [pow_zero]; decide
  | n + 1 => by rw [pow_succ]; exact TDLean.Millennium.HeckeC3OddLoc.odd_mul (odd_pow a ha n) ha

/-- **`F_off` exists** (from the axis datum) -/
theorem foff_of_axis {P : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) (A : AxisU P) : Nonempty (FOffData P) := by
  obtain ⟨H, L, hH, hdeg⟩ := div_axis hP A
  have hc := deg_coef faithG hdeg
  have hpz : pN P ^ L = (((2 * P + 1 : ℤ) ^ L : ℤ) : GaussianInt) := by
    unfold pN; push_cast; ring
  refine ⟨⟨gc H, (2 * P + 1 : ℤ) ^ L, odd_pow _ (by omega) L, fun r hP' hm hr' h2k hr g1 g2 a b c d => ?_⟩⟩
  have e := root_axis hp A hH r hP' hm hr' h2k hr a b c d
  rw [ev_Fev gC _ H (P * P) hc.1, hc.2, hpz] at e
  exact e

/-! ## 4. The `x₀`-level data and `RootPoly` -/

/-- `q(x) = 1 − D x²` as a list -/
def qL : List GaussianInt := [1, 0, -(1 + 2 * gI)]

/-- the Horner coefficients `num_k·4^{P²−k}` (`k < P²`), `den` at `P²` -/
def vx {P : ℕ} (D : FOffData P) (k : ℕ) : GaussianInt :=
  if k < P * P then D.num k * 4 ^ (P * P - k) else (D.den : GaussianInt)

/-- **`RootPoly`'s `f`**: the coefficients of `den·4^{P²}·F_off((1 − D x²)/4)` -/
def fx {P : ℕ} (D : FOffData P) : ℕ → GaussianInt := gc (hornerL qL (vx D) (P * P + 1))

/-- **`RootPoly`'s `lc`**: `den·(−D)^{P²}` -/
def lcx {P : ℕ} (D : FOffData P) : GaussianInt := (D.den : GaussianInt) * (-(1 + 2 * gI)) ^ (P * P)

theorem deg_qL : Deg (mk qL : PU GaussianInt) 2 (-(1 + 2 * gI)) :=
  ⟨qL, rfl, fun k hk => gc_len _ k hk, rfl⟩

theorem deg_fx {P : ℕ} (D : FOffData P) : (∀ k, 2 * (P * P) < k → fx D k = 0) ∧ fx D (2 * (P * P)) = lcx D := by
  have h := deg_horner deg_qL (vx D) (P * P)
  rw [← mk_hornerL] at h
  have hc := deg_coef faithG h
  refine ⟨hc.1, ?_⟩
  unfold fx lcx
  rw [hc.2]
  unfold vx
  rw [if_neg (Nat.lt_irrefl _)]

/-- the value of `RootPoly`'s polynomial: `F_x(x) = 4^{P²}·den·F_off(u)`, `4u = 1 − Dx²` -/
theorem fx_val {P : ℕ} (D : FOffData P) (x : CxQ) :
    Fev gC (fx D) (lcx D) (2 * (P * P)) x
      = 4 ^ (P * P) * Fev gC D.num (D.den : GaussianInt) (P * P) (uO x) := by
  obtain ⟨h1, h2⟩ := deg_fx D
  have e := ev_Fev gC x (hornerL qL (vx D) (P * P + 1)) (2 * (P * P)) h1
  unfold fx at h2
  rw [h2] at e
  unfold fx
  rw [← e, ← lift_mk, mk_hornerL, lift_ev, HeckeC3PolyQuot.ev_tl]
  have hq : lift gC x (mk qL) = 4 * uO x := by
    rw [four_uO, lift_mk]
    unfold qL Dt
    simp only [ev_cons, ev_nil, map_neg, map_add, map_mul, map_one, map_zero, map_ofNat, gi_I]
    ring
  rw [hq]
  unfold vev Fev
  rw [vsum_succ, mul_add, ← vsum_mul_left]
  congr 1
  · refine vsum_congr _ fun k hk => ?_
    unfold vx
    rw [if_pos hk, map_mul, map_pow, map_ofNat, mul_pow]
    have e4 : (4 : CxQ) ^ (P * P - k) * 4 ^ k = 4 ^ (P * P) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
    linear_combination (gC (D.num k) * uO x ^ k) * e4
  · unfold vx
    rw [if_neg (Nat.lt_irrefl _), mul_pow]
    ring

/-- **`RootPoly` from `F_off`** -/
theorem rootPoly_of_foff {P : ℕ} (hp : IsPrime (2 * P + 1)) {m : ℕ} (hmP : m + 1 = 2 * P * P) (D : FOffData P) :
    RootPoly P (fx D) (lcx D) m := by
  refine rootPoly_of_vanish hp hmP fun r hP hm hr' h2k hr g1 g2 a b c d => ?_
  rw [hmP, show 2 * P * P = 2 * (P * P) by ring, fx_val, D.root r hP hm hr' h2k hr g1 g2 a b c d, mul_zero]

/-- **`RootPoly` for route C's family, from the EDS and the axis datum** -/
theorem rootPoly_of_eds {P : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {m : ℕ} (hmP : m + 1 = 2 * P * P)
    (A : AxisU P) : ∃ D : FOffData P, RootPoly P (fx D) (lcx D) m := by
  obtain ⟨D⟩ := foff_of_axis hp hP A
  exact ⟨D, rootPoly_of_foff hp hmP D⟩

end TDLean.Millennium.HeckeC3FOff

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3FOff.ev_Fev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.ev_Fev

/-- info: 'TDLean.Millennium.HeckeC3FOff.div_axis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.div_axis

/-- info: 'TDLean.Millennium.HeckeC3FOff.root_axis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.root_axis

/-- info: 'TDLean.Millennium.HeckeC3FOff.FOffData.fo_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.FOffData.fo_root

/-- info: 'TDLean.Millennium.HeckeC3FOff.foff_of_axis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.foff_of_axis

/-- info: 'TDLean.Millennium.HeckeC3FOff.deg_fx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.deg_fx

/-- info: 'TDLean.Millennium.HeckeC3FOff.fx_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.fx_val

/-- info: 'TDLean.Millennium.HeckeC3FOff.rootPoly_of_foff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.rootPoly_of_foff

/-- info: 'TDLean.Millennium.HeckeC3FOff.rootPoly_of_eds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3FOff.rootPoly_of_eds

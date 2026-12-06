import TDLean.Millennium.HeckeC3Digit

/-!
# Route C+, piece N1: complex conjugation of route C's orbit units

`docs/sp_nonzero_probe_p1.md` §6 step 1 and §7 (N1). The paper argument uses

    c(w_O) = −i·w_{Ō}        (S3: `E(z̄) = conj E(z)`, `ū₂ = i u₂`, `E([i]z) = −i E(z)`),

where `c` is complex conjugation, `w_O = (1+i)(x_O² − 1)/(x_O² + 1)` and `Ō` is the orbit of the conjugate
label (`β ↦ β̄`, i.e. `(x, y) ↦ (y, x)` in CRT coordinates). This file proves it **for route C's actual
objects**: the `CxQ` values `wlab cxqHalfI (obB …) x y` that enter `W`, `W_H`, `W_π`, `W_π̄`
(`HeckeC5Assembly.Wtot`, `HeckeC3Digit.zW`).

## Results

* §1 **`cjQ : CxQ → CxQ`**, conjugation on the quotient (`Quotient.map Cx.conj`), with
  `cjQ_add`, `cjQ_mul`, `cjQ_neg`, `cjQ_sub`, `cjQ_one`, `cjQ_zero`, `cjQ_intCast`, `cjQ_i : cjQ i = −i`,
  `cjQ_cjQ`, and the bundled ring homomorphism **`cjQHom : CxQ →+* CxQ`**.
* §2 Labels: **`dlB1_swap`** (`b₁(y, x) = b₁(x, y)`), **`dlB2_swap`** (`b₂(y, x) + b₂(x, y) = 4p·k`),
  hence **`z2wB_swap`**: `conj(z₂ + wB(x, y)) = i·(z₂ + wB(y, x)) + (−k + k i)` in `CxQ`
  (from `wB_conj`: `z₂ + wB v = conj(β_v)/((2+2i)p)`).
* §3 **`HvB_conj`**: `conj H(z₂ + wB(x, y)) ≈ −i·H(z₂ + wB(y, x))` at **every** label
  (`Cx.Hs_conj`, `Hs_lat`, `Cx.Hs_mulI`); **`id4h_conj`**: `conj h = −i·h` for `h = H(z₂)`;
  **`viB_conj`**: `ϖ⁻¹ = (1+i)h⁻¹/2` is **real** (`cjQ ϖ⁻¹ = ϖ⁻¹`).
* §4 **`wlab_conj`** (the N1 target, in `CxQ`): for route C's orbits `obB` and every nonzero label
  `(x, y)`, `cjQ (w(x, y)) = −i·w(y, x)`; **`wlab_conj_cx`**: the same as a `Cx.Eqv` for the `Cx`
  representatives `(1+i)(x₀² − 1)·sInv`. Also **`wlab_sig`**: `w(σv) = w(v)` (μ₄-invariance), used by N3.

## Normalisation check against the doc

The doc's `c(w_O) = −i w_{Ō}` holds **verbatim** for the Lean objects, with `Ō` = the swapped CRT label
`(y, x)`. Two points where the Lean normalisation differs from the doc's (and the proof had to adapt):

* the doc's lattice is `ϖℤ[i]` with `ϖ` real, so its `E` satisfies `E(z̄) = conj E(z)` directly. Lean's
  `Hs` is for the lattice `ℤ[i]` and `e(v) = Hs(z₂ + wB v)·ϖ⁻¹` with `ϖ⁻¹ = (1+i)·h⁻¹/2`, `h = Hs(z₂)`; `h`
  itself is **not** real (`conj h = −i h`, `id4h_conj`), but `ϖ⁻¹` is (`viB_conj`), which is what makes the
  doc's formula come out unchanged;
* the torsion points are the corrected `wB v` (heH′), not `β/p`; `conj(wB(x, y)) ≡ i·wB(y, x)` modulo
  `ℤ[i]` (`z2wB_swap`), the analogue of the doc's `ū₂ = i u₂`.

The review (`docs/sp_nonzero_probe_p1_review.md`, 0c, G5) notes the cleaner paper route through `x²`
(`c(x(Q)) = x(Q̄)` with a real base point); in Lean no conjugation law for the theta quotient `X` is
available, so the proof goes through (ORB) instead (`orbShapeB_W`): `2 w_v · ϖ = Σ_{μ₄} H(z₂ + wB(σʲ v))`, so the
conjugation law of `w` is read off from that of `H` (no theta-function conjugation is needed).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Conj

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab)
open TDLean.Millennium.HeckeC3Digit (obB tP)

/-! ## 1. Conjugation on `CxQ` -/

/-- **Complex conjugation on `CxQ`.** -/
def cjQ : CxQ → CxQ := Quotient.map Cx.conj (fun _ _ h => Cx.sh_conj_resp h)

theorem cjQ_mk (z : Cx) : cjQ (CxQ.mk z) = CxQ.mk (Cx.conj z) := rfl

theorem cjQ_add (a b : CxQ) : cjQ (a + b) = cjQ a + cjQ b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (Cx.hc_conj_add x y)

theorem cjQ_mul (a b : CxQ) : cjQ (a * b) = cjQ a * cjQ b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (Cx.hc_conj_mul x y)

theorem cjQ_ofR (q : Q) : cjQ (CxQ.mk (Cx.ofR (R.ofQ q))) = CxQ.mk (Cx.ofR (R.ofQ q)) :=
  Quotient.sound (Cx.hc_conj_ofR _)

theorem cjQ_zero : cjQ 0 = 0 := cjQ_ofR 0

theorem cjQ_one : cjQ 1 = 1 := cjQ_ofR 1

theorem cjQ_intCast (n : ℤ) : cjQ (n : CxQ) = n := cjQ_ofR _

theorem cjQ_natCast (n : ℕ) : cjQ (n : CxQ) = n := cjQ_ofR _

theorem cjQ_neg (a : CxQ) : cjQ (-a) = -cjQ a := by
  have h : cjQ (-a) + cjQ a = 0 := by rw [← cjQ_add, neg_add_cancel, cjQ_zero]
  linear_combination h

theorem cjQ_sub (a b : CxQ) : cjQ (a - b) = cjQ a - cjQ b := by
  rw [sub_eq_add_neg, cjQ_add, cjQ_neg, ← sub_eq_add_neg]

theorem conj_cI_eqv : Cx.Eqv (Cx.conj Cx.cI) (-Cx.cI) := Cx.conj_cI

theorem cjQ_i : cjQ CxQ.i = -CxQ.i := Quotient.sound conj_cI_eqv

theorem cjQ_cjQ (a : CxQ) : cjQ (cjQ a) = a :=
  Quotient.inductionOn a fun x => Quotient.sound (TDLean.Millennium.HeckeC3Cx.conj_conj_heh x)

theorem cjQ_pow (a : CxQ) : ∀ n : ℕ, cjQ (a ^ n) = cjQ a ^ n
  | 0 => by rw [pow_zero, pow_zero, cjQ_one]
  | n + 1 => by rw [pow_succ, pow_succ, cjQ_mul, cjQ_pow a n]

/-- `cjQ` as a ring homomorphism. -/
def cjQHom : CxQ →+* CxQ where
  toFun := cjQ
  map_one' := cjQ_one
  map_mul' := cjQ_mul
  map_zero' := cjQ_zero
  map_add' := cjQ_add

/-! ## 2. Labels: the swap `(x, y) ↦ (y, x)` is `β ↦ β̄` -/

theorem dlU_swap (p x y : ℕ) : Cx.dlU p y x = Cx.dlU p x y := by
  unfold Cx.dlU; rw [Int.add_comm (y : ℤ)]

theorem dlB1_swap (p x y : ℕ) : Cx.dlB1 p y x = Cx.dlB1 p x y := by
  unfold Cx.dlB1; rw [dlU_swap]

theorem dlV_swap (p r x y : ℕ) : (p : ℤ) ∣ Cx.dlV p r y x + Cx.dlV p r x y := by
  have h1 := Cx.emod_dvd_sub (((x : ℤ) - y) * r * (((p + 1) / 2 : ℕ) : ℤ)) p
  have h2 := Cx.emod_dvd_sub (((y : ℤ) - x) * r * (((p + 1) / 2 : ℕ) : ℤ)) p
  unfold Cx.dlV
  exact Cx.dvd_of_eq_lin _ (Int.dvd_add h1 h2) (by ring)

theorem four_p_aux {p m J c : ℤ} (hm : p = 4 * m + 1) (hc : p * J = 4 * c) :
    p * J = 4 * p * (c - m * J) := by
  have hJ : J = 4 * (c - m * J) := by linear_combination hc - J * hm
  linear_combination p * hJ

/-- **`b₂(y, x) + b₂(x, y) = 4p·k`**: `b₂ ≡ v (mod p)`, `v(y, x) ≡ −v(x, y)`, and `b₂ ≡ 0 (mod 4)`. -/
theorem dlB2_swap {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    ∃ k : ℤ, ((Cx.dlB2 p r y x : ℕ) : ℤ) + ((Cx.dlB2 p r x y : ℕ) : ℤ) = 4 * (p : ℤ) * k := by
  have hp := p_pos_of4 hm
  rw [dlB2_eq hp, dlB2_eq hp]
  obtain ⟨j, hj⟩ := dlV_swap p r x y
  have m1 := Cx.lift_mod4 hm (Cx.dlV p r y x) 0
  have m2 := Cx.lift_mod4 hm (Cx.dlV p r x y) 0
  obtain ⟨c, hc⟩ := Int.dvd_add m1 m2
  refine ⟨c - m * (j + (0 - Cx.dlV p r y x) % 4 + (0 - Cx.dlV p r x y) % 4), ?_⟩
  have e := four_p_aux (J := j + (0 - Cx.dlV p r y x) % 4 + (0 - Cx.dlV p r x y) % 4) hm
    (c := c) (by linear_combination hc - hj)
  linear_combination e + hj

/-- The class `Z(x, y) = [z₂ + wB(x, y)]` in `CxQ`. -/
def Zq (p r x y : ℕ) : CxQ := CxQ.mk (Cx.ellZ2 + wB p r x y)

/-- **`conj(z₂ + wB(x, y)) = i·(z₂ + wB(y, x)) + (−k + k i)`** in `CxQ`. -/
theorem z2wB_swap {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r x y : ℕ) :
    ∃ k : ℤ, cjQ (Zq p r x y) = CxQ.i * Zq p r y x + (((-k : ℤ) : CxQ) + CxQ.i * (k : CxQ)) := by
  have hp := p_pos_of4 hm
  obtain ⟨k, hk⟩ := dlB2_swap hm r x y
  refine ⟨k, ?_⟩
  have hw := CxQ.mk_eq_mk (wB_conj hm r x y)
  have hw' := CxQ.mk_eq_mk (wB_conj hm r y x)
  simp only [mkA, mkM, mkN, mkZ, mk_cI] at hw hw'
  rw [dlB1_swap] at hw'
  have hc := congrArg cjQ hw
  simp only [cjQ_add, cjQ_mul, cjQ_neg, cjQ_intCast, cjQ_i] at hc
  have hf := mk_quarter
  have hip := mk_qinv (d := (p : ℤ)) (by omega)
  have hi := CxQ.i_sq
  have cf : cjQ (CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3)))) = CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3))) := cjQ_ofR _
  have cp : cjQ (CxQ.mk (CxQ.cq (CxQ.qinv (p : ℤ)))) = CxQ.mk (CxQ.cq (CxQ.qinv (p : ℤ))) := cjQ_ofR _
  have hk' := congrArg (Int.cast : ℤ → CxQ) hk
  unfold Zq
  simp only [mkA, cjQ_add]
  generalize CxQ.mk (Cx.ellZ2) = z2 at hc hw' ⊢
  generalize CxQ.mk (wB p r x y) = W at hc hw' ⊢
  generalize CxQ.mk (wB p r y x) = W' at hc hw' ⊢
  generalize cjQ z2 = c1 at hc ⊢
  generalize cjQ W = c2 at hc ⊢
  generalize c1 + c2 = C at hc ⊢
  generalize CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3))) = f at hf cf
  generalize CxQ.mk (CxQ.cq (CxQ.qinv (p : ℤ))) = ip at hip cp
  generalize ((Cx.dlB1 p x y : ℕ) : ℤ) = b1 at hc hw'
  generalize ((Cx.dlB2 p r x y : ℕ) : ℤ) = b2 at hc hk'
  generalize ((Cx.dlB2 p r y x : ℕ) : ℤ) = b2' at hw' hk'
  push_cast at hc hw' hk' ⊢
  -- `K = (1 − i)·(1/p)·(1/4)` inverts `2p(1 + i)`
  have hK : (1 - CxQ.i) * ip * f * (2 * (p : CxQ) + CxQ.i * (2 * (p : CxQ))) = 1 := by
    linear_combination (4 * f) * hip + hf + (-(2 * (p : CxQ) * ip * f)) * hi
  have hC : C = (b1 + CxQ.i * b2) * ((1 + CxQ.i) * ip * f) := by
    linear_combination (1 + CxQ.i) * ip * f * hc - C * (by linear_combination (4 * f) * hip + hf + (-(2 * (p : CxQ) * ip * f)) * hi :
      (1 + CxQ.i) * ip * f * (2 * (p : CxQ) + -(CxQ.i * (2 * (p : CxQ)))) = 1)
  have hZ : z2 + W' = (1 - CxQ.i) * ip * f * (b1 + -(CxQ.i * b2')) := by
    linear_combination (1 - CxQ.i) * ip * f * hw' - (z2 + W') * hK
  rw [hC, hZ]
  linear_combination (CxQ.i - 1) * ip * f * hk' + (4 * (k : CxQ) * (CxQ.i - 1) * f) * hip
    + ((k : CxQ) * (CxQ.i - 1)) * hf
    + (ip * f * ((b1 : CxQ) + b2 + b2' - CxQ.i * b2')) * hi

/-! ## 3. Conjugation of `H(z₂ + wB)`, of `h = H(z₂)` and of `ϖ⁻¹` -/

/-- `z₂ + apz(A, B, 2P)` at label `(x, y)` (the argument of `HvB`). -/
abbrev zP (P r x y : ℕ) : Cx :=
  Cx.ellZ2 + Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)

theorem mk_zP (P r x y : ℕ) : CxQ.mk (zP P r x y) = Zq (2 * P + 1) r x y := by
  unfold Zq
  change CxQ.mk Cx.ellZ2 + CxQ.mk (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P))
    = CxQ.mk Cx.ellZ2 + CxQ.mk (wB (2 * P + 1) r x y)
  rw [CxQ.mk_eq_mk (wB_apz P r x y)]

/-- **`conj H(z₂ + wB(x, y)) ≈ −i·H(z₂ + wB(y, x))`**, every label. -/
theorem HvB_conj (P r : ℕ) {m : ℤ} (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1) (x y : ℕ) :
    Cx.Eqv (Cx.conj (HvB P r x y)) (-(Cx.cI * HvB P r y x)) := by
  obtain ⟨k, hk⟩ := z2wB_swap hm r x y
  have hz := Cx.la_zp (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P
  have hz' := Cx.la_zp (wbA (2 * P + 1) r y x) (wbB (2 * P + 1) r y x) P
  have e : Cx.Eqv (Cx.conj (zP P r x y)) (Cx.cI * zP P r y x + (Cx.ofZ (-k) + Cx.cI * Cx.ofZ k)) := by
    apply eqv_of_eq
    rw [← cjQ_mk, mk_zP]
    change _ = CxQ.i * CxQ.mk (zP P r y x) + (((-k : ℤ) : CxQ) + CxQ.i * (k : CxQ))
    rw [mk_zP]
    exact hk
  have L3 := Cx.Hs_conj' (8 * P + 3) (zP P r x y) hz
  have Lp := Hs_lat (Cx.la_mulI hz') (Cx.la_conj hz) e
  have Li := Cx.Hs_mulI (8 * P + 3) (zP P r y x) hz' (Cx.la_mulI hz')
  unfold HvB
  exact Cx.eqv_trans (Cx.eqv_symm L3) (Cx.eqv_trans Lp Li)

theorem HvB_conjQ (P r : ℕ) {m : ℤ} (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1) (x y : ℕ) :
    cjQ (CxQ.mk (HvB P r x y)) = -(CxQ.i * CxQ.mk (HvB P r y x)) :=
  CxQ.mk_eq_mk (HvB_conj P r hm x y)

/-- `conj z₂ = i·z₂`. -/
theorem z2_conj : Cx.Eqv (Cx.conj Cx.ellZ2) (Cx.cI * Cx.ellZ2 + (Cx.ofZ 0 + Cx.cI * Cx.ofZ 0)) := by
  apply eqv_of_eq
  rw [← cjQ_mk]
  unfold Cx.ellZ2
  simp only [mkA, mkM, mkN, mkZ, mk_cI, cjQ_add, cjQ_neg, cjQ_mul, cjQ_ofR, cjQ_i]
  have hi := CxQ.i_sq
  push_cast
  linear_combination (CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 3)))) * hi

/-- **`conj h = −i·h`** for `h = id4h = H(z₂)`. -/
theorem id4h_conj : Cx.Eqv (Cx.conj Cx.id4h) (-(Cx.cI * Cx.id4h)) := by
  have L3 := Cx.Hs_conj' 3 Cx.ellZ2 Cx.la_z2
  have Lp := Hs_lat (Cx.la_mulI Cx.la_z2) (Cx.la_conj Cx.la_z2) z2_conj
  have Li := Cx.Hs_mulI 3 Cx.ellZ2 Cx.la_z2 (Cx.la_mulI Cx.la_z2)
  exact Cx.eqv_trans (Cx.eqv_symm L3) (Cx.eqv_trans Lp Li)

/-- `conj h⁻¹ = i·h⁻¹`. -/
theorem id4h_inv_conj : cjQ (CxQ.mk Cx.id4h_inv.v) = CxQ.i * CxQ.mk Cx.id4h_inv.v := by
  have hH : cjQ (CxQ.mk Cx.id4h) = -(CxQ.i * CxQ.mk Cx.id4h) := CxQ.mk_eq_mk id4h_conj
  have hE : CxQ.mk Cx.id4h * CxQ.mk Cx.id4h_inv.v = 1 := CxQ.mk_eq_mk Cx.id4h_inv_spec
  have hC := congrArg cjQ hE
  rw [cjQ_mul, cjQ_one, hH] at hC
  have hi := CxQ.i_sq
  generalize CxQ.mk Cx.id4h = H at hE hC
  generalize CxQ.mk Cx.id4h_inv.v = E at hE hC
  generalize cjQ E = C at hC ⊢
  linear_combination (CxQ.i * E) * hC - C * hE + (C * H * E) * hi

/-- **`ϖ⁻¹ = (1+i)·h⁻¹/2` is real.** -/
theorem viB_conj : cjQ (CxQ.mk viB) = CxQ.mk viB := by
  unfold viB viW
  simp only [mkM, mkA, mk_cI, cjQ_mul, cjQ_add, cjQ_ofR, cjQ_i, id4h_inv_conj, mk_one', cjQ_one]
  have hi := CxQ.i_sq
  linear_combination (-(CxQ.mk Cx.id4h_inv.v * CxQ.mk (Cx.ofR (R.ofQ (Q.invSucc 1))))) * hi

/-! ## 4. The orbit units -/

section units

variable {P r : ℕ} (hP : 1 ≤ P) (hp : IsPrime (2 * P + 1)) (hrp : r < 2 * P + 1)
  (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
  (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P))

/-- Route C's orbit (in `Cx`) at label `(x, y)`. -/
abbrev OC (x y : ℕ) : InvOrbitCx := torOrbitB P r hP _ hm hr' P hP (tP P) h2k x y

theorem obB_eq (x y : ℕ) : obB P r hP hm hr' h2k x y = (OC hP hm hr' h2k x y).toQ := rfl

include hp hrp in
/-- (ORB) at label `v` in `CxQ`: `(Σ_{μ₄} H)·ϖ⁻¹ = 2·w(v)`. -/
theorem orb_q {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    (CxQ.mk (HvB P r x y) + CxQ.mk (HvB P r ((2 * P + 1 - 1) * x % (2 * P + 1)) ((2 * P + 1 - 1) * y % (2 * P + 1)))
      + (CxQ.mk (HvB P r (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1)))
        + CxQ.mk (HvB P r ((2 * P + 1 - r) * x % (2 * P + 1)) (r * y % (2 * P + 1))))) * CxQ.mk viB
      = 2 * wlab cxqHalfI (obB P r hP hm hr' h2k) x y := by
  have hS := orbShapeB_W P r hP hp hrp hr' _ hm P hP (tP P) h2k x y hx hy hne _ (sInv_spec (OC hP hm hr' h2k x y))
  have hO := CxQ.mk_eq_mk hS
  simp only [mkA, mkM, mkN, mk_cI, mk_one'] at hO
  rw [mk_two, mk_sInv] at hO
  unfold wlab
  rw [obB_eq, cxqHalfI_i, InvOrbitCx.toQ_xs]
  rw [hO]
  ring

include hp hrp in
/-- **N1: `c(w_v) = −i·w_{v̄}`** for route C's orbit units, `v̄ = (y, x)`, every nonzero label. -/
theorem wlab_conj {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    cjQ (wlab cxqHalfI (obB P r hP hm hr' h2k) x y) = -(CxQ.i * wlab cxqHalfI (obB P r hP hm hr' h2k) y x) := by
  have hne' : y ≠ 0 ∨ x ≠ 0 := hne.symm
  have h1 := orb_q hP hp hrp hm hr' h2k hx hy hne
  have h2 := orb_q hP hp hrp hm hr' h2k hy hx hne'
  have hc := congrArg cjQ h1
  rw [cjQ_mul, cjQ_add, cjQ_add, cjQ_add, viB_conj, HvB_conjQ P r hm, HvB_conjQ P r hm, HvB_conjQ P r hm,
    HvB_conjQ P r hm, cjQ_mul] at hc
  have c2 : cjQ (2 : CxQ) = 2 := by
    have := cjQ_intCast 2
    push_cast at this
    exact this
  rw [c2] at hc
  have hh := V5Assembly.cxq_two_mul_half
  generalize cjQ (wlab cxqHalfI (obB P r hP hm hr' h2k) x y) = cw at hc ⊢
  generalize wlab cxqHalfI (obB P r hP hm hr' h2k) y x = w' at h2 ⊢
  linear_combination (-(CxQ.invInt 2)) * hc + (-(CxQ.invInt 2 * CxQ.i)) * h2
    + (-(cw + CxQ.i * w')) * hh

/-- The `Cx` representative of `w(x, y)`: `(1+i)(x₀² − 1)·sInv`. -/
def wCx (x y : ℕ) : Cx :=
  (Cx.ofR (R.ofQ 1) + Cx.cI) * ((OC hP hm hr' h2k x y).xs 0 * (OC hP hm hr' h2k x y).xs 0 + -Cx.ofR (R.ofQ 1))
    * sInv (OC hP hm hr' h2k x y)

theorem mk_wCx (x y : ℕ) : CxQ.mk (wCx hP hm hr' h2k x y) = wlab cxqHalfI (obB P r hP hm hr' h2k) x y := by
  unfold wCx wlab
  rw [obB_eq, cxqHalfI_i, InvOrbitCx.toQ_xs]
  simp only [mkA, mkM, mkN, mk_cI, mk_one']
  rw [mk_sInv]
  ring

include hp hrp in
/-- **N1 in `Cx`**: `conj w(x, y) ≈ −i·w(y, x)`. -/
theorem wlab_conj_cx {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    Cx.Eqv (Cx.conj (wCx hP hm hr' h2k x y)) (-(Cx.cI * wCx hP hm hr' h2k y x)) := by
  apply eqv_of_eq
  rw [← cjQ_mk, mk_wCx, mkN, mkM, mk_cI, mk_wCx]
  exact wlab_conj hP hp hrp hm hr' h2k hx hy hne

include hp hrp in
/-- **μ₄-invariance**: `w(σv) = w(v)`, `σ(x, y) = (r x mod p, (p − r) y mod p)`. -/
theorem wlab_sig {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    wlab cxqHalfI (obB P r hP hm hr' h2k) (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1))
      = wlab cxqHalfI (obB P r hP hm hr' h2k) x y := by
  have hr2 : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1 := by rw [pow_two]; exact hr'
  have hX := hXsig_torOrbitB P r hP hp hrp hr2 _ hm P hP (tP P) h2k x y hx hy hne
  unfold wlab
  rw [obB_eq, obB_eq]
  replace hX : (OC hP hm hr' h2k (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1))).toQ.xs 0
      = -(OC hP hm hr' h2k x y).toQ.xs 0 := hX
  have hs := (OC hP hm hr' h2k (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1))).toQ.hp cxqHalfI 0
  have hs0 := (OC hP hm hr' h2k x y).toQ.hp cxqHalfI 0
  rw [hX] at hs ⊢
  generalize (OC hP hm hr' h2k x y).toQ.xs 0 = X at hs hs0 ⊢
  generalize (OC hP hm hr' h2k (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1))).toQ.pinv cxqHalfI 0 = s'
    at hs ⊢
  generalize (OC hP hm hr' h2k x y).toQ.pinv cxqHalfI 0 = s at hs0 ⊢
  have e : s' = s := by linear_combination s * hs - s' * hs0
  rw [e]
  ring

end units

end TDLean.Millennium.HeckeC3Conj

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3Conj.cjQ_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.cjQ_i

/-- info: 'TDLean.Millennium.HeckeC3Conj.cjQHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.cjQHom

/-- info: 'TDLean.Millennium.HeckeC3Conj.z2wB_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.z2wB_swap

/-- info: 'TDLean.Millennium.HeckeC3Conj.HvB_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.HvB_conj

/-- info: 'TDLean.Millennium.HeckeC3Conj.id4h_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.id4h_conj

/-- info: 'TDLean.Millennium.HeckeC3Conj.viB_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.viB_conj

/-- info: 'TDLean.Millennium.HeckeC3Conj.wlab_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.wlab_conj

/-- info: 'TDLean.Millennium.HeckeC3Conj.wlab_conj_cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.wlab_conj_cx

/-- info: 'TDLean.Millennium.HeckeC3Conj.wlab_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Conj.wlab_sig

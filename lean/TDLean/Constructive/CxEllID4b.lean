/-
  TDLean.Constructive.CxEllID4b -- **C3-6, ID4 part 2: the special values at `u₂` and ID4 / (ORB)**
  (docs/c3_scoping.md §1.1, route (γ), steps 3–4), choice-free.

  `z₂ = 1/(2+2i) = (1−i)/4` (`Cx.ellZ2`, the point `u₂`), `v₀ = (1+i)/2`, `h = H(z₂)` (`Cx.id4h`, `H = Hs`).
  * **Lattice reindexing** (`z₂ + v₀ = −z₂ + 1`, `z₂ − v₀ + i = −z₂`, `z₂ + ½ = i(−z₂) + 1`, `z₂ − ½ = i(−z₂)`;
    `Hs` periodic, odd, `Hs(iz) = −iHs(z)`): **`S(v₀) = −2h`** (`Cx.id4_Sv0`), **`S(½) = 2ih`** (`Cx.id4_Shalf`).
  * **Step 3** (`Cx.ell_ID0`): (E2m) at `w = v₀` (`X(v₀) = 0`, `Cx.ellX_v0`) and at `w = ½` (`ε = 1`,
    `Cx.ellX_half`) give `h·XD(z₂)·((1+i)XN(z₂) − (i−1)XD(z₂)) = 0`; with inverses of `h`, `XD(z₂)`,
    `XD(v₀)`, `XD(½)`: **`XN(z₂) = i·XD(z₂)`** (ID0, `X(z₂) = i`) and **`D(z₂) = −4ih·XD(z₂)²`**
    (`d = X′(z₂) = −4ih`).
  * **Step 4** (`Cx.ell_ID4`): with ID2 (`X(iw) = −X(w)`, `Cx.ellX_ID2m_uncond`), (E2) at `w` and `iw`:
    for `x = X(w)` (`XN(w) = x·XD(w)`),
      **`(H(z₂+w) + H(z₂−w) + H(z₂+iw) + H(z₂−iw))·(x² + 1) = 4h·(x² − 1)`**   (ID4),
    i.e. `ORB = Σ_{ζ ∈ μ₄} H(z₂ + ζw)` satisfies `ORB·(X² + 1) = 4h(X² − 1)`.
  * **C5's (ORB)** (`Cx.ell_ORB`): with `ϖ = 2h/(1+i)` (inverse `(1+i)·h⁻¹/2`) and `s = (x² + 1)⁻¹`,
    `ORB/ϖ = 2·((1+i)(x² − 1)·s)`, the right side of `HeckeC5Orbit.OrbHyp` / `orbit4`.
  Apartness is taken as hypothesis data: inverses of `h`, `XD(z₂)`, `XD(v₀)`, `XD(½)`, `XD(w)`, `XD(iw)`,
  and lattice-avoidance rates `LA` at `z₂ ± w`, `z₂ ± iw`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllID4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- A constant-only complex identity (no variables). -/
macro "cez" : tactic => `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))

namespace Cx

local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)
local notation "c2" => ofR (R.ofQ 2)
local notation "c4" => ofR (R.ofQ 4)

/-! ## Step 3 and step 4: the algebra -/

/-- **Step 3, algebra**: (E2m) at `v₀` and `½` with `S(v₀) = −2h`, `S(½) = 2ih`, `X(v₀) = 0`, `X(½) = 1`
give `XN = i·XD` and `D = −4ih·XD²`. -/
theorem id4_S3_alg {G1 G2 h Dz Nz D Dv Nv E Nh f0 fh eh eT : Cx}
    (h1 : Eqv ((G1 + -(c2 * h)) * Dz * (Nz * Dv + -(Dz * Nv))) (Dv * D))
    (h2 : Eqv ((G2 + -(c2 * h)) * Dz * (Nz * E + -(Dz * Nh))) (E * D))
    (hG1 : Eqv G1 (-(c2 * h))) (hG2 : Eqv G2 (c2 * (cI * h))) (hNv : Eqv Nv c0) (hNh : Eqv Nh E)
    (hf0 : Eqv (Dv * f0) c1) (hfh : Eqv (E * fh) c1) (heh : Eqv (h * eh) c1) (heT : Eqv (Dz * eT) c1) :
    Eqv Nz (cI * Dz) ∧ Eqv D ((-(c4 * (cI * h))) * (Dz * Dz)) := by
  have i1 : Eqv ((-(c2 * h) + -(c2 * h)) * Dz * Nz * Dv) (D * Dv) := by
    refine eqv_trans (CE.eqv [h, Dz, Nz, Dv, E]
      (e1 := (.mul (.mul (.mul (.add (.neg (.mul (.const 2) (.var 0))) (.neg (.mul (.const 2) (.var 0)))) (.var 1)) (.var 2)) (.var 3)))
      (e2 := (.mul (.mul (.add (.neg (.mul (.const 2) (.var 0))) (.neg (.mul (.const 2) (.var 0)))) (.var 1)) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.var 1) (.const 0))))))
      (fun v => by ceringE) (fun v => by ceringE)) ?_
    refine eqv_trans (eqv_symm (mul_respects (mul_respects (add_respects hG1 (eqv_refl _)) (eqv_refl _))
      (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) hNv))))) (eqv_trans h1 ?_)
    exact CE.eqv [Dv, D] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) (fun v => by ceringE) (fun v => by ceringE)
  have i2 : Eqv ((c2 * (cI * h) + -(c2 * h)) * Dz * (Nz + -Dz) * E) (D * E) := by
    refine eqv_trans (CE.eqv [h, Dz, Nz, Dv, E]
      (e1 := (.mul (.mul (.mul (.add (.mul (.const 2) (.mul .ci (.var 0))) (.neg (.mul (.const 2) (.var 0)))) (.var 1)) (.add (.var 2) (.neg (.var 1)))) (.var 4)))
      (e2 := (.mul (.mul (.add (.mul (.const 2) (.mul .ci (.var 0))) (.neg (.mul (.const 2) (.var 0)))) (.var 1)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 1) (.var 4))))))
      (fun v => by ceringE) (fun v => by ceringE)) ?_
    refine eqv_trans (eqv_symm (mul_respects (mul_respects (add_respects hG2 (eqv_refl _)) (eqv_refl _))
      (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) hNh))))) (eqv_trans h2 ?_)
    exact CE.eqv [E, D] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) (fun v => by ceringE) (fun v => by ceringE)
  have e1 := elx3_canc i1 hf0
  have e2 := elx3_canc i2 hfh
  have hK : Eqv (c2 * (c1 + cI) * h * Dz * (ofR (R.ofQ (invSucc 3)) * (c1 + -cI) * eh * eT)) c1 := by
    refine eqv_trans (CE.eqv [h, Dz, Nz, eh, eT]
      (e1 := (.mul (.mul (.mul (.mul (.const 2) (.add (.const 1) .ci)) (.var 0)) (.var 1)) (.mul (.mul (.mul (.const (invSucc 3)) (.add (.const 1) (.neg .ci))) (.var 3)) (.var 4))))
      (e2 := (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))))
      (fun v => by ceringE) (fun v => by ceringE)) (eqv_trans (mul_respects heh heT) ?_)
    exact CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (fun v => by cez) (fun v => by cez)
  have hm : Eqv (Nz * (c2 * (c1 + cI) * h * Dz)) (cI * Dz * (c2 * (c1 + cI) * h * Dz)) := by
    refine eqv_trans (CE.eqv [h, Dz, Nz, eh, eT]
      (e1 := (.mul (.var 2) (.mul (.mul (.mul (.const 2) (.add (.const 1) .ci)) (.var 0)) (.var 1))))
      (e2 := (.add (.add (.mul (.mul (.add (.mul (.const 2) (.mul .ci (.var 0))) (.neg (.mul (.const 2) (.var 0)))) (.var 1)) (.add (.var 2) (.neg (.var 1)))) (.neg (.mul (.mul (.add (.neg (.mul (.const 2) (.var 0))) (.neg (.mul (.const 2) (.var 0)))) (.var 1)) (.var 2)))) (.mul (.mul .ci (.var 1)) (.mul (.mul (.mul (.const 2) (.add (.const 1) .ci)) (.var 0)) (.var 1)))))
      (fun v => by ceringE) (fun v => by ceringE)) ?_
    exact eqv_trans (add_respects (id4_dz (eqv_trans e2 (eqv_symm e1))) (eqv_refl _)) (zero_add' _)
  have hz := elx3_canc hm hK
  refine ⟨hz, eqv_trans (eqv_symm e1) (eqv_trans (mul_respects (eqv_refl _) hz) ?_)⟩
  exact CE.eqv [h, Dz, Nz, eh, eT]
    (e1 := (.mul (.mul (.add (.neg (.mul (.const 2) (.var 0))) (.neg (.mul (.const 2) (.var 0)))) (.var 1)) (.mul .ci (.var 1))))
    (e2 := (.mul (.neg (.mul (.const 4) (.mul .ci (.var 0)))) (.mul (.var 1) (.var 1))))
    (fun v => by cer4) (fun v => by cer4)

/-- **Step 4, algebra**: (E2) at `w` and `iw` with `x₀ = i`, `d = −4ih`, `X(iw) = −x`. -/
theorem id4_orb_alg {A B h x : Cx}
    (h1 : Eqv ((A + -(c2 * h)) * (cI + -x)) (-(c4 * (cI * h))))
    (h2 : Eqv ((B + -(c2 * h)) * (cI + -(-x))) (-(c4 * (cI * h)))) :
    Eqv ((A + B) * (x * x + c1)) (c4 * h * (x * x + -c1)) := by
  refine id4_of_sub (eqv_trans ?_ (id4_a0 (id4_m0 (-(cI + x)) (id4_dz h1)) (id4_m0 (-(cI + -x)) (id4_dz h2))))
  exact CE.eqv [A, B, h, x]
    (e1 := (.add (.mul (.add (.var 0) (.var 1)) (.add (.mul (.var 3) (.var 3)) (.const 1))) (.neg (.mul (.mul (.const 4) (.var 2)) (.add (.mul (.var 3) (.var 3)) (.neg (.const 1)))))))
    (e2 := (.add (.mul (.neg (.add .ci (.var 3))) (.add (.mul (.add (.var 0) (.neg (.mul (.const 2) (.var 2)))) (.add .ci (.neg (.var 3)))) (.neg (.neg (.mul (.const 4) (.mul .ci (.var 2))))))) (.mul (.neg (.add .ci (.neg (.var 3)))) (.add (.mul (.add (.var 1) (.neg (.mul (.const 2) (.var 2)))) (.add .ci (.neg (.neg (.var 3))))) (.neg (.neg (.mul (.const 4) (.mul .ci (.var 2)))))))))
    (fun v => by cer4) (fun v => by cer4)

/-- ID2 in value form from the multiplied form, with only `XD(w)` inverted: `XN(iw) = (−x)·XD(iw)`. -/
theorem id4_y {Ni Dw Nw Di x ew : Cx} (h : Eqv (Ni * Dw) (-(Nw * Di))) (hx : Eqv Nw (x * Dw))
    (hew : Eqv (Dw * ew) c1) : Eqv Ni ((-x) * Di) := by
  refine elx3_canc (eqv_trans h (eqv_trans (neg_respects (mul_respects hx (eqv_refl _))) ?_)) hew
  exact CE.eqv [x, Dw, Di] (e1 := (.neg (.mul (.mul (.var 0) (.var 1)) (.var 2))))
    (e2 := (.mul (.mul (.neg (.var 0)) (.var 2)) (.var 1))) (fun v => by ceringE) (fun v => by ceringE)

/-- C5's normalisation: `ORB·(x² + 1) = 4h(x² − 1)` gives `ORB·(1+i)h⁻¹/2 = 2(1+i)(x² − 1)s`. -/
theorem id4_norm_alg {O h x eh s : Cx} (hO : Eqv (O * (x * x + c1)) (c4 * h * (x * x + -c1)))
    (hs : Eqv ((x * x + c1) * s) c1) (heh : Eqv (h * eh) c1) :
    Eqv (O * ((c1 + cI) * eh * ofR (R.ofQ (invSucc 1)))) (c2 * ((c1 + cI) * (x * x + -c1) * s)) := by
  have k1 : Eqv (O * ((c1 + cI) * eh * ofR (R.ofQ (invSucc 1)))) (O * ((c1 + cI) * eh * ofR (R.ofQ (invSucc 1))) * c1) :=
    CE.eqv [O, h, x, eh, s]
      (e1 := (.mul (.var 0) (.mul (.mul (.add (.const 1) .ci) (.var 3)) (.const (invSucc 1)))))
      (e2 := (.mul (.mul (.var 0) (.mul (.mul (.add (.const 1) .ci) (.var 3)) (.const (invSucc 1)))) (.const 1)))
      (fun v => by ceringE) (fun v => by ceringE)
  have k2 : Eqv (O * ((c1 + cI) * eh * ofR (R.ofQ (invSucc 1))) * ((x * x + c1) * s))
      (O * (x * x + c1) * (((c1 + cI) * eh * ofR (R.ofQ (invSucc 1))) * s)) :=
    CE.eqv [O, h, x, eh, s]
      (e1 := (.mul (.mul (.var 0) (.mul (.mul (.add (.const 1) .ci) (.var 3)) (.const (invSucc 1)))) (.mul (.add (.mul (.var 2) (.var 2)) (.const 1)) (.var 4))))
      (e2 := (.mul (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.const 1))) (.mul (.mul (.mul (.add (.const 1) .ci) (.var 3)) (.const (invSucc 1))) (.var 4))))
      (fun v => by ceringE) (fun v => by ceringE)
  have k3 : Eqv (c4 * h * (x * x + -c1) * (((c1 + cI) * eh * ofR (R.ofQ (invSucc 1))) * s))
      (c2 * ((c1 + cI) * (x * x + -c1) * s) * (h * eh)) :=
    CE.eqv [O, h, x, eh, s]
      (e1 := (.mul (.mul (.mul (.const 4) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.neg (.const 1)))) (.mul (.mul (.mul (.add (.const 1) .ci) (.var 3)) (.const (invSucc 1))) (.var 4))))
      (e2 := (.mul (.mul (.const 2) (.mul (.mul (.add (.const 1) .ci) (.add (.mul (.var 2) (.var 2)) (.neg (.const 1)))) (.var 4))) (.mul (.var 1) (.var 3))))
      (fun v => by cer4) (fun v => by cer4)
  have k4 : Eqv (c2 * ((c1 + cI) * (x * x + -c1) * s) * c1) (c2 * ((c1 + cI) * (x * x + -c1) * s)) :=
    CE.eqv [O, h, x, eh, s]
      (e1 := (.mul (.mul (.const 2) (.mul (.mul (.add (.const 1) .ci) (.add (.mul (.var 2) (.var 2)) (.neg (.const 1)))) (.var 4))) (.const 1)))
      (e2 := (.mul (.const 2) (.mul (.mul (.add (.const 1) .ci) (.add (.mul (.var 2) (.var 2)) (.neg (.const 1)))) (.var 4))))
      (fun v => by ceringE) (fun v => by ceringE)
  exact eqv_trans k1 (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hs)) (eqv_trans k2 (eqv_trans
    (mul_respects hO (eqv_refl _)) (eqv_trans k3 (eqv_trans (mul_respects (eqv_refl _) heh) k4)))))

/-! ## The point `z₂` and lattice reindexing -/

/-- `z₂ = 1/(2+2i) = (1−i)/4`, the point `u₂`. -/
def ellZ2 : Cx := ofR (R.ofQ (invSucc 3)) + -(cI * ofR (R.ofQ (invSucc 3)))

theorem ellZ2_im : R.Eqv ellZ2.im (R.ofQ (-invSucc 3)) :=
  RE.eqv [] (e1 := .add (.const 0) (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (invSucc 3))))))
    (e2 := .const (-invSucc 3)) fun v => by qrc; rfl

theorem id4_strip : StripOK 3 (-invSucc 3) (-invSucc 3) :=
  strip_neg (by unfold Q.Le; decide) (Q.le_refl _)

/-- `z₂` is off the lattice, with rate `3` (`|Im(z₂ + γ)| ≥ 1/4`). -/
theorem la_z2 : LA 3 ellZ2 :=
  la_strip id4_strip (R.le_of_eqv (R.eqv_symm ellZ2_im)) (R.le_of_eqv ellZ2_im)

/-- `h = H(z₂)`. -/
abbrev id4h : Cx := Hs 3 ellZ2 la_z2

theorem id4_ep1 : Eqv (ellZ2 + ellV0) (-ellZ2 + c1) := by
  unfold ellZ2 ellV0
  exact CE.eqv []
    (e1 := (.add (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))) (.add (.const (invSucc 1)) (.mul .ci (.const (invSucc 1))))))
    (e2 := (.add (.neg (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3)))))) (.const 1)))
    (fun v => by cez) (fun v => by cez)

theorem id4_em1 : Eqv (ellZ2 + -ellV0 + cI) (-ellZ2) := by
  unfold ellZ2 ellV0
  exact CE.eqv []
    (e1 := (.add (.add (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))) (.neg (.add (.const (invSucc 1)) (.mul .ci (.const (invSucc 1)))))) .ci))
    (e2 := (.neg (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3)))))))
    (fun v => by cez) (fun v => by cez)

theorem id4_em1' : Eqv (-(ellZ2 + cI)) (ellZ2 + -ellV0) := by
  unfold ellZ2 ellV0
  exact CE.eqv []
    (e1 := (.neg (.add (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))) .ci)))
    (e2 := (.add (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))) (.neg (.add (.const (invSucc 1)) (.mul .ci (.const (invSucc 1)))))))
    (fun v => by cez) (fun v => by cez)

theorem id4_ep2 : Eqv (ellZ2 + ellHalf) (cI * -ellZ2 + c1) := by
  unfold ellZ2 ellHalf
  exact CE.eqv []
    (e1 := (.add (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))) (.const (invSucc 1))))
    (e2 := (.add (.mul .ci (.neg (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))))) (.const 1)))
    (fun v => by cez) (fun v => by cez)

theorem id4_em2 : Eqv (ellZ2 + -ellHalf) (cI * -ellZ2) := by
  unfold ellZ2 ellHalf
  exact CE.eqv []
    (e1 := (.add (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))) (.neg (.const (invSucc 1)))))
    (e2 := (.mul .ci (.neg (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))))))
    (fun v => by cez) (fun v => by cez)

theorem la_p1 : LA 3 (ellZ2 + ellV0) := la_resp (la_add1 (la_neg la_z2)) (eqv_symm id4_ep1)
theorem la_m1 : LA 3 (ellZ2 + -ellV0) := la_resp (la_neg (la_addI la_z2)) id4_em1'
theorem la_p2 : LA 3 (ellZ2 + ellHalf) := la_resp (la_add1 (la_mulI (la_neg la_z2))) (eqv_symm id4_ep2)
theorem la_m2 : LA 3 (ellZ2 + -ellHalf) := la_resp (la_mulI (la_neg la_z2)) (eqv_symm id4_em2)

theorem id4_Hp1 {k : Nat} (hp : LA k (ellZ2 + ellV0)) : Eqv (Hs k (ellZ2 + ellV0) hp) (-id4h) :=
  eqv_trans (Hs_congr id4_ep1 hp (la_add1 (la_neg la_z2)))
    (eqv_trans (Hs_add1 3 (-ellZ2) (la_neg la_z2) (la_add1 (la_neg la_z2))) (Hs_neg 3 ellZ2 la_z2 (la_neg la_z2)))

theorem id4_Hm1 {k : Nat} (hm : LA k (ellZ2 + -ellV0)) : Eqv (Hs k (ellZ2 + -ellV0) hm) (-id4h) :=
  eqv_trans (eqv_symm (Hs_addI k _ hm (la_addI hm)))
    (eqv_trans (Hs_congr id4_em1 (la_addI hm) (la_neg la_z2)) (Hs_neg 3 ellZ2 la_z2 (la_neg la_z2)))

theorem id4_HiZ : Eqv (Hs 3 (cI * -ellZ2) (la_mulI (la_neg la_z2))) (-(cI * -id4h)) :=
  eqv_trans (Hs_mulI 3 (-ellZ2) (la_neg la_z2) (la_mulI (la_neg la_z2)))
    (neg_respects (mul_respects (eqv_refl _) (Hs_neg 3 ellZ2 la_z2 (la_neg la_z2))))

theorem id4_Hp2 {k : Nat} (hp : LA k (ellZ2 + ellHalf)) : Eqv (Hs k (ellZ2 + ellHalf) hp) (-(cI * -id4h)) :=
  eqv_trans (Hs_congr id4_ep2 hp (la_add1 (la_mulI (la_neg la_z2))))
    (eqv_trans (Hs_add1 3 (cI * -ellZ2) (la_mulI (la_neg la_z2)) (la_add1 (la_mulI (la_neg la_z2)))) id4_HiZ)

theorem id4_Hm2 {k : Nat} (hm : LA k (ellZ2 + -ellHalf)) : Eqv (Hs k (ellZ2 + -ellHalf) hm) (-(cI * -id4h)) :=
  eqv_trans (Hs_congr id4_em2 hm (la_mulI (la_neg la_z2))) id4_HiZ

/-- **`S(v₀) = −2h`** (`z₂ + v₀ ≡ −z₂`, `z₂ − v₀ ≡ −z₂`, `H` odd). -/
theorem id4_Sv0 {k1 k2 : Nat} (hp : LA k1 (ellZ2 + ellV0)) (hm : LA k2 (ellZ2 + -ellV0)) :
    Eqv (Hs k1 (ellZ2 + ellV0) hp + Hs k2 (ellZ2 + -ellV0) hm) (-(c2 * id4h)) :=
  eqv_trans (add_respects (id4_Hp1 hp) (id4_Hm1 hm)) (CE.eqv [id4h] (e1 := .add (.neg (.var 0)) (.neg (.var 0)))
    (e2 := .neg (.mul (.const 2) (.var 0))) (fun v => by ceringE) (fun v => by ceringE))

/-- **`S(½) = 2ih`** (`z₂ ± ½ ≡ −iz₂`, CM `H(iz) = −iH(z)`). -/
theorem id4_Shalf {k1 k2 : Nat} (hp : LA k1 (ellZ2 + ellHalf)) (hm : LA k2 (ellZ2 + -ellHalf)) :
    Eqv (Hs k1 (ellZ2 + ellHalf) hp + Hs k2 (ellZ2 + -ellHalf) hm) (c2 * (cI * id4h)) :=
  eqv_trans (add_respects (id4_Hp2 hp) (id4_Hm2 hm)) (CE.eqv [id4h]
    (e1 := .add (.neg (.mul .ci (.neg (.var 0)))) (.neg (.mul .ci (.neg (.var 0)))))
    (e2 := .mul (.const 2) (.mul .ci (.var 0))) (fun v => by ceringE) (fun v => by ceringE))

/-! ## Step 3: `X(z₂) = i` and `d = −4ih` -/

/-- **Step 3 (route (γ))**: given inverses of `XD(v₀)`, `XD(½)`, `h = H(z₂)` and `XD(z₂)`,
**`XN(z₂) = i·XD(z₂)`** (ID0, `X(z₂) = i`) and **`D(z₂) = −4ih·XD(z₂)²`** (`X′(z₂) = −4ih`). -/
theorem ell_ID0 {f0 fh eh eT : Cx} (hf0 : Eqv (ellXD ellV0 * f0) c1) (hfh : Eqv (ellXD ellHalf * fh) c1)
    (heh : Eqv (id4h * eh) c1) (heT : Eqv (ellXD ellZ2 * eT) c1) :
    Eqv (ellXN ellZ2) (cI * ellXD ellZ2) ∧
      Eqv (id4D ellZ2) ((-(c4 * (cI * id4h))) * (ellXD ellZ2 * ellXD ellZ2)) :=
  id4_S3_alg (ell_E2m ellZ2 ellV0 la_z2 la_p1 la_m1) (ell_E2m ellZ2 ellHalf la_z2 la_p2 la_m2)
    (id4_Sv0 la_p1 la_m1) (id4_Shalf la_p2 la_m2) ellX_v0 ellX_half hf0 hfh heh heT

/-! ## Step 4: ID4 and C5's (ORB) -/

/-- **ID4 (route (γ), step 4)**: for `w` with `z₂ ± w`, `z₂ ± iw` off the lattice and `x = X(w)`
(`XN(w) = x·XD(w)`), given inverses of `XD(v₀)`, `XD(½)`, `h`, `XD(z₂)`, `XD(w)`, `XD(iw)`:
`(H(z₂+w) + H(z₂−w) + H(z₂+iw) + H(z₂−iw))·(x² + 1) = 4h·(x² − 1)`. -/
theorem ell_ID4 {k1 k2 k3 k4 : Nat} (w : Cx) (hp : LA k1 (ellZ2 + w)) (hm : LA k2 (ellZ2 + -w))
    (hpi : LA k3 (ellZ2 + cI * w)) (hmi : LA k4 (ellZ2 + -(cI * w)))
    {x f0 fh eh eT ew ei : Cx} (hx : Eqv (ellXN w) (x * ellXD w))
    (hf0 : Eqv (ellXD ellV0 * f0) c1) (hfh : Eqv (ellXD ellHalf * fh) c1)
    (heh : Eqv (id4h * eh) c1) (heT : Eqv (ellXD ellZ2 * eT) c1)
    (hew : Eqv (ellXD w * ew) c1) (hei : Eqv (ellXD (cI * w) * ei) c1) :
    Eqv ((Hs k1 (ellZ2 + w) hp + Hs k2 (ellZ2 + -w) hm + (Hs k3 (ellZ2 + cI * w) hpi + Hs k4 (ellZ2 + -(cI * w)) hmi)) *
        (x * x + c1))
      (c4 * id4h * (x * x + -c1)) := by
  obtain ⟨hN0, hD⟩ := ell_ID0 hf0 hfh heh heT
  have hy := id4_y (ellX_ID2m_uncond w) hx hew
  have e1 := ell_E2 ellZ2 w la_z2 hp hm hN0 hx hD heT hew
  have e2 := ell_E2 ellZ2 (cI * w) la_z2 hpi hmi hN0 hy hD heT hei
  exact id4_orb_alg e1 e2

/-- **C5's (ORB) at the Cx level**: with `ϖ⁻¹ = (1+i)h⁻¹/2` (`ϖ = 2h/(1+i)`) and `s = (x² + 1)⁻¹`,
`ORB·ϖ⁻¹ = 2·((1+i)(x² − 1)·s)` (the right side of `HeckeC5Orbit.orbit4` / `OrbHyp`). -/
theorem ell_ORB {k1 k2 k3 k4 : Nat} (w : Cx) (hp : LA k1 (ellZ2 + w)) (hm : LA k2 (ellZ2 + -w))
    (hpi : LA k3 (ellZ2 + cI * w)) (hmi : LA k4 (ellZ2 + -(cI * w)))
    {x f0 fh eh eT ew ei s : Cx} (hx : Eqv (ellXN w) (x * ellXD w))
    (hf0 : Eqv (ellXD ellV0 * f0) c1) (hfh : Eqv (ellXD ellHalf * fh) c1)
    (heh : Eqv (id4h * eh) c1) (heT : Eqv (ellXD ellZ2 * eT) c1)
    (hew : Eqv (ellXD w * ew) c1) (hei : Eqv (ellXD (cI * w) * ei) c1) (hs : Eqv ((x * x + c1) * s) c1) :
    Eqv ((Hs k1 (ellZ2 + w) hp + Hs k2 (ellZ2 + -w) hm + (Hs k3 (ellZ2 + cI * w) hpi + Hs k4 (ellZ2 + -(cI * w)) hmi)) *
        ((c1 + cI) * eh * ofR (R.ofQ (invSucc 1))))
      (c2 * ((c1 + cI) * (x * x + -c1) * s)) :=
  id4_norm_alg (ell_ID4 w hp hm hpi hmi hx hf0 hfh heh heT hew hei) hs heh

end Cx

end TDLean.Constructive

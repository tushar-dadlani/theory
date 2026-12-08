import TDLean.Millennium.BSDAdelFE3

/-!
# Adelic-lite layer over `ℤ[ω]`, G2 (adapter) IV: `SelfDual ⇒ ThetaFEPE`, choice-free

The adapter from the self-dual package of `BSDAdelGlue` to the theta functional equation:

* `thetaFE_of_selfDual1`: `SelfDual Q 1 f ε λ` (then `f = Q`) and `Σ_{Nγ = m} Re λ(γ) Tr γ = 3 c(m)` give
  `ThetaFEPE sc ε c` at `ℓ = log 2Q + (1/2) log(3/128) = (1/2) log(3 N(f)/32)`;
* `thetaFE_of_selfDualK`: `SelfDual (3Q') κ f ε λ`, `κ = 1 + 2ω` (then `f = −Q'κ`) gives
  `ThetaFEPE sc ε c` at `ℓ = log 2Q − (1/2) log 128 = (1/2) log(3 N(f)/32)`.

Conversely `selfDual1_of` / `selfDualK_of` build the package from the box identity in the shape the cube-sum
chains prove it (`L(γ) = conj λ(γ) εQ`, resp. `L(κγ') = conj λ(γ') εQκ`, `L = 0` off `κO`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

theorem cjW_intC (n : ℤ) : cjW (n : ZW) = n := by
  refine ZW.ext ?_ ?_ <;> simp only [cjW, re_intCast, im_intCast, sub_zero, neg_zero]

/-- `λ(−γ) = −λ(γ)` from the unit equivariance. -/
theorem neg_of_uEq {lam : ZW → ZW} (h : ∀ j z, j < 6 → lam (uW j * z) = cjW (uW j) * lam z) (z : ZW) :
    lam (-z) = -lam z := by
  have e := h 3 z (by decide)
  rw [show uW 3 = -1 by decide, show cjW (-1) = -1 by decide] at e
  rw [show -z = -1 * z by ring, e]; ring

/-- `κ ∤ γ` for `kP γ ≠ 6`. -/
theorem not_kdv {g : ZW} (h6 : kP g ≠ 6) : ¬ KDv kapW g := fun ⟨t, ht⟩ => h6 (by rw [ht]; exact kP_kap t)

/-- `κ̄ = −κ`. -/
theorem cj_kap : cjW kapW = -kapW := by decide

/-! ## 1. `κ = 1` -/

/-- **The `κ = 1` package from the box identity** `L(γ) = conj λ(γ) εQ`. -/
theorem selfDual1_of {Q : ℕ} {ε : ℤ} {lam : ZW → ZW} (hQ : 0 < Q)
    (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z') (hu : ∀ z, UZ (lam z))
    (huE : ∀ j z, j < 6 → lam (uW j * z) = cjW (uW j) * lam z) (hcE : ∀ z, lam (cjW z) = cjW (lam z))
    (hon : ∀ g, Eqv (dftW (Q - 1) lam g) (ofW (cjW (lam g)) * ofZ (ε * Q))) :
    SelfDual Q 1 (Q : ZW) ε lam where
  hQ := hQ
  hκf := one_mul _
  κc := Or.inl rfl
  per z t := hper ⟨t, by rw [Int.cast_natCast]; ring⟩
  unit := hu
  onK g := by
    rw [one_mul, show nW 1 = 1 by decide, ← Int.cast_natCast, cjW_intC, ← Int.cast_mul]
    refine eqv_trans (hon g) ?_
    refine eqv_trans ?_ (mul_respects (eqv_symm ofZ_one)
      (eqv_symm (eqv_trans (ofW_mul _ _) (mul_respects (eqv_refl _) (ofW_intCast _)))))
    exact CE.eqv [ofW (cjW (lam g)), ofZ (ε * Q)] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.const 1) (.mul (.var 0) (.var 1))) (fun v => by cering2) (fun v => by cering2)
  offK g hg := absurd (kdv_one g) hg
  uEq := huE
  cEq := hcE

/-- **The adapter, `κ = 1`**: a self-dual package and the circle-sum definition of `c` give the theta
functional equation `Φ_c(−v − ℓ) = ε e^{2v} Φ_c(v − ℓ)`, `ℓ = log 2Q + (1/2) log(3/128)`. -/
theorem thetaFE_of_selfDual1 {Q : ℕ} {f : ZW} {ε : ℤ} {lam : ZW → ZW} {c : ℕ → ℤ} (S : SelfDual Q 1 f ε lam)
    (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)
    (sc : ScaleE) (hℓ : R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delC)) {B : ℕ} (hc : CBd c B) :
    ThetaFEPE sc ε c hc := by
  have hQ : 1 ≤ Q := S.hQ
  have hf : f = (Q : ZW) := by have := S.hκf; rwa [one_mul] at this
  have hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z' := fun {z z'} h => by
    obtain ⟨w, hw⟩ := h
    have e : z = z' + f * w := by rw [hf, ← Int.cast_natCast, ← hw]; ring
    rw [e, S.per]
  have hon : ∀ g, Eqv (dftW (Q - 1) lam g) (ofW (cjW (lam g)) * ofZ (ε * Q)) := fun g => by
    have h := S.onK g
    rw [one_mul, show nW 1 = 1 by decide, hf, ← Int.cast_natCast, cjW_intC, ← Int.cast_mul] at h
    refine eqv_trans h ?_
    refine eqv_trans (mul_respects ofZ_one (eqv_trans (ofW_mul _ _) (mul_respects (eqv_refl _) (ofW_intCast _)))) ?_
    exact CE.eqv [ofW (cjW (lam g)), ofZ (ε * Q)] (e1 := .mul (.const 1) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) (fun v => by cering2) (fun v => by cering2)
  exact thetaFE_L hQ hper S.unit (fun hj z => S.uEq _ z hj) S.cEq (neg_of_uEq S.uEq) hon hc3 sc hℓ hc

/-! ## 2. `κ = 1 + 2ω` -/

/-- **The `κ = 1 + 2ω` package from the box identity** `L(κγ') = conj λ(γ') · εQκ`, `L = 0` off `κO`. -/
theorem selfDualK_of {Q' : ℕ} {ε : ℤ} {lam : ZW → ZW} (hQ : 0 < Q')
    (hperK : ∀ z t, lam (z + ((Q' : ℤ) : ZW) * (kapW * t)) = lam z) (hu : ∀ z, UZ (lam z))
    (huE : ∀ j z, j < 6 → lam (uW j * z) = cjW (uW j) * lam z) (hcE : ∀ z, lam (cjW z) = cjW (lam z))
    (hon : ∀ g, Eqv (dftW (Q' * 3 - 1) lam (kapW * g))
      (ofW (cjW (lam g) * (((ε * ((Q' * 3 : ℕ) : ℤ) : ℤ) : ZW) * kapW))))
    (hoff : ∀ g, kP g ≠ 6 → Eqv (dftW (Q' * 3 - 1) lam g) (ofR (R.ofQ 0))) :
    SelfDual (Q' * 3) kapW (-(((Q' : ℤ) : ZW) * kapW)) ε lam where
  hQ := by omega
  hκf := by
    rw [show kapW * -(((Q' : ℤ) : ZW) * kapW) = -(kapW * kapW) * ((Q' : ℤ) : ZW) by ring, kap_sq]
    push_cast; ring
  κc := Or.inr rfl
  per z t := by
    rw [show z + -(((Q' : ℤ) : ZW) * kapW) * t = z + ((Q' : ℤ) : ZW) * (kapW * -t) by ring]
    exact hperK z (-t)
  unit := hu
  onK g := by
    refine eqv_trans (hon g) ?_
    rw [show nW kapW = 3 by decide]
    refine eqv_trans ?_ (mul_respects (ofW_intCast 3) (eqv_refl _))
    refine eqv_trans (ofW_eq ?_) (ofW_mul _ _)
    rw [cjW_neg, cjW_mul, cjW_intC, cj_kap]
    generalize cjW (lam g) = x
    push_cast; ring
  offK g hg := hoff g (fun h6 => hg ⟨divK g, (kap_divK h6).symm⟩)
  uEq := huE
  cEq := hcE

/-- `κf = 3Q'` forces `f = −Q'κ`. -/
theorem f_of_kap {Q' : ℕ} {f : ZW} (h : kapW * f = ((Q' * 3 : ℕ) : ZW)) : f = -(((Q' : ℤ) : ZW) * kapW) := by
  rw [← Int.cast_natCast] at h
  obtain ⟨a, b⟩ := f
  have h1 := congrArg ZW.re h
  have h2 := congrArg ZW.im h
  simp only [ZW.re_mul, ZW.im_mul, re_intCast, im_intCast, kapW] at h1 h2
  push_cast at h1 h2
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_neg, ZW.im_neg, ZW.re_mul, ZW.im_mul, re_intCast, im_intCast, kapW] <;>
    omega

/-- **The adapter, `κ = 1 + 2ω`**: a self-dual package on `O/3Q'` with `κ = 1 + 2ω` and the circle-sum
definition of `c` give `Φ_c(−v − ℓ) = ε e^{2v} Φ_c(v − ℓ)`, `ℓ = log 2Q − (1/2) log 128`, `Q = 3Q'`. -/
theorem thetaFE_of_selfDualK {Q' : ℕ} {f : ZW} {ε : ℤ} {lam : ZW → ZW} {c : ℕ → ℤ}
    (S : SelfDual (Q' * 3) kapW f ε lam)
    (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)
    (sc : ScaleE) (hℓ : R.Eqv sc.ℓ (R.lnat (2 * (Q' * 3) - 1) + delK)) {B : ℕ} (hc : CBd c B) :
    ThetaFEPE sc ε c hc := by
  have hQ' : 1 ≤ Q' := by have := S.hQ; omega
  have hf := f_of_kap S.hκf
  have hperK : ∀ z t, lam (z + ((Q' : ℤ) : ZW) * (kapW * t)) = lam z := fun z t => by
    have := S.per z (-t)
    rw [hf, show z + -(((Q' : ℤ) : ZW) * kapW) * -t = z + ((Q' : ℤ) : ZW) * (kapW * t) by ring] at this
    exact this
  have hon : ∀ g, Eqv (dftW (Q' * 3 - 1) lam (kapW * g))
      (ofW (cjW (lam g) * (((ε * ((Q' * 3 : ℕ) : ℤ) : ℤ) : ZW) * kapW))) := fun g => by
    refine eqv_trans (S.onK g) ?_
    rw [show nW kapW = 3 by decide]
    refine eqv_trans (mul_respects (eqv_symm (ofW_intCast 3)) (eqv_refl _)) ?_
    refine eqv_trans (eqv_symm (ofW_mul _ _)) (ofW_eq ?_)
    rw [hf, cjW_neg, cjW_mul, cjW_intC, cj_kap]
    generalize cjW (lam g) = x
    push_cast; ring
  have hoff : ∀ g, kP g ≠ 6 → Eqv (dftW (Q' * 3 - 1) lam g) (ofR (R.ofQ 0)) := fun g h6 =>
    S.offK g (not_kdv h6)
  exact thetaFE_LK hQ' hperK S.unit S.cEq hon hoff hc3 sc hℓ hc

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_of_selfDual1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_of_selfDual1

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_of_selfDualK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_of_selfDualK

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.selfDual1_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.selfDual1_of

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.selfDualK_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.selfDualK_of

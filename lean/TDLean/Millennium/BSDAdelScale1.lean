import TDLean.Millennium.BSDAdelSextic5
import TDLean.Millennium.BSDQFE4

/-!
# Adelic-lite layer over `ℤ[ω]`, F2 closure I: the theta transformation at every scale, and the
dilation by `2`, choice-free

`ThetaFEPE sc ε c` (`BSDeMellin3`) is stated at a `ScaleE`, which carries `0 ≤ ℓ`, i.e. `N ≥ 32`. The
self-dual scale of a box of modulus `Q` is `ℓ = (1/2) log(N/32)`, `N = 3Q²` (`κ₃ = 1`) or `Q²`
(`κ₃ = √−3`), so `Q ≥ 6` was needed (`exists_sc`). The conductor-`27` curves `y² + y = x³` and
`y² + y = x³ − 7` (`Q = 3`, `ℓ = (1/2) log(27/32) < 0`) fall outside. This file:

* **`ThetaFER ε c hc ℓ`**: the theta transformation `Φ_c(−v − ℓ) = ε e^{2v} Φ_c(v − ℓ)` at a bare real
  `ℓ` (no sign condition); `ThetaFEPE sc ε c hc` is `ThetaFER ε c hc sc.ℓ` by definition;
* `thetaFE_Lr`, `thetaFE_LKr`, `thetaFE_of_selfDual1r`, `thetaFE_of_selfDualKr`, `thetaFE_sexticXr`,
  **`thetaFE_Xr`**: the chain of `BSDAdelFE3/4`, `BSDAdelSextic3/4` with `sc.ℓ` replaced by a real `ℓ`
  (same proofs; `sc` only ever entered through `sc.ℓ`);
* **`thetaFER_sp2`** (dilation): `ThetaFER ε c ℓ ⇒ ThetaFER ε c₂ (ℓ + log 2)`, `c₂(n) = [2 ∣ n] c(n/2)`
  (`Φ_{c₂}(t) = Φ_c(t + log 2)`, `BSDQFE4.Phi_sparse2`);
* **`thetaFE_X2`**: for every `k` with `4k + 1` sixth-power free at the tame primes, the theta
  transformation of `c₂ = (2aₙ(y² + y = x³ + k))₂` at `ℓ₂ = log 2Q + δ + log 2` (no bound on `Q`),
  with the same root number as `thetaFE_X`. Since `Q ≥ 3`, `ℓ₂ ≥ 0` always (`BridgeBSDSexticAll`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- **The theta transformation at a bare real scale `ℓ`** (no sign condition). -/
abbrev ThetaFER (ε : ℤ) (c : ℕ → ℤ) {B : ℕ} (hc : CBd c B) (ℓ : R) : Prop :=
  ∀ u : R, Eqv (Phi c hc (-u + -ℓ)) (ofZ ε * (exp (ofR (R.ofQ (mq 2) * u)) * Phi c hc (u + -ℓ)))

theorem thetaFEPE_of_R {sc : ScaleE} {ε : ℤ} {c : ℕ → ℤ} {B : ℕ} {hc : CBd c B}
    (h : ThetaFER ε c hc sc.ℓ) : ThetaFEPE sc ε c hc := h

/-! ## 1. `κ = 1` and `κ = 1 + 2ω` at a real scale -/

section One

variable {Q : ℕ} {lam : ZW → ZW} {ε : ℤ} {c : ℕ → ℤ} (hQ : 1 ≤ Q)
  (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
  (hu : ∀ z, UZ (lam z))
  (huE : ∀ {j : ℕ}, j < 6 → ∀ z, lam (uW j * z) = cjW (uW j) * lam z)
  (hcE : ∀ z, lam (cjW z) = cjW (lam z)) (hneg : ∀ z, lam (-z) = -lam z)
  (hon : ∀ g, Eqv (dftW (Q - 1) lam g) (ofW (cjW (lam g)) * ofZ (ε * Q)))
  (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)
include hQ hper hu huE hcE hneg hon hc3

/-- `thetaFE_L` at a real scale `ℓ = log 2Q + (1/2) log(3/128)`. -/
theorem thetaFE_Lr {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (2 * Q - 1) + delC)) {B : ℕ} (hc : CBd c B) :
    ThetaFER ε c hc ℓ := by
  have hN : Q * 2 * 4 - 1 + 1 = Q * 2 * 4 := by omega
  intro v
  have F := SXT.PhiS_feq (M := Q) (P := Q * 2 * 4 - 1) hQ (by omega) (T := TL lam)
    (fun r _ s _ => TL_bd hu r s) (c := fun m => 3 * c m)
    (fun m => by rw [hN]; exact (cUK_TL4 hQ hper hc3 (m + 1)).symm)
    (fun n hn => by rw [hN]; exact cUK_TL_off hQ hper n hn) (t3L_bd hQ hper hu huE hcE hneg hon hc3) (v + delC)
  have A := PhiKL hQ hper hu huE hcE hneg hon hc3 hN ((v + delC) + -R.lnat (3 * Q - 1))
  have Sp := Phi_sparse64 hc (tspL_bd hQ hper hu huE hcE hneg hon hc3) ((v + delC) + -R.lnat (3 * Q - 1))
  have T3 := Phi_three hc (t3L_bd hQ hper hu huE hcE hneg hon hc3) (-(v + delC) + -R.lnat (2 * Q - 1))
  have r1 := MCx.Phi_respects c hc (shiftL1 hℓ v)
  have r2 := MCx.Phi_respects c hc (shiftR1 hQ hℓ v)
  refine eqv_trans r1 (third_cancel ?_)
  refine eqv_trans (eqv_symm T3) (eqv_trans F ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans A (mul_respects (ofZ_mul _ _) (eqv_trans Sp r2)))) ?_
  exact epsShift (expShiftC v)

end One

section Kap

variable {Q' : ℕ} {lam : ZW → ZW} {ε : ℤ} {c : ℕ → ℤ} (hQ' : 1 ≤ Q')
  (hperK : ∀ z t, lam (z + ((Q' : ℤ) : ZW) * (kapW * t)) = lam z)
  (hu : ∀ z, UZ (lam z))
  (hcE : ∀ z, lam (cjW z) = cjW (lam z))
  (hon : ∀ g, Eqv (dftW (Q' * 3 - 1) lam (kapW * g))
    (ofW (cjW (lam g) * (((ε * ((Q' * 3 : ℕ) : ℤ) : ℤ) : ZW) * kapW))))
  (hoff : ∀ g, kP g ≠ 6 → Eqv (dftW (Q' * 3 - 1) lam g) (ofR (R.ofQ 0)))
  (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)
include hQ' hperK hu hcE hon hoff hc3

/-- `thetaFE_LK` at a real scale `ℓ = log 2Q − (1/2) log 128`, `Q = 3Q'`. -/
theorem thetaFE_LKr {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (2 * (Q' * 3) - 1) + delK)) {B : ℕ} (hc : CBd c B) :
    ThetaFER ε c hc ℓ := by
  have hN : Q' * 3 * 2 * 4 - 1 + 1 = Q' * 3 * 2 * 4 := by omega
  intro v
  have F := SXT.PhiS_feq (M := Q' * 3) (P := Q' * 3 * 2 * 4 - 1) (by omega) (by omega) (T := TL lam)
    (fun r _ s _ => TL_bd hu r s) (c := fun m => 3 * c m)
    (fun m => by rw [hN]; exact (cUK_TL4 (Q := Q' * 3) (by omega) (per_of_perK hperK) hc3 (m + 1)).symm)
    (fun n hn => by rw [hN]; exact cUK_TL_off (Q := Q' * 3) (by omega) (per_of_perK hperK) n hn)
    (t3LK_bd hQ' hperK hu hcE hon hoff hc3) (v + delK)
  have A := PhiKLK hQ' hperK hu hcE hon hoff hc3 hN ((v + delK) + -R.lnat (3 * (Q' * 3) - 1))
  have Sp := Phi_sparse192 hc (tsp192L_bd hQ' hperK hu hcE hon hoff hc3) ((v + delK) + -R.lnat (3 * (Q' * 3) - 1))
  have T3 := Phi_three hc (t3LK_bd hQ' hperK hu hcE hon hoff hc3) (-(v + delK) + -R.lnat (2 * (Q' * 3) - 1))
  have r1 := MCx.Phi_respects c hc (shiftLK1 hℓ v)
  have r2 := MCx.Phi_respects c hc (shiftRK1 (Q := Q' * 3) (by omega) hℓ v)
  refine eqv_trans r1 (third_cancel ?_)
  refine eqv_trans (eqv_symm T3) (eqv_trans F ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans A (mul_respects (ofZ_mul _ _) (eqv_trans Sp r2)))) ?_
  exact epsShift (expShiftK v)

end Kap

/-! ## 2. The adapters at a real scale -/

/-- `thetaFE_of_selfDual1` at a real scale. -/
theorem thetaFE_of_selfDual1r {Q : ℕ} {f : ZW} {ε : ℤ} {lam : ZW → ZW} {c : ℕ → ℤ} (S : SelfDual Q 1 f ε lam)
    (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)
    {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (2 * Q - 1) + delC)) {B : ℕ} (hc : CBd c B) :
    ThetaFER ε c hc ℓ := by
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
  exact thetaFE_Lr hQ hper S.unit (fun hj z => S.uEq _ z hj) S.cEq (neg_of_uEq S.uEq) hon hc3 hℓ hc

/-- `thetaFE_of_selfDualK` at a real scale. -/
theorem thetaFE_of_selfDualKr {Q' : ℕ} {f : ZW} {ε : ℤ} {lam : ZW → ZW} {c : ℕ → ℤ}
    (S : SelfDual (Q' * 3) kapW f ε lam)
    (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)
    {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (2 * (Q' * 3) - 1) + delK)) {B : ℕ} (hc : CBd c B) :
    ThetaFER ε c hc ℓ := by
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
  exact thetaFE_LKr hQ' hperK S.unit S.cEq hon hoff hc3 hℓ hc

/-! ## 3. `y² + y = x³ + k` at a real scale -/

/-- `thetaFE_sexticX` at a real scale. -/
theorem thetaFE_sexticXr (k : ℤ) (hsf : SF6 (4 * k + 1).natAbs) (H : Loc3X (4 * k + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε : ZW) = epsUX H ∧ ∀ ℓ : R,
      (H.B3.κ = 1 → R.Eqv ℓ (R.lnat (2 * QX H - 1) + delC)) →
      (H.B3.κ = kapW → R.Eqv ℓ (R.lnat (2 * QX H - 1) + delK)) →
      ThetaFER ε (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) ℓ := by
  have hE : (4 * k + 1) % 2 = 1 := by omega
  obtain ⟨ε, hε, hεu, S⟩ := selfDual_sexticX hE hsf H
  have hc3 := circ_lamX (4 * k + 1) (by omega)
  refine ⟨ε, hε, hεu, fun ℓ h1 hK => ?_⟩
  rcases H.κ3 with hk | hk
  · rw [hk] at S
    exact thetaFE_of_selfDual1r S hc3 (h1 hk) (SXT.tX_bd k)
  · obtain ⟨e', he'⟩ := e3_pos H.q3 hk
    have hq : 3 ^ H.e3 * tcond (4 * k + 1).natAbs = (3 ^ e' * tcond (4 * k + 1).natAbs) * 3 := by
      rw [he', pow_succ]; ring
    rw [hk, hq] at S
    exact thetaFE_of_selfDualKr S hc3 (by have := hK hk; rw [show QX H = _ from hq] at this; exact this)
      (SXT.tX_bd k)

/-- **`thetaFE_X` at a real scale**: for every `k` with `4k + 1` sixth-power free at the tame primes,
`ThetaFER ε (2aₙ(y² + y = x³ + k)) ℓ` at `ℓ = log 2Q + δ`, `Q = 3^{e₃(E)} tcond|E|`, with no sign
condition on `ℓ`. -/
theorem thetaFE_Xr (k : ℤ) (hsf : SF6 (4 * k + 1).natAbs) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : ZW) = s3X (4 * k + 1) * lam3X (4 * k + 1) (tW (4 * k + 1)) * lamTm (4 * k + 1) (f3X (4 * k + 1)) ∧
      ∀ ℓ : R,
      (k3X (4 * k + 1) = false →
        R.Eqv ℓ (R.lnat (2 * (3 ^ e3X (4 * k + 1) * tcond (4 * k + 1).natAbs) - 1) + delC)) →
      (k3X (4 * k + 1) = true →
        R.Eqv ℓ (R.lnat (2 * (3 ^ e3X (4 * k + 1) * tcond (4 * k + 1).natAbs) - 1) + delK)) →
      ThetaFER ε (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) ℓ := by
  have hE : (4 * k + 1) ≠ 0 := by omega
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_sexticXr k hsf (loc3Xi hE)
  refine ⟨ε, hε, by rw [hεu, epsUX_eq hE], fun ℓ h1 hK => F ℓ (fun hk => h1 ?_) (fun hk => hK ?_)⟩
  · have := loc3X_κk (4 * k + 1) hE
    change (loc3X _ hE).κ = 1 at hk
    rw [hk] at this
    revert this; cases k3X (4 * k + 1) <;> decide
  · have := loc3X_κk (4 * k + 1) hE
    change (loc3X _ hE).κ = kapW at hk
    rw [hk] at this
    revert this; cases k3X (4 * k + 1) <;> decide

/-! ## 4. The dilation by `2` -/

/-- `c₂` inherits the bound of `c`. -/
theorem sp2_bdS {c : ℕ → ℤ} {B : ℕ} (hc : CBd c B) : CBd (QG.sp2 c) B := fun m => by
  unfold QG.sp2
  by_cases h : (m + 1) % 2 = 0
  · rw [if_pos h]
    obtain ⟨j, hj⟩ : ∃ j, (m + 1) / 2 = j + 1 := ⟨(m + 1) / 2 - 1, by omega⟩
    rw [hj]
    exact Nat.le_trans (hc j) (Nat.mul_le_mul_left B (by omega))
  · rw [if_neg h]; exact Nat.zero_le _

theorem shift_l1 (x ℓ : R) : R.Eqv (x + -(ℓ + R.lnat 1) + R.lnat 1) (x + -ℓ) :=
  RE.eqv [x, ℓ, R.lnat 1] (e1 := .add (.add (.var 0) (.neg (.add (.var 1) (.var 2)))) (.var 2))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; ring

/-- **The dilation by `2`**: `Φ_c(−v − ℓ) = ε e^{2v} Φ_c(v − ℓ)` gives the same for `c₂` at `ℓ + log 2`. -/
theorem thetaFER_sp2 {ε : ℤ} {c : ℕ → ℤ} {B B' : ℕ} {hc : CBd c B} (hc2 : CBd (QG.sp2 c) B') {ℓ : R}
    (F : ThetaFER ε c hc ℓ) : ThetaFER ε (QG.sp2 c) hc2 (ℓ + R.lnat 1) := fun u => by
  refine eqv_trans (QG.Phi_sparse2 hc hc2 _) (eqv_trans (MCx.Phi_respects c hc (shift_l1 _ _))
    (eqv_trans (F u) ?_))
  refine mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_)
  exact eqv_symm (eqv_trans (QG.Phi_sparse2 hc hc2 _) (MCx.Phi_respects c hc (shift_l1 _ _)))

/-- **The dilated theta transformation of `y² + y = x³ + k`**: for every `k` with `4k + 1` sixth-power
free at the tame primes, with `c = thetaG χ̃_{4k+1} = 2aₙ(y² + y = x³ + k)`, the theta transformation of
`c₂` holds at every scale `sc` with `ℓ = log 2Q + δ + log 2`, `Q = 3^{e₃(E)} tcond|E|`, root number as in
`thetaFE_X`. -/
theorem thetaFE_X2 (k : ℤ) (hsf : SF6 (4 * k + 1).natAbs) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : ZW) = s3X (4 * k + 1) * lam3X (4 * k + 1) (tW (4 * k + 1)) * lamTm (4 * k + 1) (f3X (4 * k + 1)) ∧
      ∀ sc : ScaleE,
      (k3X (4 * k + 1) = false →
        R.Eqv sc.ℓ (R.lnat (2 * (3 ^ e3X (4 * k + 1) * tcond (4 * k + 1).natAbs) - 1) + delC + R.lnat 1)) →
      (k3X (4 * k + 1) = true →
        R.Eqv sc.ℓ (R.lnat (2 * (3 ^ e3X (4 * k + 1) * tcond (4 * k + 1).natAbs) - 1) + delK + R.lnat 1)) →
      ThetaFEPE sc ε (QG.sp2 (thetaG (chiX (4 * k + 1)))) (sp2_bdS (SXT.tX_bd k)) := by
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_Xr k hsf
  refine ⟨ε, hε, hεu, fun sc h1 hK => ?_⟩
  cases hk : k3X (4 * k + 1)
  · have G := thetaFER_sp2 (sp2_bdS (SXT.tX_bd k))
      (F _ (fun _ => R.eqv_refl _) (fun h => absurd (hk.symm.trans h) (by decide)))
    exact fun u => eqv_trans (MCx.Phi_respects _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects (h1 hk))))
      (eqv_trans (G u) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (MCx.Phi_respects _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (h1 hk))))))))
  · have G := thetaFER_sp2 (sp2_bdS (SXT.tX_bd k))
      (F _ (fun h => absurd (hk.symm.trans h) (by decide)) (fun _ => R.eqv_refl _))
    exact fun u => eqv_trans (MCx.Phi_respects _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects (hK hk))))
      (eqv_trans (G u) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (MCx.Phi_respects _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (hK hk))))))))

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_Lr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_Lr

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_LKr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_LKr

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_Xr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_Xr

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.sp2_bdS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.sp2_bdS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFER_sp2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFER_sp2

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_X2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_X2

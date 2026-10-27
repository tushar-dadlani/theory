/-
  TDLean.Constructive.CxLowFK -- **F11 (Selberg): the lower bound for `∫|Re F_K|`**.

  Pointwise on `[T_l+1, T]` (`Cx.low_FK_pt`): `|Re F_K(t)| ≥ ¼κ₀‖G₃(t)‖ − (ε₁ + B_φE_mε₂ + ½κ₀B_φE_z)`, from `Cx.pt_wire`
  (through `Cx.FKt_Fsum`), Stirling at height `y` (`Cx.kappa_lb`, `κ₀ = E₁^{−n_G}e^{−(¼log(T+1)+½)}`), and the ζ-head
  (`Cx.zhead_err`, error `E_z`). Integrated with the first moment (`Cx.low_int`):
  **`∫ₚ^q|Re F_K| ≥ ¼κ₀(x₀y₀²(q−p) − 8Σ|x|(Σ|y|)²) − ε(q−p)`** (`Cx.low_FK`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWire5

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Stirling's `κ₀` at height `T`. -/
abbrev kap0 (T : Nat) : R :=
  R.ofQ (invSucc (E1 ^ nG (rhoK 1 * 2 + 2) (KAg Z0) - 1)) * R.exp (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1)))

/-- The ζ-head error. -/
abbrev zhE (Tl Tu N0 M : Nat) : R :=
  R.ofQ (mq 2 * mq (M + 1) * (mq 2 * invSucc Tl)) + R.ofQ (mq 2 * invSucc M) + R.ofQ (mq (Tu + 1) * (mq 2 * invSucc (N0 + 1))) +
    R.ofQ (mq 2 * invSucc Tl) * (R.ofQ (mq (2 * emC (Tu + 1))) * (R.ofQ (invSucc M) *
      R.ofQ (invSucc (N0 + 1) * invSucc (N0 + 1) * invSucc N0)))

theorem kap0_nonneg (T : Nat) : R.Le (R.ofQ 0) (kap0 T) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.exp_nonneg _)

theorem zhE_nonneg (Tl Tu N0 M : Nat) : R.Le (R.ofQ 0) (zhE Tl Tu N0 M) := by
  have q2 : Q.Le 0 (mq 2) := ofInt_nonneg 2
  refine R.add_nn (R.add_nn (R.add_nn ?_ ?_) ?_) (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg q2 (invSucc_nonneg _)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (Q.mul_nonneg
      (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _))))))
  · exact R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg q2 (ofInt_nonneg _)) (Q.mul_nonneg q2 (invSucc_nonneg _)))
  · exact R.ofQ_le (Q.mul_nonneg q2 (invSucc_nonneg _))
  · exact R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg q2 (invSucc_nonneg _)))

section LF
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (β : Nat → R) (N : Nat) {Rb Cb : Nat}
  (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (hcB : ∀ a b, R.Le (R.abs (cMol β a b)) (R.ofQ (mq Cb)))
  {S' M : Nat} (hSM : S' ≤ M) (hM : M + Rb ≤ A')

include hy hH hm hA hy1 hyq in
/-- **The pointwise lower bound for `F_K`** on `[T_l+1, T]`. -/
theorem low_FK_pt (hy10 : Q.Le 0 y1) (hyp : Q.Lt 0 yq) (hyy : Q.Le yq y1) {Yb : Nat} (hyB : Q.Le yq (mq Yb))
    {T U D Dt c0 : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    (hS'1 : 1 ≤ S') (hDt1 : 1 ≤ Dt) (hSDt : S' + Dt = U + 1 + D) (hcS : c0 + Rb = S') (hTU : T ≤ U + 1) (hTM : T ≤ M)
    {Bφ Em : R} (hPb : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (normSq (molL β N t)) Bφ)
    (hEm : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq)) Em)
    (hpi : R.Le R.piHalf (R.ofQ yq + R.ofQ (invSucc T))) {Tl N0 Mz : Nat} (hN0 : N0 + 1 = Mz * Mz + 2 * Mz) (hTN : T + 1 ≤ N0)
    (hZT : R.Le (R.ofQ (mq Z0)) (R.ofQ (invSucc 3) + R.ofQ (invSucc 1) * R.ofQ (mq (Tl + 1))))
    (t : R) (hl : R.Le (R.ofQ (mq (Tl + 1))) t) (hT : R.Le t (R.ofQ (mq T))) :
    R.Le (R.ofQ (invSucc 3) * kap0 T * norm (G3 xH (yH β) N0 N t) + -(ptE1 A C0 U D Rb c0 Dt (cMol β) N +
        Bφ * Em * ptE2 A C0 T U yq + R.ofQ (invSucc 1) * kap0 T * (Bφ * zhE Tl T N0 Mz)))
      (R.abs (FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM t).re) := by
  have ht0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hl
  have habs : R.Eqv (R.abs t) t := R.abs_of_nonneg ht0
  have hTa : R.Le (R.abs t) (R.ofQ (mq T)) := R.le_of_eqv_of_le habs hT
  have htM : R.Le (R.abs t) (R.ofQ (mq M)) := R.le_trans hTa (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hTM)))
  have hg := FKt_Fsum A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM htM hTa
  obtain ⟨Hre, _, hb, h5⟩ := pt_wire A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hy10 hyp hyy hyB t hTa hD1 hSR hSA hS'1 hDt1
    hSDt hcS hTU hg
  -- `‖w‖ ≥ Re w + |Im w| ≥ Z₀`
  have hZ : R.Le (R.ofQ (mq Z0)) (norm (wLine t)) := by
    refine R.le_trans hZT (R.le_trans (R.add_le_add (R.le_abs_self' _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hl))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.le_abs_self' _)) (R.le_of_eqv ?_)))
    exact R.add_respects (R.abs_respects (R.eqv_refl _)) (R.eqv_refl _)
  have h6 := kappa_lb ht0 hT hZ hpi
  have h7 := zhead_err t (Tl := Tl) (Tu := T) (R.le_of_le_of_eqv hl (R.eqv_symm habs)) hTa hN0 hTN
  exact low_pt' β N0 N t (e2 := ((vC A C0 T U * R.ofQ (Q.abs (yq - 0)) + vC A C0 T U * R.ofQ (Q.abs (yq - 0))) +
      (vC A C0 T U * R.ofQ (Q.abs (yq - 0)) + vC A C0 T U * R.ofQ (Q.abs (yq - 0))))) (e3 := e8 U) hb h5 (kap0_nonneg T) h6 h7
    (hPb t hTa) (hEm t hTa) (ptE2_nonneg A C0 T U yq) (zhE_nonneg Tl T N0 Mz)

include hy hH hm hA hy1 hyq in
/-- **The lower bound for `∫ₚ^q|Re F_K|`.** -/
theorem low_FK (hy10 : Q.Le 0 y1) (hyp : Q.Lt 0 yq) (hyy : Q.Le yq y1) {Yb : Nat} (hyB : Q.Le yq (mq Yb))
    {T U D Dt c0 : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    (hS'1 : 1 ≤ S') (hDt1 : 1 ≤ Dt) (hSDt : S' + Dt = U + 1 + D) (hcS : c0 + Rb = S') (hTU : T ≤ U + 1) (hTM : T ≤ M)
    {Bφ Em : R} (hPb : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (normSq (molL β N t)) Bφ)
    (hEm : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq)) Em)
    (hpi : R.Le R.piHalf (R.ofQ yq + R.ofQ (invSucc T))) {Tl N0 Mz : Nat} (hN0 : N0 + 1 = Mz * Mz + 2 * Mz) (hTN : T + 1 ≤ N0)
    (hZT : R.Le (R.ofQ (mq Z0)) (R.ofQ (invSucc 3) + R.ofQ (invSucc 1) * R.ofQ (mq (Tl + 1))))
    (hM1 : 1 ≤ M) {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) (hpq : Q.Le p q)
    (hpl : Q.Le (mq (Tl + 1)) p) (hqT : Q.Le q (mq T)) :
    R.Le (R.ofQ (invSucc 3) * kap0 T * (xH 0 * (yH β 0 * yH β 0) * (R.ofQ q + -R.ofQ p) + -(R.ofQ (mq 8) *
        (R.sumR (fun n => R.abs (xH n)) N0 * (R.sumR (fun a => R.abs (yH β a)) N * R.sumR (fun a => R.abs (yH β a)) N)))) +
        -((ptE1 A C0 U D Rb c0 Dt (cMol β) N + Bφ * Em * ptE2 A C0 T U yq + R.ofQ (invSucc 1) * kap0 T * (Bφ * zhE Tl T N0 Mz)) *
          (R.ofQ q + -R.ofQ p)))
      (intI _ (uci_absre (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM)) hp hq).re :=
  low_int (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM) hM1 xH (yH β) N0 N hp hq hpq
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (kap0_nonneg T)) fun t h1 h2 =>
      low_FK_pt A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hcB hSM hM hy10 hyp hyy hyB hD1 hSR hSA hS'1 hDt1 hSDt hcS hTU hTM hPb
        hEm hpi hN0 hTN hZT t (R.le_trans (R.ofQ_le hpl) h1) (R.le_trans h2 (R.ofQ_le hqT))

end LF

end Cx

end TDLean.Constructive

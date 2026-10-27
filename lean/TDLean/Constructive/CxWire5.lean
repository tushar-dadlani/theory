/-
  TDLean.Constructive.CxWire5 -- **F10 (Selberg): the sign link for `F_K` itself**.

  With `g = F_K(t)` (`Cx.FKt`, transform over `[−S′, S′]`), `Cx.FKt_Fsum` feeds `Cx.pt_wire`, and `Cx.link_xi_pos/neg` turn
  `Re F_K(t) ≥ θ` into `Ξ(t) ≥ 0` and `Re F_K(t) ≤ −θ` into `Ξ(t) ≤ 0`, for `|t| ≤ T`, as soon as
  **`ε₁ + B_φ·E_m·ε₂ + δ ≤ θ`** with `|φ(½+it)|² ≤ B_φ`, `e^{ty/2} ≤ E_m` on the range (`Cx.link_FK_pos`, `Cx.link_FK_neg`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCountZ

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The truncation and pair errors of the chain. -/
abbrev ptE1 (A C0 U D Rb c0 Dt : Nat) (c : Nat → Nat → R) (N : Nat) : R :=
  epsSum A C0 U D Rb c N + R.ofQ (mq 4) * ((R.ofQ (mq 2) * R.sumR (fun a => R.sumR (fun b =>
    R.abs (c a b) * (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0))))) N) N) * R.ofQ (mq Dt))

/-- The shift and bottom errors of the chain (multiplied by `|φ|²e^{ty/2}`). -/
abbrev ptE2 (A C0 T U : Nat) (yq : Q) : R :=
  ((vC A C0 T U * R.ofQ (Q.abs (yq - 0)) + vC A C0 T U * R.ofQ (Q.abs (yq - 0))) +
    (vC A C0 T U * R.ofQ (Q.abs (yq - 0)) + vC A C0 T U * R.ofQ (Q.abs (yq - 0)))) + e8 U

theorem ptE2_nonneg (A C0 T U : Nat) (yq : Q) : R.Le (R.ofQ 0) (ptE2 A C0 T U yq) := by
  have h := R.mul_nonneg (vC_nonneg A C0 T U) (R.ofQ_le (Q.abs_nonneg (yq - 0)))
  exact R.add_nn (R.add_nn (R.add_nn h h) (R.add_nn h h)) (e8_nonneg U)

/-- **`‖φ(½+it)‖ ≤ 2(N+1)`** for `|β| ≤ 1` (ℓ¹ norm). -/
theorem molL_norm_le {β : Nat → R} (hβ : ∀ k, R.Le (R.abs (β k)) (R.ofQ 1)) (N : Nat) (t : R) :
    R.Le (norm (molL β N t)) (R.ofQ (mq (2 * (N + 1)))) := by
  have h1 : R.Le (R.ofQ 0) (R.ofQ 1) := R.ofQ_le (by unfold Q.Le; decide)
  have hterm : ∀ a, a ≤ N → R.Le (norm (ofR (β a) * npow (sL t) a)) (R.ofQ (mq 2)) := fun a _ => by
    refine R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (rmul_le2 (hβ a) (norm_npow_le _ a) h1 (norm_nonneg _)) ?_)
    refine R.le_trans (R.mul_le_mul_left' h1 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
      (rpow_le_one' (R.ofQ_le (invSucc_nonneg 1)) a))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const 1) (.mul (.const (mq 2)) (.const 1))) (e2 := .const (mq 2)) fun _ => by qfm
  refine R.le_trans (norm_dsum_le _ N) (R.le_trans (R.sumR_le (n := N) (c := fun _ => R.ofQ (mq 2)) hterm)
    (R.le_of_eqv (R.eqv_trans (R.sumR_constR _ N) ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.const (mq 2))) (e2 := .const (mq (2 * (N + 1)))) fun _ => by qfm

/-- **`|φ(½+it)|² ≤ 4(N+1)²`.** -/
theorem molL_normSq_le {β : Nat → R} (hβ : ∀ k, R.Le (R.abs (β k)) (R.ofQ 1)) (N : Nat) (t : R) :
    R.Le (normSq (molL β N t)) (R.ofQ (mq (2 * (N + 1))) * R.ofQ (mq (2 * (N + 1)))) :=
  normSq_le_of_norm (molL_norm_le hβ N t)

/-- **`e^{ty/2} ≤ e^T`** for `|t| ≤ T`, `0 ≤ y ≤ 2`. -/
theorem exp_ty_le {yq : Q} (hy0 : Q.Le 0 yq) (hy2 : Q.Le yq 2) {T : Nat} {t : R} (hT : R.Le (R.abs t) (R.ofQ (mq T))) :
    R.Le (R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq)) (R.exp (R.ofQ (mq T))) := by
  have hc0 : Q.Le 0 (invSucc 1 * yq) := Q.mul_nonneg (invSucc_nonneg 1) hy0
  have hc1 : Q.Le (invSucc 1 * yq) 1 :=
    Q.le_trans (Q.mul_le_mul (invSucc_nonneg 1) (Q.le_refl _) hy0 hy2) (by unfold Q.Le; decide)
  have e : R.Eqv (R.ofQ (invSucc 1) * t * R.ofQ yq) (R.ofQ (invSucc 1 * yq) * t) :=
    RE.eqv [t] (e1 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.const yq)) (e2 := .mul (.const (invSucc 1 * yq)) (.var 0))
      fun _ => by qfm
  refine R.exp_mono (R.le_trans (R.le_of_eqv e) (R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_mul_le_of hc0
    (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hc0)))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hc0) hT)
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hc1) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_))))))
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (mq T))) (e2 := .const (mq T)) fun _ => by qfm

section L5
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (β : Nat → R) (N : Nat) {Rb Cb : Nat}
  (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (hcB : ∀ a b, R.Le (R.abs (cMol β a b)) (R.ofQ (mq Cb)))
  {S' M : Nat} (hSM : S' ≤ M) (hM : M + Rb ≤ A')

include hy hH hm hA hy1 hyq in
/-- The chain's bound for `g = F_K(t)`, with `|φ|² ≤ B_φ` and `e^{ty/2} ≤ E_m`. -/
theorem pt_FK (hy10 : Q.Le 0 y1) (hyp : Q.Lt 0 yq) (hyy : Q.Le yq y1) {Yb : Nat} (hyB : Q.Le yq (mq Yb))
    {T U D Dt c0 : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    (hS'1 : 1 ≤ S') (hDt1 : 1 ≤ Dt) (hSDt : S' + Dt = U + 1 + D) (hcS : c0 + Rb = S') (hTU : T ≤ U + 1) (hTM : T ≤ M)
    {Bφ Em : R} (hPb : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (normSq (molL β N t)) Bφ)
    (hEm : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq)) Em)
    (t : R) (hT : R.Le (R.abs t) (R.ofQ (mq T))) :
    ∃ Hre : R, R.Eqv (RXi t) ((R.ofQ (invSucc 3) + t * t) * Hre) ∧
      R.Le (R.abs ((FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM t).re +
        -(normSq (molL β N t) * R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq) * (Hre + Hre))))
        (ptE1 A C0 U D Rb c0 Dt (cMol β) N + Bφ * Em * ptE2 A C0 T U yq) := by
  have htM : R.Le (R.abs t) (R.ofQ (mq M)) := R.le_trans hT (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hTM)))
  have hg := FKt_Fsum A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM htM hT
  obtain ⟨Hre, hxi, hb, _⟩ := pt_wire A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hy10 hyp hyy hyB t hT hD1 hSR hSA hS'1 hDt1
    hSDt hcS hTU hg
  have hP0 := normSq_nonneg (molL β N t)
  have hPE : R.Le (normSq (molL β N t) * R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq)) (Bφ * Em) :=
    rmul_le2 (hPb t hT) (hEm t hT) (R.le_trans hP0 (hPb t hT)) (R.exp_nonneg _)
  exact ⟨Hre, hxi, R.le_trans hb (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg hPE (ptE2_nonneg A C0 T U yq)))⟩

include hy hH hm hA hy1 hyq in
/-- **`Re F_K(t) ≥ θ ⇒ Ξ(t) ≥ 0`** on `|t| ≤ T`. -/
theorem link_FK_pos (hy10 : Q.Le 0 y1) (hyp : Q.Lt 0 yq) (hyy : Q.Le yq y1) {Yb : Nat} (hyB : Q.Le yq (mq Yb))
    {T U D Dt c0 : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    (hS'1 : 1 ≤ S') (hDt1 : 1 ≤ Dt) (hSDt : S' + Dt = U + 1 + D) (hcS : c0 + Rb = S') (hTU : T ≤ U + 1) (hTM : T ≤ M)
    {Bφ Em : R} (hPb : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (normSq (molL β N t)) Bφ)
    (hEm : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq)) Em)
    {θ δ : Q} (hδ : Q.Lt 0 δ) (hη : R.Le (ptE1 A C0 U D Rb c0 Dt (cMol β) N + Bφ * Em * ptE2 A C0 T U yq + R.ofQ δ) (R.ofQ θ))
    (t : R) (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (h : R.Le (R.ofQ θ) (FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM t).re) :
    R.Le (R.ofQ 0) (RXi t) := by
  obtain ⟨Hre, hxi, hb⟩ := pt_FK A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hcB hSM hM hy10 hyp hyy hyB hD1 hSR hSA hS'1 hDt1
    hSDt hcS hTU hTM hPb hEm t hT
  exact link_xi_pos (normSq_nonneg _) (R.exp_nonneg _) hxi hb h hη hδ

include hy hH hm hA hy1 hyq in
/-- **`Re F_K(t) ≤ −θ ⇒ Ξ(t) ≤ 0`** on `|t| ≤ T`. -/
theorem link_FK_neg (hy10 : Q.Le 0 y1) (hyp : Q.Lt 0 yq) (hyy : Q.Le yq y1) {Yb : Nat} (hyB : Q.Le yq (mq Yb))
    {T U D Dt c0 : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    (hS'1 : 1 ≤ S') (hDt1 : 1 ≤ Dt) (hSDt : S' + Dt = U + 1 + D) (hcS : c0 + Rb = S') (hTU : T ≤ U + 1) (hTM : T ≤ M)
    {Bφ Em : R} (hPb : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (normSq (molL β N t)) Bφ)
    (hEm : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq)) Em)
    {θ δ : Q} (hδ : Q.Lt 0 δ) (hη : R.Le (ptE1 A C0 U D Rb c0 Dt (cMol β) N + Bφ * Em * ptE2 A C0 T U yq + R.ofQ δ) (R.ofQ θ))
    (t : R) (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (h : R.Le (FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM t).re (R.ofQ (-θ))) :
    R.Le (RXi t) (R.ofQ 0) := by
  obtain ⟨Hre, hxi, hb⟩ := pt_FK A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hcB hSM hM hy10 hyp hyy hyB hD1 hSR hSA hS'1 hDt1
    hSDt hcS hTU hTM hPb hEm t hT
  exact link_xi_neg (normSq_nonneg _) (R.exp_nonneg _) hxi hb h hη hδ

end L5

end Cx

end TDLean.Constructive

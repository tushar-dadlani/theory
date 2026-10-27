/-
  TDLean.Constructive.CxWire3 -- **F6 (Selberg): the pointwise chain from the transform to `Ξ`**.

  For one `t`, the transform over `[−S′, S′]` is within the truncation error of the one over `[−S, S]` (`Cx.Fsum_trunc`), which
  is within `ε_sum` of `|φ|²·Top` (`Cx.sum_id_r`, `Cx.F_fac`); `e^{−ty/2}Top ≈ Bot` (`Cx.bot_top`) and `Re Bot ≈ 2H`
  (`Cx.bot_y`). So **there is `H` with `Ξ(t) = (¼+t²)H`, `|Re g − 2|φ|²e^{ty/2}H| ≤ ε` and `|H| ≥ ¼‖Γ‖‖ζ‖`**
  (`Cx.pt_wire`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWire2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem tri_alg3 (X Y Z : Cx) : Eqv (Z + -X) (-((X + -Y) + (Y + -Z))) :=
  ⟨RE.eqv [Z.re, X.re, Y.re] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 2) (.neg (.var 0))))) fun _ => by simp only [RE.ev]; qeqA,
    RE.eqv [Z.im, X.im, Y.im] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 2) (.neg (.var 0))))) fun _ => by simp only [RE.ev]; qeqA⟩

theorem tri_chain {g X Y Y' Z' : Cx} (hY : Eqv Y Y') (hZ : Eqv Z' g) {e1 e2 : R}
    (h1 : R.Le (norm (X + -Y)) e1) (h2 : R.Le (norm (Y' + -Z')) e2) : R.Le (norm (g + -X)) (e1 + e2) := by
  have h1' : R.Le (norm (X + -Y')) e1 := R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hY)))) h1
  have e : Eqv (g + -X) (-((X + -Y') + (Y' + -Z'))) := eqv_trans (add_respects (eqv_symm hZ) (eqv_refl _)) (tri_alg3 X Y' Z')
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_neg _)) (R.le_trans (norm_add_le _ _) (R.add_le_add h1' h2))

section PW
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1)

include hy in
/-- A slice of the Hardy kernel at a fixed `t`. -/
theorem Kf_uci_t {U M : Nat} (hU : U + 1 ≤ A) (hUM : U + 1 ≤ M) {y : Q} (hy1' : Q.Le 0 y) (hyy : Q.Le y y0) {t : R}
    (ht : R.Le (R.abs t) (R.ofQ (mq M))) : ∃ ω, UCI (Kf A hy0 hcos U y t) M ω := by
  obtain ⟨ω, hF⟩ := uc2_Kf A hy0 hcos hy hU hUM hy1' hyy
  exact ⟨ω, uci_congr (uc2_v hF t) fun s => mul_respects (eqv_refl _) (phH_resp1 (clM_fix ht) _)⟩

include hy hH hm hA hy1 hyq in
/-- **The pointwise chain**: for the transform `g` over `[−S′, S′]` at `t`, there is `H` with `Ξ(t) = (¼+t²)H`,
  `|Re g − 2|φ|²e^{ty/2}H| ≤ ε`, and `|H| ≥ ¼‖π^{−w}Γ(w)‖‖ζ(½+it)‖`. -/
theorem pt_wire (β : Nat → R) (N : Nat) {Rb : Nat} (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb)))
    (hy10 : Q.Le 0 y1) (hyp : Q.Lt 0 yq) (hyy : Q.Le yq y1) {Yb : Nat} (hyB : Q.Le yq (mq Yb))
    (t : R) {T : Nat} (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    {U D S' Dt c0 : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    (hS'1 : 1 ≤ S') (hDt1 : 1 ≤ Dt) (hSDt : S' + Dt = U + 1 + D) (hcS : c0 + Rb = S') (hTU : T ≤ U + 1)
    {g : Cx} (hg : Eqv g (intI (Fsum A hy0 hcos yq (cMol β) (fun a b => θab a b) N t)
      (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ (show S' + Rb ≤ A' by omega) t hT)
      (negmq_abs_le S') (mq_abs_le S'))) :
    ∃ Hre : R, R.Eqv (RXi t) ((R.ofQ (invSucc 3) + t * t) * Hre) ∧
      R.Le (R.abs (g.re + -(normSq (molL β N t) * R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq) * (Hre + Hre))))
        ((epsSum A C0 U D Rb (cMol β) N + R.ofQ (mq 4) * ((R.ofQ (mq 2) * R.sumR (fun a => R.sumR (fun b =>
            R.abs (cMol β a b) * (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0))))) N) N) * R.ofQ (mq Dt))) +
          normSq (molL β N t) * R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq) *
            (((vC A C0 T U * R.ofQ (Q.abs (yq - 0)) + vC A C0 T U * R.ofQ (Q.abs (yq - 0))) +
              (vC A C0 T U * R.ofQ (Q.abs (yq - 0)) + vC A C0 T U * R.ofQ (Q.abs (yq - 0)))) + e8 U)) ∧
      R.Le (R.ofQ (invSucc 3) * (norm (zGam t) * norm (zLine t))) (R.abs Hre) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy0' : Q.Le y1 y0 := Q.le_trans (Q.le_add_of_nonneg_right h4) hy1
  have htU : R.Le (R.abs t) (R.ofQ (mq (U + 1))) := R.le_trans hT (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hTU)))
  obtain ⟨ω0, h0⟩ := Kf_uci_t A hy0 hcos hy (U := U) (M := U + 1) (by omega) (Nat.le_refl _) (Q.le_refl 0) hy0 htU
  obtain ⟨ω1, h1⟩ := Kf_uci_t A hy0 hcos hy (U := U) (M := U + 1) (by omega) (Nat.le_refl _) (Q.le_of_lt hyp)
    (Q.le_trans hyy hy0') htU
  obtain ⟨ωL, hUl⟩ := HlF_lu t
  obtain ⟨KL, hDl⟩ := HlF_rd t
  have ha := negmq_abs_le (U + 1)
  have hb := mq_abs_le (U + 1)
  -- the three comparisons
  have s1 := sum_id_r A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ t hT hD1 hSR hSA h1 ha hb
  have s2 := Fsum_trunc A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ (M := U + 1 + D) (by omega) t hT
    (U := S') (D := Dt) hS'1 hDt1 (by omega) hcS
  have hfe : ∀ x y, R.Eqv x y → Eqv (Fsum A hy0 hcos yq (cMol β) (fun a b => θab a b) N t x)
      (Fsum A hy0 hcos yq (cMol β) (fun a b => θab a b) N t y) := fun x y h =>
    eqv_trans (Fsum_eq A hy0 hcos yq _ _ N t x) (eqv_trans (mul_respects (Kmol_resp A hy0 hcos yq _ _ N h) (phH_resp2 t h))
      (eqv_symm (Fsum_eq A hy0 hcos yq _ _ N t y)))
  have eS : Q.Eqv (mq (S' + Dt)) (mq (U + 1 + D)) := by rw [hSDt]; exact Q.eqv_refl _
  have eBig := intI_endpoints (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ
      (show U + 1 + D + Rb ≤ A' by omega) t hT)
    (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ (M := U + 1 + D) (by omega) t hT) hfe
    (Q.neg_respects (Q.eqv_symm eS)) (Q.eqv_symm eS) (negmq_abs_le (U + 1 + D)) (mq_abs_le (U + 1 + D))
    (negmq_abs_le' (show S' + Dt ≤ U + 1 + D by omega)) (mq_abs_le' (show S' + Dt ≤ U + 1 + D by omega))
  have eSmall := intI_congr (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ (M := U + 1 + D)
      (by omega) t hT)
    (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ (show S' + Rb ≤ A' by omega) t hT)
    (negmq_abs_le' (show S' ≤ U + 1 + D by omega)) (mq_abs_le' (show S' ≤ U + 1 + D by omega)) (negmq_abs_le S') (mq_abs_le S')
    (fun x => eqv_refl _)
  have h1' := tri_chain eBig (eqv_trans eSmall (eqv_symm hg)) s1 s2
  have h2 := F_fac β N t (intI (Kf A hy0 hcos U yq t) h1 ha hb)
  have h3 := bot_top A hy0 hcos hy hT hm hA (show U + 1 ≤ A' by omega) (show U + 1 ≤ A by omega) hy1 hyp hyy hyB h0 h1 ha hb
  have h4 := bot_y A hy0 hcos hy hm hA (show U + 1 ≤ A' by omega) hy1 hy10 t (Nat.le_refl _) h0 ha hb hUl hDl
  have hEEi : R.Eqv (R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq) * R.exp (-(R.ofQ (invSucc 1) * t * R.ofQ yq))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (invSucc 1) * t * R.ofQ yq]
      (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA)) R.exp_zero)
  have la := low_alg (normSq_nonneg _) (R.exp_nonneg _) hEEi h1' h2 h3 h4
  exact ⟨_, xi_HlF t hUl hDl, la, hint_lb t hUl hDl⟩

end PW

end Cx

end TDLean.Constructive

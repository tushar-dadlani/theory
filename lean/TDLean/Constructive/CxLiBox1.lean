/-
  TDLean.Constructive.CxLiBox1 -- **W1061: the damped residue box: `∮ W_n·φ_C·ξ′/ξ = −2πi λ_n + O(c)`**
  (move 14, L4).

  On a box `r` around `w = 1/2` inside the disc of `Cx.lb_res` (W1054), with the kernel index `2k_g + 2` of the
  other pieces (`k_g ≥ 7`), (**`Cx.li_box1`**)

      ‖∮_{∂r} W_n·φ_C·ξ′/ξ + 2πi·λ_n‖ ≤ 4·B_W·(3/(C+1))·B_F·(|Δx| + |Δy|),

  since `W_n·φ_C = W_n + W_n·(φ_C − 1)`, `∮ W_n ξ′/ξ = −2πi λ_n` (`Cx.lb_res`), `‖φ_C − 1‖ ≤ 3/(C+1)` near `1/2`
  (`Cx.dpPhi_near1`), and `ξ′·kern(ξ)` does not depend on the kernel index where `|ξ| ≥ 1/4` (`Cx.xi_near_hf`,
  `Cx.wF_agree`). The bound does not depend on `k_g`. Unconditional.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiPiece

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `W_n` is uniformly continuous on every rectangle (the kernel is clamped). -/
theorem lb_ucsW {r : Rct} {M : Nat} (hM : r.Bd M) (n E0 : Nat) : ∃ ω, UCS r.In (lbW n E0) ω := by
  have uK : UCS r.In (lbK E0) _ := lw_Ku hM (E0 := E0)
  have uI : UCS r.In (lwI E0) _ := ucs_add (ro_ucs_const r.In (ofR (R.ofQ 1))) (ucs_cmulC hf uK)
  obtain ⟨ω1, u1⟩ := ro_pow_ucs uI (fun z hz => lw_Ib hM hz) n
  exact ⟨_, ucs_congr' (ucs_add (ro_ucs_const r.In (ofR (R.ofQ 1))) (ucs_neg u1)) fun z => eqv_symm (lr_W n E0 z)⟩

theorem lb1_alg (W P F : Cx) : Eqv (W * P * F) (W * F + W * (P + -ofR (R.ofQ 1)) * F) :=
  CE.eqv [W, P, F] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.mul (.var 0) (.add (.var 1) (.neg (.const 1)))) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem lb1_U4 {z : Cx} {Eb : Nat} (hE : 1 ≤ Eb) (h : R.Le (norm (z + -hf)) (R.ofQ (invSucc Eb))) :
    R.Le (norm (dpU z)) (R.ofQ (mq 1)) := by
  have e : Eqv (dpU z) ((z + -hf) + ofR (R.ofQ (invSucc 3))) :=
    CE.eqv [z] (e1 := .add (.var 0) (.neg (.const (invSucc 3))))
      (e2 := .add (.add (.var 0) (.neg (.const (invSucc 1)))) (.const (invSucc 3))) (fun v => by cering)
      (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h
    (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 3)))))) ?_))
  refine R.le_trans (R.add_le_add (R.ofQ_le (invSucc_anti hE)) (R.le_refl _)) (R.le_trans
    (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide)))

theorem lb1_kg {kg : Nat} (hkg : 7 ≤ kg) : 2 * (2 * 3 + 1) + 1 ≤ 2 * kg + 1 := by omega

theorem lb1_kg2 {kg : Nat} (hkg : 7 ≤ kg) : 2 * 3 + 2 ≤ 2 * kg + 2 := by omega

theorem lb1_Eb {A Eb : Nat} (h : 8 * (2 * A + 1) + ωh 1 ≤ Eb) : ωh 1 ≤ Eb := Nat.le_trans (Nat.le_add_left _ _) h

theorem lb1_Eb1 {A Eb : Nat} (h : 8 * (2 * A + 1) + ωh 1 ≤ Eb) : 1 ≤ Eb :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 (2 * A)) (Nat.le_mul_of_pos_left _ (by decide)))
    (Nat.le_trans (Nat.le_add_right _ _) h)

/-- The bound of `ξ′·kern(ξ)` on the residue box. -/
abbrev lb1BF {r : Rct} {M : Nat} (hM : r.Bd M) : Nat := (xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * 3 + 2) * (2 * 3 + 2)))

section Box1
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {C0 E0 : Nat}
  (hpx : Q.Le (Q.abs (invSucc 1)) (mq C0)) (hpy : Q.Le (Q.abs 0) (mq C0))
  (hx1 : Q.Lt r.x1 (invSucc 1 + -invSucc E0)) (hx2 : Q.Lt (invSucc 1 + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (0 + -invSucc E0)) (hy2 : Q.Lt (0 + invSucc E0) r.y2)

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- **The damped residue box**: `∮ W_n·φ_C·ξ′/ξ = −2πi λ_n` up to `4·B_W·(3/(C+1))·B_F·perimeter`. -/
theorem li_box1 {A Eb kg : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)))
    (hEb : 8 * (2 * A + 1) + ωh 1 ≤ Eb) (hkg : 7 ≤ kg)
    (hin : ∀ z, r.In z → R.Le (norm (z + -hf)) (R.ofQ (invSucc Eb))) (m C : Nat) {ω : Nat → Nat}
    (hU : UCS r.In (fun z => lbW (m + 1) E0 z * dpPhi C z * wF Xi Xid (2 * kg + 2) z) ω) :
    R.Le (norm (rint (fun z => lbW (m + 1) E0 z * dpPhi C z * wF Xi Xid (2 * kg + 2) z) r hU hM +
        c2pi * ofR (liL (m + 1))))
      (R.ofQ (mq 4 * (mq (lpBW m E0 M) * (mq 3 * invSucc C) * mq (lb1BF hM)) *
        (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)))) := by
  obtain ⟨_, uW⟩ := lb_ucsW hM (m + 1) E0
  have uF := ((xiHolo hM).ucs (2 * kg + 2)).2
  have hWb : ∀ z, r.In z → R.Le (norm (lbW (m + 1) E0 z)) (R.ofQ (mq (lpBW m E0 M))) := fun z hz => lp_W_bd hM m E0 hz
  have hFb : ∀ z, r.In z → R.Le (norm (wF Xi Xid (2 * kg + 2) z)) (R.ofQ (mq ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * kg + 2) * (2 * kg + 2)))))) :=
    fun z hz => wF_bd_r (xiHolo hM) _ hz
  have u1 := ucs_mul uW uF hWb hFb
  have uP := UCS.mono (fun z hz => in_ballR hM hz) ((dpEnt C).uc (2 * M))
  have hPb : ∀ z, r.In z → R.Le (norm (dpPhi C z + -ofR (R.ofQ 1))) (R.ofQ (mq ((dpEnt C).B (2 * M) + 1))) :=
    fun z hz => bd_add ((dpEnt C).bF _ z (in_ballR hM hz)) (bd_neg one_bd1)
  have uP1 := ucs_add uP (ro_ucs_const r.In (-ofR (R.ofQ 1)))
  have u2 := ucs_mul (ucs_mul uW uP1 hWb hPb) uF (fun z hz => bd_mul (hWb z hz) (hPb z hz)) hFb
  have u12 := ucs_add u1 u2
  have e1 := rint_congr hU u12 hM hM fun z _ => lb1_alg _ _ _
  have e2 := rint_add u1 u2 u12 hM
  have hres := lb_res hM hM1 hpx hpy hx1 hx2 hy1 hy2 hA hEb (E' := 2 * kg + 1) (lb1_kg hkg) hin m u1
  have hb := rint_bound u2 hM (e := mq (lpBW m E0 M) * (mq 3 * invSucc C) * mq (lb1BF hM))
    (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (ofInt_nonneg _))
    (fun z hz => by
      have hz1 : R.Le (norm z) (R.ofQ (mq 1)) := by
        refine R.le_trans (norm_split_le z hf) (R.le_trans (R.add_le_add (R.le_of_eqv norm_hf_eqv) (hin z hz)) ?_)
        exact R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_anti (lb1_Eb1 hEb))))
          (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide : Q.Le (invSucc 1 + invSucc 1) (mq 1))))
      have hx4 : R.Le (R.ofQ (invSucc 3)) (norm (Xi z)) :=
        xi_near_hf hz1 (R.le_trans (hin z hz) (R.ofQ_le (invSucc_anti (lb1_Eb hEb))))
      have hag : Eqv (wF Xi Xid (2 * kg + 2) z) (wF Xi Xid (2 * 3 + 2) z) :=
        wF_agree (eqv_refl _) (eqv_refl _) hx4 (lb1_kg2 hkg) (Nat.le_refl _)
      have h8 : R.Le (norm (wF Xi Xid (2 * kg + 2) z)) (R.ofQ (mq (lb1BF hM))) :=
        R.le_of_eqv_of_le (norm_respects hag) (wF_bd_r (xiHolo hM) _ hz)
      refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _)
        (rmul_le2 (hWb z hz) (dpPhi_near1 C (lb1_U4 (lb1_Eb1 hEb) (hin z hz))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
        h8 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))
        (norm_nonneg _)) (R.le_of_eqv ?_))
      exact R.eqv_trans (R.mul_respects (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_refl _)) (R.eqv_symm (ofQ_mul2 _ _)))
  have e3 : Eqv (rint (fun z => lbW (m + 1) E0 z * dpPhi C z * wF Xi Xid (2 * kg + 2) z) r hU hM +
      c2pi * ofR (liL (m + 1)))
      (rint (fun z => lbW (m + 1) E0 z * (dpPhi C z + -ofR (R.ofQ 1)) * wF Xi Xid (2 * kg + 2) z) r u2 hM) := by
    refine eqv_trans (add_respects (eqv_trans e1 (eqv_trans e2 (add_respects hres (eqv_refl _)))) (eqv_refl _)) ?_
    exact CE.eqv [c2pi * ofR (liL (m + 1)),
        rint (fun z => lbW (m + 1) E0 z * (dpPhi C z + -ofR (R.ofQ 1)) * wF Xi Xid (2 * kg + 2) z) r u2 hM]
      (e1 := .add (.add (.neg (.var 0)) (.var 1)) (.var 0)) (e2 := .var 1) (fun v => by cering) (fun v => by cering)
  exact R.le_of_eqv_of_le (norm_respects e3) hb

end Box1

end Cx

end TDLean.Constructive

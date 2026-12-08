import TDLean.Millennium.BSDCube2FE2
import TDLean.Millennium.BSDCubeFE3

/-!
# Cube sums `x³ + y³ = p`, `p ≡ 2 (mod 9)`, functional equation III: the dual side of the theta
transformation, choice-free

For a prime `p ≡ 2 (mod 9)`, `p ≠ 2`, `N = 24p`, `M = 3p`, the dual side `Σ_{k,l<N} κ_{kl} Φ_{c'_{kl}}` of
the two-table theta transformation `PhiS_feq` of `TC p` (`κ = kapS M (N − 1) (TC p)`) collapses to a
single theta series of `c_θ = thetaG (chiI p)`:

* **`kap_sumK`**: `Σ_{k,l} κ_{kl} c'_{kl}(n) = 384 · [192 ∣ n] c_θ(n/192)` — from `Û = (1 + 2ω) V`
  (`Uh_TCK`), `−i(1 + 2ω) = √3` (`Zc`), `cUK 2 0 N V (192m) = 1152p c_θ(m)` (`cUK_VK`, `cUK_VK_off`) and
  `e^{−3 log 2 − 2 log 3p − (1/2) log 3} · √3 · 24p · 1152p = 384` (`constK`);
* `Phi_sparse192`: `Φ_{c₁₉₂}(t) = Φ_c(t + log 192)`;
* **`PhiKK`**: `Σ_{k,l<N} κ_{kl} Φ_{c'_{kl}}(t) = 384 Φ_{c₁₉₂}(t)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- `e^{−3 log 2 − 2 log 3p − (1/2) log 3} · √3 · 24p · 1152p = 384`. -/
theorem constK {p : ℕ} (hp1 : 1 ≤ p) :
    R.Eqv (R.exp (SXT.KKs (p * 3)) * sq3 * (R.ofQ (mq (p * 3 * 2 * 4)) * R.ofQ (mq (1152 * p))))
      (R.ofQ (mq 384)) := by
  have h1 := R.exp_lnat 1
  have hm := R.exp_lnat (p * 3 - 1)
  rw [show p * 3 - 1 + 1 = p * 3 by omega] at hm
  have eA : R.Eqv (R.exp (SXT.KKs (p * 3)) * sq3) (R.exp (-(R.ofQ (mq 3) * R.lnat 1) + -(R.ofQ (mq 2) * R.lnat (p * 3 - 1)))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [R.lnat 1, R.lnat (p * 3 - 1), R.lnat 2]
      (e1 := .add (.add (.add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1))))
        (.neg (.mul (.const (invSucc 1)) (.var 2)))) (.mul (.const (invSucc 1)) (.var 2)))
      (e2 := .add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1)))) fun v => by qringP))
  have eQ' : R.Eqv (R.ofQ (mq (p * 3 * 2 * 4)) * R.ofQ (mq (1152 * p)))
      (R.ofQ (mq 384) * (R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)) *
        R.ofQ (mq (p * 3)) * R.ofQ (mq (p * 3)))) :=
    RE.eqv [] (e1 := .mul (.const (mq (p * 3 * 2 * 4))) (.const (mq (1152 * p))))
      (e2 := .mul (.const (mq 384)) (.mul (.mul (.mul (.mul (.const (mq (1 + 1))) (.const (mq (1 + 1))))
        (.const (mq (1 + 1)))) (.const (mq (p * 3)))) (.const (mq (p * 3))))) fun v => by qrCube
  refine R.eqv_trans (R.mul_respects eA eQ') ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_symm h1) (R.eqv_symm h1)) (R.eqv_symm h1))
      (R.eqv_symm hm)) (R.eqv_symm hm)))) ?_
  generalize R.lnat 1 = a
  generalize R.lnat (p * 3 - 1) = b
  have e5 : R.Eqv (R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * b)) * (R.exp a * R.exp a * R.exp a * R.exp b * R.exp b))
      (R.ofQ 1) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
        (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))) (R.eqv_refl _))) (R.eqv_refl _))))) ?_
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
    exact RE.eqv [a, b] (e1 := .add (.add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1))))
      (.add (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 1)) (.var 1))) (e2 := .const 0) fun v => by qringP
  refine R.eqv_trans ?_ (R.eqv_trans (R.mul_respects e5 (R.eqv_refl (R.ofQ (mq 384)))) ?_)
  · generalize R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * b)) = X
    generalize R.exp a = A
    generalize R.exp b = B
    exact RE.eqv [X, A, B] (e1 := .mul (.var 0) (.mul (.const (mq 384)) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.var 2)) (.var 2)))) (e2 := .mul (.mul (.var 0) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.var 2)) (.var 2))) (.const (mq 384))) fun v => by qringP
  · exact RE.eqv [] (e1 := .mul (.const 1) (.const (mq 384))) (e2 := .const (mq 384)) fun v => by qrCube

/-- The weight constant `e^{KKs} · 24p · √3`. -/
abbrev C2k (P : ℕ) (p : ℕ) : Cx := ofR (R.exp (SXT.KKs (p * 3))) * ofR (R.ofQ (mq (P + 1))) * ofR sq3

theorem C2k_val {p P : ℕ} (hP : P + 1 = p * 3 * 2 * 4) (X : ℤ) :
    Eqv (C2k P p * ofZ (((1152 * p : ℕ) : ℤ) * X)) (ofZ (384 * X)) := by
  have hp1 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hP
    · exact h
  unfold C2k
  rw [hP]
  refine eqv_trans (mul_respects (eqv_refl _) (ofZ_mul _ _)) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (SXT.KKs (p * 3))), ofR (R.ofQ (mq (p * 3 * 2 * 4))), ofR sq3,
      ofZ ((1152 * p : ℕ) : ℤ), ofZ X]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 4))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (ofR_mul' _ _))
    (eqv_symm (ofR_mul' _ _))) (eqv_symm (ofR_mul' _ _))) (eqv_refl _)) ?_
  refine eqv_trans (mul_respects (ofR_respects' (constK hp1)) (eqv_refl _)) ?_
  exact eqv_symm (ofZ_mul _ _)

theorem lnat_192 (m : ℕ) : R.Eqv (R.lnat m + R.lnat 191) (R.lnat (192 * m + 191)) := by
  have h := lnat_add m 191
  rw [show (m + 1) * (191 + 1) - 1 = 192 * m + 191 by omega] at h
  exact h

/-- **`Φ_{c₁₉₂}(t) = Φ_c(t + log 192)`** for `c₁₉₂(n) = [192 ∣ n] c(n/192)`. -/
theorem Phi_sparse192 {c : ℕ → ℤ} {B B' : ℕ} (hc : CBd c B) (hc2 : CBd (SXT.spK 192 c) B') (t : R) :
    Eqv (MCx.Phi (SXT.spK 192 c) hc2 t) (MCx.Phi c hc (t + R.lnat 191)) := by
  unfold MCx.Phi
  refine eqv_symm (dLim_sparse (σ := fun m => 192 * m + 191) (fun m => show 192 * m + 191 < 192 * (m + 1) + 191 by omega) _ _ (fun m => ?_) (fun n hn => ?_))
  · show Eqv (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp (t + R.lnat 191))))
      (ofZ (SXT.spK 192 c (192 * m + 191 + 1)) * exp (-ofR (R.exp (Lb (192 * m + 191)) * R.exp t)))
    unfold SXT.spK
    rw [if_pos (show (192 * m + 191 + 1) % 192 = 0 by omega), show (192 * m + 191 + 1) / 192 = m + 1 by omega]
    refine mul_respects (eqv_refl _) (exp_respects (neg_respects (ofR_respects' ?_)))
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.eqv_refl _) (lnat_192 m)) (R.eqv_refl _))
    exact RE.eqv [lB, R.lnat m, t, R.lnat 191]
      (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 3))) (.var 2)) fun v => by qringP
  · show Eqv (ofZ (SXT.spK 192 c (n + 1)) * _) _
    unfold SXT.spK
    rw [if_neg (show ¬ ((n + 1) % 192 = 0) from fun h => hn (n / 192) (show 192 * (n / 192) + 191 = n by omega))]
    exact Cx.ofZ_zero_mul _

section P2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

/-- `cUK 2 0 (24p) V n = 1152p · [192 ∣ n] c_θ(n/192)`. -/
theorem cUK_VK_sp (n : ℕ) :
    SXT.cUK 2 0 (p * 3 * 2 * 4) (VK p) n = ((1152 * p : ℕ) : ℤ) * SXT.spK 192 (thetaG (chiI p)) n := by
  unfold SXT.spK
  by_cases h : n % 192 = 0
  · rw [if_pos h]
    have e := cUK_VK hp hp9 hp2 (n / 192)
    rw [show 192 * (n / 192) = n by omega] at e
    rw [e]; push_cast; ring
  · rw [if_neg h, cUK_VK_off hp hp9 hp2 n h]; ring

/-- **The finite identity**: `Σ_{k,l<N} κ_{kl} c'_{kl}(n) = 384 · [192 ∣ n] c_θ(n/192)`, `N = 24p`. -/
theorem kap_sumK {P : ℕ} (hP : P + 1 = p * 3 * 2 * 4) (n : ℕ) :
    Eqv (esum (fun k => esum (fun l => SXT.kapS (p * 3) P (TC p) k l * ofZ (SXT.csS (P + 1) k l n)) (P + 1)) (P + 1))
      (ofZ (384 * SXT.spK 192 (thetaG (chiI p)) n)) := by
  have hPm : p * 3 * 2 * 4 - 1 = P := by omega
  have t1 : ∀ k l, Eqv (SXT.kapS (p * 3) P (TC p) k l * ofZ (SXT.csS (P + 1) k l n))
      (C2k P p * ofZ (VK p k l * SXT.csS (P + 1) k l n)) := fun k l => by
    have hU := Uh_TCK hp hp9 hp2 k l
    rw [hPm] at hU
    unfold SXT.kapS SXT.KcS
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) hU) (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [ofR (R.exp (SXT.KKs (p * 3))), ofR (R.ofQ (mq (P + 1))), ofR (R.ofQ 1) + ofZ 2 * Wc,
        ofZ (VK p k l), ofZ (SXT.csS (P + 1) k l n)]
      (e1 := .mul (.mul (.mul (.var 0) (.mul (.var 1) (.neg .ci))) (.mul (.var 2) (.var 3))) (.var 4))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.neg (.mul .ci (.var 2)))) (.mul (.var 3) (.var 4)))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (neg_respects Zc)) (eqv_symm (ofZ_mul _ _))) ?_
    refine mul_respects ?_ (eqv_refl _)
    have hc : ∀ E0 N0 S : Cx, Eqv ((E0 * N0) * - -S) ((E0 * N0) * S) := fun E0 N0 S =>
      CE.eqv [E0, N0, S] (e1 := .mul (.mul (.var 0) (.var 1)) (.neg (.neg (.var 2))))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering2) (fun v => by cering2)
    exact hc _ _ _
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_respects' fun l _ => t1 k l)
    (eqv_symm (mul_esum' _ _ _))) ?_
  refine eqv_trans (eqv_symm (mul_esum' _ _ _)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun k _ => esum_ofZ _ _) (esum_ofZ _ _))) ?_
  have e : chIsum (fun k => chIsum (fun l => VK p k l * SXT.csS (P + 1) k l n) (P + 1)) (P + 1) =
      ((1152 * p : ℕ) : ℤ) * SXT.spK 192 (thetaG (chiI p)) n := by
    rw [cUK_ind_lin (Nat.succ_pos P) 2 0 (VK p) n, show P.succ = p * 3 * 2 * 4 from hP]
    exact cUK_VK_sp hp hp9 hp2 n
  rw [e]
  exact C2k_val hP _

/-- `|c_θ(n)| ≤ 8n`. -/
theorem tI_bdK : CBd (thetaG (chiI p)) 8 := fun m => by
  have h := SXT.cUK_lin (N := p * 3 * 2 * 4) (by have := hp.1; omega) 0 2 (fun r _ s _ => TC_bd p r s) (4 * (m + 1))
  rw [cUK_TC24K hp hp9 hp2, Int.natAbs_mul] at h
  generalize (thetaG (chiI p) (m + 1)).natAbs = X at h ⊢
  have : (3 : ℤ).natAbs = 3 := rfl
  rw [this] at h
  omega

theorem t3_bdK : CBd (fun m => 3 * thetaG (chiI p) m) 24 := fun m => by
  have h := tI_bdK hp hp9 hp2 m
  show (3 * thetaG (chiI p) (m + 1)).natAbs ≤ 24 * (m + 1)
  rw [Int.natAbs_mul]
  have : (3 : ℤ).natAbs = 3 := rfl
  rw [this]; omega

theorem tsp192_bd : CBd (SXT.spK 192 (thetaG (chiI p))) 8 := fun m => by
  show (if (m + 1) % 192 = 0 then thetaG (chiI p) ((m + 1) / 192) else 0).natAbs ≤ 8 * (m + 1)
  by_cases h : (m + 1) % 192 = 0
  · rw [if_pos h]
    obtain ⟨j, hj⟩ : ∃ j, (m + 1) / 192 = j + 1 := ⟨(m + 1) / 192 - 1, by omega⟩
    have hb := tI_bdK hp hp9 hp2 j
    rw [hj]
    generalize (thetaG (chiI p) (j + 1)).natAbs = X at hb ⊢
    omega
  · rw [if_neg h]; exact Nat.zero_le _

/-- **The dual side collapses**: `Σ_{k,l<24p} κ_{kl} Φ_{c'_{kl}}(t) = 384 Φ_{c₁₉₂}(t)`. -/
theorem PhiKK {P : ℕ} (hP : P + 1 = p * 3 * 2 * 4) (u : R) :
    Eqv (esum (fun k => esum (fun l => SXT.kapS (p * 3) P (TC p) k l *
        MCx.Phi (SXT.csS (P + 1) k l) (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)) (P + 1))
      (ofZ 384 * MCx.Phi (SXT.spK 192 (thetaG (chiI p))) (tsp192_bd hp hp9 hp2) u) := by
  unfold MCx.Phi
  have i0 : ∀ k, Eqv (esum (fun l => SXT.kapS (p * 3) P (TC p) k l * dLim (qB (SXT.csS (P + 1) k l) u)
        (qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u)) (P + 1))
      (dLim (fun m => esum (fun l => SXT.kapS (p * 3) P (TC p) k l * qB (SXT.csS (P + 1) k l) u m) (P + 1))
        (QG.dbLin (SXT.kapS (p * 3) P (TC p) k) (fun l => qB (SXT.csS (P + 1) k l) u)
          (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
          (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1))) := fun k =>
    QG.dLin (SXT.kapS (p * 3) P (TC p) k) (fun l => qB (SXT.csS (P + 1) k l) u)
      (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)
  refine eqv_trans (esum_respects' fun k _ => i0 k) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_symm (QG.one_mulC _)) ?_
  refine eqv_trans (QG.dLin (fun _ => ofR (R.ofQ 1)) _ _
    (fun k => QG.dbLin (SXT.kapS (p * 3) P (TC p) k) (fun l => qB (SXT.csS (P + 1) k l) u)
      (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)) (P + 1)) ?_
  refine eqv_trans ?_ (dLim_cmul _ _ (DBound_cmul _ (qB_dbound (tsp192_bd hp hp9 hp2) u)))
  refine dLim_congr _ _ fun m => ?_
  show Eqv (esum (fun k => ofR (R.ofQ 1) * esum (fun l => SXT.kapS (p * 3) P (TC p) k l *
      (ofZ (SXT.csS (P + 1) k l (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u)))) (P + 1)) (P + 1))
    (ofZ 384 * (ofZ (SXT.spK 192 (thetaG (chiI p)) (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u))))
  generalize exp (-ofR (R.exp (Lb m) * R.exp u)) = E
  have i1 : ∀ k, Eqv (ofR (R.ofQ 1) * esum (fun l => SXT.kapS (p * 3) P (TC p) k l *
      (ofZ (SXT.csS (P + 1) k l (m + 1)) * E)) (P + 1))
      (esum (fun l => SXT.kapS (p * 3) P (TC p) k l * ofZ (SXT.csS (P + 1) k l (m + 1))) (P + 1) * E) := fun k =>
    eqv_trans (QG.one_mulC _) (eqv_trans (esum_respects' fun l _ => eqv_symm (Cx.mul_assoc _ _ _))
      (QG.esum_mulR _ _ _))
  refine eqv_trans (eqv_trans (esum_respects' fun k _ => i1 k) (QG.esum_mulR _ _ _)) ?_
  refine eqv_trans (mul_respects (kap_sumK hp hp9 hp2 hP (m + 1)) (eqv_refl _)) ?_
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)

end P2

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.constK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.constK

/-- info: 'TDLean.Millennium.BSD.SX.CS.kap_sumK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.kap_sumK

/-- info: 'TDLean.Millennium.BSD.SX.CS.Phi_sparse192' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.Phi_sparse192

/-- info: 'TDLean.Millennium.BSD.SX.CS.PhiKK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.PhiKK

/-- info: 'TDLean.Millennium.BSD.SX.CS.tI_bdK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.tI_bdK

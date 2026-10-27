/-
  TDLean.Constructive.CxDsplit -- **D31 (Selberg): `∫_{−S}^{S}|k|²` split into the two dyadic halves**.

  For the clamped kernel `k = K·m_h` (W500) with `S = x_{J+1}` a dyadic node:
  **`Re∫_{−S}^{S}|k|² ≤ Σ_{±}(H²Re∫_0^{x_0}|K_{±y}|² + Σ_{j≤J}(64e/x_j²)T_j^±)`** (`Cx.D_split`), where
  `H = 4h` bounds `m_h` and `T_j^±` bound `Re∫_0^{S₀}e^{−ε_jx/2}|K_{±y}|²`, `ε_j = 1/x_j`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDhalf

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem clM_id {S : Nat} {w : R} (hw : R.Le (R.abs w) (R.ofQ (mq S))) : R.Eqv (clM S w) w := by
  refine R.clampQ_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq S))) (e2 := .neg (.const (mq S)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg hw) (R.le_trans (R.neg_le_neg (R.neg_le_abs w))
      (R.le_of_eqv (RE.eqv [w] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)))))
    (R.le_trans (R.le_abs_self' w) hw)

section Ds
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hH hm hA hy1 in
/-- **`∫_{−S}^{S}|k|²` split into the two dyadic halves.** -/
theorem D_split (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq' : Q.Le (Q.abs (-yq)) y1) (β : Nat → R) (N : Nat) {Rb Cb : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (hcB : ∀ a b, R.Le (R.abs (cMol β a b)) (R.ofQ (mq Cb)))
    (N0 J S0 SK : Nat) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0K : S0 ≤ SK) (hSKA : SK + Rb ≤ A') (h1K : 1 ≤ SK)
    (hq : Q) (hbS : Q.Le (Q.abs hq) (mq (Pmd N0 (J + 1) + 1))) {M : Nat} (hSM : Pmd N0 (J + 1) + 1 ≤ M) {ωk : Nat → Nat}
    (hkk : UCI (fun u => kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u *
      conj (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u)) M ωk)
    (Tp Tn : Nat → R)
    (hTp : ∀ j, j ≤ J → R.Le (intI _ (uci_mulB (rexp_uci' (-(hqe (Pmd N0 j))) h1K)
      (uci_sqB (Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hSKA)))
        (zero_abs_le SK) (mq_abs_le' hS0K)).re (Tp j))
    (hTn : ∀ j, j ≤ J → R.Le (intI _ (uci_mulB (rexp_uci' (-(hqe (Pmd N0 j))) h1K)
      (uci_sqB (Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol β) (fun a b => θab a b) N hθ hSKA)))
        (zero_abs_le SK) (mq_abs_le' hS0K)).re (Tn j)) :
    R.Le (intI _ hkk (negmq_abs_le' hSM) (mq_abs_le' hSM)).re
      ((R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          (intI _ (uci_sqB (Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol β) (fun a b => θab a b) N hθ hSKA))
            (zero_abs_le SK) (mq_abs_le' (Pmd_bd hS0 hS0K (Nat.zero_le _)))).re +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * Tn j)) J) +
       (R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          (intI _ (uci_sqB (Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hSKA))
            (zero_abs_le SK) (mq_abs_le' (Pmd_bd hS0 hS0K (Nat.zero_le _)))).re +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * Tp j)) J)) := by
  -- names
  have hS1 : 1 ≤ Pmd N0 (J + 1) + 1 := Nat.succ_pos _
  have hKp := Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hSKA
  have hKn := Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol β) (fun a b => θab a b) N hθ hSKA
  have hmS := mhS_uci (Pmd N0 (J + 1) + 1) hq hbS
  have hmp := uci_of_clamp hmS SK
  have hmn := uci_refl0 hmp
  have hmresp : ∀ x y : R, R.Eqv x y →
      Eqv (mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) x)) (mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) y)) :=
    fun x y e => uci_eqv hmS (clM_abs _ _) (clM_abs _ _) (R.clampQ_respects _ _ e)
  have hSA : Pmd N0 (J + 1) + 1 + Rb ≤ A' := by omega
  -- k respects equality
  have hkresp : ∀ x y : R, R.Eqv x y →
      Eqv (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS x *
        conj (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS x))
      (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS y *
        conj (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS y)) :=
    fun x y e => mulconj_resp (mul_respects (Kmol_resp A hy0 hcos yq _ _ N (R.clampQ_respects _ _ e)) (hmresp x y e))
  have hnS : Q.Lt (-(mq (Pmd N0 (J + 1) + 1))) 0 := by
    unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega
  have hsp := intI_split hkk hkresp (negmq_abs_le' hSM) (zero_abs_le M) (mq_abs_le' hSM) hnS (mq_lt (Nat.succ_pos _))
  have hng := intI_negside hkk hkresp hSM
  have en : ∀ u : R, R.Eqv (R.ofQ 0 + -u) (-u) := fun u => RE.eqv [u] (e1 := .add (.const 0) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun _ => by simp only [RE.ev]; qeqA
  -- the negative half
  have hkn := uci_refl0 hkk
  have hkmn := uci_sqB (uci_mulB hKn hmn)
  have hkmp := uci_sqB (uci_mulB hKp hmp)
  have Dn := dyad_k (k := fun u => kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS (R.ofQ 0 + -u))
    (K := Kmol A hy0 hcos (-yq) (cMol β) (fun a b => θab a b) N)
    (m := fun u => mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))
    hkn hkmn
    (fun x y e => mulconj_resp (mul_respects (Kmol_resp A hy0 hcos (-yq) _ _ N e)
      (hmresp _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects e)))))
    (uci_sqB hKn) (fun e => uci_mulB (rexp_uci' (-(hqe e)) h1K) (uci_sqB hKn))
    (fun e x y h => mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) h)))
      (mulconj_resp (Kmol_resp A hy0 hcos (-yq) _ _ N h)))
    h1K N0 J S0 hS0 hS0K hSM (fun u _ _ => mh_le_h _ hbS _)
    (fun u h1 h2 => by
      have h0 : R.Le (R.ofQ 0) u := R.le_trans (mq_nn _) h1
      have hu : R.Le (R.abs u) (R.ofQ (mq (Pmd N0 (J + 1) + 1))) := R.le_of_eqv_of_le (R.abs_of_nonneg h0) h2
      have hw : R.Le (R.abs (R.ofQ 0 + -u)) (R.ofQ (mq (Pmd N0 (J + 1) + 1))) :=
        R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (en u)) (R.abs_neg_eqv u)) hu
      refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (R.eqv_trans (R.abs_respects (R.eqv_trans (clM_id (clM_abs _ _))
        (R.eqv_trans (clM_id hw) (en u)))) (R.abs_neg_eqv u))) (R.eqv_refl _)) (mh_le_x _ hS1 hbS _))
    Tn hTn (fun q h0q hqS => kmol_neg_pt A hy0 hcos hy hm hA hy1 yq hyq' β N _ hq hbS hθ hSA (R.ofQ_le h0q) (R.ofQ_le hqS))
  -- the positive half
  have Dp := dyad_k (k := kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS)
    (K := Kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N)
    (m := fun u => mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u))
    hkk hkmp
    (fun x y e => mulconj_resp (mul_respects (Kmol_resp A hy0 hcos yq _ _ N e) (hmresp _ _ e)))
    (uci_sqB hKp) (fun e => uci_mulB (rexp_uci' (-(hqe e)) h1K) (uci_sqB hKp))
    (fun e x y h => mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) h)))
      (mulconj_resp (Kmol_resp A hy0 hcos yq _ _ N h)))
    h1K N0 J S0 hS0 hS0K hSM (fun u _ _ => mh_le_h _ hbS _)
    (fun u h1 h2 => by
      have h0 : R.Le (R.ofQ 0) u := R.le_trans (mq_nn _) h1
      have hu : R.Le (R.abs u) (R.ofQ (mq (Pmd N0 (J + 1) + 1))) := R.le_of_eqv_of_le (R.abs_of_nonneg h0) h2
      refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (R.abs_respects (R.eqv_trans (clM_id (clM_abs _ _))
        (clM_id hu)))) (R.eqv_refl _)) (mh_le_x _ hS1 hbS _))
    Tp hTp (fun q h0q hqS => kmol_pos_pt A hy0 hcos yq _ _ N _ hq hbS (R.ofQ_le (Q.le_trans (by
      unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; omega) h0q)) (R.ofQ_le hqS))
  exact R.le_of_eqv_of_le hsp.1 (R.add_le_add (R.le_of_eqv_of_le hng.1 Dn) Dp)

end Ds

end Cx

end TDLean.Constructive

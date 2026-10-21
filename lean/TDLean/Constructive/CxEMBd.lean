/-
  TDLean.Constructive.CxEMBd -- **`ζ_E` is polynomially bounded** on `Re s ≥ −3 + 1/(j+1)`.

  Each power `(n+1)^{−u}` with `Re u ≥ −4` is at most `2 (n+1)⁴` (`Cx.npow_poly4`); the head, the boundary terms
  and the dominated tail of `Cx.zetaE` give **`‖ζ_E(s)‖ ≤ B(S, k, j, N₀)`**, polynomial in all four (`Cx.zetaE_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMAgree

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖(n+1)^{−u}‖ ≤ 2 (n+1)⁴`** for `Re u ≥ −4`. -/
theorem npow_poly4 {u : Cx} (hu : R.Le (-(R.ofQ (mq 4))) u.re) (n : Nat) :
    R.Le (norm (npow u n)) (R.ofQ (mq 2) * R.ofQ (mq ((n + 1) ^ 4))) := by
  have hL := R.lnat_nonneg n
  have h1 : R.Le (-u.re) (R.ofQ (mq 4)) :=
    R.le_trans (R.neg_le_neg hu) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.neg (.const (mq 4)))) (e2 := .const (mq 4))
      fun v => by first | qr2 | qrh2 | qringc))
  have h2 : R.Le (-(u.re * R.lnat n)) (R.ofQ (mq 4) * R.lnat n) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u.re, R.lnat n] (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .mul (.neg (.var 0)) (.var 1)) fun v => by qringc)) (R.mul_le_mul_nonneg h1 hL)
  exact R.le_trans (norm_npow_le u n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono h2) (R.le_of_eqv (R.exp_mul_lnat n 4))))

theorem npow_poly4' {u : Cx} (hu : R.Le (-(R.ofQ (mq 4))) u.re) {n N : Nat} (hn : n ≤ N) :
    R.Le (norm (npow u n)) (R.ofQ (mq 2) * R.ofQ (mq ((N + 1) ^ 4))) :=
  R.le_trans (npow_poly4 hu n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (mqle (Nat.pow_le_pow_left (by omega) 4)))

/-- The bound of `ζ_E`. -/
abbrev zEB (S k j N0 : Nat) : Nat :=
  (N0 + 1) * (2 * (N0 + 1) ^ 4) + 2 * (N0 + 2) ^ 4 * (2 * (k + 1)) + 2 * (N0 + 2) ^ 4 + S * (2 * (N0 + 2) ^ 4) +
    (emK S k * (j + 2) + 2)

/-- **`ζ_E` is polynomially bounded.** -/
theorem zetaE_bd {S k j N0 : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1))))
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) (s.re + R.ofQ (mq 4))) (hN0 : S ≤ N0) :
    R.Le (norm (zetaE N0 s ⟨k, hk⟩ (emtail_dbound hS hk (by omega) hσ))) (R.ofQ (mq (zEB S k j N0))) := by
  have h3 : R.Le (-(R.ofQ (mq 3))) s.re := by
    refine R.le_trans ?_ (R.le_trans (R.add_le_add hσ (R.le_refl (-(R.ofQ (mq 4))))) (R.le_of_eqv (RE.eqv [s.re]
      (e1 := .add (.add (.var 0) (.const (mq 4))) (.neg (.const (mq 4)))) (e2 := .var 0) fun v => by qringc)))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq 3))) (e2 := .add (.add (.const 1) (.const 0)) (.neg (.const (mq 4))))
      fun v => by qrh2)) (R.add_le_add (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg j))) (R.le_refl _))
  have hs4 : R.Le (-(R.ofQ (mq 4))) s.re :=
    R.le_trans (R.ofQ_le (show Q.Le (-(mq 4)) (-(mq 3)) by unfold Q.Le mq ofInt; decide)) h3
  have hsm : R.Le (-(R.ofQ (mq 4))) (s + -ofR (R.ofQ 1)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq 4))) (e2 := .add (.neg (.const (mq 3))) (.neg (.const 1)))
      fun v => by qrh2)) (R.add_le_add h3 (R.le_refl _))
  have hsp : R.Le (-(R.ofQ (mq 4))) (s + ofR (R.ofQ 1)).re := R.le_trans hs4 (le_add_nn (R.ofQ_le (by unfold Q.Le; decide)))
  have t1 : R.Le (norm (zsum s N0)) (R.ofQ (mq (N0 + 1)) * (R.ofQ (mq 2) * R.ofQ (mq ((N0 + 1) ^ 4)))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (dsum_npow s N0))) (dsum_norm_const N0 fun n hn => npow_poly4' hs4 hn)
  have t2 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (N0 + 1) * inv (s + -ofR (R.ofQ 1)) ⟨k, hk⟩))
      ((R.ofQ (mq 2) * R.ofQ (mq ((N0 + 1 + 1) ^ 4))) * R.ofQ (mq (2 * (k + 1)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (npow_poly4' hsm (Nat.le_refl _)) (inv_bdK ⟨k, hk⟩ rfl)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have t3 : R.Le (norm (ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1))) (R.ofQ (mq 1) * (R.ofQ (mq 2) * R.ofQ (mq ((N0 + 1 + 1) ^ 4)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (npow_poly4' hs4 (Nat.le_refl _))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have t4 : R.Le (norm ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1)))
      ((R.ofQ (mq S) * R.ofQ (mq 1)) * (R.ofQ (mq 2) * R.ofQ (mq ((N0 + 1 + 1) ^ 4)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hS
      (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (npow_poly4' hsp (Nat.le_refl _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have t5 := dLim_bd (emtail_dbound hS hk (N0 := N0) (by omega) hσ)
  unfold zetaE
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add t1 t2)) t3)) t4)) t5) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.add (.add (.mul (.const (mq (N0 + 1))) (.mul (.const (mq 2)) (.const (mq ((N0 + 1) ^ 4)))))
      (.mul (.mul (.const (mq 2)) (.const (mq ((N0 + 1 + 1) ^ 4)))) (.const (mq (2 * (k + 1))))))
      (.mul (.const (mq 1)) (.mul (.const (mq 2)) (.const (mq ((N0 + 1 + 1) ^ 4))))))
      (.mul (.mul (.const (mq S)) (.const (mq 1))) (.mul (.const (mq 2)) (.const (mq ((N0 + 1 + 1) ^ 4))))))
      (.const (mq (emK S k * (j + 2) + 2))))
    (e2 := .const (mq (zEB S k j N0))) fun v => by
      unfold zEB; generalize (N0 + 1) ^ 4 = A; generalize (N0 + 1 + 1) ^ 4 = B; generalize emK S k = K; qringc

end Cx

end TDLean.Constructive

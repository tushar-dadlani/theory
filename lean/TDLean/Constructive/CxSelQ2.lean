/-
  TDLean.Constructive.CxSelQ2 -- **H2b (Selberg): the mean square `Q₂ᴷ` in closed form** (W704).

  `Q2K_inst` (W562) bounds `Q₂ᴷ` by `q2K = 2e((e+1)U + V)` with `U = thU`, `V = thV` explicit sums. With the
  polynomial bounds of W701 they become closed: for `ℓ_c ≥ −log(C₀+1)` (so `e^{−ℓ_c/2} ≤ √(C₀+1)`),
  `|S(0)| ≤ S_b` and the pair exponents `≤ 0`,
  `U ≤ 2(321·√(C₀+1)·S_b + (1 + 4(4S+8))(N+1)⁵)` (`thU_le`); once `N₁` is large enough,
  `B_k ≤ (N+1)³ + (N+1)²` (`BkE_le`) and every pair error `EPP ≤ 2 + (N+1)⁴(8+8S₀)·12(1+log(N₁+1))² + (4S+8)K_pf`
  (`EPP_le`), hence `V ≤ 2B²S₀ + 2(N+1)⁵·E` (`thV_le`) and `q2K ≤ q2B` (`q2K_le`). Only `√(C₀+1) ≍ √T` grows with the
  height; everything else is a power of `N` times powers of `log N₁`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelLow
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

namespace Cx

/-- `a·(a·(a·(a·a))) = a⁵` in `R`. -/
theorem nest5 (a : Nat) : R.Eqv (R.ofQ (mq a) * (R.ofQ (mq a) * (R.ofQ (mq a) * (R.ofQ (mq a) * R.ofQ (mq a)))))
    (R.ofQ (mq (a ^ 5))) := by
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (mq_mulR a a)))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (mq_mulR a (a * a)))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (mq_mulR a (a * (a * a)))) ?_
  refine R.eqv_trans (mq_mulR a (a * (a * (a * a)))) ?_
  exact R.ofQ_eqv (by rw [show a * (a * (a * (a * a))) = a ^ 5 by iring]; exact Q.eqv_refl _)

/-- `e^{−ℓ/2} ≤ √(C₀+1)` for `ℓ ≥ −log(C₀+1)`. -/
theorem selExpHalf_le {ℓc : R} {C0 : Nat} (hℓ : R.Le (-R.lnat C0) ℓc) :
    R.Le (R.exp (-(R.ofQ (invSucc 1) * ℓc))) (R.rpowNeg (-R.ofQ (invSucc 1)) C0) := by
  refine R.exp_mono (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hℓ)) (R.le_of_eqv ?_))
  exact RE.eqv [R.lnat C0] (e1 := .neg (.mul (.const (invSucc 1)) (.neg (.var 0))))
    (e2 := .neg (.mul (.neg (.const (invSucc 1))) (.var 0))) fun v => by qringc

/-- **`U ≤ 2(√(C₀+1)·S_b + (N+1)⁵ + √(C₀+1)·S_b·320 + 4(4S+8)(N+1)⁵)`.** -/
theorem thU_le {Bk ℓc Sb : R} {η : Q} (hη : Q.Le 0 η) {N S C0 : Nat} (hℓ : R.Le (-R.lnat C0) ℓc)
    (hS : R.Le (R.abs (Seps 0 η N)) Sb)
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0)) :
    R.Le (thU Bk ℓc η N S Sb)
      (R.ofQ (mq 2) * (R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb + R.ofQ (mq ((N + 1) ^ 5)) +
        R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb * R.ofQ (mq 320) + R.ofQ (mq (4 * (4 * S + 8))) * R.ofQ (mq ((N + 1) ^ 5)))) := by
  have he := selExpHalf_le hℓ
  have hr0 : R.Le (R.ofQ 0) (R.rpowNeg (-R.ofQ (invSucc 1)) C0) := R.exp_nonneg _
  have hSb : R.Le (R.ofQ 0) Sb := R.le_trans (R.abs_nonneg _) hS
  have t1 := rmul_le2 he hS hr0 (R.abs_nonneg _)
  have t2 := R.le_trans (wQ_esum_le hη N ℓc hℓ0) (R.le_of_eqv (nest5 (N + 1)))
  have t3 : R.Le (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * Sb * R.ofQ (mq 320))
      (R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb * R.ofQ (mq 320)) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_nonneg he hSb) (R.ofQ_le (ofInt_nonneg _))
  have t4 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (4 * (4 * S + 8))))
    (R.le_trans (wQ_sum_le hη N) (R.le_of_eqv (nest5 (N + 1))))
  exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.add_le_add (R.add_le_add (R.add_le_add t1 t2) t3) t4)

/-- `¼θ ≤ log(N+1)` for `|θ| ≤ 2log(N+1)`. -/
theorem selQuarter_le {θ ℓ : R} (hℓ : R.Le (R.ofQ 0) ℓ) (h : R.Le (R.abs θ) (ℓ + ℓ)) : R.Le (R.ofQ (invSucc 3) * θ) ℓ := by
  have a := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) (R.le_trans (R.le_abs_self' θ) h)
  have e1 : R.Eqv (R.ofQ (invSucc 3) * (ℓ + ℓ)) (R.ofQ (invSucc 1) * ℓ + R.ofQ 0) :=
    RE.eqv [ℓ] (e1 := .mul (.const (invSucc 3)) (.add (.var 0) (.var 0)))
      (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.const 0)) fun v => by qrpr
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * ℓ) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hℓ
  have e2 : R.Eqv (R.ofQ (invSucc 1) * ℓ + R.ofQ (invSucc 1) * ℓ) ℓ :=
    RE.eqv [ℓ] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .var 0) fun v => by qrpr
  exact R.le_trans a (R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add (R.le_refl _) h0) (R.le_of_eqv e2)))

/-- **`B_k ≤ (N+1)³ + (N+1)²`** once `2e^{(S₀+R_b)/4}(b_K+1) ≤ N₁+1`. -/
theorem BkE_le {A C0 : Nat} {η : Q} (hη : Q.Le 0 η) {N N1 S0 Rb : Nat}
    (hN1 : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * R.ofQ (mq (S0 + Rb))) * R.ofQ (mq (bK A C0 + 1)))
      (R.ofQ (mq (N1 + 1)))) :
    R.Le (BkE A C0 η N N1 S0 Rb) (R.ofQ (mq ((N + 1) * ((N + 1) * (N + 1)))) + R.ofQ (mq ((N + 1) * (N + 1)))) := by
  have h1c : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (cMol (betaM η N) a b) * R.exp (R.ofQ (invSucc 3) * θab a b))
      (R.ofQ (mq (N + 1))) := fun a b ha hb => by
    have e1 : R.Le (R.exp (R.ofQ (invSucc 3) * θab a b)) (R.ofQ (mq (N + 1))) :=
      R.le_trans (R.exp_mono (selQuarter_le (R.lnat_nonneg N) (θab_abs_le ha hb))) (R.le_of_eqv (R.exp_lnat N))
    refine R.le_trans (rmul_le2 (cMol_betaM_bd hη N a b) e1 (R.ofQ_le (ofInt_nonneg 1)) (R.exp_nonneg _)) (R.le_of_eqv ?_)
    exact R.eqv_trans (R.mul_respects (R.ofQ_eqv (by decide : Q.Eqv (mq 1) 1)) (R.eqv_refl _))
      (RE.eqv [R.ofQ (mq (N + 1))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)
  have s1 := R.le_trans (sum2_le_const h1c) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (mq_mulR _ _))
    (mq_mulR _ _)))
  -- the second term
  iset K' := R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * R.ofQ (mq (S0 + Rb))) with hK'
  have hK0 : R.Le (R.ofQ 0) K' := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)
  have h2c : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (cMol (betaM η N) a b) * K') (R.ofQ (mq 1) * K') := fun a b _ _ =>
    R.mul_le_mul_nonneg (cMol_betaM_bd hη N a b) hK0
  have s2 := sum2_le_const h2c
  have hZ : R.Le (K' * (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1))) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [K', R.ofQ (mq (bK A C0 + 1)), R.ofQ (invSucc N1)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc))
      (R.le_trans (R.mul_le_mul_nonneg hN1 (R.ofQ_le (invSucc_nonneg N1))) (R.le_of_eqv ?_))
    exact R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
  have hZ0 : R.Le (R.ofQ 0) (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))
  have s2' := R.mul_le_mul_nonneg s2 hZ0
  have hNN : R.Le (R.ofQ 0) (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have eA : R.Eqv (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq 1) * K')) *
      (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1)))
      (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1)) * (K' * (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1)))) :=
    RE.eqv [R.ofQ (mq (N + 1)), K', R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1)]
      (e1 := .mul (.mul (.var 0) (.mul (.var 0) (.mul (.const (mq 1)) (.var 1)))) (.var 2))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qringc
  have eB : R.Eqv (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1)) * R.ofQ 1) (R.ofQ (mq ((N + 1) * (N + 1)))) :=
    R.eqv_trans (rmul_one _) (mq_mulR _ _)
  exact R.add_le_add s1 (R.le_trans s2' (R.le_trans (R.le_of_eqv eA) (R.le_trans (R.mul_le_mul_left' hNN hZ) (R.le_of_eqv eB))))

/-- `R_p ≥ (N₁+1)/(N+1)²` for indices `≤ N`. -/
theorem RpP_ge {N N1 a b a' b' : Nat} (ha : a ≤ N) (hb : b ≤ N) (ha' : a' ≤ N) (hb' : b' ≤ N) :
    (N1 + 1) / ((N + 1) * (N + 1)) ≤ RpP a b a' b' N1 := by
  have hA : ApP a b' ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hB : BpP a' b ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hA0 : 0 < ApP a b' := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hg0 : 0 < Nat.gcd (ApP a b') (BpP a' b) := Nat.gcd_pos_of_pos_left _ hA0
  have hA1 : 0 < A1P a b a' b' := Nat.div_pos (Nat.gcd_le_left _ hA0) hg0
  have hB0 : 0 < BpP a' b := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hB1 : 0 < B1P a b a' b' := Nat.div_pos (Nat.gcd_le_right _ hB0) hg0
  have hA2 : A1P a b a' b' ≤ (N + 1) * (N + 1) := Nat.le_trans (Nat.div_le_self _ _) hA
  have hB2 : B1P a b a' b' ≤ (N + 1) * (N + 1) := Nat.le_trans (Nat.div_le_self _ _) hB
  exact Nat.le_min.mpr ⟨Nat.div_le_div_left hA2 hA1, Nat.div_le_div_left hB2 hB1⟩

/-- **The pair error**: `EPP ≤ 2 + (N+1)⁴(8+8S₀)·12(1+log(N₁+1))² + (4S+8)K_pf` once `e^{2R_b}S₀ ≤ W`,
  `W = (N₁+1)/(N+1)² ≥ 1`. -/
theorem EPP_le {e S0 S Rb N N1 a b a' b' : Nat} (ha : a ≤ N) (hb : b ≤ N) (ha' : a' ≤ N) (hb' : b' ≤ N)
    (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    (hW : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (Q.abs (mq S0 - mq 0))) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1)))))) :
    R.Le (EPP e S0 S Rb N1 a b a' b')
      ((R.ofQ 1 + R.ofQ 1) + R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) *
        R.ofQ (Q.abs (mq S0 - mq 0))) * (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))) +
        R.ofQ (mq ((4 * S + 8) * Kpf e))) := by
  iset W := (N1 + 1) / ((N + 1) * (N + 1)) with hWd
  have hR := RpP_ge (N1 := N1) ha hb ha' hb'
  have hinv : Q.Le (invSucc (RpP a b a' b' N1 - 1)) (invSucc (W - 1)) := invSucc_anti (by omega)
  have hX0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq (2 * Rb)))) := R.exp_nonneg _
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (Q.abs (mq S0 - mq 0))) := R.ofQ_le (Q.abs_nonneg _)
  have t1 : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0)))
      (R.ofQ 1) := by
    have e1 : R.Eqv (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (W - 1)) * R.ofQ (Q.abs (mq S0 - mq 0)))
        (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (Q.abs (mq S0 - mq 0)) * R.ofQ (invSucc (W - 1))) :=
      RE.eqv [R.exp (R.ofQ (mq (2 * Rb))), R.ofQ (invSucc (W - 1)), R.ofQ (Q.abs (mq S0 - mq 0))]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by qringc
    have e2 : R.Eqv (R.ofQ (mq W) * R.ofQ (invSucc (W - 1))) (R.ofQ 1) :=
      R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by
        have hW' : W = (W - 1) + 1 := by omega
        rw [hW']; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' hX0 (R.ofQ_le hinv)) hS0) ?_
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_nonneg hW (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv e2))
  have hbb : (b + 1) * (b' + 1) * ((b + 1) * (b' + 1)) ≤ (N + 1) * (N + 1) * ((N + 1) * (N + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  have hrest : R.Le (R.ofQ 0) ((R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (mq S0 - mq 0))) *
      (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) :=
    R.mul_nonneg (R.add_nn (R.ofQ_le (ofInt_nonneg 8)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8)) hS0))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 12)) (R.mul_nonneg hL0 hL0))
  have t2 := R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hbb))) hrest
  refine R.add_le_add (R.add_le_add (R.add_le_add t1 t1) (R.le_trans (R.le_of_eqv ?_) (R.le_trans t2 (R.le_of_eqv ?_))))
    (R.le_refl _)
  · exact RE.eqv [R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))), R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (mq S0 - mq 0)),
      R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc
  · exact RE.eqv [R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))), R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (mq S0 - mq 0)),
      R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc

/-- The closed bound of one pair error. -/
abbrev eppB (e S0 S N N1 : Nat) : R :=
  (R.ofQ 1 + R.ofQ 1) + R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) *
    R.ofQ (Q.abs (mq S0 - mq 0))) * (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))) +
    R.ofQ (mq ((4 * S + 8) * Kpf e))

theorem eppB_nonneg (e S0 S N N1 : Nat) : R.Le (R.ofQ 0) (eppB e S0 S N N1) := by
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (Q.abs (mq S0 - mq 0))) := R.ofQ_le (Q.abs_nonneg _)
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  refine R.add_nn (R.add_nn (R.add_nn (R.ofQ_le (by decide)) (R.ofQ_le (by decide))) ?_) (R.ofQ_le (ofInt_nonneg _))
  exact R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nn (R.ofQ_le (ofInt_nonneg 8))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8)) hS0))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 12)) (R.mul_nonneg hL0 hL0))

/-- The closed bound of `U`. -/
abbrev thUB (C0 N S : Nat) (Sb : R) : R :=
  R.ofQ (mq 2) * (R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb + R.ofQ (mq ((N + 1) ^ 5)) +
    R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb * R.ofQ (mq 320) + R.ofQ (mq (4 * (4 * S + 8))) * R.ofQ (mq ((N + 1) ^ 5)))

/-- The closed bound of `V`. -/
abbrev thVB (Bb : R) (N N1 S0 S : Nat) : R :=
  R.ofQ (mq 2) * (Bb * Bb * R.ofQ (Q.abs (mq S0 - mq 0))) + R.ofQ (mq 2) * (R.ofQ (mq ((N + 1) ^ 5)) * eppB 0 S0 S N N1)

/-- **`V ≤ 2B²S₀ + 2(N+1)⁵·E`.** -/
theorem thV_le {Bk Bb : R} {η : Q} (hη : Q.Le 0 η) {N N1 S0 S Rb : Nat} (hBk0 : R.Le (R.ofQ 0) Bk) (hBk : R.Le Bk Bb)
    (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    (hW : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (Q.abs (mq S0 - mq 0))) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1)))))) :
    R.Le (thV Bk η N N1 S0 S Rb) (thVB Bb N N1 S0 S) := by
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (Q.abs (mq S0 - mq 0))) := R.ofQ_le (Q.abs_nonneg _)
  have t1 : R.Le (Bk * Bk * R.ofQ (Q.abs (mq S0 - mq 0))) (Bb * Bb * R.ofQ (Q.abs (mq S0 - mq 0))) :=
    R.mul_le_mul_nonneg (rmul_le2 hBk hBk (R.le_trans hBk0 hBk) hBk0) hS0
  have hE0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (wQ η N a b a' b') * EPP 0 S0 S Rb N1 a b a' b')
      (R.ofQ (mq (N + 1)) * eppB 0 S0 S N N1) := fun a b a' b' ha hb ha' hb' => by
    have h : R.Le (EPP 0 S0 S Rb N1 a b a' b') (eppB 0 S0 S N N1) := EPP_le (e := 0) ha hb ha' hb' hW1 hW
    have hw : R.Le (R.abs (wQ η N a b a' b')) (R.ofQ (mq (N + 1))) := wQ_abs_le hη ha hb ha' hb'
    exact R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) h) (R.mul_le_mul_nonneg hw (eppB_nonneg 0 S0 S N N1))
  have t2 := sum4_le_const hE0
  have e5 : R.Eqv (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) *
      (R.ofQ (mq (N + 1)) * eppB 0 S0 S N N1)))))
      (R.ofQ (mq ((N + 1) ^ 5)) * eppB 0 S0 S N N1) := by
    refine R.eqv_trans ?_ (R.mul_respects (nest5 (N + 1)) (R.eqv_refl _))
    exact RE.eqv [R.ofQ (mq (N + 1)), eppB 0 S0 S N N1]
      (e1 := .mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 1))))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0))))) (.var 1)) fun v => by qringc
  have u1 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) t1
  have u2 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans t2 (R.le_of_eqv e5))
  have u := R.add_le_add u1 u2
  exact u

/-- The closed bound of `Q₂ᴷ`. -/
abbrev q2B (e C0 N N1 S0 L : Nat) (Bb Sb : R) : R :=
  R.ofQ (mq 2) * (R.ofQ (mq eN1) * (R.ofQ (mq (e + 1)) * thUB C0 N (4 * (L + 1)) Sb + thVB Bb N N1 S0 (4 * (L + 1))))

/-- **`Q₂ᴷ`'s bound in closed form**: `q2K ≤ q2B`. -/
theorem q2K_le {e : Nat} {Bk ℓc Sb Bb : R} {η : Q} (hη : Q.Le 0 η) {N N1 S0 L Rb C0 : Nat}
    (hℓ : R.Le (-R.lnat C0) ℓc) (hS : R.Le (R.abs (Seps 0 η N)) Sb)
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hBk0 : R.Le (R.ofQ 0) Bk) (hBk : R.Le Bk Bb) (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    (hW : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (Q.abs (mq S0 - mq 0))) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1)))))) :
    R.Le (q2K e Bk ℓc η N N1 S0 L Rb Sb) (q2B e C0 N N1 S0 L Bb Sb) :=
  R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (thU_le hη hℓ hS hℓ0)) (thV_le hη hBk0 hBk hW1 hW)))

end Cx

end TDLean.Constructive

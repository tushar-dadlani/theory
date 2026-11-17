/-
  TDLean.PureReal.PRamPrimeErr -- **H474: the error of the graph prime number theorem in closed form, with no axioms
  at all** (move 9 of `docs/rh_status.md`; complements `PRamPrime`).

  **`Ram.errN_le`**: for `n ≥ 1`, `q ≥ 1`, `r ≥ 0`, with `k = m + 2`,
  `err(k) ≤ (1 + r·k)·(n − 1)·2(k+1)·q^{⌈k/2⌉}`; with `r = q − 1` this is
  `err(k) ≤ 2(n−1)(k+1)(1 + (q−1)k)·q^{⌈k/2⌉} = O(n·k²·q^{k/2+1})`.

  Guards: `TDLean/Audit/PureRealWave574.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamPrime

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

theorem hc_succ : ∀ k, hc k ≤ hc (k + 1)
  | 0 => Nat.zero_le _
  | 1 => Nat.le_refl _
  | k + 2 => Nat.succ_le_succ (hc_succ k)

theorem hc_mono {j k : Nat} (h : j ≤ k) : hc j ≤ hc k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (hc_succ _)

theorem qp_le {c : Q} (hc : Q.Le 1 c) {a b : Nat} (h : a ≤ b) : Q.Le (qp c a) (qp c b) := by
  induction h with
  | refl => exact Q.le_refl _
  | step _ ih =>
    have h0 : Q.Le 0 c := Q.le_trans (by decide) hc
    exact Q.le_trans ih (Q.le_of_eqv_of_le (Q.mul_one _) (Q.mul_le_mul (qp_nonneg h0 _) (Q.le_refl _) (by decide) hc))

theorem zq_le_nat {a b : Nat} (h : a ≤ b) : Q.Le (zq (Z.ofNat a)) (zq (Z.ofNat b)) :=
  Q.ofZ_le (show a + 0 ≤ b + 0 by rw [Nat.add_zero, Nat.add_zero]; exact h)

/-- Every term of the error is at most the last one. -/
theorem eN_le {nn qq : Q} (hn : Q.Le 1 nn) (hq : Q.Le 1 qq) (m : Nat) : ∀ j, j ≤ m + 2 →
    Q.Le (eN nn qq j) ((nn - 1) * (zq (Z.ofNat (m + 3)) * qp qq (hc (m + 2)) + zq (Z.ofNat (m + 3)) * qp qq (hc (m + 2))))
  | 0, _ => bnonneg
  | 1, _ => bnonneg
  | i + 2, hi => by
    have hi' : i ≤ m := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi)
    have hT : Q.Le (zq (Z.ofNat (i + 3))) (zq (Z.ofNat (m + 3))) := zq_le_nat (Nat.add_le_add_right hi' 3)
    have hP : Q.Le (qp qq (hc (i + 2))) (qp qq (hc (m + 2))) := qp_le hq (hc_mono hi)
    have hq0 : Q.Le 0 qq := Q.le_trans (by decide) hq
    have hTP := Q.mul_le_mul (Q.ofNat_nonneg _) hT (qp_nonneg hq0 _) hP
    exact Q.mul_le_mul (n1 hn) (Q.le_refl _) (Q.add_nonneg (q_mul_nonneg (Q.ofNat_nonneg _) (qp_nonneg hq0 _))
      (q_mul_nonneg (Q.ofNat_nonneg _) (qp_nonneg hq0 _))) (Q.add_le_add hTP hTP)
where
  n1 {nn : Q} (hn : Q.Le 1 nn) : Q.Le 0 (nn - 1) := q_le_of_sub_nonneg_rev hn
  q_le_of_sub_nonneg_rev {a b : Q} (h : Q.Le a b) : Q.Le 0 (b - a) := by
    have := Q.add_le_add h (Q.le_refl (-a))
    exact Q.le_of_eqv_of_le (by generalize a = A; pring) (Q.le_of_le_of_eqv this (by generalize a = A; generalize b = B; pring))
  bnonneg : Q.Le 0 ((nn - 1) * (zq (Z.ofNat (m + 3)) * qp qq (hc (m + 2)) + zq (Z.ofNat (m + 3)) * qp qq (hc (m + 2)))) :=
    q_mul_nonneg (n1 hn) (Q.add_nonneg (q_mul_nonneg (Q.ofNat_nonneg _) (qp_nonneg (Q.le_trans (by decide) hq) _))
      (q_mul_nonneg (Q.ofNat_nonneg _) (qp_nonneg (Q.le_trans (by decide) hq) _)))

theorem cts_le {f : Nat → Q} {B : Q} (hB : Q.Le 0 B) {M : Nat} (hf : ∀ j, j ≤ M → Q.Le (f j) B) :
    ∀ k, k ≤ M → Q.Le (cts f k) (zq (Z.ofNat k) * B)
  | 0, _ => Q.le_of_eqv' (by generalize B = B0; pring)
  | 1, _ => q_mul_nonneg (Q.ofNat_nonneg 1) hB
  | 2, _ => q_mul_nonneg (Q.ofNat_nonneg 2) hB
  | k + 3, hk => by
    have h1 := hf (k + 1) (Nat.le_trans (Nat.le_add_right (k + 1) 2) hk)
    have ih := cts_le hB hf (k + 1) (Nat.le_trans (Nat.le_add_right (k + 1) 2) hk)
    show Q.Le (f (k + 1) + cts f (k + 1)) _
    refine Q.le_trans (Q.add_le_add h1 ih) ?_
    have e1 := zq_succ (k + 1)
    have e2 := zq_succ (k + 2)
    refine q_le_of_sub_nonneg (Q.le_of_le_of_eqv hB ?_)
    refine Q.eqv_trans' ?_ (Q.sub_respects (Q.mul_respects (Q.eqv_symm' e2) (Q.eqv_refl' B)) (Q.eqv_refl' _))
    refine Q.eqv_trans' ?_ (Q.sub_respects (Q.mul_respects (Q.add_respects (Q.eqv_symm' e1) (Q.eqv_refl' 1)) (Q.eqv_refl' B)) (Q.eqv_refl' _))
    generalize zq (Z.ofNat (k + 1)) = K0; generalize B = B0; pring

/-- **The error in closed form**: `err(m+2) ≤ (1 + r(m+2))·(n−1)·2(m+3)·q^{⌈(m+2)/2⌉}`. -/
theorem errN_le {nn qq r : Q} (hn : Q.Le 1 nn) (hq : Q.Le 1 qq) (hr : Q.Le 0 r) (m : Nat) :
    Q.Le (errN nn qq r m) ((1 + r * zq (Z.ofNat (m + 2))) *
      ((nn - 1) * (zq (Z.ofNat (m + 3)) * qp qq (hc (m + 2)) + zq (Z.ofNat (m + 3)) * qp qq (hc (m + 2))))) := by
  have hB := eN_le.bnonneg hn hq m
  have h1 := eN_le hn hq m (m + 2) (Nat.le_refl _)
  have h2 := cts_le hB (eN_le hn hq m) (m + 2) (Nat.le_refl _)
  generalize ((nn - 1) * (zq (Z.ofNat (m + 3)) * qp qq (hc (m + 2)) + zq (Z.ofNat (m + 3)) * qp qq (hc (m + 2)))) = B at hB h1 h2 ⊢
  unfold errN
  refine Q.le_trans (Q.add_le_add h1 (mulL hr h2)) (Q.le_of_eqv' ?_)
  generalize zq (Z.ofNat (m + 2)) = K0; generalize r = R0; generalize B = B0; pring
where
  mulL {D a b : Q} (hD : Q.Le 0 D) (h : Q.Le a b) : Q.Le (D * a) (D * b) :=
    q_le_of_sub_nonneg (Q.le_of_le_of_eqv (q_mul_nonneg hD (eN_le.q_le_of_sub_nonneg_rev h))
      (by generalize D = D0; generalize a = A0; generalize b = B0; pring))

end Ram

end TDLean.PureReal

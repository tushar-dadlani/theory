/-
  TDLean.Constructive.CxZFChoice -- **W296a: the precision conditions from integer inequalities**.

  Each rational condition of `Cx.zf_core` (exclusion `hX`, Cauchy scale `hK`, comparison `hC`) follows from
  one inequality between natural numbers in the precision `A`, the line parameter `M` and the degree `D`
  (`Cx.condX`, `Cx.condK1`, `Cx.condK2`, `Cx.condC1`, `Cx.condC2`): every term is `k/(n+1)` and products
  are `1/((a+1)(b+1))` (`Cx.inv_mul_eqv`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFCore
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem kprod_succ (a b : Nat) : kprod a b + 1 = (a + 1) * (b + 1) := by unfold kprod; iring

theorem invSucc_lt_succ (m : Nat) : Q.Lt (invSucc (m + 1)) (invSucc m) := by
  unfold Q.Lt invSucc; simp only; push_cast; omega

/-- `mq k · 1/(p+1)`, the normal form. -/
theorem mqi_eqv_sq (k a : Nat) :
    Q.Eqv ((mq k * invSucc a) * (mq k * invSucc a)) (mq (k * k) * invSucc (kprod a a)) := by
  unfold Q.Eqv mq ofInt invSucc kprod; simp only [mul_num, mul_den]; push_cast; iring

theorem two_e (a : Nat) : Q.Eqv (invSucc a + invSucc a) (mq 2 * invSucc a) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **The exclusion condition**: `16((X+1)² + 1) ≤ A²` gives `4(2/A)² < 1/(X+1)²`. -/
theorem condX {A X : Nat} (hA : 1 ≤ A) (h : 16 * ((X + 1) * (X + 1) + 1) ≤ A * A) :
    Q.Lt (mq 4 * ((invSucc (A - 1) + invSucc (A - 1)) * (invSucc (A - 1) + invSucc (A - 1)))) (invSucc X * invSucc X) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  rw [show a + 1 - 1 = a by omega]
  have e1 : Q.Eqv (mq 4 * ((invSucc a + invSucc a) * (invSucc a + invSucc a))) (mq 16 * invSucc (kprod a a)) := by
    unfold Q.Eqv mq ofInt invSucc kprod; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  have h1 : Q.Le (mq 16 * invSucc (kprod a a)) (invSucc (kprod X X + 1)) := by
    refine ofInt_mul_invSucc_le ?_
    have e1 := kprod_succ a a; have e2 := kprod_succ X X
    generalize (a + 1) * (a + 1) = P at *; generalize (X + 1) * (X + 1) = P' at *
    omega
  exact Q.lt_of_le_of_lt (Q.le_trans (Q.le_of_eqv e1) h1) (Q.lt_of_lt_of_le (invSucc_lt_succ _)
    (Q.le_of_eqv (Q.eqv_symm (inv_mul_eqv X X))))

theorem invSucc0_mq1 : Q.Eqv (invSucc 0) (mq 1) := by unfold Q.Eqv invSucc mq ofInt; decide

/-- **The Cauchy scale**: `2(K+1) ≤ A` gives `(K+1)(2/A) ≤ 1`. -/
theorem condK1 {A KK : Nat} (hA : 1 ≤ A) (h : 2 * (KK + 1) ≤ A) :
    Q.Le (mq (KK + 1) * (invSucc (A - 1) + invSucc (A - 1))) (mq 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  rw [show a + 1 - 1 = a by omega]
  have e1 : Q.Eqv (mq (KK + 1) * (invSucc a + invSucc a)) (mq (2 * (KK + 1)) * invSucc a) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans (ofInt_mul_invSucc_le (m := 0) (by omega)) (Q.le_of_eqv invSucc0_mq1))

theorem condK2 {A KK : Nat} (hA : 1 ≤ A) (h : KK + 1 ≤ A) : Q.Le (mq (KK + 1) * invSucc (A - 1)) (mq 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  rw [show a + 1 - 1 = a by omega]
  exact Q.le_trans (ofInt_mul_invSucc_le (m := 0) (by omega)) (Q.le_of_eqv invSucc0_mq1)

theorem qsq_le {x y : Q} (hx : Q.Le 0 x) (h : Q.Le x y) : Q.Le (x * x) (y * y) :=
  Q.le_trans (Q.mul_le_mul_left' hx h) (Q.le_trans (Q.le_of_eqv (Q.mul_comm x y))
    (Q.mul_le_mul_left' (Q.le_trans hx h) h))

theorem mq_inv_nonneg (k a : Nat) : Q.Le 0 (mq k * invSucc a) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg a)

/-- **The comparison condition, core**: with `q_b = q`, `ε = r/(a+1)`, `K ≤ a`, `g = 1/(P+1)`:
`2(116 + rq)²(P+1)² ≤ (K+1)²` gives `2(ε_d + q_b ε)² ≤ g²`. -/
theorem condC_core {qbQ εQ gQ : Q} {qN r a KK P : Nat} (hqb : Q.Eqv qbQ (mq qN)) (hε : Q.Eqv εQ (mq r * invSucc a))
    (hKA : KK ≤ a) (hg : Q.Eqv (gQ * gQ) (invSucc (kprod P P)))
    (h : 2 * ((116 + r * qN) * (116 + r * qN)) * ((P + 1) * (P + 1)) ≤ (KK + 1) * (KK + 1)) :
    Q.Le (mq 2 * ((εd KK + qbQ * εQ) * (εd KK + qbQ * εQ))) (gQ * gQ) := by
  have e1 : Q.Eqv (εd KK + qbQ * εQ) (mq 116 * invSucc KK + mq (r * qN) * invSucc a) := by
    refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.mul_respects hqb hε)) ?_
    unfold Q.Eqv εd mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  have h1 : Q.Le (mq 116 * invSucc KK + mq (r * qN) * invSucc a) (mq (116 + r * qN) * invSucc KK) := by
    refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti hKA)))
      (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  have h0 : Q.Le 0 (εd KK + qbQ * εQ) :=
    Q.le_trans (Q.add_nonneg (mq_inv_nonneg _ _) (mq_inv_nonneg _ _)) (Q.le_of_eqv (Q.eqv_symm e1))
  have h2 := qsq_le h0 (Q.le_trans (Q.le_of_eqv e1) h1)
  have h3 : Q.Le (mq 2 * ((mq (116 + r * qN) * invSucc KK) * (mq (116 + r * qN) * invSucc KK)))
      (invSucc (kprod P P)) := by
    refine Q.le_trans (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _) (mqi_eqv_sq _ _))) ?_
    refine Q.le_trans (Q.le_of_eqv (?_ : Q.Eqv _ (mq (2 * ((116 + r * qN) * (116 + r * qN))) * invSucc (kprod KK KK))))
      (ofInt_mul_invSucc_le ?_)
    · unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
    · rw [kprod_succ, kprod_succ]; exact h
  exact Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg 2) h2) (Q.le_trans h3 (Q.le_of_eqv (Q.eqv_symm hg)))

theorem gMz_sq (Mm : Nat) : Q.Eqv ((gMz Mm * 1) * (gMz Mm * 1)) (invSucc (kprod (kprod (2 * (Mm + 2) + 2 - 1) 1)
    (kprod (2 * (Mm + 2) + 2 - 1) 1))) := by
  unfold Q.Eqv gMz invSucc kprod; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

theorem qbM_eqv (z T Mm : Nat) : Q.Eqv (qbM z T Mm) (mq (2 * (2 * Mm + 2) + (DM z T + 2) * (2 * (2 * Mm + 2)))) := by
  unfold Q.Eqv qbM mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem qbF_eqv (z T Mm : Nat) : Q.Eqv (qbF z T Mm) (mq ((DM z T + 3) * (2 * (2 * Mm + 2)))) := by
  unfold Q.Eqv qbF mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem one_e (a : Nat) : Q.Eqv (invSucc a) (mq 1 * invSucc a) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

end Cx

end TDLean.Constructive

/-
  TDLean.PureReal.CRH308Key308 -- **H295: the pairwise separation of the 286 points of the RH-to-308 assembly, with no axioms
  at all** (from `TDLean.Constructive.CxRH308`): the thirteen row blocks `CRH308K0308`–`CRH308K12308` joined into
  `keyW3_all` (axiom-free index arithmetic `rhk_join`), the table form `keyW3`, and `hapW3`: the points `zsW3` are pairwise
  `1/8` apart.

  Guards: `TDLean/Audit/PureRealWave342.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRH308K0308
import TDLean.PureReal.CRH308K1308
import TDLean.PureReal.CRH308K2308
import TDLean.PureReal.CRH308K3308
import TDLean.PureReal.CRH308K4308
import TDLean.PureReal.CRH308K5308
import TDLean.PureReal.CRH308K6308
import TDLean.PureReal.CRH308K7308
import TDLean.PureReal.CRH308K8308
import TDLean.PureReal.CRH308K9308
import TDLean.PureReal.CRH308K10308
import TDLean.PureReal.CRH308K11308
import TDLean.PureReal.CRH308K12308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- Two points whose imaginary parts are `1/(A+1)` apart are `1/(A+1)` apart. -/
theorem rh3_apart_of_im_gapE {z w : C} {hi lo : Q} {A : Nat} (hz : R.Le z.im (R.ofQ hi)) (hw : R.Le (R.ofQ lo) w.im)
    (h : Q.Le (hi + invSucc A) lo) : R.Le (R.ofQ (invSucc A)) (n1 (z + -w)) :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ hi, R.ofQ lo] (e1 := .const (invSucc A)) (e2 := .add (.add (.var 0) (.const (invSucc A))) (.neg (.var 0))) fun _ => by dsimp only [RE.ev]; pring)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le h)) (R.le_refl _))
      (R.le_trans (R.add_le_add hw (R.neg_le_neg hz)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (RE.eqvQ [w.im, z.im] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) (by decide +kernel)))
        (R.abs_neg_eqv _))))))) (abs_im_le (z + -w))

theorem rhk_ex_add {m r : Nat} (h : m ≤ r) : ∃ s, r = m + s := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨s, hs⟩ := ih; exact ⟨s + 1, congrArg Nat.succ hs⟩

theorem rhk_lt_cancel : ∀ {m s n : Nat}, m + s < m + n → s < n
  | 0, s, n, h => by rwa [Nat.zero_add, Nat.zero_add] at h
  | m + 1, s, n, h => by
    rw [Nat.succ_add, Nat.succ_add] at h; exact rhk_lt_cancel (Nat.lt_of_succ_lt_succ h)

/-- Two adjacent ranges of a Boolean test join (axiom-free). -/
theorem rhk_join {f : Nat → Bool} {a m n : Nat} (h1 : ∀ r, r < m → f (a + r) = true)
    (h2 : ∀ r, r < n → f (a + m + r) = true) : ∀ r, r < m + n → f (a + r) = true := fun r hr =>
  match Nat.decLt r m with
  | isTrue h => h1 r h
  | isFalse h => by
    obtain ⟨s, hs⟩ := rhk_ex_add (Nat.ge_of_not_lt h)
    subst hs
    rw [← Nat.add_assoc]; exact h2 s (rhk_lt_cancel hr)

/-- The thirteen row blocks `CxRH308K0`–`K12` cover every row `i < 286`. -/
theorem keyW3_all : ∀ i, i < 286 → keyRowW i = true := by
  have s1 : ∀ r, r < 22 → keyRowW (0 + r) = true := keyW3_b0
  have s2 : ∀ r, r < 44 → keyRowW (0 + r) = true := rhk_join (m := 22) (n := 22) s1 keyW3_b1
  have s3 : ∀ r, r < 66 → keyRowW (0 + r) = true := rhk_join (m := 44) (n := 22) s2 keyW3_b2
  have s4 : ∀ r, r < 88 → keyRowW (0 + r) = true := rhk_join (m := 66) (n := 22) s3 keyW3_b3
  have s5 : ∀ r, r < 110 → keyRowW (0 + r) = true := rhk_join (m := 88) (n := 22) s4 keyW3_b4
  have s6 : ∀ r, r < 132 → keyRowW (0 + r) = true := rhk_join (m := 110) (n := 22) s5 keyW3_b5
  have s7 : ∀ r, r < 154 → keyRowW (0 + r) = true := rhk_join (m := 132) (n := 22) s6 keyW3_b6
  have s8 : ∀ r, r < 176 → keyRowW (0 + r) = true := rhk_join (m := 154) (n := 22) s7 keyW3_b7
  have s9 : ∀ r, r < 198 → keyRowW (0 + r) = true := rhk_join (m := 176) (n := 22) s8 keyW3_b8
  have s10 : ∀ r, r < 220 → keyRowW (0 + r) = true := rhk_join (m := 198) (n := 22) s9 keyW3_b9
  have s11 : ∀ r, r < 242 → keyRowW (0 + r) = true := rhk_join (m := 220) (n := 22) s10 keyW3_b10
  have s12 : ∀ r, r < 264 → keyRowW (0 + r) = true := rhk_join (m := 242) (n := 22) s11 keyW3_b11
  have s13 : ∀ r, r < 286 → keyRowW (0 + r) = true := rhk_join (m := 264) (n := 22) s12 keyW3_b12
  intro i hi
  have := s13 i hi
  rwa [Nat.zero_add] at this

/-- The intervals (and their conjugates) are pairwise `1/8` apart in `w`. -/
theorem keyW3 : ∀ i, i < 286 → ∀ j, j < 286 → i ≠ j →
    Q.Le (ivHiW i + invSucc 7) (ivLoW j) ∨ Q.Le (ivHiW j + invSucc 7) (ivLoW i) := fun i hi =>
  of_decide_eq_true (keyW3_all i hi)

theorem hapW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) : ∀ i j, i < 286 → j < 286 → i ≠ j →
    R.Le (R.ofQ (invSucc 7)) (n1 ((zsW3 Ls i).z + -(zsW3 Ls j).z)) := fun i j hi hj hij => by
  rcases keyW3 i hi j hj hij with h | h
  · exact rh3_apart_of_im_gapE (imW3 Ls hi).2 (imW3 Ls hj).1 h
  · exact R.le_of_le_of_eqv (rh3_apart_of_im_gapE (imW3 Ls hj).2 (imW3 Ls hi).1 h) (n1_sub_comm _ _)

end C

end TDLean.PureReal

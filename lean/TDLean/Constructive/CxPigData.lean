/-
  TDLean.Constructive.CxPigData -- **W434: the pigeonhole height as data**.

  `Cx.height_pigeon` only asserts that a good index exists.  Its proof already names the bad indices by a
  computation (rounding the rational approximations), so the first index `≤ B` outside that list
  (`Cx.firstNot`) is a choice-free **datum**: `Cx.dpig co B S N y₀ L` for any coordinate `co`
  (real or imaginary part), with **`|co a − (y₀ + i/(S+1))| ≥ 1/(2(S+1)) − 1/(N+1)` for every `a ∈ L`**
  (`Cx.dpig_spec`).  This is what lets the nested boxes of the Hurwitz construction be defined by recursion.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPigeon
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Search upward from `i` for an index not in `l`, with `f` more steps. -/
def fnotFrom (l : List Nat) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if i ∈ l then fnotFrom l f (i + 1) else i

theorem fnotFrom_spec (l : List Nat) : ∀ (f i j : Nat), i ≤ j → j ≤ i + f → j ∉ l →
    i ≤ fnotFrom l f i ∧ fnotFrom l f i ≤ i + f ∧ fnotFrom l f i ∉ l
  | 0, i, j, h1, h2, hj => by
    have : j = i := by omega
    subst this; exact ⟨Nat.le_refl _, Nat.le_refl _, hj⟩
  | f + 1, i, j, h1, h2, hj => by
    unfold fnotFrom
    by_cases hi : i ∈ l
    · rw [if_pos hi]
      have hne : i ≠ j := fun e => hj (e ▸ hi)
      obtain ⟨a, b, c⟩ := fnotFrom_spec l f (i + 1) j (by omega) (by omega) hj
      exact ⟨by omega, by omega, c⟩
    · rw [if_neg hi]; exact ⟨Nat.le_refl _, by omega, hi⟩

/-- The first `i ≤ B` not in `l`. -/
def firstNot (B : Nat) (l : List Nat) : Nat := fnotFrom l B 0

theorem firstNot_spec {B : Nat} {l : List Nat} (hl : l.length ≤ B) : firstNot B l ≤ B ∧ firstNot B l ∉ l := by
  obtain ⟨j, hj, hnj⟩ := exists_not_mem B l hl
  obtain ⟨_, b, c⟩ := fnotFrom_spec l B 0 j (Nat.zero_le _) (by omega) hnj
  exact ⟨by unfold firstNot; omega, c⟩

/-- **The pigeonhole index**, as data. -/
def dpig (co : Cx → R) (B S N : Nat) (y0 : Q) (L : List Cx) : Nat :=
  firstNot B (L.map (fun a => (qround (((co a).seq N + -y0) * mq (S + 1))).toNat))

/-- **The data pigeonhole**: `dpig ≤ B` and every `a ∈ L` keeps `co a` at distance
  `≥ 1/(2(S+1)) − 1/(N+1)` from `y₀ + dpig/(S+1)`. -/
theorem dpig_spec (co : Cx → R) {B S N : Nat} (y0 : Q) (L : List Cx) (hL : L.length ≤ B) :
    dpig co B S N y0 L ≤ B ∧ ∀ a, a ∈ L → R.Le (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N))
      (R.abs (co a + -R.ofQ (y0 + mq (dpig co B S N y0 L) * invSucc S))) := by
  unfold dpig
  obtain ⟨hi, hni⟩ := firstNot_spec (B := B) (l := L.map (fun a => (qround (((co a).seq N + -y0) * mq (S + 1))).toNat))
    (by rw [List.length_map]; exact hL)
  generalize firstNot B (L.map (fun a => (qround (((co a).seq N + -y0) * mq (S + 1))).toNat)) = i at hi hni ⊢
  refine ⟨hi, fun a ha => ?_⟩
  have hne : (i : Int) ≠ qround (((co a).seq N + -y0) * mq (S + 1)) := by
    intro e; apply hni
    have : (qround (((co a).seq N + -y0) * mq (S + 1))).toNat = i := by omega
    rw [← this]; exact List.mem_map_of_mem ha
  have hf := qround_far _ _ hne
  have hsc : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc S)) (R.abs (R.ofQ ((co a).seq N) + -R.ofQ (y0 + mq i * invSucc S))) := by
    refine R.le_trans (R.mul_le_mul_nonneg hf (R.ofQ_le (invSucc_nonneg S))) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg S)))))
      (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_respects ?_))
    exact RE.eqv [] (e1 := .mul (.add (.const (((co a).seq N + -y0) * mq (S + 1))) (.neg (.const (ofInt (i : Int)))))
      (.const (invSucc S))) (e2 := .add (.const ((co a).seq N)) (.neg (.const (y0 + mq i * invSucc S)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          invSucc]; push_cast; iring
  have ht : R.Le (R.abs (R.ofQ ((co a).seq N) + -R.ofQ (y0 + mq i * invSucc S)))
      (R.ofQ (invSucc N) + R.abs (co a + -R.ofQ (y0 + mq i * invSucc S))) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [co a] (e1 := .add (.const ((co a).seq N)) (.neg (.const (y0 + mq i * invSucc S))))
      (e2 := .add (.add (.const ((co a).seq N)) (.neg (.var 0))) (.add (.var 0) (.neg (.const (y0 + mq i * invSucc S)))))
      fun v => by qringc)) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_seq_le _ N) (R.le_refl _)))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans hsc ht)) ?_)
  exact RE.eqv [R.abs (co a + -R.ofQ (y0 + mq i * invSucc S))]
    (e1 := .add (.add (.const (invSucc N)) (.var 0)) (.neg (.mul (.const (invSucc 1)) (.const (invSucc S)))))
    (e2 := .add (.var 0) (.neg (.add (.const (invSucc 1 * invSucc S)) (.neg (.const (invSucc N)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxZeroList -- **C4 (Selberg): from good windows to distinct zeros**.

  Counting with Booleans (`Cx.cntN`, `Cx.cntN_ind`); some residue class mod `d` holds at least a `1/d` share of the good
  windows (`Cx.pigeon_cls`, via a finite maximum `Cx.argmaxN`). Windows `[W_k, W_{k+m′+1}]` of one class mod `d = m′+2`
  are separated by a grid step, so their zeros form a **list of distinct zeros, one per good window of the class, with
  gaps `≥ δ`** (`Cx.zero_list`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWin

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The number of `k ≤ n` with `f k`. -/
def cntN (f : Nat → Bool) : Nat → Nat
  | 0 => if f 0 then 1 else 0
  | n + 1 => cntN f n + (if f (n + 1) then 1 else 0)

theorem ind_eqv (f : Nat → Bool) (k : Nat) : R.Eqv (R.ofQ (mq (if f k then 1 else 0))) (indR f k) := by
  unfold indR; cases f k <;> exact R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)

theorem cntN_ind (f : Nat → Bool) : ∀ n, R.Eqv (R.ofQ (mq (cntN f n))) (R.sumR (indR f) n)
  | 0 => ind_eqv f 0
  | n + 1 => R.eqv_trans (R.eqv_symm (mq_addR _ _)) (R.add_respects (cntN_ind f n) (ind_eqv f (n + 1)))

/-- A finite sum of naturals. -/
def sumN (c : Nat → Nat) : Nat → Nat
  | 0 => c 0
  | n + 1 => sumN c n + c (n + 1)

/-- **A finite maximum.** -/
theorem argmaxN (c : Nat → Nat) : ∀ n, ∃ r, r ≤ n ∧ ∀ s, s ≤ n → c s ≤ c r
  | 0 => ⟨0, Nat.le_refl _, fun s hs => by rw [Nat.le_zero.mp hs]⟩
  | n + 1 => by
    obtain ⟨r, hr, h⟩ := argmaxN c n
    rcases Nat.le_total (c (n + 1)) (c r) with h1 | h1
    · exact ⟨r, by omega, fun s hs => by
        rcases Nat.lt_or_ge s (n + 1) with h2 | h2
        · exact h s (by omega)
        · rw [show s = n + 1 by omega]; exact h1⟩
    · exact ⟨n + 1, Nat.le_refl _, fun s hs => by
        rcases Nat.lt_or_ge s (n + 1) with h2 | h2
        · exact Nat.le_trans (h s (by omega)) h1
        · rw [show s = n + 1 by omega]⟩

theorem sumN_le (c : Nat → Nat) (r : Nat) : ∀ n, (∀ s, s ≤ n → c s ≤ c r) → sumN c n ≤ (n + 1) * c r
  | 0, h => by have := h 0 (Nat.le_refl _); simp only [sumN]; omega
  | n + 1, h => by
    have ih := sumN_le c r n fun s hs => h s (by omega)
    have h1 := h (n + 1) (Nat.le_refl _)
    simp only [sumN]; rw [Nat.add_mul]; omega

theorem sumN_add (c e : Nat → Nat) : ∀ n, sumN (fun r => c r + e r) n = sumN c n + sumN e n
  | 0 => rfl
  | n + 1 => by simp only [sumN]; rw [sumN_add c e n]; omega

theorem sumN_ite (x : Nat) : ∀ n, sumN (fun r => if decide (x = r) = true then 1 else 0) n = if x ≤ n then 1 else 0
  | 0 => by
    simp only [sumN]
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; rfl
    · rw [if_neg (by simp only [decide_eq_true_eq]; omega), if_neg (by omega)]
  | n + 1 => by
    simp only [sumN]; rw [sumN_ite x n]
    rcases Nat.lt_trichotomy x (n + 1) with h | h | h
    · rw [if_pos (show x ≤ n by omega), if_neg (by simp only [decide_eq_true_eq]; omega), if_pos (show x ≤ n + 1 by omega)]
    · subst h; rw [if_neg (show ¬ n + 1 ≤ n by omega), if_pos (by simp only [decide_eq_true_eq]), if_pos (Nat.le_refl _)]
    · rw [if_neg (show ¬ x ≤ n by omega), if_neg (by simp only [decide_eq_true_eq]; omega), if_neg (show ¬ x ≤ n + 1 by omega)]

/-- **The classes mod `d` split the count.** -/
theorem cls_sum (f : Nat → Bool) {d : Nat} (hd : 0 < d) :
    ∀ n, sumN (fun r => cntN (fun k => f k && decide (k % d = r)) n) (d - 1) = cntN f n := by
  have one : ∀ k, sumN (fun r => if (f k && decide (k % d = r)) = true then 1 else 0) (d - 1) = if f k = true then 1 else 0 := by
    intro k
    cases hk : f k
    · have : ∀ n, sumN (fun r => if (false && decide (k % d = r)) = true then 1 else 0) n = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp only [sumN] at ih ⊢; rw [ih]; rfl
      exact this _
    · have e := sumN_ite (k % d) (d - 1)
      rw [if_pos (show k % d ≤ d - 1 by have := Nat.mod_lt k hd; omega)] at e
      simp only [Bool.true_and]; exact e
  intro n
  induction n with
  | zero => exact one 0
  | succ n ih =>
    simp only [cntN]
    rw [sumN_add, ih, one (n + 1)]

/-- **Some class holds a `1/d` share.** -/
theorem pigeon_cls (f : Nat → Bool) {d : Nat} (hd : 0 < d) (n : Nat) :
    ∃ r, r ≤ d - 1 ∧ cntN f n ≤ d * cntN (fun k => f k && decide (k % d = r)) n := by
  obtain ⟨r, hr, h⟩ := argmaxN (fun r => cntN (fun k => f k && decide (k % d = r)) n) (d - 1)
  refine ⟨r, hr, ?_⟩
  have := sumN_le _ r (d - 1) h
  rw [cls_sum f hd n] at this
  rw [show d - 1 + 1 = d by omega] at this
  exact this

/-- Descending lists with gaps `≥ δ`. -/
def gapsDesc (δ : R) : List R → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => R.Le (b + δ) a ∧ gapsDesc δ (b :: t)

/-- The head of the list lies in a window of the class. -/
def headOK (W : Nat → Q) (m' d r n : Nat) : List R → Prop
  | [] => True
  | γ :: _ => ∃ k, k ≤ n ∧ k % d = r ∧ R.Le γ (R.ofQ (W (k + m' + 1)))

/-- **Distinct zeros, one per good window of a class.** -/
theorem zero_list {Z : R → Prop} {good : Nat → Bool} {W : Nat → Q} {δ : R} {m' d : Nat} (hd : d = m' + 2)
    (hz : ∀ k, good k = true → ∃ γ, R.Le (R.ofQ (W k)) γ ∧ R.Le γ (R.ofQ (W (k + m' + 1))) ∧ Z γ)
    (hW : ∀ i j, i ≤ j → Q.Le (W i) (W j)) (hWδ : ∀ j, R.Le (R.ofQ (W j) + δ) (R.ofQ (W (j + 1)))) (r : Nat) :
    ∀ n, ∃ l : List R, l.length = cntN (fun k => good k && decide (k % d = r)) n ∧
      (∀ γ ∈ l, Z γ ∧ R.Le (R.ofQ (W 0)) γ ∧ R.Le γ (R.ofQ (W (n + m' + 1)))) ∧ gapsDesc δ l ∧ headOK W m' d r n l := by
  intro n
  induction n with
  | zero =>
    cases h : (good 0 && decide (0 % d = r)) with
    | false => exact ⟨[], by simp only [cntN, h]; rfl, (fun γ hγ => nomatch hγ), trivial, trivial⟩
    | true =>
      have hg : good 0 = true := by simp only [Bool.and_eq_true] at h; exact h.1
      have hr : 0 % d = r := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
      obtain ⟨γ, g1, g2, gz⟩ := hz 0 hg
      refine ⟨[γ], by simp only [cntN, h]; rfl, fun x hx => ?_, trivial, ⟨0, Nat.le_refl _, hr, g2⟩⟩
      cases hx with
      | head => exact ⟨gz, g1, g2⟩
      | tail _ h' => cases h'
  | succ n ih =>
    obtain ⟨l, hlen, hmem, hgap, hhead⟩ := ih
    have hmono : R.Le (R.ofQ (W (n + m' + 1))) (R.ofQ (W (n + 1 + m' + 1))) := R.ofQ_le (hW _ _ (by omega))
    cases h : (good (n + 1) && decide ((n + 1) % d = r)) with
    | false =>
      refine ⟨l, by simp only [cntN, h]; rw [hlen]; rfl, fun γ hγ => ?_, hgap, ?_⟩
      · obtain ⟨a, b, c⟩ := hmem γ hγ; exact ⟨a, b, R.le_trans c hmono⟩
      · cases l with
        | nil => trivial
        | cons γ t => obtain ⟨k, hk, hkr, hkγ⟩ := hhead; exact ⟨k, by omega, hkr, hkγ⟩
    | true =>
      have hg : good (n + 1) = true := by simp only [Bool.and_eq_true] at h; exact h.1
      have hr : (n + 1) % d = r := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
      obtain ⟨γ, g1, g2, gz⟩ := hz (n + 1) hg
      refine ⟨γ :: l, by simp only [cntN, h, List.length_cons]; rw [hlen]; rfl, fun x hx => ?_, ?_, ⟨n + 1, Nat.le_refl _, hr, g2⟩⟩
      · cases hx with
        | head => exact ⟨gz, R.le_trans (R.ofQ_le (hW _ _ (Nat.zero_le _))) g1, g2⟩
        | tail _ h' => obtain ⟨a, b, c⟩ := hmem x h'; exact ⟨a, b, R.le_trans c hmono⟩
      · cases l with
        | nil => trivial
        | cons γ' t =>
          refine ⟨?_, hgap⟩
          obtain ⟨k, hk, hkr, hkγ⟩ := hhead
          -- the previous window of the class ends a full step before `W (n+1)`
          have hdiv : d ∣ (n + 1 - k) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hr, hkr]))
          have hge : d ≤ n + 1 - k := Nat.le_of_dvd (by omega) hdiv
          have h1 : R.Le (R.ofQ (W (k + m' + 1)) + δ) (R.ofQ (W (k + m' + 1 + 1))) := hWδ _
          have h2 : R.Le (R.ofQ (W (k + m' + 1 + 1))) (R.ofQ (W (n + 1))) := R.ofQ_le (hW _ _ (by omega))
          exact R.le_trans (R.add_le_add hkγ (R.le_refl δ)) (R.le_trans h1 (R.le_trans h2 g1))

end Cx

end TDLean.Constructive

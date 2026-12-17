/-
  TDLean.Constructive.CxDiagR -- **D11 (Selberg): the diagonal re-indexed**.

  The diagonal of `|K|²` for mollifier pairs with `U = (n+1)A`, `V = (n′+1)B` is `U = V`.  With `g = gcd(A,B)`,
  `A′ = A/g`, `B′ = B/g` coprime: **`(n+1)A = (n′+1)B ⇔ ∃r, n+1 = (r+1)B′ ∧ n′+1 = (r+1)A′`** (`Cx.diag_nat`), so
  `Σ_{n,n′ ≤ N}[U = V]F(n) = Σ_{r ≤ N}[(r+1)A′ ≤ N+1 ∧ (r+1)B′ ≤ N+1]F((r+1)B′ − 1)` (`Cx.diag_reindex`):
  the common values are `U = (r+1)·lcm(A,B)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOffS

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem dsum_zero {f : Nat → Cx} : ∀ n, (∀ i, i ≤ n → Eqv (f i) (ofR (R.ofQ 0))) → Eqv (dsum f n) (ofR (R.ofQ 0))
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    show Eqv (dsum f n + f (n + 1)) _
    refine eqv_trans (add_respects (dsum_zero n fun i hi => h i (by omega)) (h _ (Nat.le_refl _))) ?_
    exact ⟨RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA,
      RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA⟩

theorem dsum_single {f : Nat → Cx} {q : Nat} : ∀ n, q ≤ n → (∀ i, i ≤ n → i ≠ q → Eqv (f i) (ofR (R.ofQ 0))) →
    Eqv (dsum f n) (f q)
  | 0, hq, _ => by rw [Nat.le_zero.mp hq]; exact eqv_refl _
  | n + 1, hq, h => by
    show Eqv (dsum f n + f (n + 1)) (f q)
    by_cases hqn : q = n + 1
    · subst hqn
      refine eqv_trans (add_respects (dsum_zero n fun i hi => h i (by omega) (by omega)) (eqv_refl _)) ?_
      exact ⟨RE.eqv [(f (n + 1)).re] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA,
        RE.eqv [(f (n + 1)).im] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA⟩
    · refine eqv_trans (add_respects (dsum_single n (by omega) fun i hi hiq => h i (by omega) hiq)
        (h _ (Nat.le_refl _) (fun e => hqn e.symm))) ?_
      exact ⟨RE.eqv [(f q).re] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA,
        RE.eqv [(f q).im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA⟩

/-- **`(n+1)A = (n′+1)B ⇔ ∃r, n+1 = (r+1)B′ ∧ n′+1 = (r+1)A′`.** -/
theorem diag_nat {A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) {n n' : Nat} :
    (n + 1) * A = (n' + 1) * B ↔ ∃ r, n + 1 = (r + 1) * (B / Nat.gcd A B) ∧ n' + 1 = (r + 1) * (A / Nat.gcd A B) := by
  have hg : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B (by omega)
  have eA : A / Nat.gcd A B * Nat.gcd A B = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have eB : B / Nat.gcd A B * Nat.gcd A B = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have hco : Nat.Coprime (B / Nat.gcd A B) (A / Nat.gcd A B) := Nat.coprime_div_gcd_div_gcd hg |>.symm
  generalize Nat.gcd A B = g at hg eA eB hco
  generalize A / g = A' at eA hco ⊢
  generalize B / g = B' at eB hco ⊢
  subst eA eB
  constructor
  · intro h
    have h1 : (n + 1) * A' = (n' + 1) * B' := Nat.eq_of_mul_eq_mul_right hg (by rw [Nat.mul_assoc, Nat.mul_assoc]; exact h)
    have hd : B' ∣ (n + 1) * A' := ⟨n' + 1, by rw [h1, Nat.mul_comm]⟩
    obtain ⟨k, hk⟩ := hco.dvd_of_dvd_mul_right hd
    have hB' : 0 < B' := Nat.pos_of_ne_zero (by rintro rfl; simp at hB)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    refine ⟨k - 1, by rw [hk, show k - 1 + 1 = k by omega, Nat.mul_comm], ?_⟩
    have : (n' + 1) * B' = k * A' * B' := by rw [← h1, hk]; iring
    have h2 : n' + 1 = k * A' := Nat.eq_of_mul_eq_mul_right hB' this
    rw [h2, show k - 1 + 1 = k by omega]
  · rintro ⟨r, h1, h2⟩
    rw [h1, h2]; iring

theorem le_mul_pos {r B : Nat} (hB : 1 ≤ B) : r + 1 ≤ (r + 1) * B := Nat.le_mul_of_pos_right _ hB

/-- **The diagonal re-indexed**: `Σ_{n,n′≤N}[(n+1)A = (n′+1)B]F(n) = Σ_{r≤N}[(r+1)A′, (r+1)B′ ≤ N+1]F((r+1)B′−1)`. -/
theorem diag_reindex {A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) (N : Nat) (F : Nat → Cx) :
    Eqv (dsum (fun n => dsum (fun n' => if (n + 1) * A = (n' + 1) * B then F n else ofR (R.ofQ 0)) N) N)
      (dsum (fun r => if (r + 1) * (A / Nat.gcd A B) ≤ N + 1 ∧ (r + 1) * (B / Nat.gcd A B) ≤ N + 1
        then F ((r + 1) * (B / Nat.gcd A B) - 1) else ofR (R.ofQ 0)) N) := by
  have key : ∀ n n', (n + 1) * A = (n' + 1) * B ↔ ∃ r, n + 1 = (r + 1) * (B / Nat.gcd A B) ∧ n' + 1 = (r + 1) * (A / Nat.gcd A B) :=
    fun n n' => diag_nat hA hB
  have hg : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B (by omega)
  have eA : A / Nat.gcd A B * Nat.gcd A B = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have eB : B / Nat.gcd A B * Nat.gcd A B = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  generalize A / Nat.gcd A B = A' at key eA ⊢
  generalize B / Nat.gcd A B = B' at key eB ⊢
  have hA' : 1 ≤ A' := Nat.pos_of_ne_zero (by rintro rfl; simp at eA; omega)
  have hB' : 1 ≤ B' := Nat.pos_of_ne_zero (by rintro rfl; simp at eB; omega)
  have inj : ∀ {i j : Nat}, (i + 1) * B' = (j + 1) * B' → i = j := fun h => by
    have := Nat.eq_of_mul_eq_mul_right (show 0 < B' by omega) h; omega
  have injA : ∀ {i j : Nat}, (i + 1) * A' = (j + 1) * A' → i = j := fun h => by
    have := Nat.eq_of_mul_eq_mul_right (show 0 < A' by omega) h; omega
  -- inner sums over `n′` against sums over `r`
  have stepA : ∀ n, n ≤ N → Eqv (dsum (fun n' => if (n + 1) * A = (n' + 1) * B then F n else ofR (R.ofQ 0)) N)
      (dsum (fun r => if n + 1 = (r + 1) * B' ∧ (r + 1) * A' ≤ N + 1 then F n else ofR (R.ofQ 0)) N) := by
    intro n hn
    by_cases hd : ∃ r0, r0 ≤ N ∧ n + 1 = (r0 + 1) * B'
    · obtain ⟨r0, hr0N, hr0⟩ := hd
      have R1 : Eqv (dsum (fun r => if n + 1 = (r + 1) * B' ∧ (r + 1) * A' ≤ N + 1 then F n else ofR (R.ofQ 0)) N)
          (if n + 1 = (r0 + 1) * B' ∧ (r0 + 1) * A' ≤ N + 1 then F n else ofR (R.ofQ 0)) :=
        dsum_single N hr0N fun i _ hne => by
          rw [if_neg (fun h => hne (inj (h.1.symm.trans hr0)))]; exact eqv_refl _
      by_cases hc : (r0 + 1) * A' ≤ N + 1
      · have hpos := le_mul_pos (r := r0) hA'
        have L1 : Eqv (dsum (fun n' => if (n + 1) * A = (n' + 1) * B then F n else ofR (R.ofQ 0)) N)
            (if (n + 1) * A = ((r0 + 1) * A' - 1 + 1) * B then F n else ofR (R.ofQ 0)) :=
          dsum_single N (by omega) fun i _ hne => by
            rw [if_neg (fun h => by
              obtain ⟨r, h1, h2⟩ := (key n i).mp h
              have := inj (h1.symm.trans hr0); subst this; omega)]
            exact eqv_refl _
        rw [if_pos ((key n _).mpr ⟨r0, hr0, by omega⟩)] at L1
        rw [if_pos ⟨hr0, hc⟩] at R1
        exact eqv_trans L1 (eqv_symm R1)
      · rw [if_neg (fun h => hc h.2)] at R1
        refine eqv_trans (dsum_zero N fun i hi => ?_) (eqv_symm R1)
        rw [if_neg (fun h => by
          obtain ⟨r, h1, h2⟩ := (key n i).mp h
          have := inj (h1.symm.trans hr0); subst this; omega)]
        exact eqv_refl _
    · refine eqv_trans (dsum_zero N fun i hi => ?_) (eqv_symm (dsum_zero N fun r hr => ?_))
      · rw [if_neg (fun h => by
          obtain ⟨r, h1, h2⟩ := (key n i).mp h
          exact hd ⟨r, by have := le_mul_pos (r := r) hB'; omega, h1⟩)]
        exact eqv_refl _
      · rw [if_neg (fun h => hd ⟨r, hr, h.1⟩)]; exact eqv_refl _
  refine eqv_trans (dsum_congr_le N stepA) (eqv_trans (dsum_swap _ N N) (dsum_congr_le N fun r hr => ?_))
  by_cases hc : (r + 1) * A' ≤ N + 1 ∧ (r + 1) * B' ≤ N + 1
  · rw [if_pos hc]
    have hpos := le_mul_pos (r := r) hB'
    refine eqv_trans (dsum_single N (q := (r + 1) * B' - 1) (by omega) fun i _ hne => ?_) ?_
    · rw [if_neg (fun h => hne (by omega))]; exact eqv_refl _
    · rw [if_pos ⟨by omega, hc.1⟩]; exact eqv_refl _
  · rw [if_neg hc]
    exact dsum_zero N fun i hi => by
      rw [if_neg (fun h => hc ⟨h.2, by omega⟩)]; exact eqv_refl _

end Cx

end TDLean.Constructive

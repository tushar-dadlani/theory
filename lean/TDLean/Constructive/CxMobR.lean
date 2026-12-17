/-
  TDLean.Constructive.CxMobR -- **A6e (Selberg): Möbius inversion of real divisor functions**.

  In range form, `Σ_{d<n, (d+1) ∣ k} μ(d+1) = [k = 1]` (`mob_range`, from `mobius_inversion` on `divList`), and the
  coefficient count `Σ_{r,d<q} [(r+1) ∣ q, (d+1) ∣ (r+1), (r+1)/(d+1) = m] μ(d+1) = [m = q]` (`mob_coeff`). A fibre
  regrouping of real sums with respect to a map `φ` (`sumR_fiber`) turns this into: for any `f : ℕ → ℝ`,
  **`Σ_{ρ ∣ q} J_f(ρ) = f(q)`** with `J_f(ρ) = Σ_{d ∣ ρ} μ(d) f(ρ/d)` (`Jf_sum`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLocBd
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Integer Möbius sums in range form -/

theorem lsum_range_mem (f : Nat → Int) (n : Nat) : ∀ l : List Nat, l.Nodup → (∀ x, x ∈ l → x < n) →
    lsum (fun x => if x ∈ l then f x else 0) (List.range n) = lsum f l
  | [], _, _ => by
    rw [lsum_range_congr (g := fun _ => (0 : Int)) _ fun x _ => by rw [if_neg (List.not_mem_nil)], lsum_range_const,
      Int.mul_zero]; rfl
  | a :: l, hnd, hl => by
    have ha : a ∉ l := (List.nodup_cons.mp hnd).1
    have ih := lsum_range_mem f n l (List.nodup_cons.mp hnd).2 (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))
    have e : ∀ x, (if x ∈ a :: l then f x else 0) = (if x = a then f x else 0) + (if x ∈ l then f x else 0) := fun x => by
      by_cases h1 : x = a
      · subst h1; rw [if_pos (List.mem_cons.mpr (Or.inl rfl)), if_pos rfl, if_neg ha, Int.add_zero]
      · by_cases h2 : x ∈ l
        · rw [if_pos (List.mem_cons.mpr (Or.inr h2)), if_neg h1, if_pos h2, Int.zero_add]
        · rw [if_neg (fun h => (List.mem_cons.mp h).elim h1 h2), if_neg h1, if_neg h2]; rfl
    rw [lsum_range_congr _ fun x _ => e x, lsum_add, lsum_range_single, ih, if_pos (hl a (List.mem_cons.mpr (Or.inl rfl)))]
    rfl

/-- **`Σ_{d < n, (d+1) ∣ k} μ(d+1) = [k = 1]`** for `1 ≤ k ≤ n`. -/
theorem mob_range {k : Nat} (hk : 0 < k) {n : Nat} (hkn : k ≤ n) :
    lsum (fun d => if (d + 1) ∣ k then muNat (d + 1) else 0) (List.range n) = if k = 1 then 1 else 0 := by
  have h := lsum_range_mem muNat (n + 1) (divList k) (divList_nodup k) (fun x hx => by
    have := Nat.le_of_dvd hk ((mem_divList hk x).mp hx); omega)
  rw [mobius_inversion hk, lsum_range_succ', if_neg (fun h0 => by
    have := (mem_divList hk 0).mp h0; rw [Nat.zero_dvd] at this; omega), Int.zero_add] at h
  rw [← h]
  refine lsum_range_congr _ fun d _ => ?_
  by_cases hd : (d + 1) ∣ k
  · rw [if_pos hd, if_pos ((mem_divList hk _).mpr hd)]
  · rw [if_neg hd, if_neg (fun h' => hd ((mem_divList hk _).mp h'))]

theorem lsum_range_swap (g : Nat → Nat → Int) (m : Nat) : ∀ n,
    lsum (fun i => lsum (fun j => g i j) (List.range m)) (List.range n) =
      lsum (fun j => lsum (fun i => g i j) (List.range n)) (List.range m)
  | 0 => by
    show (0 : Int) = _
    rw [lsum_range_congr (f := fun j => lsum (fun i => g i j) (List.range 0)) (g := fun _ => (0 : Int)) m fun _ _ => rfl,
      lsum_range_const, Int.mul_zero]
  | n + 1 => by
    rw [lsum_range_succ, lsum_range_swap g m n, ← lsum_add]
    exact lsum_range_congr _ fun j _ => (lsum_range_succ _ n).symm

/-- **The coefficient count**: `Σ_{r,d<q} [(r+1) ∣ q, (d+1) ∣ (r+1), (r+1)/(d+1) = m] μ(d+1) = [m = q]`. -/
theorem mob_coeff {q : Nat} (hq : 0 < q) (m : Nat) :
    lsum (fun r => lsum (fun d => if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) ∧ (r + 1) / (d + 1) = m then muNat (d + 1) else 0)
      (List.range q)) (List.range q) = if m = q then 1 else 0 := by
  rw [lsum_range_swap]
  have inner : ∀ d, d < q → lsum (fun r => if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) ∧ (r + 1) / (d + 1) = m then muNat (d + 1) else 0)
      (List.range q) = if 0 < m ∧ (d + 1) * m ∣ q then muNat (d + 1) else 0 := by
    intro d _
    have e : ∀ r, (if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) ∧ (r + 1) / (d + 1) = m then muNat (d + 1) else 0) =
        (if r = (d + 1) * m - 1 then (if 0 < m ∧ (d + 1) * m ∣ q then muNat (d + 1) else 0) else 0) := fun r => by
      by_cases hC : (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) ∧ (r + 1) / (d + 1) = m
      · obtain ⟨h1, h2, h3⟩ := hC
        have hr : r + 1 = (d + 1) * m := by rw [← h3, Nat.mul_div_cancel' h2]
        have hm : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, Nat.mul_zero] at hr; omega
          · exact h
        rw [if_pos ⟨h1, h2, h3⟩, if_pos (by omega), if_pos ⟨hm, hr ▸ h1⟩]
      · rw [if_neg hC]
        by_cases hr : r = (d + 1) * m - 1
        · rw [if_pos hr]
          by_cases hD : 0 < m ∧ (d + 1) * m ∣ q
          · exfalso; apply hC
            have hr' : r + 1 = (d + 1) * m := by
              have : 0 < (d + 1) * m := Nat.mul_pos (Nat.succ_pos d) hD.1
              omega
            refine ⟨hr' ▸ hD.2, ⟨m, hr'⟩, ?_⟩
            rw [hr', Nat.mul_div_cancel_left m (Nat.succ_pos d)]
          · rw [if_neg hD]
        · rw [if_neg hr]
    rw [lsum_range_congr _ fun r _ => e r, lsum_range_single]
    by_cases hD : 0 < m ∧ (d + 1) * m ∣ q
    · rw [if_pos (by have := Nat.le_of_dvd hq hD.2; have : 0 < (d + 1) * m := Nat.mul_pos (Nat.succ_pos d) hD.1; omega)]
    · rw [if_neg hD]; split <;> rfl
  rw [lsum_range_congr _ inner]
  by_cases hm : 0 < m ∧ m ∣ q
  · obtain ⟨k, hk⟩ := hm.2
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, Nat.mul_zero] at hk; omega
      · exact h
    have hkq : k ≤ q := by rw [hk]; exact Nat.le_mul_of_pos_left k hm.1
    have key : lsum (fun d => if 0 < m ∧ (d + 1) * m ∣ q then muNat (d + 1) else 0) (List.range q) =
        lsum (fun d => if (d + 1) ∣ k then muNat (d + 1) else 0) (List.range q) := lsum_range_congr _ fun d _ => by
      by_cases hd : (d + 1) ∣ k
      · rw [if_pos hd, if_pos ⟨hm.1, by rw [hk, Nat.mul_comm (d + 1) m]; exact Nat.mul_dvd_mul_left m hd⟩]
      · rw [if_neg hd, if_neg (fun h => hd (by
          rw [hk, Nat.mul_comm (d + 1) m] at h; exact Nat.dvd_of_mul_dvd_mul_left hm.1 h.2))]
    rw [key, mob_range hk0 hkq]
    have : (k = 1) ↔ (m = q) := ⟨fun h => by rw [hk, h, Nat.mul_one], fun h => by
      rw [h] at hk; have := Nat.eq_of_mul_eq_mul_left hq (show q * k = q * 1 by rw [← hk, Nat.mul_one]); exact this⟩
    by_cases h1 : k = 1
    · rw [if_pos h1, if_pos (this.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (this.mpr h))]
  · have hz : ∀ d, d < q → (if 0 < m ∧ (d + 1) * m ∣ q then muNat (d + 1) else 0) = 0 := fun d _ => by
      rw [if_neg (fun h => hm ⟨h.1, Nat.dvd_trans (Nat.dvd_mul_left m (d + 1)) h.2⟩)]
    rw [lsum_range_congr _ hz, lsum_range_const, Int.mul_zero, if_neg (fun (h : m = q) => hm ⟨by omega, Eq.subst (motive := fun x => m ∣ x) h (Nat.dvd_refl m)⟩)]

/-! ## Regrouping real sums along fibres -/

theorem sumR_fiber (G : Nat → R) (φ : Nat → Nat) (f : Nat → R) (K : Nat) : ∀ n, (∀ x, x ≤ n → φ x ≤ K) →
    R.Eqv (R.sumR (fun x => G x * f (φ x)) n)
      (R.sumR (fun m => R.sumR (fun x => if φ x = m then G x else R.ofQ 0) n * f m) K) := by
  intro n hφ
  have step1 : ∀ x, x ≤ n → R.Eqv (G x * f (φ x)) (R.sumR (fun m => (if φ x = m then G x else R.ofQ 0) * f m) K) := by
    intro x hx
    refine R.eqv_symm (R.eqv_trans (sumR_single' (q := φ x) K (hφ x hx) fun m _ hm => ?_) ?_)
    · rw [if_neg (fun h => hm h.symm)]
      exact RE.eqv [f m] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA
    · rw [if_pos rfl]; exact R.eqv_refl _
  refine R.eqv_trans (R.sumR_congr step1) (R.eqv_trans (sumR_swapR _ K n) (R.sumR_congr fun m _ => ?_))
  refine R.eqv_trans (R.sumR_congr fun x _ => RE.eqv [if φ x = m then G x else R.ofQ 0, f m]
    (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA) ?_
  refine R.eqv_trans (R.sumR_smul (f m) _ n) ?_
  exact RE.eqv [f m, R.sumR (fun x => if φ x = m then G x else R.ofQ 0) n]
    (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA

theorem sumR_ofInt (c : Nat → Int) : ∀ n, R.Eqv (R.sumR (fun i => R.ofQ (ofInt (c i))) n) (R.ofQ (ofInt (lsum c (List.range (n + 1)))))
  | 0 => by
    show R.Eqv (R.ofQ (ofInt (c 0))) (R.ofQ (ofInt (c 0 + 0)))
    rw [Int.add_zero]; exact R.eqv_refl _
  | n + 1 => by
    show R.Eqv (R.sumR _ n + R.ofQ (ofInt (c (n + 1)))) _
    rw [lsum_range_succ]
    exact R.eqv_trans (R.add_respects (sumR_ofInt c n) (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (ofInt_add _ _)))

theorem sumR_ext0 (f : Nat → R) (n : Nat) : ∀ k, (∀ i, n < i → i ≤ n + k → R.Eqv (f i) (R.ofQ 0)) →
    R.Eqv (R.sumR f (n + k)) (R.sumR f n)
  | 0, _ => R.eqv_refl _
  | k + 1, h => by
    show R.Eqv (R.sumR f (n + k) + f (n + k + 1)) _
    refine R.eqv_trans (R.add_respects (sumR_ext0 f n k fun i h1 h2 => h i h1 (by omega)) (h _ (by omega) (by omega))) ?_
    exact RE.eqv [R.sumR f n] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

theorem ite_ofInt (P : Prop) [Decidable P] (a : Int) :
    (if P then R.ofQ (ofInt a) else R.ofQ 0) = R.ofQ (ofInt (if P then a else 0)) := by
  by_cases h : P
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; rfl

/-! ## `J_f` and `Σ_{ρ ∣ q} J_f(ρ) = f(q)` -/

/-- `J_f(ρ) = Σ_{d ∣ ρ} μ(d) f(ρ/d)`. -/
def Jf (f : Nat → R) (ρ : Nat) : R :=
  R.sumR (fun d => if (d + 1) ∣ ρ then R.ofQ (ofInt (muNat (d + 1))) * f (ρ / (d + 1)) else R.ofQ 0) (ρ - 1)

/-- **Möbius inversion**: `Σ_{ρ ∣ q} J_f(ρ) = f(q)` for `q ≥ 1`. -/
theorem Jf_sum (f : Nat → R) {q : Nat} (hq : 0 < q) :
    R.Eqv (R.sumR (fun r => if (r + 1) ∣ q then Jf f (r + 1) else R.ofQ 0) (q - 1)) (f q) := by
  iset G : Nat → Nat → R := fun r d => R.ofQ (ofInt (if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) then muNat (d + 1) else 0))
  -- 1: extend each `J_f(r+1)` to the range `d ≤ q − 1`
  have h1 : ∀ r, r ≤ q - 1 → R.Eqv (if (r + 1) ∣ q then Jf f (r + 1) else R.ofQ 0)
      (R.sumR (fun d => G r d * f ((r + 1) / (d + 1))) (q - 1)) := by
    intro r hr
    by_cases hrq : (r + 1) ∣ q
    · rw [if_pos hrq]
      unfold Jf
      rw [show r + 1 - 1 = r from rfl]
      have hext := sumR_ext0 (fun d => G r d * f ((r + 1) / (d + 1))) r (q - 1 - r) (fun i h1 _ => by
        show R.Eqv (R.ofQ (ofInt (if (r + 1) ∣ q ∧ (i + 1) ∣ (r + 1) then muNat (i + 1) else 0)) * _) _
        rw [if_neg (fun h => by have := Nat.le_of_dvd (Nat.succ_pos r) h.2; omega)]
        exact RE.eqv [f ((r + 1) / (i + 1))] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun _ => by
          simp only [RE.ev]; qeqA)
      rw [show r + (q - 1 - r) = q - 1 by omega] at hext
      refine R.eqv_trans ?_ (R.eqv_symm hext)
      refine R.sumR_congr fun d _ => ?_
      by_cases hd : (d + 1) ∣ (r + 1)
      · rw [if_pos hd]; show R.Eqv _ (R.ofQ (ofInt (if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) then _ else _)) * _)
        rw [if_pos ⟨hrq, hd⟩]; exact R.eqv_refl _
      · rw [if_neg hd]; show R.Eqv _ (R.ofQ (ofInt (if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) then _ else _)) * _)
        rw [if_neg (fun h => hd h.2)]
        exact R.eqv_symm (RE.eqv [f ((r + 1) / (d + 1))] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun _ => by
          simp only [RE.ev]; qeqA)
    · rw [if_neg hrq]
      refine R.eqv_symm (sumR_zero' _ fun d _ => ?_)
      show R.Eqv (R.ofQ (ofInt (if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) then _ else _)) * _) _
      rw [if_neg (fun h => hrq h.1)]
      exact RE.eqv [f ((r + 1) / (d + 1))] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA
  refine R.eqv_trans (R.sumR_congr h1) ?_
  -- 2: regroup along `m = (r+1)/(d+1)`
  have h2 : ∀ r, r ≤ q - 1 → R.Eqv (R.sumR (fun d => G r d * f ((r + 1) / (d + 1))) (q - 1))
      (R.sumR (fun m => R.sumR (fun d => if (r + 1) / (d + 1) = m then G r d else R.ofQ 0) (q - 1) * f m) q) :=
    fun r hr => sumR_fiber (G r) (fun d => (r + 1) / (d + 1)) f q (q - 1) fun d _ =>
      Nat.le_trans (Nat.div_le_self _ _) (by omega)
  refine R.eqv_trans (R.sumR_congr h2) (R.eqv_trans (sumR_swapR _ q (q - 1)) ?_)
  -- 3: the coefficients are `[m = q]`
  have h3 : ∀ m, m ≤ q → R.Eqv (R.sumR (fun r => R.sumR (fun d => if (r + 1) / (d + 1) = m then G r d else R.ofQ 0) (q - 1) * f m) (q - 1))
      (R.ofQ (ofInt (if m = q then 1 else 0)) * f m) := by
    intro m _
    refine R.eqv_trans (R.sumR_congr fun r _ => RE.eqv [R.sumR (fun d => if (r + 1) / (d + 1) = m then G r d else R.ofQ 0) (q - 1), f m]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA) ?_
    refine R.eqv_trans (R.sumR_smul (f m) _ (q - 1)) ?_
    refine R.eqv_trans (RE.eqv [f m, R.sumR (fun r => R.sumR (fun d => if (r + 1) / (d + 1) = m then G r d else R.ofQ 0) (q - 1)) (q - 1)]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA) ?_
    refine R.mul_respects ?_ (R.eqv_refl _)
    have e : ∀ r d, (if (r + 1) / (d + 1) = m then G r d else R.ofQ 0) =
        R.ofQ (ofInt (if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) ∧ (r + 1) / (d + 1) = m then muNat (d + 1) else 0)) := fun r d => by
      show (if (r + 1) / (d + 1) = m then R.ofQ (ofInt (if (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1) then muNat (d + 1) else 0)) else R.ofQ 0) = _
      rw [ite_ofInt]
      congr 2
      by_cases ha : (r + 1) / (d + 1) = m
      · by_cases hb : (r + 1) ∣ q ∧ (d + 1) ∣ (r + 1)
        · rw [if_pos ha, if_pos hb, if_pos ⟨hb.1, hb.2, ha⟩]
        · rw [if_pos ha, if_neg hb, if_neg (fun h => hb ⟨h.1, h.2.1⟩)]
      · rw [if_neg ha, if_neg (fun h => ha h.2.2)]
    refine R.eqv_trans (R.sumR_congr fun r _ => R.eqv_trans (R.sumR_congr fun d _ => by rw [e r d]; exact R.eqv_refl _)
      (sumR_ofInt _ (q - 1))) ?_
    refine R.eqv_trans (sumR_ofInt _ (q - 1)) ?_
    rw [Nat.sub_add_cancel hq, mob_coeff hq m]; exact R.eqv_refl _
  refine R.eqv_trans (R.sumR_congr h3) (R.eqv_trans (sumR_single' (q := q) q (Nat.le_refl q) fun m _ hm => ?_) ?_)
  · rw [if_neg hm]
    exact RE.eqv [f m] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA
  · rw [if_pos rfl]
    exact RE.eqv [f q] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive

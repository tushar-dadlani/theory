/-
  TDLean.Constructive.CxHsum -- **A6h (Selberg): `Σ_{ρ ≤ Q} h(ρ) ≤ e^{71}(1 + log(Q+1))`**.

  `ρ²h(ρ) ≤ (f_N ⋆ id)(ρ)` (W488) means `h(ρ) ≤ Σ_{ab = ρ} F(a)/b` with `F(a) = f_N(a)/a²` (`h_conv`). Summing over `ρ ≤ Q`
  and reindexing the multiples of `a` (`mult_sum`, from `(m+1)/a = m/a + [a ∣ m+1]`, `succ_div'`):
  `Σ_{ρ≤Q} h(ρ) ≤ (Σ_{a≤Q} F(a))·H_Q ≤ e^{71}(1 + log(Q+1))` (`sum_h_le`, W489 `sumF_le`, sharpened to `e^{71}` by W717 `sumF_le71`, `Hh_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEulerF2
import TDLean.Constructive.CxDirMVT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `(m+1)/a = m/a + [a ∣ m+1]` -/

theorem succ_div_dvd' {a m : Nat} (ha : 0 < a) (h : a ∣ m + 1) : (m + 1) / a = m / a + 1 := by
  obtain ⟨k, hk⟩ := h
  have hdm := Nat.div_add_mod m a
  have hr := Nat.mod_lt m ha
  have h1 : a * (m / a) < a * k := by omega
  have h2 : a * k ≤ a * (m / a + 1) := by rw [Nat.mul_succ]; omega
  have h3 : m / a < k := by
    rcases Nat.lt_or_ge (m / a) k with h | h
    · exact h
    · have := Nat.mul_le_mul_left a h; omega
  have h4 := Nat.le_of_mul_le_mul_left h2 ha
  rw [hk, Nat.mul_div_cancel_left k ha]; omega

theorem succ_div_ndvd' {a m : Nat} (ha : 0 < a) (h : ¬ a ∣ m + 1) : (m + 1) / a = m / a := by
  have hdm := Nat.div_add_mod m a
  have hr := Nat.mod_lt m ha
  have hr1 : m % a + 1 < a := by
    rcases Nat.lt_or_ge (m % a + 1) a with h' | h'
    · exact h'
    · exact absurd ⟨m / a + 1, by rw [Nat.mul_succ]; omega⟩ h
  rw [show m + 1 = a * (m / a) + (m % a + 1) by omega, Nat.mul_add_div ha, Nat.div_eq_of_lt hr1, Nat.add_zero]

/-! ## Sums over multiples -/

/-- `Σ_{b ≤ k} g(b)` with `g(0)` omitted: `Hg k = Σ_{b=1}^{k} g(b)`. -/
def Hg (g : Nat → R) : Nat → R
  | 0 => R.ofQ 0
  | k + 1 => Hg g k + g (k + 1)

/-- **`Σ_{r ≤ n, a ∣ r+1} g((r+1)/a) = Σ_{b=1}^{(n+1)/a} g(b)`.** -/
theorem mult_sum (g : Nat → R) {a : Nat} (ha : 0 < a) : ∀ n,
    R.Eqv (R.sumR (fun r => if a ∣ r + 1 then g ((r + 1) / a) else R.ofQ 0) n) (Hg g ((n + 1) / a))
  | 0 => by
    show R.Eqv (if a ∣ 0 + 1 then g ((0 + 1) / a) else R.ofQ 0) (Hg g ((0 + 1) / a))
    by_cases h : a ∣ 0 + 1
    · rw [if_pos h, succ_div_dvd' ha h, Nat.zero_div]
      exact RE.eqv [g (0 + 1)] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by simp only [RE.ev]; qeqA
    · rw [if_neg h, succ_div_ndvd' ha h, Nat.zero_div]; exact R.eqv_refl _
  | n + 1 => by
    show R.Eqv (R.sumR _ n + (if a ∣ n + 1 + 1 then g ((n + 1 + 1) / a) else R.ofQ 0)) _
    refine R.eqv_trans (R.add_respects (mult_sum g ha n) (R.eqv_refl _)) ?_
    by_cases h : a ∣ n + 1 + 1
    · rw [if_pos h, succ_div_dvd' ha h]; exact R.eqv_refl _
    · rw [if_neg h, succ_div_ndvd' ha h]
      exact RE.eqv [Hg g ((n + 1) / a)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

theorem Hg_mono (g : Nat → R) (hg : ∀ b, R.Le (R.ofQ 0) (g b)) (k : Nat) : ∀ j, R.Le (Hg g k) (Hg g (k + j))
  | 0 => R.le_refl _
  | j + 1 => R.le_trans (Hg_mono g hg k j) (R.le_trans (R.le_of_eqv (RE.eqv [Hg g (k + j)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA)) (R.add_le_add (R.le_refl _) (hg _)))

theorem Hg_inv (m : Nat) : R.Eqv (Hg (fun b => R.ofQ (invSucc (b - 1))) m) (Hh m) := by
  induction m with
  | zero => exact R.eqv_refl _
  | succ k ih => exact R.add_respects ih (R.eqv_refl _)

/-! ## `h(ρ) ≤ Σ_{ab = ρ} F(a)/b` -/

/-- `1/b`. -/
abbrev Gb (b : Nat) : R := R.ofQ (invSucc (b - 1))

theorem h_conv {ρ : Nat} (hρ : 0 < ρ) :
    R.Le (R.ofQ (hQ ρ)) (R.sumR (fun d => if (d + 1) ∣ ρ then Fa d * Gb (ρ / (d + 1)) else R.ofQ 0) (ρ - 1)) := by
  have hρ2 : 0 < ρ * ρ := Nat.mul_pos hρ hρ
  -- `h ≤ conv/ρ²`
  have h1 : Q.Le (hQ ρ) ⟨mulN (cconv fNc cid) ρ, ρ * ρ, hρ2⟩ := by
    have := h_pt hρ
    have hH := mulN_hDen_pos ρ
    unfold Q.Le
    show mulN hNum ρ * ((ρ * ρ : Nat) : Int) ≤ mulN (cconv fNc cid) ρ * (((mulN hDen ρ).toNat : Nat) : Int)
    rw [Int.toNat_of_nonneg (by omega)]; push_cast
    exact Int.le_trans this (Int.le_of_eq (Int.mul_comm _ _))
  refine R.le_trans (R.ofQ_le h1) (R.le_of_eqv ?_)
  rw [← conv_range _ _ (fun _ => rfl) (fun _ => rfl) hρ, zsum_eq_lsum]
  have h2 := sumR_den (fun d => if ρ % (d + 1) = 0 then mulN fNc (d + 1) * mulN cid (ρ / (d + 1)) else 0) (ρ * ρ) hρ2 (ρ - 1)
  rw [Nat.sub_add_cancel hρ] at h2
  refine R.eqv_trans (R.eqv_symm h2) (R.sumR_congr fun d _ => ?_)
  by_cases hd : (d + 1) ∣ ρ
  · rw [if_pos (Nat.mod_eq_zero_of_dvd hd), if_pos hd]
    obtain ⟨b, hb⟩ := hd
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, Nat.mul_zero] at hb; omega
      · exact h
    have hdiv : ρ / (d + 1) = b := by rw [hb]; exact Nat.mul_div_cancel_left b (Nat.succ_pos d)
    rw [hdiv, mulN_cid hb0]
    refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_mulA _ _)
    unfold Q.Eqv invSucc
    simp only [mul_num, mul_den]
    show mulN fNc (d + 1) * (b : Int) * ((((d + 1) * (d + 1)) * (b - 1 + 1) : Nat) : Int) = mulN fNc (d + 1) * 1 * ((ρ * ρ : Nat) : Int)
    rw [Nat.sub_add_cancel hb0, hb]; push_cast; iring
  · rw [if_neg (fun h => hd (Nat.dvd_of_mod_eq_zero h)), if_neg hd]
    exact R.ofQ_eqv (by unfold Q.Eqv; show (0 : Int) * _ = 0 * _; rw [Int.zero_mul, Int.zero_mul])

/-- **`Σ_{ρ ≤ n+1} h(ρ) ≤ e^{71}(1 + log(n+2))`.** -/
theorem sum_h_le (n : Nat) :
    R.Le (R.sumR (fun r => R.ofQ (hQ (r + 1))) n) (R.exp (R.ofQ (mq 71)) * (R.ofQ 1 + R.lnat (n + 1))) := by
  have hF0 : ∀ d, R.Le (R.ofQ 0) (Fa d) := fun d => R.ofQ_le (by
    unfold Q.Le; show (0 : Int) * _ ≤ mulN fNc (d + 1) * 1
    have : 0 ≤ mulN fNc (d + 1) := by unfold mulN mulV; exact zprod_nonneg' (fun i => fNc_nonneg i _) _
    omega)
  have hG0 : ∀ b, R.Le (R.ofQ 0) (Gb b) := fun b => R.ofQ_le (invSucc_nonneg _)
  -- step 1: `h ≤` the convolution, extended to `d ≤ n`
  have s1 : ∀ r, r ≤ n → R.Le (R.ofQ (hQ (r + 1)))
      (R.sumR (fun d => if (d + 1) ∣ (r + 1) then Fa d * Gb ((r + 1) / (d + 1)) else R.ofQ 0) n) := by
    intro r hr
    refine R.le_trans (h_conv (Nat.succ_pos r)) (R.le_of_eqv (R.eqv_symm ?_))
    have hext := sumR_ext0 (fun d => if (d + 1) ∣ (r + 1) then Fa d * Gb ((r + 1) / (d + 1)) else R.ofQ 0) r (n - r)
      (fun i h1 _ => by
        show R.Eqv (if (i + 1) ∣ (r + 1) then _ else _) _
        rw [if_neg (fun h => by have := Nat.le_of_dvd (Nat.succ_pos r) h; omega)]; exact R.eqv_refl _)
    rw [show r + (n - r) = n by omega] at hext
    exact hext
  refine R.le_trans (R.sumR_le s1) ?_
  -- step 2: swap and sum the multiples
  refine R.le_trans (R.le_of_eqv (sumR_swapR _ n n)) ?_
  have s2 : ∀ d, d ≤ n → R.Le (R.sumR (fun r => if (d + 1) ∣ (r + 1) then Fa d * Gb ((r + 1) / (d + 1)) else R.ofQ 0) n)
      (Fa d * Hh (n + 1)) := by
    intro d _
    have e : ∀ r, R.Eqv (if (d + 1) ∣ (r + 1) then Fa d * Gb ((r + 1) / (d + 1)) else R.ofQ 0)
        (Fa d * (if (d + 1) ∣ (r + 1) then Gb ((r + 1) / (d + 1)) else R.ofQ 0)) := fun r => by
      by_cases h : (d + 1) ∣ (r + 1)
      · rw [if_pos h, if_pos h]; exact R.eqv_refl _
      · rw [if_neg h, if_neg h]; exact R.eqv_symm (rmul_zero_eqv _)
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.sumR_congr fun r _ => e r) (R.sumR_smul _ _ n))) ?_
    refine R.mul_le_mul_left' (hF0 d) (R.le_trans (R.le_of_eqv (mult_sum Gb (Nat.succ_pos d) n)) ?_)
    refine R.le_trans (Hg_mono Gb hG0 ((n + 1) / (d + 1)) (n + 1 - (n + 1) / (d + 1))) (R.le_of_eqv ?_)
    rw [show (n + 1) / (d + 1) + (n + 1 - (n + 1) / (d + 1)) = n + 1 by have := Nat.div_le_self (n + 1) (d + 1); omega]
    exact Hg_inv (n + 1)
  refine R.le_trans (R.sumR_le s2) (R.le_trans (R.le_of_eqv (sumR_mulR _ _ n)) ?_)
  have hH0 : R.Le (R.ofQ 0) (Hh (n + 1)) :=
    R.le_trans (Hg_mono Gb hG0 0 (n + 1)) (R.le_of_eqv (by rw [Nat.zero_add]; exact Hg_inv (n + 1)))
  exact rmul_le2 (sumF_le71 n) (Hh_le (n + 1)) (R.exp_nonneg _) hH0

end Cx

end TDLean.Constructive

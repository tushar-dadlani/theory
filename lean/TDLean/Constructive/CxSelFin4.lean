/-
  TDLean.Constructive.CxSelFin4 -- **H6 (Selberg): positive proportion at every height** (W714).

  The count of W713 holds at the special heights `T + 1 = 2^{Br}` (`B = 120·2^a`, `r ≥ 1`). Between two special
  heights the ratio is the fixed factor `2^B`, so monotonicity in `T` gives the count at every height with the constant
  worsened by `2^B`. For `2^k ≤ T + 1 < 2^{k+1}` and `k ≥ B` (so `k = ⌊log₂(T+1)⌋`) there is a δ-separated list of
  `ℓ` zeros of `ζ(½+it)` with `0 ≤ t ≤ T` and `(T+1)·k ≤ K·ℓ`: Selberg's `N₀(T) ≥ c·T log T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelFin3
import TDLean.Constructive.CxNearInt

namespace TDLean.Constructive

open Q

namespace Cx

/-- A rational within `1/(N+1)` of `π/2`. -/
theorem sel_pi_approx (N : Nat) : ∃ p : Q, R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc N)) :=
  ⟨_, abs_seq_le' _ _⟩

/-- Splitting `k ≥ B` as `k = Br + m`, `m < B`, `r ≥ 1`. -/
theorem sel_split {B k : Nat} (hB : 1 ≤ B) (hk : B ≤ k) : ∃ r m, 1 ≤ r ∧ m < B ∧ k = B * r + m := by
  refine ⟨k / B, k % B, ?_, Nat.mod_lt _ hB, (Nat.div_add_mod k B).symm⟩
  rcases Nat.eq_zero_or_pos (k / B) with h | h
  · have e := Nat.div_add_mod k B
    rw [h, Nat.mul_zero, Nat.zero_add] at e
    have := Nat.mod_lt k hB
    omega
  · exact h

/-- The interpolation inequality: `(T+1)·k ≤ 27·2^a·2^B·(9r·2^{Br})` for `T + 1 < 2^{k+1}`, `k = Br + m`, `m < B`,
`B = 120·2^a`. -/
theorem sel_interp_nat {a r m k T B : Nat} (hBd : B = 120 * 2 ^ a) (hr : 1 ≤ r) (hm : m < B) (hk : k = B * r + m)
    (hT : T + 1 < 2 ^ (k + 1)) : (T + 1) * k ≤ 27 * 2 ^ a * 2 ^ B * (9 * r * 2 ^ (B * r)) := by
  have hpw : ∀ x y : Nat, x ≤ y → 2 ^ x ≤ 2 ^ y := fun x y h => Nat.pow_le_pow_right (by decide) h
  have hk1 : k + 1 ≤ B * r + B := by omega
  have hBr : B ≤ B * r := Nat.le_mul_of_pos_right _ hr
  have hk2 : k ≤ 2 * (B * r) := by omega
  have hT' : T + 1 ≤ 2 ^ (B * r) * 2 ^ B := by
    rw [← pow_add]; exact Nat.le_trans (Nat.le_of_lt hT) (hpw _ _ hk1)
  calc (T + 1) * k ≤ (2 ^ (B * r) * 2 ^ B) * (2 * (B * r)) := Nat.mul_le_mul hT' hk2
    _ = 240 * 2 ^ a * 2 ^ B * (r * 2 ^ (B * r)) := by rw [hBd]; ring
    _ ≤ 243 * 2 ^ a * 2 ^ B * (r * 2 ^ (B * r)) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    _ = 27 * 2 ^ a * 2 ^ B * (9 * r * 2 ^ (B * r)) := by ring

/-- **Selberg's positive proportion at every height.** Under Selberg's condition `2^{52}G²c_S ≤ 2^a`, put
`B = 120·2^a`. For `k ≥ B` and `2^k ≤ T + 1 < 2^{k+1}` there is a δ-separated list of `ℓ` zeros of `ζ(½+it)`,
`0 ≤ t ≤ T`, with `(T+1)·k ≤ 27·2^a·2^B·2^{58}G²c_S·ℓ`. -/
theorem selberg_interp {a : Nat} (hsel : 2 ^ 52 * (selG * selG * cSN) ≤ 2 ^ a) {k T : Nat}
    (hk : 120 * 2 ^ a ≤ k) (hT1 : 2 ^ k ≤ T + 1) (hT2 : T + 1 < 2 ^ (k + 1)) :
    ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ 0) γ ∧ R.Le γ (R.ofQ (mq T))) ∧
      (∃ δ : Q, Q.Lt 0 δ ∧ gapsDesc (R.ofQ δ) l) ∧
      (T + 1) * k ≤ 27 * 2 ^ a * 2 ^ (120 * 2 ^ a) * (2 ^ 58 * (selG * selG * cSN)) * l.length := by
  obtain ⟨B, hBd⟩ : ∃ B, B = 120 * 2 ^ a := ⟨_, rfl⟩
  rw [← hBd] at hk ⊢
  have hB : 1 ≤ B := by rw [hBd]; exact Nat.mul_pos (by decide) Nat.one_le_two_pow
  obtain ⟨r, m, hr, hm, hkd⟩ := sel_split hB hk
  obtain ⟨p, hp⟩ := sel_pi_approx (8 * schK a r + 7)
  obtain ⟨l, hl1, hl2, hl3⟩ := selberg_count hr hsel hp
  clear hsel hp
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = 2 ^ 58 * (selG * selG * cSN) := ⟨_, rfl⟩
  rw [← hKc] at hl3 ⊢
  have hI : 40 * schI a r = B * r := by unfold schI schS; rw [hBd]; ring
  rw [hI] at hl3
  have hTT : schT a r ≤ T := by
    have h1 : 2 ^ (B * r) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : schT a r + 1 = 2 ^ (B * r) := by unfold schT; rw [hI]; exact two_pow_sub_one_add _
    omega
  refine ⟨l, fun γ hγ => ?_, hl2, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hl1 γ hγ
    exact ⟨h1, h2, R.le_trans h3 (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hTT)))⟩
  · refine Nat.le_trans (sel_interp_nat hBd hr hm hkd hT2) ?_
    calc 27 * 2 ^ a * 2 ^ B * (9 * r * 2 ^ (B * r)) ≤ 27 * 2 ^ a * 2 ^ B * (Kc * l.length) :=
          Nat.mul_le_mul_left _ hl3
      _ = 27 * 2 ^ a * 2 ^ B * Kc * l.length := by ring

/-- **Selberg's theorem `N₀(T) ≥ c·T log T`**, constructively: there are explicit `K` and `k₀` such that for every
height `T` with `2^k ≤ T + 1 < 2^{k+1}`, `k ≥ k₀`, at least `(T+1)·k / K` zeros of `ζ(½+it)` with `0 ≤ t ≤ T` are
exhibited, pairwise δ-separated. -/
theorem selberg_positive :
    ∃ K k0 : Nat, ∀ k T : Nat, k0 ≤ k → 2 ^ k ≤ T + 1 → T + 1 < 2 ^ (k + 1) →
      ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ 0) γ ∧ R.Le γ (R.ofQ (mq T))) ∧
        (∃ δ : Q, Q.Lt 0 δ ∧ gapsDesc (R.ofQ δ) l) ∧ (T + 1) * k ≤ K * l.length := by
  obtain ⟨X, hXd⟩ : ∃ X, X = 2 ^ 52 * (selG * selG * cSN) := ⟨_, rfl⟩
  have hX : 2 ^ 52 * (selG * selG * cSN) ≤ 2 ^ X := by rw [← hXd]; exact Nat.le_of_lt Nat.lt_two_pow_self
  exact ⟨27 * 2 ^ X * 2 ^ (120 * 2 ^ X) * (2 ^ 58 * (selG * selG * cSN)), 120 * 2 ^ X, fun k T hk h1 h2 => selberg_interp hX hk h1 h2⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxSelFin4 -- **H6 (Selberg): positive proportion at every height** (W714, W715).

  W715: the count of `CxSelFin3` holds at every special height `T + 1 = 2^{120 s}`, `s ≥ 2^{52}G²c_S` (the window
  `r = ⌊s/(2^{52}G²c_S)⌋` adapts to `s`). Consecutive special heights differ by the fixed factor `2^{120}`, so
  monotonicity in `T` gives the count at every height with the constant worsened only by `2^{120}` (W714 lost
  `2^{120·2^a}` with `2^a ≥ 2^{52}G²c_S`). For `2^k ≤ T + 1 < 2^{k+1}` and `k ≥ 120·2^{52}G²c_S` there is a δ-separated
  list of `ℓ` zeros of `ζ(½+it)` with `0 ≤ t ≤ T` and `(T+1)·k ≤ 54·2^{231}(G²c_S)²·ℓ`: Selberg's `N₀(T) ≥ c·T log T`
  with `c` polynomial in `G²c_S`.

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

/-- Splitting `k ≥ 120 A` as `k = 120 s + m`, `m < 120`, and `s = A r + j`, `j < A`, `r ≥ 1`. -/
theorem sel_split2 {A k : Nat} (hA : 1 ≤ A) (hk : 120 * A ≤ k) :
    ∃ s m r, k = 120 * s + m ∧ m < 120 ∧ 1 ≤ r ∧ A * r ≤ s ∧ s ≤ 2 * (A * r) := by
  refine ⟨k / 120, k % 120, k / 120 / A, (Nat.div_add_mod k 120).symm, Nat.mod_lt _ (by decide), ?_, ?_, ?_⟩
  · have h1 : A ≤ k / 120 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    exact (Nat.le_div_iff_mul_le hA).mpr (by omega)
  · rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  · have h1 : A ≤ k / 120 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have h2 : 1 ≤ k / 120 / A := (Nat.le_div_iff_mul_le hA).mpr (by omega)
    have h3 := Nat.lt_div_mul_add (a := k / 120) hA
    have h4 : A ≤ k / 120 / A * A := Nat.le_trans (by omega) (Nat.mul_le_mul_right A h2)
    rw [Nat.mul_comm A (k / 120 / A)]; omega

/-- The interpolation inequality: `(T+1)·k ≤ 54·2^{120}·A·(9r·2^{120 s})` for `T + 1 < 2^{k+1}`, `k = 120 s + m`,
`m < 120`, `s ≤ 2Ar`. -/
theorem sel_interp_nat {A r s m k T : Nat} (hs1 : 1 ≤ s) (hsr : s ≤ 2 * (A * r)) (hm : m < 120)
    (hk : k = 120 * s + m) (hT : T + 1 < 2 ^ (k + 1)) : (T + 1) * k ≤ 54 * 2 ^ 120 * A * (9 * r * 2 ^ (120 * s)) := by
  have hpw : ∀ x y : Nat, x ≤ y → 2 ^ x ≤ 2 ^ y := fun x y h => Nat.pow_le_pow_right (by decide) h
  have hT' : T + 1 ≤ 2 ^ (120 * s) * 2 ^ 120 := by
    rw [← pow_add]; exact Nat.le_trans (Nat.le_of_lt hT) (hpw _ _ (by omega))
  have hk2 : k ≤ 480 * (A * r) := by omega
  calc (T + 1) * k ≤ (2 ^ (120 * s) * 2 ^ 120) * (480 * (A * r)) := Nat.mul_le_mul hT' hk2
    _ = 480 * 2 ^ 120 * A * (r * 2 ^ (120 * s)) := by ring
    _ ≤ 486 * 2 ^ 120 * A * (r * 2 ^ (120 * s)) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    _ = 54 * 2 ^ 120 * A * (9 * r * 2 ^ (120 * s)) := by ring

/-- **Selberg's positive proportion at every height** (W715). For `k ≥ 120·2^{52}G²c_S` and
`2^k ≤ T + 1 < 2^{k+1}` there is a δ-separated list of `ℓ` zeros of `ζ(½+it)`, `0 ≤ t ≤ T`, with
`(T+1)·k ≤ 54·2^{120}·(2^{52}G²c_S)·(2^{59}G²c_S)·ℓ`. -/
theorem selberg_interp {k T : Nat} (hk : 120 * (2 ^ 52 * (selG * selG * cSN)) ≤ k) (hT1 : 2 ^ k ≤ T + 1)
    (hT2 : T + 1 < 2 ^ (k + 1)) :
    ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ 0) γ ∧ R.Le γ (R.ofQ (mq T))) ∧
      (∃ δ : Q, Q.Lt 0 δ ∧ gapsDesc (R.ofQ δ) l) ∧
      (T + 1) * k ≤ 54 * 2 ^ 120 * (2 ^ 52 * (selG * selG * cSN)) * (2 ^ 59 * (selG * selG * cSN)) * l.length := by
  obtain ⟨A, hAd⟩ : ∃ A, A = 2 ^ 52 * (selG * selG * cSN) := ⟨_, rfl⟩
  rw [← hAd] at hk ⊢
  have hA : 1 ≤ A := by
    rw [hAd]; exact Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _))
      (Nat.one_le_pow _ _ (Nat.succ_pos _))) cSN_pos)
  obtain ⟨s, m, r, hkd, hm, hr, hAr, hsr⟩ := sel_split2 hA hk
  have hs1 : 1 ≤ s := Nat.le_trans (Nat.mul_le_mul hA hr) hAr
  obtain ⟨p, hp⟩ := sel_pi_approx (8 * schK s r + 7)
  have hsel : 2 ^ 52 * (selG * selG * cSN) * r ≤ s := by rw [← hAd]; exact hAr
  obtain ⟨l, hl1, hl2, hl3⟩ := selberg_count hr hsel hp
  clear hsel hp
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = 2 ^ 59 * (selG * selG * cSN) := ⟨_, rfl⟩
  rw [← hKc] at hl3 ⊢
  have hI : 40 * schI s r = 120 * s := by unfold schI schS; ring
  rw [hI] at hl3
  have hTT : schT s r ≤ T := by
    have h1 : 2 ^ (120 * s) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : schT s r + 1 = 2 ^ (120 * s) := by unfold schT; rw [hI]; exact two_pow_sub_one_add _
    omega
  refine ⟨l, fun γ hγ => ?_, hl2, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hl1 γ hγ
    exact ⟨h1, h2, R.le_trans h3 (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hTT)))⟩
  · refine Nat.le_trans (sel_interp_nat hs1 hsr hm hkd hT2) ?_
    calc 54 * 2 ^ 120 * A * (9 * r * 2 ^ (120 * s)) ≤ 54 * 2 ^ 120 * A * (Kc * l.length) :=
          Nat.mul_le_mul_left _ hl3
      _ = 54 * 2 ^ 120 * A * Kc * l.length := by ring

/-- **Selberg's theorem `N₀(T) ≥ c·T log T`**, constructively: there are explicit `K` and `k₀` such that for every
height `T` with `2^k ≤ T + 1 < 2^{k+1}`, `k ≥ k₀`, at least `(T+1)·k / K` zeros of `ζ(½+it)` with `0 ≤ t ≤ T` are
exhibited, pairwise δ-separated. Here `K = 54·2^{231}(G²c_S)²`, `k₀ = 120·2^{52}G²c_S` (`selberg_interp`). -/
theorem selberg_positive :
    ∃ K k0 : Nat, ∀ k T : Nat, k0 ≤ k → 2 ^ k ≤ T + 1 → T + 1 < 2 ^ (k + 1) →
      ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ 0) γ ∧ R.Le γ (R.ofQ (mq T))) ∧
        (∃ δ : Q, Q.Lt 0 δ ∧ gapsDesc (R.ofQ δ) l) ∧ (T + 1) * k ≤ K * l.length :=
  ⟨_, _, fun _ _ hk h1 h2 => selberg_interp hk h1 h2⟩

end Cx

end TDLean.Constructive

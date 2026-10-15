/-
  TDLean.Spectral.ZetaNTBound

  ORACLE: spectral-theory/ZetaNTBound.v

  WHAT IS PROVED. All 8 Rocq results and the definitions `WM`, `below`. An UPPER bound for
  the number of zeros of ζ in the strip at heights `3 ≤ Im z ≤ T`, by covering `[3, T]` with
  `k + 1` windows of height `11/10` and applying `ZetaWindowCount.zeta_window_count` to each:
  * `WM T`: a monotone majorant of the per-window bound `Wbnd` (`Wbnd_le_WM`, `WM_mono`,
    `WM_nonneg`, with `lnq_pos`, `Mcirc_mono`, `ln2T_nonneg`).
  * `zeta_N_bound_k`, `zeta_N_bound`: for `3 ≤ T ≤ 3 + 11k/10`, a duplicate-free list of
    zeros of `zF` with `0 < Re < 1` and `3 ≤ Im ≤ T` has length `≤ 2 (k + 1) WM T`.
  Transcription: `NoDup` is `List.Nodup`, `INR (length L)` is `(L.length : ℝ)`, `ln` is
  `Real.log` (at positive arguments), `filter (below T')` is `List.filter`.

  BEYOND ROCQ.
  * `NSet T`: the zeros of `ζ = TDLean.Zeta.zetaCont` with `0 < Re < 1`, `3 ≤ Im ≤ T`.
    `NSet_finite_ncard`: it is finite with `ncard ≤ 2 (k + 1) WM T` (`T ≤ 3 + 11k/10`).
  * `WM_le_log`: `WM T ≤ 11 log T / log (11/9)` for `T ≥ 3`.
  * **`NSet_ncard_le_T_log_T`**: `ncard (NSet T) ≤ (22 / log (11/9)) · T log T` for `T ≥ 3`,
    the order `N(T) = O(T log T)` of Riemann–von Mangoldt, with an explicit (poor) constant.

  FINDINGS. All true, none vacuous (the windows contain the zero in `(14, 15)`,
  `ZetaWindowCount.window_14_15_nonempty`). What is proved is only an UPPER bound of order
  `T log T`, not the asymptotic `N(T) = (T/2π) log (T/2πe) + O(log T)`, and no lower bound.
  Heights `0 ≤ Im < 3` are not counted (there are no zeros there, but that is not proved
  here). Nothing about where in the strip the zeros lie; nothing about RH.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaWindowCount

namespace TDLean.Spectral.ZetaNTBound

open TDLean.Spectral.ZetaFn (zF)
open TDLean.Spectral.ZetaWindowCount (Mcirc Lcen Wbnd zeta_window_count filter_split_length
  Mcirc_pos)

/-! ## 1. a monotone majorant for the per-window bound -/

/-- ORACLE (definition): spectral-theory/ZetaNTBound.v : WM.
`(log (2 Mcirc T) − log 3 + (log 1000 + log (343 (log (2T) + 10)))/4) / log (11/9)`. -/
noncomputable def WM (T : ℝ) : ℝ :=
  (Real.log (2 * Mcirc T) - Real.log 3 +
    (Real.log 1000 + Real.log (343 * (Real.log (2 * T) + 10))) / 4) / Real.log (11 / 9)

/-- ORACLE: spectral-theory/ZetaNTBound.v : lnq_pos. -/
theorem lnq_pos : 0 < Real.log (11 / 9) := Real.log_pos (by norm_num)

/-- ORACLE: spectral-theory/ZetaNTBound.v : Mcirc_mono. -/
theorem Mcirc_mono (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) : Mcirc a ≤ Mcirc b := by
  unfold Mcirc
  have H1 : (a + 59 / 20) * (a + 79 / 20) ≤ (b + 59 / 20) * (b + 79 / 20) := by nlinarith
  have : 0 ≤ b + 79 / 20 := by linarith
  gcongr

/-- ORACLE: spectral-theory/ZetaNTBound.v : ln2T_nonneg. -/
theorem ln2T_nonneg (T : ℝ) (HT : 3 ≤ T) : 0 ≤ Real.log (2 * T) :=
  Real.log_nonneg (by linarith)

private theorem log343_mono (a b : ℝ) (Ha : 3 ≤ a) (Hab : a ≤ b) :
    Real.log (343 * (Real.log (2 * a) + 10)) ≤ Real.log (343 * (Real.log (2 * b) + 10)) := by
  have h0 := ln2T_nonneg a Ha
  have h1 : Real.log (2 * a) ≤ Real.log (2 * b) := Real.log_le_log (by linarith) (by linarith)
  exact Real.log_le_log (by positivity) (by linarith)

/-- ORACLE: spectral-theory/ZetaNTBound.v : Wbnd_le_WM. -/
theorem Wbnd_le_WM (tj T : ℝ) (H3 : 3 ≤ tj) (HT : tj ≤ T) : Wbnd tj ≤ WM T := by
  have HM1 := Mcirc_pos tj H3
  have Ha : Real.log (2 * Mcirc tj) ≤ Real.log (2 * Mcirc T) :=
    Real.log_le_log (by linarith) (by linarith [Mcirc_mono tj T (by linarith) HT])
  have Hb : Real.log 3 ≤ Real.log tj := Real.log_le_log (by norm_num) H3
  have Hc := log343_mono tj T H3 HT
  unfold Wbnd WM Lcen
  exact div_le_div_of_nonneg_right (by linarith) lnq_pos.le

/-- ORACLE: spectral-theory/ZetaNTBound.v : WM_mono. -/
theorem WM_mono (T1 T2 : ℝ) (H3 : 3 ≤ T1) (H12 : T1 ≤ T2) : WM T1 ≤ WM T2 := by
  have HM1 := Mcirc_pos T1 H3
  have Ha : Real.log (2 * Mcirc T1) ≤ Real.log (2 * Mcirc T2) :=
    Real.log_le_log (by linarith) (by linarith [Mcirc_mono T1 T2 (by linarith) H12])
  have Hc := log343_mono T1 T2 H3 H12
  unfold WM
  exact div_le_div_of_nonneg_right (by linarith) lnq_pos.le

/-- ORACLE: spectral-theory/ZetaNTBound.v : WM_nonneg. -/
theorem WM_nonneg (T : ℝ) (HT : 3 ≤ T) : 0 ≤ WM T := by
  have Hl := ln2T_nonneg T HT
  have HM : 3 ≤ 2 * Mcirc T := by
    unfold Mcirc
    have h1 : (1 : ℝ) ≤ T + 79 / 20 := by linarith
    have h2 : (2⁻¹ : ℝ) ≤ 2⁻¹ + 6⁻¹ * ((T + 59 / 20) * (T + 79 / 20)) * 5 := by
      have : 0 ≤ (T + 59 / 20) * (T + 79 / 20) := by
        have : 0 ≤ T + 59 / 20 := by linarith
        positivity
      linarith
    have := mul_le_mul h1 h2 (by norm_num) (by linarith)
    linarith
  have Ha : Real.log 3 ≤ Real.log (2 * Mcirc T) := Real.log_le_log (by norm_num) HM
  have Hb : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
  have Hc : 0 ≤ Real.log (343 * (Real.log (2 * T) + 10)) := Real.log_nonneg (by nlinarith)
  unfold WM
  exact div_nonneg (by linarith) lnq_pos.le

/-! ## 2. the covering induction -/

/-- ORACLE (definition): spectral-theory/ZetaNTBound.v : below. `Im z ≤ T'` as a boolean. -/
noncomputable def below (T' : ℝ) (z : ℂ) : Bool := if z.im ≤ T' then true else false

theorem below_iff (T' : ℝ) (z : ℂ) : below T' z = true ↔ z.im ≤ T' := by
  unfold below; split_ifs with h <;> simp [h]

/-- The hypothesis on the list: zeros of `zF` in the strip at heights `[3, T]`. -/
def InStripBelow (T : ℝ) (z : ℂ) : Prop :=
  zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3 ≤ z.im ∧ z.im ≤ T

private theorem single_window (T : ℝ) (L : List ℂ) (HT3 : 3 ≤ T) (HT : T ≤ 71 / 20)
    (Hnd : L.Nodup) (Hz : ∀ z ∈ L, InStripBelow T z) : (L.length : ℝ) ≤ 2 * WM T := by
  have Hcov := zeta_window_count 3 L le_rfl Hnd fun z hz => by
    obtain ⟨Ha, Hb, Hc, Hd, He⟩ := Hz z hz
    exact ⟨Ha, Hb, Hc, by rw [abs_le]; constructor <;> linarith⟩
  linarith [Wbnd_le_WM 3 T le_rfl HT3]

/-- ORACLE: spectral-theory/ZetaNTBound.v : zeta_N_bound_k.
For `3 ≤ T ≤ 3 + 11k/10`, a duplicate-free list of zeros of `zF` with `0 < Re < 1`,
`3 ≤ Im ≤ T` has length `≤ (k + 1) · 2 WM T` (an upper bound only). -/
theorem zeta_N_bound_k (k : ℕ) (T : ℝ) (L : List ℂ) (HT3 : 3 ≤ T)
    (HTk : T ≤ 3 + 11 / 10 * k) (Hnd : L.Nodup)
    (Hz : ∀ z ∈ L, zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3 ≤ z.im ∧ z.im ≤ T) :
    (L.length : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (2 * WM T) := by
  induction k generalizing T L with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero] at HTk
    have := single_window T L HT3 (by linarith) Hnd Hz
    simpa using this
  | succ k IH =>
    have HW0 := WM_nonneg T HT3
    by_cases Hsmall : T ≤ 3 + 11 / 10 * k
    · have HIH := IH T L HT3 Hsmall Hnd Hz
      have Hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      nlinarith
    push_neg at Hsmall
    by_cases Hbig2 : 71 / 20 ≤ T
    · set T' : ℝ := 3 + 11 / 10 * k with hT'
      have Hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have HT'3 : 3 ≤ T' := by rw [hT']; linarith
      have HT'T : T' ≤ T := Hsmall.le
      have Hgap : T - T' ≤ 11 / 10 := by rw [hT']; push_cast at HTk; linarith
      set Lr := L.filter (below T')
      set Lt := L.filter fun z => !below T' z
      have Hsplit : Lr.length + Lt.length = L.length := filter_split_length _ L
      have HLr : (Lr.length : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (2 * WM T') := by
        refine IH T' Lr HT'3 le_rfl (Hnd.filter _) fun z hz => ?_
        obtain ⟨HinL, Hf⟩ := List.mem_filter.1 hz
        obtain ⟨Ha, Hb, Hc, Hd, _⟩ := Hz z HinL
        exact ⟨Ha, Hb, Hc, Hd, (below_iff T' z).1 Hf⟩
      have HLt : (Lt.length : ℝ) ≤ 2 * Wbnd (T - 11 / 20) := by
        refine zeta_window_count (T - 11 / 20) Lt (by linarith) (Hnd.filter _) fun z hz => ?_
        obtain ⟨HinL, Hf⟩ := List.mem_filter.1 hz
        obtain ⟨Ha, Hb, Hc, Hd, He⟩ := Hz z HinL
        have Hlt : T' < z.im := by
          by_contra h
          push_neg at h
          simp [(below_iff T' z).2 h] at Hf
        exact ⟨Ha, Hb, Hc, by rw [abs_le]; constructor <;> linarith⟩
      have HW1 := Wbnd_le_WM (T - 11 / 20) T (by linarith) (by linarith)
      have HW2 := WM_mono T' T HT'3 HT'T
      have Hchain : (L.length : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (2 * WM T) + 2 * WM T := by
        rw [← Hsplit, Nat.cast_add]
        have : ((k + 1 : ℕ) : ℝ) * (2 * WM T') ≤ ((k + 1 : ℕ) : ℝ) * (2 * WM T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      push_cast at Hchain ⊢
      linarith
    · push_neg at Hbig2
      have H1 := single_window T L HT3 Hbig2.le Hnd Hz
      have H2 : (1 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith

/-- ORACLE: spectral-theory/ZetaNTBound.v : zeta_N_bound.
For `3 ≤ T ≤ 3 + 11k/10`, a duplicate-free list of zeros of `zF` with `0 < Re < 1`,
`3 ≤ Im ≤ T` has length `≤ 2 (k + 1) WM T` (an upper bound only). -/
theorem zeta_N_bound (k : ℕ) (T : ℝ) (L : List ℂ) (HT3 : 3 ≤ T)
    (HTk : T ≤ 3 + 11 / 10 * k) (Hnd : L.Nodup)
    (Hz : ∀ z ∈ L, zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3 ≤ z.im ∧ z.im ≤ T) :
    (L.length : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * WM T := by
  have := zeta_N_bound_k k T L HT3 HTk Hnd Hz
  linarith

/-! ## Beyond Rocq: the zero set, and `N(T) = O(T log T)` -/

/-- The zeros of `ζ = TDLean.Zeta.zetaCont` with `0 < Re < 1` and `3 ≤ Im ≤ T`. -/
def NSet (T : ℝ) : Set ℂ :=
  {z | TDLean.Zeta.zetaCont z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3 ≤ z.im ∧ z.im ≤ T}

theorem mem_NSet_iff (T : ℝ) (z : ℂ) :
    z ∈ NSet T ↔ zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3 ≤ z.im ∧ z.im ≤ T := by
  have key : ∀ (h1 : 0 < z.re) (h2 : z.re < 1), zF z = TDLean.Zeta.zetaCont z := fun h1 h2 =>
    ZetaFn.zF_eq_zetaCont ⟨h1, ZetaWindowCount.strip_ne1 z h1 h2⟩
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨by rwa [key h1 h2], h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨by rwa [← key h1 h2], h1, h2, h3⟩

/-- **`NSet T` is finite with `ncard ≤ 2 (k + 1) WM T`** when `3 ≤ T ≤ 3 + 11k/10`. -/
theorem NSet_finite_ncard (k : ℕ) (T : ℝ) (HT3 : 3 ≤ T) (HTk : T ≤ 3 + 11 / 10 * k) :
    (NSet T).Finite ∧ ((NSet T).ncard : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * WM T := by
  have Hcard : ∀ s : Finset ℂ, ↑s ⊆ NSet T → (s.card : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * WM T := by
    intro s hs
    have h := zeta_N_bound k T s.toList HT3 HTk s.nodup_toList fun z hz =>
      (mem_NSet_iff T z).1 (hs (Finset.mem_toList.1 hz))
    rwa [Finset.length_toList] at h
  have hfin : (NSet T).Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ((k + 1 : ℕ) : ℝ) * WM T)
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have := Hcard s hs
    rw [hc] at this; linarith
  refine ⟨hfin, ?_⟩
  have h := Hcard hfin.toFinset (by simp)
  rwa [← Set.ncard_eq_toFinset_card _ hfin] at h

/-- `WM T ≤ 11 log T / log (11/9)` for `T ≥ 3`. -/
theorem WM_le_log (T : ℝ) (HT : 3 ≤ T) : WM T ≤ 11 * Real.log T / Real.log (11 / 9) := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hT3 : (27 : ℝ) ≤ T ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) HT 3; norm_num at this; exact this
  have hT7 : (2187 : ℝ) ≤ T ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num) HT 7; norm_num at this; exact this
  have hpow : ∀ n : ℕ, Real.log (T ^ n) = n * Real.log T := fun n => by rw [Real.log_pow]
  -- `2 Mcirc T ≤ T⁷`
  have HM : 2 * Mcirc T ≤ T ^ 7 := by
    have hM : Mcirc T ≤ 17 * T ^ 3 := by
      unfold Mcirc
      have h1 : T + 79 / 20 ≤ 3 * T := by linarith
      have h2 : T + 59 / 20 ≤ 2 * T := by linarith
      have h3 : (T + 59 / 20) * (T + 79 / 20) ≤ 6 * T ^ 2 := by nlinarith
      have h4 : 2⁻¹ + 6⁻¹ * ((T + 59 / 20) * (T + 79 / 20)) * 5 ≤ 2⁻¹ + 5 * T ^ 2 := by
        linarith
      have h5 : (T + 79 / 20) * (2⁻¹ + 6⁻¹ * ((T + 59 / 20) * (T + 79 / 20)) * 5)
          ≤ 3 * T * (2⁻¹ + 5 * T ^ 2) :=
        mul_le_mul h1 h4 (by positivity) (by positivity)
      nlinarith
    have hT4 : (81 : ℝ) ≤ T ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) HT 4; norm_num at this; exact this
    have h7 : T ^ 7 = T ^ 3 * T ^ 4 := by ring
    nlinarith
  have Ha : Real.log (2 * Mcirc T) ≤ 7 * Real.log T := by
    have := Real.log_le_log (by linarith [Mcirc_pos T HT]) HM
    rw [hpow] at this; exact_mod_cast this
  have Hb : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have Hc : Real.log 1000 ≤ 7 * Real.log T := by
    have := Real.log_le_log (by norm_num) (show (1000 : ℝ) ≤ T ^ 7 by linarith)
    rw [hpow] at this; exact_mod_cast this
  have Hd : Real.log (343 * (Real.log (2 * T) + 10)) ≤ 8 * Real.log T := by
    have hl : Real.log (2 * T) ≤ 2 * T := (Real.log_le_sub_one_of_pos (by linarith)).trans
      (by linarith)
    have hl0 := ln2T_nonneg T HT
    have h8 : 343 * (Real.log (2 * T) + 10) ≤ T ^ 8 := by
      have : (2187 : ℝ) * T ≤ T ^ 8 := by
        rw [pow_succ]; nlinarith
      nlinarith
    have := Real.log_le_log (by positivity) h8
    rw [hpow] at this; exact_mod_cast this
  unfold WM
  refine div_le_div_of_nonneg_right ?_ lnq_pos.le
  linarith

/-- **`N(T) = O(T log T)`** (upper bound only): for `T ≥ 3`, the zeros of ζ with
`0 < Re < 1`, `3 ≤ Im ≤ T` number at most `(22 / log (11/9)) · T log T`. -/
theorem NSet_ncard_le_T_log_T (T : ℝ) (HT : 3 ≤ T) :
    (NSet T).Finite ∧
      ((NSet T).ncard : ℝ) ≤ 22 / Real.log (11 / 9) * (T * Real.log T) := by
  set x : ℝ := 10 * (T - 3) / 11
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by norm_num)
  set k := ⌈x⌉₊
  have hk1 : x ≤ k := Nat.le_ceil x
  have hk2 : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have HTk : T ≤ 3 + 11 / 10 * k := by simp only [x] at hk1; linarith
  obtain ⟨hfin, hle⟩ := NSet_finite_ncard k T HT HTk
  refine ⟨hfin, hle.trans ?_⟩
  have hk : ((k + 1 : ℕ) : ℝ) ≤ T := by push_cast; simp only [x] at hk2; linarith
  have HW0 := WM_nonneg T HT
  have HW := WM_le_log T HT
  have hq := lnq_pos
  calc 2 * ((k + 1 : ℕ) : ℝ) * WM T ≤ 2 * T * WM T := by gcongr
    _ ≤ 2 * T * (11 * Real.log T / Real.log (11 / 9)) := by gcongr
    _ = 22 / Real.log (11 / 9) * (T * Real.log T) := by ring

end TDLean.Spectral.ZetaNTBound

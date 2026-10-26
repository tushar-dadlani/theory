/-
  TDLean.Constructive.CxRHUniform -- **W442: the Riemann hypothesis, pointwise ⇒ uniform**.

  * `Cx.fin_max`, `Cx.fin_max2`: finitely many rates `∃ k` combine into one (monotone predicates).
  * `Cx.grid1`: every `x ∈ [a, a + I/(H+1)]` is within `2/(H+1)` of some grid point `a + i/(H+1)`, `i ≤ I`
    (an integer floor of a rational approximation).
  * `Cx.right_low`: `‖(s−1)ζ(s)‖ ≥ 1/12` on `Re s ≥ 2`.
  * **`Cx.rh_zfhpU`**: the pointwise Riemann hypothesis gives the uniform half-plane `Re s > 1/2`: the squares of
    `Cx.rh_local` at the grid centres `σ₀ + i·g + i(−S + l·g)` cover `{1/2 + 1/(m+1) ≤ Re s ≤ 5/2, ‖s‖ ≤ S}`, the rest of
    the half-plane has `Re s ≥ 2`, and one rate serves all.
  * **`Cx.rh_rhU`**, **`Cx.rh_iff_rhU`**: `RiemannHypothesis ⇔ RiemannHypothesisU` -- so the equivalences and
    consequences proved for the uniform form (`MertensHalf`, `ψ = x + O(x^{1/2+ε})`, Lindelöf) hold for plain RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHLocal
import TDLean.Constructive.CxOpen
import TDLean.Constructive.CxRHMertens
import TDLean.Constructive.CxPSZFH
import TDLean.Constructive.CxRHLindelof

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Finitely many rates -/

theorem fin_max {P : Nat → Nat → Prop} (hm : ∀ i k k', k ≤ k' → P i k → P i k') :
    ∀ I, (∀ i, i ≤ I → ∃ k, P i k) → ∃ K, ∀ i, i ≤ I → P i K
  | 0, h => by
    obtain ⟨k, hk⟩ := h 0 (Nat.le_refl 0)
    exact ⟨k, fun i hi => by rw [Nat.le_zero.1 hi]; exact hk⟩
  | I + 1, h => by
    obtain ⟨K, hK⟩ := fin_max hm I (fun i hi => h i (Nat.le_succ_of_le hi))
    obtain ⟨k, hk⟩ := h (I + 1) (Nat.le_refl _)
    refine ⟨K + k, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (I + 1) with hlt | hge
    · exact hm i K (K + k) (Nat.le_add_right _ _) (hK i (Nat.le_of_lt_succ hlt))
    · rw [show i = I + 1 by omega]; exact hm _ k (K + k) (Nat.le_add_left _ _) hk

theorem fin_max2 {P : Nat → Nat → Nat → Prop} (hm : ∀ i l k k', k ≤ k' → P i l k → P i l k') (I L : Nat)
    (h : ∀ i, i ≤ I → ∀ l, l ≤ L → ∃ k, P i l k) : ∃ K, ∀ i, i ≤ I → ∀ l, l ≤ L → P i l K :=
  fin_max (P := fun i k => ∀ l, l ≤ L → P i l k) (fun i k k' hk h l hl => hm i l k k' hk (h l hl)) I
    (fun i hi => fin_max (P := fun l k => P i l k) (fun l k k' hk h => hm i l k k' hk h) L (h i hi))

/-! ## A grid on an interval -/

/-- `ofQ((q − a)(H+1)) · 1/(H+1) = ofQ q − ofQ a`. -/
theorem grid_eqv (q a : Q) (H : Nat) : R.Eqv (R.ofQ ((q + -a) * mq (H + 1)) * R.ofQ (invSucc H)) (R.ofQ q + -R.ofQ a) :=
  RE.eqv [] (e1 := .mul (.const ((q + -a) * mq (H + 1))) (.const (invSucc H))) (e2 := .add (.const q) (.neg (.const a)))
    fun _ => by simp only [RE.ev]; qeq

/-- From `n ≤ (q − a)(H+1)`: `a + n/(H+1) ≤ q`. -/
theorem grid_lo {q a : Q} {H : Nat} {n : Q} (h : Q.Le n ((q + -a) * mq (H + 1))) :
    R.Le (R.ofQ (a + n * invSucc H)) (R.ofQ q) := by
  have h1 := R.mul_le_mul_nonneg (R.ofQ_le h) (R.ofQ_le (invSucc_nonneg H)) |> fun h => R.le_trans h (R.le_of_eqv (grid_eqv q a H))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + n * invSucc H)) (e2 := .add (.const a) (.mul (.const n) (.const (invSucc H))))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) h1) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const a) (.add (.const q) (.neg (.const a)))) (e2 := .const q) fun _ => by simp only [RE.ev]; qeq

/-- From `(q − a)(H+1) ≤ n`: `q ≤ a + n/(H+1)`. -/
theorem grid_hi {q a : Q} {H : Nat} {n : Q} (h : Q.Le ((q + -a) * mq (H + 1)) n) :
    R.Le (R.ofQ q) (R.ofQ (a + n * invSucc H)) := by
  have h1 := R.mul_le_mul_nonneg (R.ofQ_le h) (R.ofQ_le (invSucc_nonneg H)) |> fun h => R.le_trans (R.le_of_eqv (R.eqv_symm (grid_eqv q a H))) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl _) h1) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const a) (.mul (.const n) (.const (invSucc H)))) (e2 := .const (a + n * invSucc H)) fun _ => Q.eqv_refl _)))
  exact RE.eqv [] (e1 := .const q) (e2 := .add (.const a) (.add (.const q) (.neg (.const a)))) fun _ => by simp only [RE.ev]; qeq

/-- The integer floor of a rational: `⌊r⌋ ≤ r < ⌊r⌋ + 1`. -/
theorem qfloor_spec (r : Q) : Q.Le (ofInt (r.num / (r.den : Int))) r ∧ Q.Lt r (ofInt (r.num / (r.den : Int) + 1)) := by
  have hd : (0 : Int) < r.den := Int.ofNat_lt.mpr r.den_pos
  constructor
  · unfold Q.Le ofInt; simp only; have := Int.ediv_mul_le r.num (by omega : (r.den : Int) ≠ 0); push_cast; omega
  · unfold Q.Lt ofInt; simp only; have := Int.lt_ediv_add_one_mul_self r.num hd; push_cast; omega

theorem grid_tau (H : Nat) : Q.Le (invSucc (2 * H + 1)) (invSucc H) := invSucc_anti (by omega)

theorem lem_lo {x : R} {σ c b : Q} (hq : R.Le (R.ofQ b) x) (h : Q.Le (σ + -c) b) : R.Le (R.ofQ σ + -R.ofQ c) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const σ) (.neg (.const c))) (e2 := .const (σ + -c)) fun _ => Q.eqv_refl _))
    (R.le_trans (R.ofQ_le h) hq)

theorem lem_hi {x : R} {σ c b : Q} (hq : R.Le x (R.ofQ b)) (h : Q.Le b (σ + c)) : R.Le x (R.ofQ σ + R.ofQ c) :=
  R.le_trans hq (R.le_trans (R.ofQ_le h) (R.le_of_eqv (RE.eqv [] (e1 := .const (σ + c)) (e2 := .add (.const σ) (.const c))
    fun _ => Q.eqv_refl _)))

/-- **A grid on an interval**: every `x ∈ [a, a + I/(H+1)]` is within `2/(H+1)` of a grid point. -/
theorem grid1 {x : R} {a : Q} {H I : Nat} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ (a + mq I * invSucc H))) :
    ∃ i, i ≤ I ∧ R.Le (R.abs (x + -R.ofQ (a + mq i * invSucc H))) (R.ofQ (invSucc H + invSucc H)) := by
  have hq1 := seq_hi' x (2 * H + 1)
  have hq2 := seq_lo' x (2 * H + 1)
  generalize x.seq (2 * H + 1) = q at hq1 hq2
  obtain ⟨hf1, hf2⟩ := qfloor_spec ((q + -a) * mq (H + 1))
  generalize ((q + -a) * mq (H + 1)).num / (((q + -a) * mq (H + 1)).den : Int) = f at hf1 hf2
  have ht := grid_tau H
  have hg0 := invSucc_nonneg H
  have h2g : Q.Le (invSucc (2 * H + 1)) (invSucc H + invSucc H) := Q.le_trans ht (Q.le_add_of_nonneg_right hg0)
  rcases Int.lt_or_le f 0 with hneg | hpos
  · -- below the first point
    have hr : Q.Le ((q + -a) * mq (H + 1)) (mq 0) :=
      Q.le_trans (Q.le_of_lt hf2) (by unfold Q.Le mq ofInt; simp only; push_cast; omega)
    have hqa := R.ofQ_le_reflect (grid_hi hr)
    refine ⟨0, Nat.zero_le _, abs_win (c' := invSucc (2 * H + 1)) (lem_lo h1 ?_) (lem_hi hq1 (Q.add_le_add hqa (Q.le_refl _))) h2g⟩
    exact Q.le_of_eqv_of_le (a := a + -(invSucc H + invSucc H)) (by qeq) (Q.le_trans (qadd_l a (qneg_nonpos (Q.add_nonneg hg0 hg0)))
      (Q.le_of_le_of_eqv (Q.le_refl _) (show Q.Eqv (a + 0) a by qeq)))
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, f = (n : Int) := ⟨f.toNat, by omega⟩
    rcases Nat.lt_or_ge I n with hbig | hle
    · -- beyond the last point: impossible
      exfalso
      have hI : Q.Le (mq (I + 1)) ((q + -a) * mq (H + 1)) := Q.le_trans (ofInt_le (by omega)) hf1
      have hl := R.ofQ_le_reflect (grid_lo hI)
      have hx := R.ofQ_le_reflect (R.le_trans hq2 h2)
      have hc := Q.le_trans (Q.add_le_add hl (Q.le_refl (-invSucc (2 * H + 1)))) hx
      have e : Q.Eqv (a + mq (I + 1) * invSucc H + -invSucc (2 * H + 1)) ((a + mq I * invSucc H) + invSucc (2 * H + 1)) := by qeq
      exact Q.lt_irrefl _ (Q.lt_of_lt_of_le (Q.lt_add_of_pos (invSucc_pos' (2 * H + 1))) (Q.le_of_eqv_of_le e hc))
    · have hl := R.ofQ_le_reflect (grid_lo hf1)
      have hh := R.ofQ_le_reflect (grid_hi (Q.le_of_lt hf2))
      refine ⟨n, hle, abs_win (c' := invSucc H + invSucc (2 * H + 1)) (lem_lo hq2 ?_) (lem_hi hq1 ?_) (Q.add_le_add (Q.le_refl _) ht)⟩
      · exact Q.le_trans (qadd_l _ (qneg_mono h2g)) (Q.add_le_add hl (Q.le_refl _))
      · exact Q.le_trans (Q.add_le_add hh (Q.le_refl _)) (Q.le_of_eqv_of_le (Q.eqv_refl _) (Q.le_of_le_of_eqv (Q.le_refl _)
          (by unfold ofInt; qeq)))

/-! ## The right half -/

/-- **`‖(s−1)ζ(s)‖ ≥ 1/12` on `Re s ≥ 2`.** -/
theorem right_low {j S' : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S'))) (h2 : R.Le (R.ofQ 2) s.re) :
    R.Le (R.ofQ (invSucc 11)) (norm (zeta1 j S' s hs hS)) := by
  have hz : ZHalf 0 s := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0))) (e2 := .const 2)
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) h2
  have h1 : ZStrip 1 s := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) h2
  have hk : R.Le (R.ofQ 1) (norm (s + -ofR (R.ofQ 1))) := by
    have hre : R.Le (R.ofQ 1) (R.abs (s.re + -R.ofQ 1)) :=
      R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 2) (.neg (.const 1)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add h2 (R.le_refl _))) (R.le_abs_self' _)
    exact R.le_trans hre (abs_re_le (s + -ofR (R.ofQ 1)))
  have g : R.Le (R.ofQ (invSucc (2 * (0 + 2) + 2 - 1) * invSucc 1)) (norm (zeta1 1 S' s h1 hS)) :=
    G_right (j := 0) (S := S') hz hk h1 hS
  exact R.le_trans (R.ofQ_le q_twelve) (R.le_trans g (R.le_of_eqv (norm_respects (zeta1_resp h1 hS hs hS (eqv_refl _)))))

/-! ## Pointwise ⇒ uniform -/

/-- The grid: spacing `g = 1/(1280(m+1))`, `σ₀ = 1/2 + 1/(m+1)`. -/
abbrev rgH (m : Nat) : Nat := 1280 * m + 1279

theorem two_g (m : Nat) : Q.Eqv (invSucc (rgH m) + invSucc (rgH m)) (lh m) := by unfold lh q15; qeq

theorem sig_end (m : Nat) : Q.Eqv ((invSucc 1 + invSucc m) + mq (2560 * m + 1280) * invSucc (rgH m)) rq52 := by unfold rq52; qeq

theorem t_end (m S : Nat) : Q.Eqv (-(mq S) + mq (2560 * S * (m + 1)) * invSucc (rgH m)) (mq S) := by qeq

theorem P_mono {P : Cx → Prop} (k k' : Nat) (hk : k ≤ k')
    (h : ∀ s, P s → ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))), R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS))) :
    ∀ s, P s → ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))), R.Le (R.ofQ (invSucc k')) (norm (zeta1 j' S' s hs hS)) :=
  fun s hP j' S' hs hS => R.le_trans (R.ofQ_le (invSucc_anti hk)) (h s hP j' S' hs hS)

/-- **The pointwise Riemann hypothesis gives the uniform zero-free half-plane `Re s > 1/2`.** -/
theorem rh_zfhpU (hRH : RiemannHypothesis) : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1)) := fun m S => by
  have hloc : ∀ i, i ≤ 2560 * m + 1280 → ∀ l, l ≤ 2560 * S * (m + 1) → ∃ k, ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))) (R.ofQ (lh m)) ∧
        R.Le (R.abs (s.im + -R.ofQ (-(mq S) + mq l * invSucc (rgH m)))) (R.ofQ (lh m))) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := fun i hi l hl => by
    have hσ1 : Q.Le (invSucc 1 + invSucc m) ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) :=
      Q.le_add_of_nonneg_right (qms_nonneg _ _)
    have hσ2 : Q.Le ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) rq52 :=
      Q.le_trans (qadd_l _ (qms_le hi)) (Q.le_of_le_of_eqv (Q.le_refl _) (sig_end m))
    have hy : Q.Le (Q.abs (-(mq S) + mq l * invSucc (rgH m))) (mq S) :=
      qabs_le_of (Q.le_add_of_nonneg_right (qms_nonneg _ _)) (Q.le_trans (qadd_l _ (qms_le hl))
        (Q.le_of_le_of_eqv (Q.le_refl _) (t_end m S)))
    obtain ⟨k, hk⟩ := rh_local hRH m S hσ1 hσ2 hy
    exact ⟨k, fun s hsq => hk s hsq.1 hsq.2⟩
  obtain ⟨K, hK⟩ := fin_max2 (P := fun i l k => ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))) (R.ofQ (lh m)) ∧
        R.Le (R.abs (s.im + -R.ofQ (-(mq S) + mq l * invSucc (rgH m)))) (R.ofQ (lh m))) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)))
    (fun i l k k' hk h => P_mono k k' hk h) _ _ hloc
  refine ⟨K + 11, fun j S' s hs hS' hSs hre => ?_⟩
  by_cases hq : Q.Le (s.re.seq 7) ⟨9, 4, by decide⟩
  · -- the grid
    have hre' : R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + invSucc m)) (e2 := .add (.const (invSucc 1)) (.const (invSucc m)))
        fun _ => Q.eqv_refl _)) hre
    have hr2 : R.Le s.re (R.ofQ ((invSucc 1 + invSucc m) + mq (2560 * m + 1280) * invSucc (rgH m))) :=
      R.le_trans (seq_hi' _ 7) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _))
        (Q.le_of_le_of_eqv (by unfold rq52 Q.Le invSucc; decide) (Q.eqv_symm (sig_end m)))))
    obtain ⟨i, hi, hir⟩ := grid1 hre' hr2
    have him := R.le_trans (abs_im_le s) hSs
    have hi1 : R.Le (R.ofQ (-(mq S))) s.im :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq S))) (e2 := .neg (.const (mq S))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.neg_le_neg him) (negabs_le _))
    have hi2 : R.Le s.im (R.ofQ (-(mq S) + mq (2560 * S * (m + 1)) * invSucc (rgH m))) :=
      R.le_trans (R.le_abs_self' _) (R.le_trans him (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_refl _) (Q.eqv_symm (t_end m S)))))
    obtain ⟨l, hl, hil⟩ := grid1 hi1 hi2
    have hg := R.le_of_eqv (R.ofQ_eqv (two_g m))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right K 11)))
      (hK i hi l hl s ⟨R.le_trans hir hg, R.le_trans hil hg⟩ j S' hs hS')
  · -- the right half
    have h2 : R.Le (R.ofQ 2) s.re := by
      have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
      refine R.le_trans ?_ (seq_lo' _ 7)
      exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left 11 K))) (right_low hs hS' h2)

/-- **`RiemannHypothesis ⇒ RiemannHypothesisU`**, constructively (no fan theorem). -/
theorem rh_rhU (hRH : RiemannHypothesis) : RiemannHypothesisU := zfhp_rhU (rh_zfhpU hRH)

/-- **The pointwise and uniform forms of the Riemann hypothesis are equivalent.** -/
theorem rh_iff_rhU : RiemannHypothesis ↔ RiemannHypothesisU := ⟨rh_rhU, rhU_rh⟩

/-! ## Consequences for the plain Riemann hypothesis -/

/-- **RH ⇔ `M(x) = O(x^{1/2+ε})`.** -/
theorem rh_iff_mertensHalf : RiemannHypothesis ↔ MertensHalf := rh_iff_rhU.trans mertensHalf_iff.symm

/-- **RH ⇔ `ψ(x) = x + O(x^{1/2+ε})` for every `ε`.** -/
theorem rh_iff_psaving : RiemannHypothesis ↔ ∀ m : Nat, PNTPowerSaving (R.ofQ (invSucc 1 + invSucc m)) :=
  rh_iff_rhU.trans rh_iff_ps

/-- **RH ⇒ Lindelöf.** -/
theorem rh_lindelof' (h : RiemannHypothesis) : Lindelof := rh_lindelof (rh_rhU h)

end Cx

end TDLean.Constructive

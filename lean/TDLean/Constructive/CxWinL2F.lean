/-
  TDLean.Constructive.CxWinL2F -- **W1275: RH ⇔ the mean-square bound `∫₀^{N+1} qSh(u)² du ≤ C·e^{ε(N+1)}`**
  (move 20 axis C, the L² form of P_½ in the memo's form; a reformulation; **RH stays open**).

  * `Cx.wlG ε N = Σ_{n≤N} e^{−εn}` and `Cx.wlG_bd`: `wlG ε N ≤ den ε + 2` (from `(1 − e^{−ε})·wlG = 1 − e^{−ε(N+1)}`
    and `e^{−ε} ≤ (d+1)/(d+2)`, `e^{ε} ≥ 1 + ε`);
  * `Cx.wl_piece_mono`: `∫_n^{n+1} q²e^{−σu} ≤ e^{−σn}·∫_n^{n+1} q²`; `Cx.wl_piece_L2`: `∫_n^{n+1} q² ≤ ∫₀^{n+1} q²`;
  * **`Cx.L2growth_L2w`**: `L2Growth ε → L2wBd σ` for `2ε ≤ σ` (unweighted ⇒ weighted, by pieces);
  * **`Cx.rh_iff_window_L2`**: `RH ↔ ∀ ε > 0 (rational), ∃ C, ∀ N, ∫₀^{N+1} qSh(u)² du ≤ C·e^{ε(N+1)}`
    (`Cx.rh_L2growth` for `→`, `Cx.L2growth_L2w` and `Cx.L2w_rh` for `←`).

  Nothing here is progress on RH: an equivalence between unproved statements. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinL2E
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## The geometric sum -/

/-- `e^{−εn}`. -/
abbrev wlEx (ε : Q) (n : Nat) : R := R.exp (-(R.ofQ ε * R.ofQ (mq n)))

/-- `Σ_{n≤N} e^{−εn}`. -/
def wlG (ε : Q) : Nat → R
  | 0 => wlEx ε 0
  | N + 1 => wlG ε N + wlEx ε (N + 1)

theorem wlEx_zero (ε : Q) : R.Eqv (wlEx ε 0) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const ε) (.const (mq 0)))) (e2 := .const 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den, mul_num, mul_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)) R.exp_zero

theorem wlEx_succ (ε : Q) (n : Nat) : R.Eqv (R.exp (-(R.ofQ ε)) * wlEx ε n) (wlEx ε (n + 1)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv []
    (e1 := .add (.neg (.const ε)) (.neg (.mul (.const ε) (.const (mq n)))))
    (e2 := .neg (.mul (.const ε) (.const (mq (n + 1))))) fun v => by
      simp only [RE.ev]; generalize ε = e; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring))

/-- **`(1 − e^{−ε})·Σ_{n≤N} e^{−εn} = 1 − e^{−ε(N+1)}`.** -/
theorem wlG_id (ε : Q) : ∀ N, R.Eqv ((R.ofQ 1 + -R.exp (-(R.ofQ ε))) * wlG ε N) (R.ofQ 1 + -wlEx ε (N + 1))
  | 0 => by
    show R.Eqv ((R.ofQ 1 + -R.exp (-(R.ofQ ε))) * wlEx ε 0) _
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (wlEx_zero ε)) (R.eqv_trans ?_
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_trans (R.eqv_symm (R.mul_respects (R.eqv_refl _)
        (wlEx_zero ε))) (wlEx_succ ε 0)))))
    exact RE.eqv [R.exp (-(R.ofQ ε))] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.const 1))
      (e2 := .add (.const 1) (.neg (.mul (.var 0) (.const 1)))) fun v => by qrc
  | N + 1 => by
    show R.Eqv ((R.ofQ 1 + -R.exp (-(R.ofQ ε))) * (wlG ε N + wlEx ε (N + 1))) _
    have ih := wlG_id ε N
    have es := wlEx_succ ε (N + 1)
    generalize wlG ε N = G at ih ⊢
    generalize wlEx ε (N + 1) = x at ih es ⊢
    generalize wlEx ε (N + 1 + 1) = y at es ⊢
    generalize R.exp (-(R.ofQ ε)) = r at ih es ⊢
    refine R.eqv_trans (RE.eqv [G, x, r] (e1 := .mul (.add (.const 1) (.neg (.var 2))) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.add (.const 1) (.neg (.var 2))) (.var 0)) (.add (.var 1) (.neg (.mul (.var 2) (.var 1)))))
      fun v => by qrc) (R.eqv_trans (R.add_respects ih (R.eqv_refl _)) (R.eqv_trans (RE.eqv [x, r]
        (e1 := .add (.add (.const 1) (.neg (.var 0))) (.add (.var 0) (.neg (.mul (.var 1) (.var 0)))))
        (e2 := .add (.const 1) (.neg (.mul (.var 1) (.var 0)))) fun v => by qrc)
        (R.add_respects (R.eqv_refl _) (R.neg_respects es))))

theorem wlG_nonneg (ε : Q) : ∀ N, R.Le (R.ofQ 0) (wlG ε N)
  | 0 => R.exp_nonneg _
  | N + 1 => R.add_nn (wlG_nonneg ε N) (R.exp_nonneg _)

/-- `e^{−ε} ≤ (d+1)/(d+2)`, `d = den ε` (from `e^{ε} ≥ 1 + ε ≥ (d+2)/(d+1)`). -/
theorem wl_expneg_le {ε : Q} (hε : Q.Lt 0 ε) :
    R.Le (R.exp (-(R.ofQ ε))) (R.ofQ (mq (ε.den + 1) * invSucc (ε.den + 1))) := by
  have hεn : 0 < ε.num := by
    unfold Q.Lt at hε; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hε; omega
  have hE := q_inv_den_le ε hεn
  have hy : R.Le (R.ofQ (mq (ε.den + 2) * invSucc ε.den)) (R.exp (R.ofQ ε)) := by
    refine R.le_trans ?_ (R.one_add_le_exp (R.ofQ_le (Q.le_of_lt hε)))
    refine R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add (Q.le_refl 1) hE))) (R.le_of_eqv R.ofQ_add)
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hxy : R.Eqv (R.exp (-(R.ofQ ε)) * R.exp (R.ofQ ε)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.neg (.const ε)) (.const ε))
      (e2 := .const 0) fun v => by simp only [RE.ev]; generalize ε = e; unfold Q.Eqv
                                   simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
                                     show (0 : Q).den = 1 from rfl]; push_cast; iring)) R.exp_zero)
  have hx0 := R.exp_nonneg (-(R.ofQ ε))
  have h1 : R.Le (R.exp (-(R.ofQ ε)) * R.ofQ (mq (ε.den + 2) * invSucc ε.den)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' hx0 hy) (R.le_of_eqv hxy)
  generalize R.exp (-(R.ofQ ε)) = x at h1 hx0 ⊢
  have h2 := R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg (ε.den + 1)) (invSucc_nonneg (ε.den + 1)))) h1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · refine RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (mq (ε.den + 1) * invSucc (ε.den + 1)))
      (.mul (.var 0) (.const (mq (ε.den + 2) * invSucc ε.den)))) fun v => ?_
    simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  · exact RE.eqv [] (e1 := .mul (.const (mq (ε.den + 1) * invSucc (ε.den + 1))) (.const 1))
      (e2 := .const (mq (ε.den + 1) * invSucc (ε.den + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **`Σ_{n≤N} e^{−εn} ≤ den ε + 2`.** -/
theorem wlG_bd {ε : Q} (hε : Q.Lt 0 ε) (N : Nat) : R.Le (wlG ε N) (R.ofQ (mq (ε.den + 2))) := by
  have hr := wl_expneg_le hε
  have hid := wlG_id ε N
  have hG := wlG_nonneg ε N
  have hy0 := R.exp_nonneg (-(R.ofQ ε * R.ofQ (mq (N + 1))))
  -- `1/(d+2) ≤ 1 − e^{−ε}`
  have hc : R.Le (R.ofQ (invSucc (ε.den + 1))) (R.ofQ 1 + -R.exp (-(R.ofQ ε))) := by
    refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg hr))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (ε.den + 1)))
      (e2 := .add (.const 1) (.neg (.const (mq (ε.den + 1) * invSucc (ε.den + 1))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)
  have h1 : R.Le (R.ofQ (invSucc (ε.den + 1)) * wlG ε N) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_nonneg hc hG) (R.le_trans (R.le_of_eqv hid)
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hy0)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0)))
        (e2 := .const 1) fun v => by simp only [RE.ev]; decide))))
  generalize wlG ε N = G at h1 hG ⊢
  have h2 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (ε.den + 2))) h1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · refine RE.eqv [G] (e1 := .var 0) (e2 := .mul (.const (mq (ε.den + 2))) (.mul (.const (invSucc (ε.den + 1))) (.var 0)))
      fun v => ?_
    simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  · exact RE.eqv [] (e1 := .mul (.const (mq (ε.den + 2))) (.const 1)) (e2 := .const (mq (ε.den + 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring

/-! ## Pieces -/

/-- The canonical data of `q2Ew σ`. -/
abbrev wlU (σ : Q) := (q2Ew_loc (gedgeF_dec S0.adm).2 σ).2

theorem q2W_re_nonneg (u : R) : R.Le (R.ofQ 0) (q2W u).re :=
  R.le_trans (R.mul_self_nonneg _) (R.le_of_eqv (R.eqv_symm (q2W_re u)))

/-- **`∫_n^{n+1} q²e^{−σu} ≤ e^{−σn}·∫_n^{n+1} q²`** (`σ ≥ 0`). -/
theorem wl_piece_mono {σ : Q} (hσ : Q.Le 0 σ) (n : Nat) :
    R.Le (hpiece (q2Ew σ) (wlU σ) n).re (wlEx σ n * (hpiece q2W q2WLoc.2 n).re) := by
  have hp := pc_uc (wlU σ) (argR_abs n)
  have hq := pc_uc q2WLoc.2 (argR_abs n)
  have hq' := uci_cmul (ofR (wlEx σ n)) hq
  have hm := intI_re_mono' hp hq' (Nat.le_refl 1) q_abs0 q_abs1 (by unfold Q.Le; decide) fun y _ _ => by
    have hn := argR_ge n y
    have hv0 : R.Le (R.ofQ 0) (R.ofQ (mq n) + R.clampQ 0 1 y) := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
    generalize R.ofQ (mq n) + R.clampQ 0 1 y = v at hn hv0 ⊢
    refine R.le_trans (R.le_of_eqv (q2Ew_re σ v)) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (qe_re_cmul _ _)
      (R.mul_respects (R.eqv_refl _) (q2W_re v))))))
    have he : R.Le (R.exp (-(R.ofQ σ * v))) (wlEx σ n) :=
      R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hσ) hn))
    refine R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) (R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-(R.ofQ σ * v))]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)) he)) (R.le_of_eqv ?_)
    exact R.mul_comm _ _
  exact R.le_trans hm (R.le_of_eqv (R.eqv_trans (intI_cmul _ hq hq' q_abs0 q_abs1).1 (qe_re_cmul _ _)))

/-- **`∫_n^{n+1} q² ≤ ∫₀^{n+1} q²`.** -/
theorem wl_piece_L2 (n : Nat) : R.Le (hpiece q2W q2WLoc.2 n).re (L2Int n) :=
  R.le_trans (qe_le_dsum (qt_piece_nonneg q2WLoc.2 (fun u _ => q2W_re_nonneg u)) n)
    (R.le_of_eqv (hpiece_dsum q2WLoc.2 n).1)

/-- `e^{−σn}·e^{ε(n+1)} ≤ e^{ε}·e^{−εn}` for `2ε ≤ σ`. -/
theorem wl_exp_comb {ε σ : Q} (h : Q.Le (ε + ε) σ) (n : Nat) :
    R.Le (wlEx σ n * R.exp (R.ofQ ε * R.ofQ (mq (n + 1)))) (R.exp (R.ofQ ε) * wlEx ε n) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_add _ _)))
  have h1 : R.Le (-(R.ofQ σ * R.ofQ (mq n))) (-(R.ofQ (ε + ε) * R.ofQ (mq n))) :=
    R.neg_le_neg (R.mul_le_mul_nonneg (R.ofQ_le h) (R.ofQ_le (ofInt_nonneg _)))
  refine R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.neg (.mul (.const (ε + ε)) (.const (mq n)))) (.mul (.const ε) (.const (mq (n + 1)))))
    (e2 := .add (.const ε) (.neg (.mul (.const ε) (.const (mq n))))) fun v => by
      simp only [RE.ev]; generalize ε = e; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

/-- The piece bound `∫_n^{n+1} q²e^{−σu} ≤ |C|e^{ε}·e^{−εn}` from `L2Growth`. -/
theorem wl_piece_bd {ε σ : Q} (hε : Q.Lt 0 ε) (h2 : Q.Le (ε + ε) σ) {C : R}
    (hC : ∀ N : Nat, R.Le (L2Int N) (C * R.exp (R.ofQ ε * R.ofQ (mq (N + 1))))) (n : Nat) :
    R.Le (hpiece (q2Ew σ) (wlU σ) n).re (R.abs C * R.exp (R.ofQ ε) * wlEx ε n) := by
  have hσ : Q.Le 0 σ := Q.le_trans (Q.le_of_lt (Q.lt_of_lt_of_le hε (le_add_of_nonneg_right (Q.le_of_lt hε)))) h2
  have h1 := wl_piece_mono hσ n
  have h3 : R.Le (hpiece q2W q2WLoc.2 n).re (R.abs C * R.exp (R.ofQ ε * R.ofQ (mq (n + 1)))) :=
    R.le_trans (wl_piece_L2 n) (R.le_trans (hC n) (R.mul_le_mul_nonneg (R.le_abs_self' C) (R.exp_nonneg _)))
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) h3) ?_)
  have h4 := R.mul_le_mul_left' (R.abs_nonneg C) (wl_exp_comb h2 n)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h4 (R.le_of_eqv ?_))
  · exact RE.eqv [wlEx σ n, R.abs C, R.exp (R.ofQ ε * R.ofQ (mq (n + 1)))] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qrc
  · exact RE.eqv [R.abs C, R.exp (R.ofQ ε), wlEx ε n] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qrc

theorem wl_dsum_bd {ε σ : Q} (hε : Q.Lt 0 ε) (h2 : Q.Le (ε + ε) σ) {C : R}
    (hC : ∀ N : Nat, R.Le (L2Int N) (C * R.exp (R.ofQ ε * R.ofQ (mq (N + 1))))) :
    ∀ N, R.Le (dsum (hpiece (q2Ew σ) (wlU σ)) N).re (R.abs C * R.exp (R.ofQ ε) * wlG ε N)
  | 0 => wl_piece_bd hε h2 hC 0
  | N + 1 => R.le_trans (R.add_le_add (wl_dsum_bd hε h2 hC N) (wl_piece_bd hε h2 hC (N + 1))) (R.le_of_eqv
      (RE.eqv [R.abs C * R.exp (R.ofQ ε), wlG ε N, wlEx ε (N + 1)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qrc))

/-- **Unweighted ⇒ weighted**: `∫₀^{N+1} q² ≤ C e^{ε(N+1)}` (all `N`) gives `∫₀^{N+1} q²e^{−σu} ≤ |C|e^{ε}(den ε + 2)`
  for `2ε ≤ σ`. -/
theorem L2growth_L2w {ε σ : Q} (hε : Q.Lt 0 ε) (h2 : Q.Le (ε + ε) σ) (h : L2Growth ε) : L2wBd σ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨R.abs C * R.exp (R.ofQ ε) * R.ofQ (mq (ε.den + 2)), fun N => ?_⟩
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (hpiece_dsum (wlU σ) N).1)) (R.le_trans (wl_dsum_bd hε h2 hC N)
    (R.mul_le_mul_left' (R.mul_nonneg (R.abs_nonneg C) (R.exp_nonneg _)) (wlG_bd hε N)))

/-- **RH ⇔ the mean-square P_½**: `RH ↔ ∀ ε > 0 (rational), ∃ C, ∀ N, ∫₀^{N+1} qSh(u)² du ≤ C·e^{ε(N+1)}` — the window
  error `qSh u = poleW u + archW u − 2·winW u` (W1161) is `O(e^{εu})` in mean square for every `ε > 0`.
  A reformulation; RH stays open. -/
theorem rh_iff_window_L2 : RiemannHypothesis ↔
    ∀ ε : Q, Q.Lt 0 ε → ∃ C : R, ∀ N : Nat, R.Le (L2Int N) (C * R.exp (R.ofQ ε * R.ofQ (mq (N + 1)))) := by
  refine ⟨fun hRH _ hε => rh_L2growth hRH hε, fun h => L2w_rh fun σ hσ => ?_⟩
  have hε : Q.Lt 0 (σ * invSucc 1) := by
    unfold Q.Lt invSucc at *; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl] at *; push_cast at *; omega
  exact L2growth_L2w hε (Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
    (h _ hε)

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxLineTrunc -- **truncations**: `∫_ℝ f = lim_{N → ∞} ∫_{−N}^{N} f`.

  The first `N + 1` pieces of `∫_0^∞ f` are `∫_0^{N+1} f` (shifts and additivity), the reflected
  half gives `∫_{−(N+1)}^0 f`, and the partial sums converge.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMellin
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem mq_abs_le (n : Nat) : Q.Le (Q.abs (mq n)) (mq n) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg (ofInt_nonneg n))) (Q.le_refl _)

theorem mq_abs_le' {n M : Nat} (h : n ≤ M) : Q.Le (Q.abs (mq n)) (mq M) :=
  Q.le_trans (mq_abs_le n) (ofInt_le (Int.ofNat_le.2 h))

theorem zero_abs_le (M : Nat) : Q.Le (Q.abs 0) (mq M) := by
  unfold Q.Le mq ofInt; simp only [show (Q.abs 0).num = 0 from rfl,
    show (Q.abs 0).den = 1 from rfl]; push_cast; omega

/-- **The first pieces are a finite integral**: `Σ_{n ≤ N} ∫_n^{n+1} f = ∫_0^{N+1} f`. -/
theorem hpiece_dsum {h : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC h ω) : ∀ N,
    Eqv (dsum (hpiece h hU) N) (intI h (hU (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)))
  | 0 => by
    have hq01 : Q.Le 0 (1 : Q) := by unfold Q.Le; decide
    have e := intI_endpoints (hU 1) (hU 1) (fun _ _ e => locuc_respects hU e) (Q.eqv_refl 0)
      (by unfold Q.Eqv mq ofInt; decide : Q.Eqv 1 (mq (0 + 1))) q_abs0 q_abs1 (zero_abs_le 1)
      (mq_abs_le 1)
    refine eqv_trans ?_ e
    exact intI_congr_on (pc_uc hU (argR_abs 0)) (hU 1) q_abs0 q_abs1 q_abs0 q_abs1 hq01
      fun x hx0 hx1 => locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _)
        (clamp_self hx0 hx1)) (RE.eqv [R.ofQ x] (e1 := .add (.const (mq 0)) (.var 0))
          (e2 := .var 0) fun v => by
            simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt
            simp only [add_num, add_den]; first | iring | (push_cast; iring)))
  | N + 1 => by
    have ih := hpiece_dsum hU N
    have hlt1 : Q.Lt 0 (mq (N + 1)) := by
      unfold Q.Lt mq ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; omega
    have hlt2 : Q.Lt (mq (N + 1)) (mq (N + 1 + 1)) := by unfold Q.Lt mq ofInt; simp only; push_cast; omega
    have sp := intI_split (hU (N + 1 + 1)) (fun _ _ e => locuc_respects hU e) (zero_abs_le _)
      (mq_abs_le' (Nat.le_succ (N + 1))) (mq_abs_le _) hlt1 hlt2
    have c1 := intI_congr (hU (N + 1)) (hU (N + 1 + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
      (zero_abs_le _) (mq_abs_le' (Nat.le_succ (N + 1))) fun _ => eqv_refl _
    -- the new piece
    have hcR : R.Le (R.abs (R.ofQ (mq (N + 1)))) (R.ofQ (mq (N + 1))) := R.abs_ofQ_le (mq_abs_le _)
    have U1 := uci_shiftR (hU (N + 1 + 1)) (R.ofQ (mq (N + 1))) (M' := 1) fun x hx =>
      R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hcR) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq 1)) (.const (mq (N + 1)))) (e2 := .const (mq (N + 1 + 1)))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast
          iring)))
    have b0 : Q.Le (Q.abs (0 + mq (N + 1))) (mq (N + 1 + 1)) :=
      Q.le_of_eqv_of_le (Q.abs_respects (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring) :
        Q.Eqv (mq (N + 1)) (0 + mq (N + 1)))) (mq_abs_le' (Nat.le_succ _))
    have b1 : Q.Le (Q.abs (1 + mq (N + 1))) (mq (N + 1 + 1)) :=
      Q.le_of_eqv_of_le (Q.abs_respects (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring) :
        Q.Eqv (mq (N + 1 + 1)) (1 + mq (N + 1)))) (mq_abs_le _)
    have es := intI_shift (mq (N + 1)) (hU (N + 1 + 1)) U1 (fun _ _ e => locuc_respects hU e)
      q_abs0 q_abs1 b0 b1
    have en := intI_endpoints (hU (N + 1 + 1)) (hU (N + 1 + 1)) (fun _ _ e => locuc_respects hU e)
      (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring) : Q.Eqv (0 + mq (N + 1)) (mq (N + 1)))
      (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring) : Q.Eqv (1 + mq (N + 1)) (mq (N + 1 + 1)))
      b0 b1 (mq_abs_le' (Nat.le_succ _)) (mq_abs_le _)
    have cp : Eqv (hpiece h hU (N + 1)) (intI (fun x => h (x + R.ofQ (mq (N + 1)))) U1 q_abs0 q_abs1) :=
      intI_congr_on (pc_uc hU (argR_abs (N + 1))) U1 q_abs0 q_abs1 q_abs0 q_abs1
        (by unfold Q.Le; decide) fun x hx0 hx1 => locuc_respects hU (R.eqv_trans
          (R.add_respects (R.eqv_refl _) (clamp_self hx0 hx1)) (RE.eqv [R.ofQ (mq (N + 1)), R.ofQ x]
            (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring))
    exact eqv_trans (add_respects (eqv_trans ih c1) (eqv_trans cp (eqv_trans es en)))
      (eqv_symm sp)

theorem z0n (x : R) : R.Eqv (R.ofQ 0 + -x) (-x) :=
  RE.eqv [x] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc

theorem negmq_abs_le (n : Nat) : Q.Le (Q.abs (-mq n)) (mq n) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_neg _) (Q.abs_of_nonneg (ofInt_nonneg n))))
    (Q.le_refl _)

/-- **The reflected half**: `Σ_{n ≤ N} ∫_n^{n+1} f(−u) du = ∫_{−(N+1)}^0 f`. -/
theorem hpiece_dsum_neg {h : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC h ω) (N : Nat) :
    Eqv (dsum (hpiece (fun u => h (-u)) (locuc_neg hU)) N)
      (intI h (hU (N + 1)) (negmq_abs_le (N + 1)) (zero_abs_le (N + 1))) := by
  have e1 := hpiece_dsum (locuc_neg hU) N
  have hUr : UCI (fun x => h (R.ofQ 0 + -x)) (N + 1) (ω (N + 1)) := by
    intro k x y hx hy hxy
    have b : R.Le (norm (h (-x) + -h (-y))) (R.ofQ (invSucc k)) := hU (N + 1) k (-x) (-y)
      (R.le_of_eqv_of_le (R.abs_neg_eqv x) hx) (R.le_of_eqv_of_le (R.abs_neg_eqv y) hy)
      (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
        (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
        (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring)) (R.abs_neg_eqv _)) hxy)
    have ex : Eqv (h (R.ofQ 0 + -x)) (h (-x)) := locuc_respects hU (z0n x)
    have ey : Eqv (h (R.ofQ 0 + -y)) (h (-y)) := locuc_respects hU (z0n y)
    exact R.le_of_eqv_of_le (norm_respects (add_respects ex (neg_respects ey))) b
  have c := intI_congr (locuc_neg hU (N + 1)) hUr (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
    (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) fun x => locuc_respects hU (R.eqv_symm (z0n x))
  have e00 : Q.Eqv (0 - mq (N + 1)) (-mq (N + 1)) := by
    simp only [Q.sub_def']; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have e0 : Q.Eqv (0 - 0) 0 := by unfold Q.Eqv; decide
  have ha' : Q.Le (Q.abs (0 - mq (N + 1))) (mq (N + 1)) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm e00)) (negmq_abs_le _)
  have hb' : Q.Le (Q.abs (0 - 0)) (mq (N + 1)) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm e0)) (zero_abs_le _)
  have r := intI_refl 0 (hU (N + 1)) hUr (fun _ _ e => locuc_respects hU e)
    (Q.le_of_lt (by unfold Q.Lt mq ofInt; simp only [show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
    ha' hb'
  have en := intI_endpoints (hU (N + 1)) (hU (N + 1)) (fun _ _ e => locuc_respects hU e) e00 e0
    ha' hb' (negmq_abs_le _) (zero_abs_le _)
  exact eqv_trans e1 (eqv_trans c (eqv_trans r en))

theorem trunc_alg (HR HL DR DL I : Cx) (hI : Eqv I (DL + DR)) :
    Eqv ((HR + HL) + -I) (-(DR + -HR) + -(DL + -HL)) := by
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects hI)) ?_
  exact ⟨RE.eqv [HR.re, HL.re, DR.re, DL.re] (e1 := .add (.add (.var 0) (.var 1))
      (.neg (.add (.var 3) (.var 2))))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.neg (.add (.var 3) (.neg (.var 1)))))
      fun v => by qring,
    RE.eqv [HR.im, HL.im, DR.im, DL.im] (e1 := .add (.add (.var 0) (.var 1))
      (.neg (.add (.var 3) (.var 2))))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.neg (.add (.var 3) (.neg (.var 1)))))
      fun v => by qring⟩

/-- **Truncations converge**: `‖∫_ℝ f − ∫_{−(N+1)}^{N+1} f‖ ≤ 4/(k+1)` from `N = dμ (2K) 0 k` on. -/
theorem LInt_trunc {h : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC h ω) (hD : TDecay h K)
    (k N : Nat) (hN : dμ (2 * K) 0 k ≤ N) :
    R.Le (norm (LInt h hU hD + -intI h (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))))
      (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc k)) := by
  have sR := dLim_spec (hpiece_bound hU (rdecay_of hD)) k N hN
  have sL := dLim_spec (hpiece_bound (locuc_neg hU) (rdecay_neg hD)) k N hN
  have eR := hpiece_dsum hU N
  have eL := hpiece_dsum_neg hU N
  have hlt1 : Q.Lt (-mq (N + 1)) 0 := by
    unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hlt2 : Q.Lt 0 (mq (N + 1)) := by
    unfold Q.Lt mq ofInt; simp only [show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have sp := intI_split (hU (N + 1)) (fun _ _ e => locuc_respects hU e) (negmq_abs_le (N + 1))
    (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) hlt1 hlt2
  have hI := eqv_trans sp (add_respects (eqv_symm eL) (eqv_symm eR))
  unfold LInt
  refine R.le_of_eqv_of_le (norm_respects (trunc_alg _ _ _ _ _ hI)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) sR) (R.le_of_eqv_of_le (norm_neg _) sL))
      (R.le_of_eqv (four_k_eqv k))))

end Cx

end TDLean.Constructive

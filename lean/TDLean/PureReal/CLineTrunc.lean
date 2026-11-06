/-
  TDLean.PureReal.CLineTrunc -- **H61: truncations, `∫_ℝ f = lim_{N → ∞} ∫_{−N}^{N} f`, with no axioms at all** (the parts
  of `TDLean.Constructive.CxLineTrunc` the RH chain uses).

  The first `N + 1` pieces of `∫_0^∞ f` are `∫_0^{N+1} f` (shifts and additivity, `C.hpiece_dsum`), the reflected half
  gives `∫_{−(N+1)}^0 f` (`C.hpiece_dsum_neg`), and the partial sums converge: **`C.LInt_trunc`**.

  Guards: `TDLean/Audit/PureRealWave101.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMellin

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def truncb_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 3) (.var 2))))
def truncb_algR : CE := (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.neg (.add (.var 3) (.neg (.var 1)))))

theorem truncb_alg (HR HL DR DL : C) : Eqv ((HR + HL) + (-((DL + DR)))) ((-((DR + (-HR)))) + (-((DL + (-HL))))) := by
  have e : Eqv (truncb_algL.toC [HR, HL, DR, DL]) (truncb_algR.toC [HR, HL, DR, DL]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem mq_abs_le (n : Nat) : Q.Le (Q.abs (qn n)) (qn n) := qabs_le (Q.ofNat_nonneg n) (Q.le_refl _)

theorem mq_abs_le' {n M : Nat} (h : n ≤ M) : Q.Le (Q.abs (qn n)) (qn M) := Q.le_trans (mq_abs_le n) (Q.ofZ_le (Z.ofNat_le h))

theorem zero_abs_le (M : Nat) : Q.Le (Q.abs 0) (qn M) := Q.le_trans (by decide : Q.Le (Q.abs 0) 0) (Q.ofNat_nonneg M)

theorem q01_lt : Q.Lt 0 1 := qlt_congr (Q.invSucc_pos 0) (Q.eqv_refl' _) (by decide)

theorem qn_pos_succ (N : Nat) : Q.Lt 0 (qn (N + 1)) := Q.lt_of_lt_of_le q01_lt (one_le_mq_succ' N)

/-- **The first pieces are a finite integral**: `Σ_{n ≤ N} ∫_n^{n+1} f = ∫_0^{N+1} f`. -/
theorem hpiece_dsum {h : R → C} {ω : Nat → Nat → Nat} (hU : LocUC h ω) : ∀ N,
    Eqv (dsum (hpiece h hU) N) (intI h (hU (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)))
  | 0 => by
    have e := intI_endpoints (hU 1) (hU 1) (fun _ _ e => locuc_respects hU e) (Q.eqv_refl' 0) (by decide : Q.Eqv 1 (qn (0 + 1)))
      q_abs0 q_abs1 (zero_abs_le 1) (mq_abs_le 1)
    refine eqv_trans ?_ e
    exact intI_congr_on (pc_uc hU (argR_abs 0)) (hU 1) q_abs0 q_abs1 q_abs0 q_abs1 (by decide) fun x hx0 hx1 =>
      locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) (clamp_self hx0 hx1)) (RE.eqv [R.ofQ x] (e1 := .add (.const (qn 0)) (.var 0))
        (e2 := .var 0) fun v => by
          show Q.Eqv (qn 0 + v 0) (v 0)
          generalize v 0 = a; pring))
  | N + 1 => by
    have ih := hpiece_dsum hU N
    have hlt1 := qn_pos_succ N
    have hlt2 : Q.Lt (qn (N + 1)) (qn (N + 1 + 1)) :=
      qlt_congr (Q.add_lt_add_of_lt_of_le q01_lt (Q.le_refl (qn (N + 1)))) (show Q.Eqv (qn (N + 1)) (0 + qn (N + 1)) by pring)
        (show Q.Eqv (1 + qn (N + 1)) (qn (N + 1 + 1)) by pring)
    have sp := intI_split (hU (N + 1 + 1)) (fun e => locuc_respects hU e) (zero_abs_le _) (mq_abs_le' (Nat.le_succ (N + 1))) (mq_abs_le _) hlt1 hlt2
    have c1 := intI_congr (hU (N + 1)) (hU (N + 1 + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) (zero_abs_le _)
      (mq_abs_le' (Nat.le_succ (N + 1))) fun _ => eqv_refl _
    have hcR : R.Le (R.abs (R.ofQ (qn (N + 1)))) (R.ofQ (qn (N + 1))) := R.abs_ofQ_le (mq_abs_le _)
    have U1 := uci_shiftR (hU (N + 1 + 1)) (R.ofQ (qn (N + 1))) (M' := 1) fun x hx =>
      R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hcR) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn 1)) (.const (qn (N + 1))))
        (e2 := .const (qn (N + 1 + 1))) fun _ => show Q.Eqv (qn 1 + qn (N + 1)) (qn (N + 1 + 1)) by pring)))
    have b0 : Q.Le (Q.abs (0 + qn (N + 1))) (qn (N + 1 + 1)) :=
      Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (qn (N + 1)) (0 + qn (N + 1)) by pring)) (mq_abs_le' (Nat.le_succ _))
    have b1 : Q.Le (Q.abs (1 + qn (N + 1))) (qn (N + 1 + 1)) :=
      Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (qn (N + 1 + 1)) (1 + qn (N + 1)) by pring)) (mq_abs_le _)
    have es := intI_shift (qn (N + 1)) (hU (N + 1 + 1)) U1 (fun _ _ e => locuc_respects hU e) q_abs0 q_abs1 b0 b1
    have en := intI_endpoints (hU (N + 1 + 1)) (hU (N + 1 + 1)) (fun _ _ e => locuc_respects hU e)
      (show Q.Eqv (0 + qn (N + 1)) (qn (N + 1)) by pring) (show Q.Eqv (1 + qn (N + 1)) (qn (N + 1 + 1)) by pring)
      b0 b1 (mq_abs_le' (Nat.le_succ _)) (mq_abs_le _)
    have cp : Eqv (hpiece h hU (N + 1)) (intI (fun x => h (x + R.ofQ (qn (N + 1)))) U1 q_abs0 q_abs1) :=
      intI_congr_on (pc_uc hU (argR_abs (N + 1))) U1 q_abs0 q_abs1 q_abs0 q_abs1 (by decide) fun x hx0 hx1 =>
        locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) (clamp_self hx0 hx1)) (R.add_comm _ _))
    exact eqv_trans (add_respects (eqv_trans ih c1) (eqv_trans cp (eqv_trans es en))) (eqv_symm sp)

theorem z0n (x : R) : R.Eqv (R.ofQ 0 + -x) (-x) := zero_add_r _

theorem negmq_abs_le (n : Nat) : Q.Le (Q.abs (-qn n)) (qn n) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_neg _) (Q.abs_of_nonneg (Q.ofNat_nonneg n)))) (Q.le_refl _)

/-- **The reflected half**: `Σ_{n ≤ N} ∫_n^{n+1} f(−u) du = ∫_{−(N+1)}^0 f`. -/
theorem hpiece_dsum_neg {h : R → C} {ω : Nat → Nat → Nat} (hU : LocUC h ω) (N : Nat) :
    Eqv (dsum (hpiece (fun u => h (-u)) (locuc_neg hU)) N) (intI h (hU (N + 1)) (negmq_abs_le (N + 1)) (zero_abs_le (N + 1))) := by
  have e1 := hpiece_dsum (locuc_neg hU) N
  have hUr : UCI (fun x => h (R.ofQ 0 + -x)) (N + 1) (ω (N + 1)) := by
    intro k x y hx hy hxy
    have b : R.Le (n1 (h (-x) + -h (-y))) (R.ofQ (invSucc k)) := locuc_neg hU (N + 1) k x y hx hy hxy
    exact R.le_of_eqv_of_le (n1_respects (add_respects (locuc_respects hU (z0n x)) (neg_respects (locuc_respects hU (z0n y))))) b
  have c := intI_congr (locuc_neg hU (N + 1)) hUr (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
    fun x => locuc_respects hU (R.eqv_symm (z0n x))
  have e00 : Q.Eqv (0 - qn (N + 1)) (-qn (N + 1)) := by generalize qn (N + 1) = q; pring
  have e0 : Q.Eqv (0 - 0) 0 := by decide
  have ha' : Q.Le (Q.abs (0 - qn (N + 1))) (qn (N + 1)) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' e00)) (negmq_abs_le _)
  have hb' : Q.Le (Q.abs (0 - 0)) (qn (N + 1)) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' e0)) (zero_abs_le _)
  have r := intI_refl 0 (hU (N + 1)) hUr (fun _ _ e => locuc_respects hU e) (Q.ofNat_nonneg _) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) ha' hb'
  have en := intI_endpoints (hU (N + 1)) (hU (N + 1)) (fun _ _ e => locuc_respects hU e) e00 e0 ha' hb' (negmq_abs_le _) (zero_abs_le _)
  exact eqv_trans e1 (eqv_trans c (eqv_trans r en))

theorem trunc_alg (HR HL DR DL I : C) (hI : Eqv I (DL + DR)) : Eqv ((HR + HL) + -I) (-(DR + -HR) + -(DL + -HL)) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects hI)) (truncb_alg _ _ _ _)

/-- **Truncations converge**: `n1 (∫_ℝ f − ∫_{−(N+1)}^{N+1} f) ≤ 4/(k+1)` from `N = dμ (2K) 0 k` on. -/
theorem LInt_trunc {h : R → C} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC h ω) (hD : TDecay h K) (k N : Nat) (hN : dμ (2 * K) 0 k ≤ N) :
    R.Le (n1 (LInt h hU hD + -intI h (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)))) (R.ofQ (qn 4 * invSucc k)) := by
  have sR := dLim_spec (hpiece_bound hU (rdecay_of hD)) k N hN
  have sL := dLim_spec (hpiece_bound (locuc_neg hU) (rdecay_neg hD)) k N hN
  have eR := hpiece_dsum hU N
  have eL := hpiece_dsum_neg hU N
  have hlt2 := qn_pos_succ N
  have hlt1 : Q.Lt (-qn (N + 1)) 0 :=
    qlt_congr (Q.add_lt_add_of_lt_of_le hlt2 (Q.le_refl (-qn (N + 1)))) (show Q.Eqv (-qn (N + 1)) (0 + -qn (N + 1)) by generalize qn (N + 1) = q; pring)
      (show Q.Eqv (qn (N + 1) + -qn (N + 1)) 0 by generalize qn (N + 1) = q; pring)
  have sp := intI_split (hU (N + 1)) (fun e => locuc_respects hU e) (negmq_abs_le (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) hlt1 hlt2
  have hI := eqv_trans sp (add_respects (eqv_symm eL) (eqv_symm eR))
  unfold LInt
  exact R.le_of_eqv_of_le (n1_respects (trunc_alg _ _ _ _ _ hI)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) sR) (R.le_of_eqv_of_le (n1_neg _) sL)) (R.le_of_eqv (four_k_eqv k))))

end C

end TDLean.PureReal

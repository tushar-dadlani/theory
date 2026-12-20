/-
  TDLean.Constructive.CxThreeZetaUp -- **W412: the three-circles chain for `(s−1)ζ(s)` above height `3`**.

  Under a uniform zero-free half-plane `Re s > σ₀`, the chain of `R₁`-disks from `2 + iy` down to `s` carries the
  three-circles step (`Cx.ChainHyp.three_low`) with
  * the start bound `α₀ = log 14112` (`Cx.start_ratio`), uniform in the height;
  * the centre bound `|G(c_i)| ≥ 1/(K₀ + kCov(T+1) + 1)` from the cover (`Cx.zeta_cover`);
  * the adaptive degrees `n₀(i) = ⌊d_i/5⌋ + 1` along the gaps `d_i = gaps (β−4) i`.
  **`Cx.zeta_three_upper`**: for every `β ≥ β₀(m)` with `A(T)·2(K₀ + kCov(T+1) + 1) ≤ 2^{2^β − 1}`,
  `|s − 1|² ≤ 1440·|(s−1)ζ(s)|²·e^{2N}`, `N = (J_m+1)·2^{β − d_{J_m+1}}`, on `sLo₃ ≤ Re s ≤ 2`, `3 ≤ Im s ≤ T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThreeStart
import TDLean.Constructive.CxZetaBits
import TDLean.Constructive.CxBudgetTools
import TDLean.Constructive.CxZetaCover
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrpN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; try iring))


/-! ## The Taylor error is at most `1` -/

theorem cR_le_q (m BF N : Nat) (h : 256 * BF * (m + 1) + 1 ≤ 2 ^ N) : Q.Le (cR m BF N) (invSucc 3) := by
  have e := qpw_invE 1 N
  unfold cR Q.Le; simp only [mul_num, mul_den]; rw [e.1, e.2]
  unfold mq ofInt invSucc; simp only
  have h' : ((1 : Nat) + 1) ^ N = 2 ^ N := rfl
  rw [h']
  show ((BF * (1 * (2 * (2 * m + 1 + 1))) * (16 * 1) * (3 + 1) : Nat) : Int) ≤ ((1 * (1 * (2 ^ N * 1) * 1) : Nat) : Int)
  refine Int.ofNat_le.mpr ?_
  have e : BF * (1 * (2 * (2 * m + 1 + 1))) * (16 * 1) * (3 + 1) = 256 * BF * (m + 1) := by iring
  rw [e]; generalize 256 * BF * (m + 1) = X at *; generalize 2 ^ N = Y at *; omega

namespace ChainHyp

variable (C : ChainHyp)

theorem εC_le_one : Q.Le C.εC 1 := by
  have hN : 256 * (C.LamC * 4) * (C.mT + 1) + 1 ≤ 2 ^ (C.KtC + 1) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 256 ≤ 2304))) 1)
      (p2_self _)
  have c := cR_le_q C.mT (C.LamC * 4) (C.KtC + 1) hN
  exact Q.le_trans (Q.add_le_add (Q.add_le_add c c) (Q.add_le_add c c)) (by decide)

end ChainHyp

/-! ## The centres -/

theorem q_xi (m i : Nat) :
    Q.Eqv (2 + -(mq i * thS (8 * m + 7))) (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) := by
  unfold Q.Eqv thS mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring

theorem xi_le_two (m i : Nat) : Q.Le (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) 2 :=
  Q.sub_le_nn (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))

theorem chain_hrange {σL σ' : Q} {m J : Nat} (hσ : Q.Le (σL + mq 4 * rho m) σ') (hm : Q.Le (mq 4 * rho m) 1)
    (h : ∀ i, i ≤ J → Q.Le σ' (2 + -(mq i * thS (8 * m + 7)))) :
    ∀ i, i ≤ J → Q.Le (σL + mq 4 * rho m) (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) ∧
      Q.Le ((2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) + mq 4 * rho m) 3 := fun i hi =>
  ⟨Q.le_of_le_of_eqv (Q.le_trans hσ (h i hi)) (q_xi m i), Q.le_trans (Q.add_le_add (xi_le_two m i) hm) (by decide)⟩

theorem q_rho87 (m : Nat) : Q.Le (mq 4 * rho (8 * m + 7)) 1 := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

/-! ## The end of the chain -/

/-- `|c − 1|² ≤ 72 |G(c)|²` at `c = 2 + iy₀`. -/
theorem nsq_c_le {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
    (hy : Q.Le (Q.abs y0) (mq Sy)) (h1 : Q.Le σL 1) {c : Cx} (hc : Eqv c (ctr 2 y0)) :
    R.Le (normSq (c + -ofR (R.ofQ 1))) (R.ofQ (mq 72) * normSq (Gz hj h0 h3 hy c)) := by
  have hc2 : Reg σL y0 (ctr 2 y0) :=
    ⟨R.ofQ_le (Q.le_trans h1 (by decide)), R.ofQ_le (by decide), R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (RE.eqv [] (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _))))
      (R.ofQ_le (by decide))⟩
  have hRc : Reg σL y0 c := reg_resp (eqv_symm hc) hc2
  have hzc : ZHalf 0 c := R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' 1 (invSucc 0))))
    (R.le_trans (R.ofQ_le (by decide : Q.Le (1 + invSucc 0) 2)) (R.le_of_eqv (R.eqv_symm hc.1)))
  have hkc : R.Le (R.ofQ (invSucc 0)) (norm (c + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le _))
    show R.Le _ (c.re + -R.ofQ 1)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 2) (.neg (.const 1)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.le_of_eqv (R.eqv_symm hc.1)) (R.le_refl _))
  have ec := (reg_edom hj h0 h3 hy hRc)
  have nC : R.Eqv (normSq (Gz hj h0 h3 hy c)) (normSq (c + -ofR (R.ofQ 1)) * normSq (zeta 0 c hzc)) :=
    R.eqv_trans (normSq_respects (eqv_trans (Gz_eq hj h0 h3 hy hRc ec.1 ec.2) (zeta1_mul_eq hzc hkc _ _))) (normSq_mul _ _)
  have hl : R.Le (R.ofQ (invSucc 5)) (norm (zeta 0 c hzc)) := zeta_lower_mu hzc
  have hZc : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc 5) * R.ofQ (invSucc 5))) (normSq (zeta 0 c hzc)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 hl hl (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _))))
      (normSq_ge_half _)
  have hP0 : R.Le (R.ofQ 0) (normSq (c + -ofR (R.ofQ 1))) := nsq_nonneg _
  generalize normSq (c + -ofR (R.ofQ 1)) = P at hP0 nC ⊢
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.mul_le_mul_left' hP0 hZc)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm nC))))
  exact RE.eqv [P] (e1 := .var 0)
    (e2 := .mul (.const (mq 72)) (.mul (.var 0) (.mul (.const (invSucc 1)) (.mul (.const (invSucc 5)) (.const (invSucc 5))))))
    fun v => by qrp

/-- **The end ratio**: `|s − 1|² ≤ 1440 |G(c)|²` for `0 ≤ Re s ≤ 2`, `|Im s − y₀| ≤ 1`, `c = 2 + iy₀`. -/
theorem end_ratio {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
    (hy : Q.Le (Q.abs y0) (mq Sy)) (h1 : Q.Le σL 1) {c s : Cx} (hc : Eqv c (ctr 2 y0))
    (hs0 : R.Le (R.ofQ 0) s.re) (hs2 : R.Le s.re (R.ofQ 2)) (hsi : R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ 1)) :
    R.Le (normSq (s + -ofR (R.ofQ 1))) (R.ofQ (mq 1440) * normSq (Gz hj h0 h3 hy c)) := by
  have hre : R.Le (R.abs (s.re + -c.re)) (R.ofQ 2) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hc.1)))) ?_
    show R.Le (R.abs (s.re + -R.ofQ 2)) _
    refine R.abs_le_of_both (R.le_trans (R.add_le_add hs2 (R.le_refl _)) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .add (.const 2) (.neg (.const 2))) (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)
      (R.ofQ_le (by decide)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .neg (.add (.var 0) (.neg (.const 2))))
      (e2 := .add (.const 2) (.neg (.var 0))) fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hs0))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 2) (.neg (.const 0))) (e2 := .const 2) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide)))
  have him : R.Le (R.abs (s.im + -c.im)) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hc.2)))) hsi
  have hn : R.Le (norm (s + -c)) (R.ofQ 3) :=
    R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 2) (.const 1)) (e2 := .const 3)
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
  have hP := nsq_c_one y0 hc
  have hcl := nsq_c_le hj h0 h3 hy h1 hc
  have hsc : R.Le (normSq (s + -c)) (R.ofQ (mq 9) * normSq (c + -ofR (R.ofQ 1))) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 hn hn (R.ofQ_le (by decide)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 3) (.const 3)) (e2 := .mul (.const (mq 9)) (.const 1))
        fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hP)))
  refine R.le_trans (R.le_of_eqv (normSq_respects (sub_split s c _))) (R.le_trans (nsq_add_le _ _) ?_)
  generalize normSq (c + -ofR (R.ofQ 1)) = P at hP hcl hsc
  generalize normSq (Gz hj h0 h3 hy c) = X at hcl ⊢
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.add_le_add (R.le_refl _) hsc))
    (R.le_trans (R.le_of_eqv (RE.eqv [P] (e1 := .mul (.const 2) (.add (.var 0) (.mul (.const (mq 9)) (.var 0))))
      (e2 := .mul (.const (mq 20)) (.var 0)) fun v => by qrp)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hcl)
        (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const (mq 20)) (.mul (.const (mq 72)) (.var 0)))
          (e2 := .mul (.const (mq 1440)) (.var 0)) fun v => by qrpN))))

/-! ## The parameters -/

/-- The number of steps of the chain, at most. -/
abbrev Jm (m : Nat) : Nat := 64 * (8 * m + 7) + 65
/-- Past `β₀`, the gaps stay `≥ 14`. -/
abbrev β0 (m : Nat) : Nat := 129 * 5 ^ Jm m + 4
/-- The exponent `N = (J_m+1)·2^{β − d_{J_m+1}}`. -/
abbrev Nexp (m β : Nat) : Nat := (Jm m + 1) * 2 ^ (β - gaps (β - 4) (Jm m + 1))
/-- The left edge of the three-circles cover. -/
abbrev sLo3 (σ0 : Q) (m0 m : Nat) : Q := ((sLo σ0 m0 m + invSucc m0) + mq 4 * rho (8 * m + 7)) + thS (8 * m + 7)

theorem gaps_big {m β : Nat} (h : β0 m ≤ β) : 14 ≤ gaps (β - 4) (Jm m) := by
  have r := gap_rec (β - 4) (Jm m)
  have h' : 129 * 5 ^ Jm m + 4 ≤ β := h
  have hP : 1 ≤ 5 ^ Jm m := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ 3 ^ Jm m := Nat.one_le_pow _ _ (by omega)
  have hD : β - 4 ≤ 3 ^ Jm m * (β - 4) := Nat.le_mul_of_pos_left _ h3
  generalize 5 ^ Jm m = P at r h' hP
  generalize 3 ^ Jm m * (β - 4) = X at r hD
  generalize gaps (β - 4) (Jm m) = g at r ⊢
  have : P * 14 ≤ P * g := by omega
  exact Nat.le_of_mul_le_mul_left this (by omega)

theorem S_to_Nexp {m β J : Nat} (hJ : J ≤ Jm m) : (J + 1) * 2 ^ (β - gaps (β - 4) (J + 1)) ≤ Nexp m β :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide)
    (by have := gaps_anti (β - 4) (show J + 1 ≤ Jm m + 1 by omega); omega))

theorem q_pred {n : Nat} (h : 1 ≤ n) : Q.Le (mq (n - 1) + 1) (mq n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]; unfold Q.Le mq ofInt
  simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem lam_le {A k β : Nat} {ε : Q} (hε1 : Q.Le ε 1) (h1 : 1 ≤ A * (2 * (k + 1)))
    (h : A * (2 * (k + 1)) ≤ 2 ^ (2 ^ β - 1)) :
    R.Le (R.lnat (A * (2 * (k + 1)) - 1) + R.ofQ ε) (R.ofQ (mq (2 ^ β))) :=
  R.le_trans (R.add_le_add (lnat_le_pow2 (k := A * (2 * (k + 1)) - 1) (t := 2 ^ β - 1) (by omega)) (R.ofQ_le hε1))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.ofQ_le (q_pred Nat.one_le_two_pow)))

theorem a0_le {β : Nat} {ε : Q} (hε1 : Q.Le ε 1) (hβ : 4 ≤ β) :
    R.Le (R.lnat 14111 + R.ofQ ε) (R.ofQ (mq (2 ^ (β - (β - 4))))) := by
  rw [show β - (β - 4) = 4 by omega]
  exact R.le_trans (R.add_le_add (lnat_le_pow2 (k := 14111) (t := 14) (by decide)) (R.ofQ_le hε1))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))

theorem q_R1_3 (m : Nat) : Q.Le (mq 2 * invSucc (256 * (2 * m + 1) + 255)) (invSucc 3) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; omega

theorem q_th4 (m : Nat) : Q.Le (thS (8 * m + 7)) (mq 4 * invSucc (256 * (2 * m + 1) + 255)) := by
  unfold Q.Le thS mq ofInt invSucc; simp only [mul_num, mul_den]; iring_nf; omega

theorem q_x0 (R1 y : Q) (J' : Nat) (h : J' = 0) : Eqv (ctr (2 + -(mq J' * R1)) y) (ctr 2 y) := by
  subst h; exact ChainHyp.ctr_eqv y (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring)

/-! ## The chain above height `3` -/

/-- **Step 3 above height `3`.** Under a uniform zero-free half-plane `Re s > σ₀` (`σ_L = σ₀ + 1/(m₀+1)`): there
is `K₀` such that for every `T` and every `β ≥ β₀(m)` with `A(T)·2(K₀ + kCov(T+1) + 1) ≤ 2^{2^β − 1}`,
**`|s − 1|² ≤ 1440·|(s−1)ζ(s)|²·e^{2N(β)}`**, `N(β) = (J_m+1)·2^{β − d_{J_m+1}}`, on `sLo₃ ≤ Re s ≤ 2`,
`3 ≤ Im s ≤ T`. Since `d_{J_m+1} ≥ (3/5)^{J_m+1}(β − 4) − 115`, `N(β) ≪ 2^{(1−δ)β}` with `δ = (3/5)^{J_m+1}`. -/
theorem zeta_three_upper {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) :
    ∃ K0 : Nat, ∀ (T β : Nat), β0 m ≤ β → Az j (T + 1) * (2 * (K0 + kCov j m (T + 1) + 1)) ≤ 2 ^ (2 ^ β - 1) →
      ∀ {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.ofQ 3) s.im → R.Le s.im (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq 1440) * (normSq (zeta1 j' S' s hs' hS') * R.exp (R.ofQ (mq (Nexp m β)) + R.ofQ (mq (Nexp m β))))) := by
  obtain ⟨K0, hK0⟩ := zeta_cover hz hj h0 h1 hm
  refine ⟨K0, fun T β hβ hlamβ s j' S' hs' hS' hre hre2 him him2 => ?_⟩
  have h3 : Q.Le (σ0 + invSucc m0) 3 := Q.le_trans h1 (by decide)
  have h4 : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hθ := q_th_nn m
  have hσs : Q.Le (σ0 + invSucc m0) (sLo σ0 m0 m) :=
    Q.le_trans (le_add_of_nonneg_right h4) (le_add_of_nonneg_right hθ)
  have hs1 : Q.Le (sLo σ0 m0 m) (sLo σ0 m0 m + invSucc m0) := le_add_of_nonneg_right (invSucc_nonneg _)
  have hs2 : Q.Le (sLo σ0 m0 m + invSucc m0) ((sLo σ0 m0 m + invSucc m0) + mq 4 * rho (8 * m + 7)) :=
    le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have h0' : Q.Le 0 (sLo σ0 m0 m + invSucc m0) := Q.le_trans h0 (Q.le_trans hσs hs1)
  obtain ⟨y, J, hy, hy2, hJb, hrange', hsR, hsJ⟩ :=
    upper_read (σ0 := sLo σ0 m0 m) (m0 := m0) (m := 8 * m + 7) h0' (q_rho87 m) T hre hre2 him him2
  have hσ' : Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) ((sLo σ0 m0 m + invSucc m0) + mq 4 * rho (8 * m + 7)) :=
    Q.le_trans (le_add_of_nonneg_right hθ) (Q.le_trans hs1 hs2)
  have hrange := chain_hrange hσ' hm (fun i hi => (hrange' i hi).1)
  -- the chain of `(s−1)ζ(s)` on the strip piece at height `y`
  obtain ⟨K, hK⟩ := hz m0 (T + 1 + 4)
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE j (T + 1 + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have low : ∀ w, Reg (σ0 + invSucc m0) y w → R.Le (R.ofQ (invSucc K)) (norm (Gz hj h0 h3 hy w)) := fun w _ =>
    hK j (T + 1 + 4) (clR (σ0 + invSucc m0) y w) (clR_strip hj w) (clR_norm h0 h3 hy w) (clR_norm h0 h3 hy w)
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.clampQ_lo _ _ _))
  have lip : ∀ w w', Reg (σ0 + invSucc m0) y w → Reg (σ0 + invSucc m0) y w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w'))
        (R.ofQ (mq (0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)) + 1)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  let C : ChainHyp := ⟨Gz hj h0 h3 hy, Gz' hj h0 h3 hy, σ0 + invSucc m0, y, m, K,
    0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)) + 1,
    0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)),
    Az j (T + 1), ω, fun h => Gz_resp hj h0 h3 hy h, fun h => Gz'_resp hj h0 h3 hy h, hm, Nat.mul_pos (by omega) (by omega),
    low, lip, fun w hw => Gz_poly_bd hj h0 h3 hy hy2 hw, fun w _ => Gz'_bd hj h0 h3 hy w, hder⟩
  -- the centre bounds from the cover
  have hyy : R.Le (R.abs (R.ofQ y + -R.ofQ y)) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const y) (.neg (.const y)))
      (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _)))) (R.ofQ_le (by decide))
  have hk : ∀ i, i ≤ J → R.Le (R.ofQ (invSucc (K0 + kCov j m (T + 1))))
      (norm (C.G (ctr (2 + -(mq i * (mq 2 * C.R1C))) C.y0))) := fun i hi => by
    have hr := hrange i hi
    have hxi : Q.Le (sLo σ0 m0 m) (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) :=
      Q.le_of_le_of_eqv (Q.le_trans (Q.le_trans hs1 hs2) (hrange' i hi).1) (q_xi m i)
    have hreg : Reg (σ0 + invSucc m0) y (ctr (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) y) :=
      ⟨R.ofQ_le (Q.le_trans (le_add_of_nonneg_right h4) hr.1), R.ofQ_le (Q.le_trans (le_add_of_nonneg_right h4) hr.2), hyy⟩
    have e := reg_edom hj h0 h3 hy hreg
    exact R.le_of_le_of_eqv (hK0 (T + 1) e.1 e.2 (R.ofQ_le hxi) (abs_ofQ_le hy))
      (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hreg e.1 e.2)))
  -- the parameters
  have hε1 := C.εC_le_one
  have hJ14 : 14 ≤ gaps (β - 4) J := Nat.le_trans (gaps_big hβ) (gaps_anti _ hJb)
  have hβ4 : 4 ≤ β := Nat.le_trans (Nat.le_add_left _ _) hβ
  have hlam := lam_le (A := C.A) (k := K0 + kCov j m (T + 1)) hε1
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hlamβ
  have ha0 := a0_le hε1 hβ4
  -- the start bound
  have hc0 : Eqv (ctr (C.xT 2 J 0) C.y0) (ctr 2 y) := q_x0 (mq 2 * C.R1C) y (min 0 J) (Nat.zero_min J)
  have hM : ∀ w, R.Le (norm (w + -(C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).c 0))
      (R.ofQ (mq 2 * (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).R1)) →
      R.Le (normSq ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).G w))
        (R.ofQ (mq (14111 + 1)) * normSq ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).G
          ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).c 0))) := fun w hw =>
    start_ratio hj h0 h3 hy h1 hc0 (R.le_trans hw (R.ofQ_le (q_R1_3 m)))
  have hA0 := (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).re0_le hM
  -- `s` is near the last centre
  have hz4 : R.Le (norm (s + -ctr (C.xT 2 J J) C.y0)) (R.ofQ (mq 4 * C.R1C)) := by
    show R.Le (norm (s + -ctr (2 + -(mq (min J J) * (mq 2 * C.R1C))) y)) _
    rw [Nat.min_self]
    exact R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects (ChainHyp.ctr_eqv y (Q.eqv_symm (q_xi m J)))))))
      (R.le_trans hsJ (R.ofQ_le (q_th4 m)))
  have key := C.three_low 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1) (R.lnat_nonneg 14111) hA0 s hz4
  have hS := (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).S_bits (ε := C.εC)
    (lam := R.lnat (C.A * (2 * (K0 + kCov j m (T + 1) + 1)) - 1)) (β := β) (D := β - 4) (J := J)
    (a0 := R.lnat 14111) C.εC_nonneg hε1 (R.lnat_nonneg _) (fun i α => rfl) hlam (Nat.sub_le β 4) hJ14
    (R.lnat_nonneg _) ha0 J (Nat.le_refl J)
  have hSN := R.le_trans hS (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (S_to_Nexp (β := β) hJb))))
  -- `G` at `s`
  have hRs : Reg (σ0 + invSucc m0) y s := ⟨R.le_trans (R.ofQ_le (Q.le_trans hσs hs1)) hsR.1, hsR.2.1, hsR.2.2⟩
  have eG : Eqv (C.G s) (zeta1 j' S' s hs' hS') := Gz_eq hj h0 h3 hy hRs hs' hS'
  have hend := end_ratio hj h0 h3 hy h1 hc0 (R.le_trans (R.ofQ_le h0') hsR.1) hre2 hsR.2.2
  refine R.le_trans hend (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans key ?_))
  exact R.le_trans (R.le_of_eqv (R.mul_respects (normSq_respects eG) (R.eqv_refl _)))
    (R.mul_le_mul_left' (nsq_nonneg _) (R.exp_mono (R.add_le_add hSN hSN)))

end Cx

end TDLean.Constructive

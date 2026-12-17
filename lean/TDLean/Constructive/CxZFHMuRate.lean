/-
  TDLean.Constructive.CxZFHMuRate -- **W418: `M(x)` from a zero-free half-plane and a bound for `1/ζ`**.

  * `Cx.ZFC.Fm_ucs`, `Cx.ZFC.mu_bd`: `4|M(N+1)|` is at most the explicit sum of `Cx.ZFC.zfh_mu`;
  * `Cx.ZFC.uHyp_of`: `|s−1|² ≤ A|(s−1)ζ(s)|²` on the rectangle (the form of `Cx.zeta_eps`) gives `‖1/ζ‖ ≤ 2A`;
  * **`Cx.mu_rate_b`**: at `T = (N+1)³`, **`4|M(N+1)| ≤ M_μ(2A, b)·x^{σ₁}`**, `M_μ` linear in `A` and in
    `b = ⌊log₂(N+1)⌋ + 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHMuSides
import TDLean.Constructive.CxZFHRate
import TDLean.Constructive.CxLogThree
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

namespace ZFC

variable (P : ZFC)

theorem Fm_ucs (N : Nat) : ∃ ω, UCS P.rP.In (P.Fm N) ω := by
  have hDe : ∀ {a b : Cx}, Eqv a b → P.rP.In a → P.rP.In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := P.ru_deriv
  have hq := ucs_of_deriv hDe (fun h => P.ruT_respects h) d1 b1'
  obtain ⟨G2, ω2, B2, B2', d2, b2, b2'⟩ := P.holo_Hx N
  have hH := ucs_of_deriv hDe (fun h => Hx_respects N h) d2 b2'
  exact ⟨_, ucs_mul hq hH (fun z hz => b1 z hz) (fun z hz => b2 z hz)⟩

/-- **`4|M(N+1)|` is at most the explicit sum.** -/
theorem mu_bd (N U W t K : Nat) (hU : P.UHyp U) (hW : t * (2 * N + 4) ≤ W + 1)
    (ht : (P.T + 1) * (P.T + 1) ≤ 2 ^ t) (hK : P.T + 2 ≤ 2 ^ K) :
    R.Le (R.ofQ 4 * R.abs (mertN N))
      (((P.eHm N U * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) + P.eHm N U * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
        (P.eHm N U * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) + P.eHm N U * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
          R.ofQ (mq (16 * K + 24)) * P.aLM N U) + pB1 N (cj P.jc) P.T W * R.ofQ (SBM P.jc)) := by
  obtain ⟨ω, hF⟩ := P.Fm_ucs N
  exact R.le_trans (c2pi_norm_ge _) (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects (zero_add' _))
    (norm_neg _))) (P.zfh_mu N U W t K hU hW ht hK hF))

/-- **`|X|² ≤ A|G|²` gives `|X/G|² ≤ A`.** -/
theorem nsq_div_le {X G : Cx} (a : Apart0 G) {A : R} (hb : R.Le (normSq X) (A * normSq G)) :
    R.Le (normSq (X * inv G a)) A := by
  have hI := nsq_mul_inv G a
  refine R.le_trans (R.le_of_eqv (normSq_mul _ _)) (R.le_trans (R.mul_le_mul_nonneg hb (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _))) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [A, normSq G, normSq (inv G a)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qr2)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) hI) (RE.eqv [A] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) fun v => by qr2))

/-- **`|s−1|² ≤ A|G|²` on the rectangle gives `‖1/ζ‖ ≤ 2A`.** -/
theorem uHyp_of {A : Nat} (hA1 : 1 ≤ A)
    (hA : ∀ s (h : P.rP.In s), R.Le (normSq (s + -ofR (R.ofQ 1)))
      (R.ofQ (mq A) * normSq (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) *
        eta 1 P.reg.S s (P.reg.edom s (P.rP_in h)).1 (P.reg.edom s (P.rP_in h)).2))) :
    P.UHyp (2 * A) := fun s hs => by
  have hn : R.Le (normSq (P.ruT s)) (R.ofQ (mq A)) :=
    R.le_of_eqv_of_le (normSq_respects (P.ruT_eq (P.rP_in hs))) (nsq_div_le _ (hA s hs))
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (2 * A))) := R.ofQ_le (by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
  refine R.le_of_sq_le_ge1 (norm_nonneg _) h1 (R.le_trans (norm_sq_le_two _) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hn) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 2)) (.const (mq A))) (e2 := .mul (.const (mq (2 * A))) (.const 1)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1))))

end ZFC

/-- `eHm ≤ 16U` at `T = (N+1)³`. -/
theorem eHm_le (P : ZFC) (N U : Nat) (hT : P.T = (N + 1) ^ 3) : R.Le (P.eHm N U) (R.ofQ (mq (16 * U))) := by
  have hE := expc_le N (Q.le_trans (by decide) (Q.le_of_lt (cj_gt P.jc))) (cj_le2 P.jc)
  have hk := ZFC.k2T_nonneg P.T
  have hB : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ (cj P.jc) * xlog N) *
      R.ofQ (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega)))) (R.ofQ 16) := by
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg _) hE) (R.ofQ_le hk)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq 2)) (.const (mq ((N + 2) * (N + 2)))))
      (.const (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega)))))
      (e2 := .const (mq 2 * mq ((N + 2) * (N + 2)) * (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega)))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
    exact q_EkT' P.T N hT
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hB) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq U)) (.const 16)) (e2 := .const (mq (16 * U))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (16 : Q).num = 16 from rfl,
          show (16 : Q).den = 1 from rfl]; push_cast; iring))

theorem SBM_eqv (j : Nat) : Q.Eqv (SBM j) (mq (j + 2)) := by
  unfold SBM mq ofInt; unfold Q.Eqv; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- The Perron term `≤ 256(t+3)(j_c+2)` at `T = (N+1)³`, `W = t(2N+4)`. -/
theorem perr_leM (P : ZFC) (N t : Nat) (hT : P.T = (N + 1) ^ 3) :
    R.Le (pB1 N (cj P.jc) P.T (t * (2 * N + 4)) * R.ofQ (SBM P.jc)) (R.ofQ (mq (256 * (t + 3) * (P.jc + 2)))) := by
  have hE := expc_le N (Q.le_trans (by decide) (Q.le_of_lt (cj_gt P.jc))) (cj_le2 P.jc)
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) hE)
    (R.ofQ_le (Q.le_of_le_of_eqv (ofInt_nonneg _) (Q.eqv_symm (SBM_eqv _))))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (16 * (t * (2 * N + 4) + 6)) * invSucc P.T))
      (.const (mq ((N + 2) * (N + 2))))) (.const (SBM P.jc)))
    (e2 := .const (mq (16 * (t * (2 * N + 4) + 6)) * invSucc P.T * mq ((N + 2) * (N + 2)) * SBM P.jc))
    fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
  rw [hT]
  refine Q.le_trans (Q.le_of_le_of_eqv (Q.le_refl _) (Q.mul_respects (Q.eqv_refl _) (SBM_eqv _)))
    (Q.le_trans (q_mul_le_r (ofInt_nonneg _) (q_perr N t)) (Q.le_of_eqv ?_))
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- The polynomial `M_μ(U, b)`. -/
abbrev Mμ (U j b : Nat) : Nat := 128 * U + 256 * (2 * (3 * b + 2) + 3) * (j + 2) + (16 * (3 * b + 2) + 24) * (2 * U)

/-- **`4|M(N+1)| ≤ M_μ(2A, b)·x^{σ₁}`**, `b = ⌊log₂(N+1)⌋ + 1`, under a uniformly zero-free half-plane and
`|s−1|² ≤ A|(s−1)ζ(s)|²` up to height `(N+1)³ + 2`. -/
theorem mu_rate_b {σ0 : Q} {m0 j m : Nat} (hh : Q.Le (invSucc 1) (sLo σ0 m0 m)) (h3 : Q.Le (sLo σ0 m0 m) 3)
    (K0 : Nat)
    (hK0 : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (R.ofQ (invSucc (K0 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')))
    (mP jc E1 : Nat) (hσc : Q.Lt (σ1 (sLo σ0 m0 m) mP) (cj jc))
    (hw1 : Q.Le (mq 4 * rho mP + invSucc (32 * mP + 31)) 1)
    (hE1a : Q.Lt (σ1 (sLo σ0 m0 m) mP) (1 + -invSucc E1)) (hE1b : Q.Lt (1 + invSucc E1) (cj jc)) (N A : Nat)
    (hA1 : 1 ≤ A)
    (hA : ∀ {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq ((N + 1) ^ 3 + 2))) →
      R.Le (normSq (s + -ofR (R.ofQ 1))) (R.ofQ (mq A) * normSq (zeta1 j' S' s hs' hS'))) :
    R.Le (R.ofQ 4 * R.abs (mertN N))
      (R.ofQ (mq (Mμ (2 * A) jc (Nat.log2 (N + 1) + 1))) * R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog N)) := by
  let P := mkZFC hh h3 K0 hK0 mP jc ((N + 1) ^ 3) E1 hσc hw1 hE1a hE1b
  have hT : P.T = (N + 1) ^ 3 := rfl
  have hU : P.UHyp (2 * A) := P.uHyp_of hA1 fun s h => by
    have hre : R.Le (R.ofQ (sLo σ0 m0 m)) s.re :=
      R.le_trans (R.ofQ_le (le_add_of_nonneg_right (Q.add_nonneg (w4_nonneg _) (invSucc_nonneg _)))) h.1.1
    have hre2 : R.Le s.re (R.ofQ 2) := R.le_trans h.1.2 (R.ofQ_le (cj_le2 P.jc))
    exact hA _ _ hre hre2 (P.rP_im h)
  have hcube := fun c (hc : c ≤ 8) => log2_cube N c hc
  generalize hb : Nat.log2 (N + 1) + 1 = b at hcube
  have ht : (P.T + 1) * (P.T + 1) ≤ 2 ^ (2 * (Nat.log2 ((N + 1) ^ 3 + 1) + 1)) := by
    have h := Nat.le_of_lt (Nat.lt_log2_self (n := (N + 1) ^ 3 + 1))
    rw [show 2 * (Nat.log2 ((N + 1) ^ 3 + 1) + 1) = (Nat.log2 ((N + 1) ^ 3 + 1) + 1) + (Nat.log2 ((N + 1) ^ 3 + 1) + 1)
      by omega, Nat.pow_add]
    exact Nat.mul_le_mul h h
  have hK : P.T + 2 ≤ 2 ^ (Nat.log2 ((N + 1) ^ 3 + 2) + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hp := P.mu_bd N _ _ _ _ hU (Nat.le_succ _) ht hK
  refine R.le_trans hp ?_
  have l2 := hcube 1 (by omega)
  have l3 := hcube 2 (by omega)
  have hE0 := R.exp_nonneg (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog N)
  have hE1 := exp_ge_one (R.mul_nonneg (R.ofQ_le P.σ1_nonneg) (xlog_nonneg N))
  have hw := R.ofQ_le (rP_width_le P)
  have he : R.Le (P.eHm N (2 * A) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) (R.ofQ (mq (32 * (2 * A)))) :=
    R.le_trans (rmul_le2 (eHm_le P N _ hT) hw (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (Q.abs_nonneg _)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (16 * (2 * A)))) (.const 2))
        (e2 := .const (mq (32 * (2 * A)))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
            show (2 : Q).den = 1 from rfl]; push_cast; iring))
  have hpe := perr_leM P N (2 * (Nat.log2 ((N + 1) ^ 3 + 1) + 1)) hT
  have ha : R.Le (R.ofQ (mq (16 * (Nat.log2 ((N + 1) ^ 3 + 2) + 1) + 24)) * P.aLM N (2 * A))
      (R.ofQ (mq ((16 * (3 * b + 2) + 24) * (2 * (2 * A)))) * R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog N)) := by
    refine R.le_trans (R.mul_le_mul_nonneg (mq_mono (show 16 * (Nat.log2 ((N + 1) ^ 3 + 2) + 1) + 24 ≤
      16 * (3 * b + 2) + 24 by omega)) (P.aLM_nonneg N _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog N)]
      (e1 := .mul (.const (mq (16 * (3 * b + 2) + 24))) (.mul (.const (mq (2 * A))) (.mul (.const (mq 2)) (.var 0))))
      (e2 := .mul (.const (mq ((16 * (3 * b + 2) + 24) * (2 * (2 * A))))) (.var 0))
      fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  have hp3 : R.Le (pB1 N (cj P.jc) P.T (2 * (Nat.log2 ((N + 1) ^ 3 + 1) + 1) * (2 * N + 4)) * R.ofQ (SBM P.jc))
      (R.ofQ (mq (256 * (2 * (3 * b + 2) + 3) * (P.jc + 2)))) :=
    R.le_trans hpe (mq_mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  have e4 : R.Le (((P.eHm N (2 * A) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) +
      P.eHm N (2 * A) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
      (P.eHm N (2 * A) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) +
      P.eHm N (2 * A) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)))))
      (R.ofQ (mq (128 * (2 * A)))) :=
    R.le_trans (R.add_le_add (R.add_le_add he he) (R.add_le_add he he)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const (mq (32 * (2 * A)))) (.const (mq (32 * (2 * A)))))
        (.add (.const (mq (32 * (2 * A)))) (.const (mq (32 * (2 * A))))))
      (e2 := .const (mq (128 * (2 * A)))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))
  refine R.le_trans (R.add_le_add (R.add_le_add e4 ha) hp3) (R.le_trans (comb_gen (R.ofQ_le (ofInt_nonneg _))
    (R.ofQ_le (ofInt_nonneg _)) hE1 (R.ofQ_le (ofInt_nonneg _))) (R.mul_le_mul_nonneg (R.le_of_eqv ?_) hE0))
  exact RE.eqv [] (e1 := .add (.add (.const (mq (128 * (2 * A))))
      (.const (mq (256 * (2 * (3 * b + 2) + 3) * (P.jc + 2)))))
      (.const (mq ((16 * (3 * b + 2) + 24) * (2 * (2 * A))))))
    (e2 := .const (mq (Mμ (2 * A) jc b))) fun _ => by
      have e1 : P.jc = jc := rfl
      simp only [RE.ev]; rw [e1]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

end Cx

end TDLean.Constructive

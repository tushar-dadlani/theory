/-
  TDLean.Constructive.CxThetaSum -- **D20 (Selberg): the ε-weighted θ-part of `∫|K|²`**.

  Summing W519 over all pairs of pairs and using W516:
  **`Re∫₀^{S₀}e^{−εx/2}|K₂|² ≤ (1/ε)e^{−ℓ_c/2}|S(0)| + |C_ε|e^{(ε−1)ℓ_c/2}|S(ε)| + (1/ε)Σ|w|e^{ℓ/2} + Σ|w|E`**
  (`Cx.theta_bd`).  The factor `e^{−e^ℓ}` of the main term costs `Σ|w|e^{ℓ/2}` (`Cx.tau_gap`: `e^{−ℓ/2}(1 − e^{−e^ℓ}) ≤ e^{ℓ/2}`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPPmain
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`e^{−ℓ/2}(1 − e^{−e^ℓ}) ≤ e^{ℓ/2}`**, and the gap is nonnegative. -/
theorem tau_gap (ℓ : R) : R.Le (R.ofQ 0) (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * (R.ofQ 1 + -tauE ℓ)) ∧
    R.Le (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * (R.ofQ 1 + -tauE ℓ)) (R.exp (R.ofQ (invSucc 1) * ℓ)) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ 1 + -tauE ℓ) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 1) (.neg (.const 1))) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA))
    (R.add_le_add (R.le_refl _) (R.neg_le_neg (tau_le_one ℓ)))
  refine ⟨R.mul_nonneg (R.exp_nonneg _) h0, R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (one_sub_tau ℓ)) (R.le_of_eqv ?_)⟩
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  exact RE.eqv [ℓ] (e1 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.var 0)) (e2 := .mul (.const (invSucc 1)) (.var 0))
    fun _ => by simp only [RE.ev]; qeqA

/-- Pointwise: `w e^{−ℓ/2}e^{−e^ℓ} ≤ w e^{−ℓ/2} + |w|e^{ℓ/2}`. -/
theorem wtau_le (w ℓ : R) :
    R.Le (w * (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * tauE ℓ)) (w * R.exp (-(R.ofQ (invSucc 1) * ℓ)) + R.abs w * R.exp (R.ofQ (invSucc 1) * ℓ)) := by
  obtain ⟨g0, g1⟩ := tau_gap ℓ
  have e : R.Eqv (w * (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * tauE ℓ))
      (w * R.exp (-(R.ofQ (invSucc 1) * ℓ)) + -(w * (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * (R.ofQ 1 + -tauE ℓ)))) :=
    RE.eqv [w, R.exp (-(R.ofQ (invSucc 1) * ℓ)), tauE ℓ] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.mul (.var 1) (.add (.const 1) (.neg (.var 2))))))) fun _ => by
        simp only [RE.ev]; qeqA
  refine R.le_trans (R.le_of_eqv e) (R.add_le_add (R.le_refl _) ?_)
  exact R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg g0)))))) (R.mul_le_mul_left' (R.abs_nonneg w) g1)

/-- **`Σ w e^{−ℓ/2}e^{−e^ℓ} ≤ e^{−ℓ_c/2}|S(0)| + Σ|w|e^{ℓ/2}`.** -/
theorem quad_tau_le (η : Q) (N : Nat) (ℓc : R) :
    R.Le (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      wPP (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b') *
        (R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) * tauE (ellPP ℓc a b a' b'))) N) N) N) N)
      (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N) + R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
        R.abs (wPP (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b')) *
          R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N) := by
  refine R.le_trans (R.sumR_le fun a _ => R.sumR_le fun b _ => R.sumR_le fun a' _ => R.sumR_le fun b' _ => wtau_le _ _) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.sumR_congr fun a _ => R.eqv_trans (R.sumR_congr fun b _ =>
    R.eqv_trans (R.sumR_congr fun a' _ => R.sumR_add _ _ N) (R.sumR_add _ _ N)) (R.sumR_add _ _ N)) (R.sumR_add _ _ N)))
    (R.add_le_add (R.le_trans (R.le_of_eqv (quad_S0 η N ℓc)) (R.mul_le_mul_left' (R.exp_nonneg _) (R.le_abs_self' _))) (R.le_refl _))

/-- The pair-of-pairs weight of the mollifier kernel. -/
abbrev wQ (η : Q) (N a b a' b' : Nat) : R := wPP (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b')

/-- The error of one pair of pairs (W519). -/
abbrev EPP (e S0 S Rb N1 a b a' b' : Nat) : R :=
  ((R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0)) +
      R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0))) +
    R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (mq S0 - mq 0))) *
      (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) + R.ofQ (mq ((4 * S + 8) * Kpf e))

theorem mterm_re (w X cl : R) (CR : Cx) : R.Eqv (ofR w * (ofR X + ofR cl * CR)).re (w * X + w * cl * CR.re) :=
  RE.eqv [w, X, cl, CR.re, CR.im]
    (e1 := .add (.mul (.var 0) (.add (.var 1) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4))))))
      (.neg (.mul (.const 0) (.add (.const 0) (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3)))))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3))) fun _ => by simp only [RE.ev]; qeqA

theorem dsum4_re (F : Nat → Nat → Nat → Nat → Cx) (N : Nat) :
    R.Eqv (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' => F a b a' b') N) N) N) N).re
      (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' => (F a b a' b').re) N) N) N) N) :=
  R.eqv_trans (dsum_re _ N) (R.sumR_congr fun a _ => R.eqv_trans (dsum_re _ N) (R.sumR_congr fun b _ =>
    R.eqv_trans (dsum_re _ N) (R.sumR_congr fun a' _ => dsum_re _ N)))

theorem norm_dsum4_le (F : Nat → Nat → Nat → Nat → Cx) (N : Nat) :
    R.Le (norm (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' => F a b a' b') N) N) N) N))
      (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' => norm (F a b a' b')) N) N) N) N) :=
  R.le_trans (norm_dsum_le _ N) (R.sumR_le fun a _ => R.le_trans (norm_dsum_le _ N) (R.sumR_le fun b _ =>
    R.le_trans (norm_dsum_le _ N) (R.sumR_le fun a' _ => norm_dsum_le _ N)))

theorem dsum4_split (T Mn : Nat → Nat → Nat → Nat → Cx) (N : Nat) :
    Eqv (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' => T a b a' b') N) N) N) N)
      (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' => Mn a b a' b') N) N) N) N +
        dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' => T a b a' b' + -Mn a b a' b') N) N) N) N) := by
  have pt : ∀ X M : Cx, Eqv X (M + (X + -M)) := fun X M =>
    ⟨RE.eqv [X.re, M.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun _ => by simp only [RE.ev]; qeqA,
     RE.eqv [X.im, M.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun _ => by simp only [RE.ev]; qeqA⟩
  refine eqv_trans (dsum_congr_le N fun a _ => dsum_congr_le N fun b _ => dsum_congr_le N fun a' _ =>
    eqv_trans (dsum_congr_le N fun b' _ => pt (T a b a' b') (Mn a b a' b')) (dsum_add' _ _ N)) ?_
  exact eqv_trans (dsum_congr_le N fun a _ => dsum_congr_le N fun b _ => dsum_add' _ _ N) (eqv_trans
    (dsum_congr_le N fun a _ => dsum_add' _ _ N) (dsum_add' _ _ N))

section ThetaBd
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **The ε-weighted θ-part of `∫|K|²`**:
  `Re∫₀^{S₀}e^{−εx/2}|K₂|² ≤ (1/ε)(e^{−ℓ_c/2}|S(0)| + Σ|w|e^{ℓ/2}) + |C_ε|e^{(ε−1)ℓ_c/2}|S(ε)| + Σ|w|E`. -/
theorem theta_bd (e : Nat) (he : 1 ≤ e) (yq : Q) {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq)))) (η : Q) (N N1 : Nat)
    {S0 S M Rb : Nat} (hS0 : 2 * Rb ≤ S0) (h1S0 : 1 ≤ S0) (hS0S : S0 < S) (hS : 7 * Rb + 5 ≤ S) (hSM : S + (Rb + 1) ≤ M)
    (hMA : M ≤ A)
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1)
    {ωR : Nat → Nat} (hR : UCI (Rpl A hy0 hcos e) M ωR) {ωK : Nat → Nat}
    (hK : UCI (fun x => ofR (wv e x) * (K2N yq (cMol (betaM η N)) (fun a b => θab a b) N N1 x *
      conj (K2N yq (cMol (betaM η N)) (fun a b => θab a b) N N1 x))) S ωK) :
    R.Le (intI _ hK (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' (Nat.le_of_lt hS0S))).re
      (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N) +
          R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
            R.abs (wQ η N a b a' b') * R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N) +
        R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc) * R.abs (Seps (invSucc e) η N) *
          norm (intI (Rpl A hy0 hcos e) hR (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega))) +
        R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
          R.abs (wQ η N a b a' b') * EPP e S0 S Rb N1 a b a' b') N) N) N) N) := by
  have h1S : 1 ≤ S := by omega
  have hK2 := K2_sq_int e yq (cMol (betaM η N)) (fun a b => θab a b) N N1 h1S (mq_abs_le' (Nat.zero_le S))
    (mq_abs_le' (Nat.le_of_lt hS0S)) hK
  generalize hCR : intI (Rpl A hy0 hcos e) hR (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega)) = CR
  -- the main terms
  iset Mn : Nat → Nat → Nat → Nat → Cx := fun a b a' b' => ofR (wQ η N a b a' b') *
    (ofR (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) * tauE (ellPP ℓc a b a' b'))) +
      ofR (cl e (ellPP ℓc a b a' b')) * CR) with hMn
  have hsplit := dsum4_split (fun a b a' b' => intI _ (pp_uci e (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b)
    (θab a' b') (R.ofQ yq) N1 h1S) (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' (Nat.le_of_lt hS0S))) Mn N
  have hoff : R.Le (norm (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' =>
      intI _ (pp_uci e (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b') (R.ofQ yq) N1 h1S)
        (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' (Nat.le_of_lt hS0S)) + -Mn a b a' b') N) N) N) N))
      (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
        R.abs (wQ η N a b a' b') * EPP e S0 S Rb N1 a b a' b') N) N) N) N) := by
    refine R.le_trans (norm_dsum4_le _ N) (R.sumR_le fun a ha => R.sumR_le fun b hb => R.sumR_le fun a' ha' =>
      R.sumR_le fun b' hb' => ?_)
    have P := pp_main A hy0 hcos e he hℓc hcy hsy (cMol (betaM η N) a b) (cMol (betaM η N) a' b') a b a' b' N1 hS0 h1S0 hS0S hS hSM hMA
      (hℓb a b a' b' ha hb ha' hb') (hℓ0 a b a' b' ha hb ha' hb') (hRp a b a' b' ha hb ha' hb') hR
    rw [hCR] at P
    exact P
  have hmain : R.Le (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' => Mn a b a' b') N) N) N) N).re
      (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N) +
          R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
            R.abs (wQ η N a b a' b') * R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N) +
        R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc) * R.abs (Seps (invSucc e) η N) * norm CR) := by
    refine R.le_of_eqv_of_le (dsum4_re _ N) ?_
    have hre : ∀ a b a' b', R.Eqv (Mn a b a' b').re
        (R.ofQ (mq (e + 1)) * (wQ η N a b a' b' * (R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) * tauE (ellPP ℓc a b a' b'))) +
          CR.re * (wQ η N a b a' b' * cl e (ellPP ℓc a b a' b'))) := fun a b a' b' => by
      rw [hMn]
      refine R.eqv_trans (mterm_re _ _ _ _) ?_
      generalize wQ η N a b a' b' = w; generalize R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) * tauE (ellPP ℓc a b a' b') = X
      generalize cl e (ellPP ℓc a b a' b') = cc
      exact RE.eqv [w, X, cc, CR.re] (e1 := .add (.mul (.var 0) (.mul (.const (mq (e + 1))) (.var 1))) (.mul (.mul (.var 0) (.var 2)) (.var 3)))
        (e2 := .add (.mul (.const (mq (e + 1))) (.mul (.var 0) (.var 1))) (.mul (.var 3) (.mul (.var 0) (.var 2)))) fun _ => by
          simp only [RE.ev]; qeqA
    refine R.le_of_eqv_of_le (R.sumR_congr fun a _ => R.sumR_congr fun b _ => R.sumR_congr fun a' _ => R.sumR_congr fun b' _ =>
      hre a b a' b') ?_
    refine R.le_of_eqv_of_le (R.eqv_trans (R.sumR_congr fun a _ => R.eqv_trans (R.sumR_congr fun b _ =>
      R.eqv_trans (R.sumR_congr fun a' _ => R.sumR_add _ _ N) (R.sumR_add _ _ N)) (R.sumR_add _ _ N)) (R.sumR_add _ _ N)) ?_
    refine R.add_le_add ?_ ?_
    · refine R.le_of_eqv_of_le (sumR_smul4 _ _ N) (R.mul_le_mul_left' (mq_nn _) (quad_tau_le η N ℓc))
    · refine R.le_of_eqv_of_le (sumR_smul4 _ _ N) ?_
      refine R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_nonneg
        (R.le_trans (abs_re_le CR) (R.le_refl _)) (R.abs_nonneg _)) (R.le_of_eqv ?_)))
      refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects (quad_Sε η N ℓc e))
        (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))) ?_
      exact RE.eqv [norm CR, R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc), R.abs (Seps (invSucc e) η N)]
        (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 2)) (.var 0)) fun _ => by
          simp only [RE.ev]; qeqA
  refine R.le_of_eqv_of_le (eqv_trans hK2 hsplit).1 (R.le_trans (R.add_le_add hmain (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) hoff))) (R.le_of_eqv ?_))
  exact R.eqv_refl _

end ThetaBd

end Cx

end TDLean.Constructive

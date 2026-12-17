/-
  TDLean.Constructive.CxJgTur0 -- **W1079: the Φ-moments of Ξ and the algebra of the Turán inequalities** (move 15, P4).

  For one theta term (`A ≥ 1`) put `φ_A(u) = A e^{(5/4)u − Aeᵘ}(Aeᵘ − 3/2)` (CNV's kernel `Φ` in the variable `u = 4t`,
  up to the factor 1/2). Its moments `β_k(A) = ∫₀^∞ uᵏ φ_A = A(Aμ_k(9/4)) − (3/2)(Aμ_k(5/4))` (`Cx.jtB`, integrand
  `Cx.jmH`) and the moments of the derivative `β'_k(A) = ∫₀^∞ uᵏ φ_A′` (`Cx.jtQ`, integrand `Cx.jQf`) satisfy the
  integration by parts

      **`β'_{k+1}(A) = −(k+1)·β_k(A)`**   (`Cx.jt_ibp`, pure algebra from two instances of `jm_rec`).

  Summed over the theta terms, `Σ_{m≤M} β_{j+2}(A_m)` converges to `β_{j+2} := Re((j+2)(j+1)m_j − m_{j+2}/16)`
  (`Cx.jt_D_tail`, rate `jmB j/(M+1)`), and `γ(n+1) = 8(n+1)!·4^{−(n+1)}·4·β_{2n+2}/(2n+2)!`. The Turán inequality
  `γ(n−1)γ(n+1) ≤ γ(n)²` for `n ≥ 2` is therefore equivalent to CNV's form

      **`(2n−1)·β_{2n−2}·β_{2n+2} ≤ (2n+1)·β_{2n}²`**   (`Cx.jt_red`, the factorials are a rational identity `jt_q_id`).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgPos1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `c₃ = c₂ + 1 = 13/4`. -/
abbrev jmc3 : Cx := jmc2 + ofR (R.ofQ 1)

/-- **`uᵏ φ_A′(u) = uᵏ(−A³e^{c₃u − Aeᵘ} + (15/4)A²e^{c₂u − Aeᵘ} − (15/8)A e^{c₁u − Aeᵘ})`.** -/
abbrev jQf (A : R) (k : Nat) (u : R) : Cx :=
  (-(ofR A * (ofR A * ofR A))) * jmF jmc3 A k u + (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) * jmF jmc2 A k u +
    (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) * jmF jmc1 A k u

/-- **`β_k(A) = ∫₀^∞ uᵏ φ_A`.** -/
abbrev jtB {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) : Cx :=
  ofR A * (ofR A * jmu jmc2 hA k) + -(ofR (R.ofQ (1 + invSucc 1)) * (ofR A * jmu jmc1 hA k))

/-- **`β'_k(A) = ∫₀^∞ uᵏ φ_A′`.** -/
abbrev jtQ {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) : Cx :=
  -(ofR A * (ofR A * (ofR A * jmu jmc3 hA k))) + ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * (ofR A * jmu jmc2 hA k)) +
    -(ofR (R.ofQ (mq 15 * invSucc 7)) * (ofR A * jmu jmc1 hA k))

/-! ## Integration by parts -/

theorem jt_ibp_alg (A K Y3 X2 Y2 X1 Y1 : Cx)
    (h1 : Eqv (A * Y3) (K * X2 + jmc2 * Y2))
    (h2 : Eqv (A * Y2) (K * X1 + jmc1 * Y1)) :
    Eqv (-(A * (A * (A * Y3))) + ofR (R.ofQ (mq 15 * invSucc 3)) * (A * (A * Y2)) +
        -(ofR (R.ofQ (mq 15 * invSucc 7)) * (A * Y1)))
      (-(K * (A * (A * X2) + -(ofR (R.ofQ (1 + invSucc 1)) * (A * X1))))) := by
  refine eqv_trans (add_respects (add_respects (neg_respects (mul_respects (eqv_refl A) (mul_respects (eqv_refl A) h1)))
    (eqv_refl _)) (eqv_refl _)) ?_
  have e1 : Eqv (-(A * (A * (K * X2 + jmc2 * Y2))) + ofR (R.ofQ (mq 15 * invSucc 3)) * (A * (A * Y2)) +
        -(ofR (R.ofQ (mq 15 * invSucc 7)) * (A * Y1)))
      (-(K * (A * (A * X2))) + ofR (R.ofQ (1 + invSucc 1)) * (A * (A * Y2)) +
        -(ofR (R.ofQ (mq 15 * invSucc 7)) * (A * Y1))) :=
    CE.eqv [A, K, X2, Y2, Y1]
      (e1 := .add (.add (.neg (.mul (.var 0) (.mul (.var 0) (.add (.mul (.var 1) (.var 2))
          (.mul (.add (.add (.const (invSucc 3)) (.const 1)) (.const 1)) (.var 3))))))
          (.mul (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.mul (.var 0) (.var 3)))))
        (.neg (.mul (.const (mq 15 * invSucc 7)) (.mul (.var 0) (.var 4)))))
      (e2 := .add (.add (.neg (.mul (.var 1) (.mul (.var 0) (.mul (.var 0) (.var 2)))))
          (.mul (.const (1 + invSucc 1)) (.mul (.var 0) (.mul (.var 0) (.var 3)))))
        (.neg (.mul (.const (mq 15 * invSucc 7)) (.mul (.var 0) (.var 4)))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e1 (eqv_trans (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl A) h2))) (eqv_refl _)) ?_)
  exact CE.eqv [A, K, X2, X1, Y1]
    (e1 := .add (.add (.neg (.mul (.var 1) (.mul (.var 0) (.mul (.var 0) (.var 2)))))
        (.mul (.const (1 + invSucc 1)) (.mul (.var 0) (.add (.mul (.var 1) (.var 3))
          (.mul (.add (.const (invSucc 3)) (.const 1)) (.var 4))))))
      (.neg (.mul (.const (mq 15 * invSucc 7)) (.mul (.var 0) (.var 4)))))
    (e2 := .neg (.mul (.var 1) (.add (.mul (.var 0) (.mul (.var 0) (.var 2)))
      (.neg (.mul (.const (1 + invSucc 1)) (.mul (.var 0) (.var 3)))))))
    (fun v => by cering) (fun v => by cering)

/-- **Integration by parts: `β'_{k+1}(A) = −(k+1)·β_k(A)`.** -/
theorem jt_ibp {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :
    Eqv (jtQ hA (k + 1)) (-(ofR (R.ofQ (mq (k + 1))) * jtB hA k)) :=
  jt_ibp_alg _ _ _ _ _ _ _ (jm_rec jmc2 hA k) (jm_rec jmc1 hA k)

/-! ## The moments of `φ_A′` as one integral -/

theorem jt_Q_alg (A M3 M2 M1 : Cx) :
    Eqv ((-(A * (A * A))) * M3 + (ofR (R.ofQ (mq 15 * invSucc 3)) * (A * A)) * M2 +
        (-(ofR (R.ofQ (mq 15 * invSucc 7)) * A)) * M1)
      (-(A * (A * (A * M3))) + ofR (R.ofQ (mq 15 * invSucc 3)) * (A * (A * M2)) +
        -(ofR (R.ofQ (mq 15 * invSucc 7)) * (A * M1))) :=
  CE.eqv [A, M3, M2, M1]
    (e1 := .add (.add (.mul (.neg (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.var 1))
      (.mul (.mul (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.var 0))) (.var 2)))
      (.mul (.neg (.mul (.const (mq 15 * invSucc 7)) (.var 0))) (.var 3)))
    (e2 := .add (.add (.neg (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 1)))))
      (.mul (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.mul (.var 0) (.var 2)))))
      (.neg (.mul (.const (mq 15 * invSucc 7)) (.mul (.var 0) (.var 3)))))
    (fun v => by cering) (fun v => by cering)

/-- **`∫₀^∞ uᵏ φ_A′ = β'_k(A)`.** -/
theorem jt_qcomb {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :
    ∃ (ω : Nat → Nat → Nat) (hU : LocUC (jQf A k) ω) (K : Nat) (hD : RDecay (jQf A k) K),
      Eqv (HInt (jQf A k) hU hD) (jtQ hA k) := by
  have hU3 := locuc_cmul (-(ofR A * (ofR A * ofR A))) (jm_locuc jmc3 A k)
  have hD3 := rdecay_cmul' (-(ofR A * (ofR A * ofR A))) (jm_rdecay jmc3 hA k)
  have hU2 := locuc_cmul (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) (jm_locuc jmc2 A k)
  have hD2 := rdecay_cmul' (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) (jm_rdecay jmc2 hA k)
  have hU1 := locuc_cmul (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) (jm_locuc jmc1 A k)
  have hD1 := rdecay_cmul' (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) (jm_rdecay jmc1 hA k)
  have hU32 := locuc_add hU3 hU2
  have hD32 := rdecay_add hD3 hD2
  have hUg := locuc_add hU32 hU1
  have hDg := rdecay_add hD32 hD1
  refine ⟨_, hUg, _, hDg, ?_⟩
  have s1 := HInt_add hU32 hD32 hU1 hD1 hUg hDg
  have s2 := HInt_add hU3 hD3 hU2 hD2 hU32 hD32
  have c3 := HInt_cmul (-(ofR A * (ofR A * ofR A))) (jm_locuc jmc3 A k) (jm_rdecay jmc3 hA k) hU3 hD3
  have c2 := HInt_cmul (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) (jm_locuc jmc2 A k) (jm_rdecay jmc2 hA k)
    hU2 hD2
  have c1 := HInt_cmul (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) (jm_locuc jmc1 A k) (jm_rdecay jmc1 hA k) hU1 hD1
  exact eqv_trans s1 (eqv_trans (add_respects (eqv_trans s2 (add_respects c3 c2)) c1) (jt_Q_alg _ _ _ _))

/-! ## The sum over the theta terms -/

/-- **`‖D_j − Σ_{m≤M} β_{j+2}(A_m)‖ ≤ jmB j/(M+1)`**, `D_j = (j+2)(j+1)m_j − m_{j+2}/16`. -/
theorem jt_D_tail (j M : Nat) :
    R.Le (norm (jmDt j + -dsum (fun m => jtB (jmAh m) (j + 1 + 1)) M))
      (R.ofQ (ofInt ((jmB j : Nat) : Int) * invSucc M)) := by
  have eD := dsum_respects (fun m => jm_comb (jmAh m) j) M
  have eL := jm_dsum_lin (ofR (R.ofQ (mq (j + 1 + 1)))) (ofR (R.ofQ (mq (j + 1)))) (ofR (R.ofQ (invSucc 15)))
    (fun m => jmu jq (jmAh m) j) (fun m => jmu jq (jmAh m) (j + 1 + 1)) M
  have t1 := jm_mom_tail j M
  have t2 := jm_mom_tail (j + 1 + 1) M
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects
    (eqv_trans (eqv_symm eD) eL))) (jm_diff_alg _ _ _ _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (jm_norm_mq _) (R.le_trans (norm_mul_le _ _)
        (rmul_le2 (jm_norm_mq _) t1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
        (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_refl _)))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _)
        (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))))) t2 (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _)))))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg (R.ofQ_le (by decide : Q.Le (invSucc 15) 1))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))))) (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (j + 1 + 1))) (.mul (.const (mq (j + 1)))
      (.mul (.const (mq (4 * jmCk j))) (.const (invSucc M)))))
      (.mul (.const 1) (.mul (.const (mq (4 * jmCk (j + 1 + 1)))) (.const (invSucc M)))))
    (e2 := .const (ofInt ((jmB j : Nat) : Int) * invSucc M)) fun v => by
      simp only [RE.ev]; unfold jmB; generalize jmCk j = a; generalize jmCk (j + 1 + 1) = b
      unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-! ## The algebra of the Turán inequality -/

/-- `β_{j+2} = Re D_j`. -/
abbrev jβ (j : Nat) : R := (jmDt j).re

/-- The rational factor of `γ(n+1) = jgq n · β_{2n+2}`. -/
abbrev jgq (n : Nat) : Q := mq (8 * fact (n + 1)) * liPq (invSucc 3) (n + 1) * (mq 4 * tm (mq 1) (2 * n + 1 + 1))

theorem jt_gam_eqv (n : Nat) : R.Eqv (jgam (n + 1)) (R.ofQ (jgq n) * jβ (2 * n)) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (jm_jb_eqv n))
    (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_refl _)))

set_option maxHeartbeats 2000000 in
theorem jt_q_id (p F : Nat) (L T : Q) :
    Q.Eqv ((mq (8 * F) * L * (mq 4 * T)) *
        (mq (8 * ((p + 1 + 1 + 1) * ((p + 1 + 1) * F))) * (L * invSucc 3 * invSucc 3) *
          (mq 4 * (T * mq 1 * invSucc (2 * p + 1 + 1) * mq 1 * invSucc (2 * p + 1 + 1 + 1) * mq 1 *
            invSucc (2 * p + 1 + 1 + 1 + 1) * mq 1 * invSucc (2 * p + 1 + 1 + 1 + 1 + 1)))))
      (((mq (8 * ((p + 1 + 1) * F)) * (L * invSucc 3) * (mq 4 * (T * mq 1 * invSucc (2 * p + 1 + 1) * mq 1 *
          invSucc (2 * p + 1 + 1 + 1)))) *
        (mq (8 * ((p + 1 + 1) * F)) * (L * invSucc 3) * (mq 4 * (T * mq 1 * invSucc (2 * p + 1 + 1) * mq 1 *
          invSucc (2 * p + 1 + 1 + 1))))) * invSucc (2 * p + 1 + 1 + 1 + 1) * mq (2 * p + 1 + 1 + 1)) := by
  unfold Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
  push_cast; iring

/-- `γ(p+1)γ(p+3) = s·(2p+3)` and `γ(p+2)² = s·(2p+5)` with one rational `s ≥ 0` (times the β's). -/
theorem jt_scale (p : Nat) :
    Q.Eqv (jgq p * jgq (p + 1 + 1)) ((jgq (p + 1) * jgq (p + 1)) * invSucc (2 * p + 1 + 1 + 1 + 1) *
      mq (2 * p + 1 + 1 + 1)) := by
  have h := jt_q_id p (fact (p + 1)) (liPq (invSucc 3) (p + 1)) (tm (mq 1) (2 * p + 1 + 1))
  exact h

theorem jt_scale2 (p : Nat) :
    Q.Eqv (jgq (p + 1) * jgq (p + 1)) ((jgq (p + 1) * jgq (p + 1)) * invSucc (2 * p + 1 + 1 + 1 + 1) *
      mq (2 * p + 1 + 1 + 1 + 1 + 1)) := by
  generalize jgq (p + 1) * jgq (p + 1) = g
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem jt_red_alg (a b x y : R) :
    R.Eqv ((a * x) * (b * y)) ((a * b) * (x * y)) :=
  RE.eqv [a, b, x, y] (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) fun v => by qring

theorem jt_red_alg2 (s k X : R) : R.Eqv ((s * k) * X) (s * (k * X)) := R.mul_assoc _ _ _

/-- **The Turán inequality at `n = p + 2` from CNV's form** `(2n−1)β_{2n−2}β_{2n+2} ≤ (2n+1)β_{2n}²`. -/
theorem jt_red (p : Nat)
    (h : R.Le (R.ofQ (mq (2 * p + 1 + 1 + 1)) * (jβ (2 * p) * jβ (2 * (p + 1 + 1))))
      (R.ofQ (mq (2 * p + 1 + 1 + 1 + 1 + 1)) * (jβ (2 * (p + 1)) * jβ (2 * (p + 1))))) :
    R.Le (jgam (p + 1) * jgam (p + 1 + 1 + 1)) (jgam (p + 1 + 1) * jgam (p + 1 + 1)) := by
  have hs0 : Q.Le 0 ((jgq (p + 1) * jgq (p + 1)) * invSucc (2 * p + 1 + 1 + 1 + 1)) :=
    Q.mul_nonneg (Q.mul_self_nonneg _) (invSucc_nonneg _)
  have e1 : R.Eqv (jgam (p + 1) * jgam (p + 1 + 1 + 1))
      (R.ofQ ((jgq (p + 1) * jgq (p + 1)) * invSucc (2 * p + 1 + 1 + 1 + 1)) *
        (R.ofQ (mq (2 * p + 1 + 1 + 1)) * (jβ (2 * p) * jβ (2 * (p + 1 + 1))))) :=
    R.eqv_trans (R.mul_respects (jt_gam_eqv p) (jt_gam_eqv (p + 1 + 1)))
      (R.eqv_trans (jt_red_alg _ _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
        (R.eqv_trans (R.ofQ_eqv (jt_scale p)) (ofQ_mul2 _ _))) (R.eqv_refl _)) (jt_red_alg2 _ _ _)))
  have e2 : R.Eqv (jgam (p + 1 + 1) * jgam (p + 1 + 1))
      (R.ofQ ((jgq (p + 1) * jgq (p + 1)) * invSucc (2 * p + 1 + 1 + 1 + 1)) *
        (R.ofQ (mq (2 * p + 1 + 1 + 1 + 1 + 1)) * (jβ (2 * (p + 1)) * jβ (2 * (p + 1))))) :=
    R.eqv_trans (R.mul_respects (jt_gam_eqv (p + 1)) (jt_gam_eqv (p + 1)))
      (R.eqv_trans (jt_red_alg _ _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
        (R.eqv_trans (R.ofQ_eqv (jt_scale2 p)) (ofQ_mul2 _ _))) (R.eqv_refl _)) (jt_red_alg2 _ _ _)))
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_ofQ hs0 h) (R.le_of_eqv (R.eqv_symm e2)))

end Cx

end TDLean.Constructive

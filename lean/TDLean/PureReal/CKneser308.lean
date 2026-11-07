/-
  TDLean.PureReal.CKneser308 -- **H166: Kneser's lemma, with no axioms at all** (the parts of
  `TDLean.Constructive.CxKneser` the height-308 chain uses): for a monic polynomial `p = b₀ + b₁w + ⋯ + wⁿ` (`n ≥ 1`)
  with `|b₀|² ≥ 1/(e₀+1)` and `|b_j|² ≤ B`, a point `z` with `|p(z)|² ≤ q |b₀|²` and `|z|²ⁿ ≤ |b₀|²`, where
  `q = 1 − ℓ_n/2 < 1` depends only on `n` (`C.kneser`). The weights `C_j = |b_j|²/|b₀|²` feed the scale data
  (`C.kscale_facts`); multiplied back by `|b₀|²` they are the hypotheses of the descent step (`C.kn_descent`).

  Guards: `TDLean/Audit/PureRealWave206.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CKnData308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem normSq_oneK : R.Eqv (normSq (ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.eqv_trans (normSq_ofRK _) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => Q.mul_one 1)

theorem kns308_re1 (v0 : Q) (e : Nat) :
    Q.Eqv (v0) (((v0) * (invSucc e)) * (qn (e + 1))) := by pring

theorem kns308_re2  (e : Nat) :
    Q.Eqv ((1) * (qn (e + 1))) (qn (e + 1)) := by pring

theorem inv_le_of_ge {c : R} {e : Nat} (hc : R.Le (R.ofQ (invSucc e)) c) :
    R.Le (R.inv c (R.posBound_of_ge e hc)) (R.ofQ (qn (e + 1))) := by
  have hi0 := R.inv_nonneg (R.posBound_of_ge e hc)
  have h1 := R.mul_inv c (R.posBound_of_ge e hc)
  generalize R.inv c (R.posBound_of_ge e hc) = I at hi0 h1 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [I] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (invSucc e))) (.const (qn (e + 1)))) fun v => kns308_re1 (v 0) e))
    (R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.mul_le_mul_left hi0 hc) (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) h1)))
      (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (qn (e + 1))))
        (e2 := .const (qn (e + 1))) fun v => kns308_re2 e)))

theorem kns308_re3  (B : Nat) :
    Q.Eqv (invSucc B) ((1) * (invSucc B)) := by pring

theorem kns308_re4 (v0 : Q) (B : Nat) :
    Q.Eqv (((v0) * (qn (B + 1))) * (invSucc B)) (v0) := by pring

theorem inv_ge_of_le {c : R} {e B : Nat} (hc : R.Le (R.ofQ (invSucc e)) c) (hB : R.Le c (R.ofQ (qn B))) :
    R.Le (R.ofQ (invSucc B)) (R.inv c (R.posBound_of_ge e hc)) := by
  have hi0 := R.inv_nonneg (R.posBound_of_ge e hc)
  have h1 := R.mul_inv c (R.posBound_of_ge e hc)
  generalize R.inv c (R.posBound_of_ge e hc) = I at hi0 h1 ⊢
  have a : R.Le (R.ofQ 1) (I * R.ofQ (qn (B + 1))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_comm _ _) h1))) (R.mul_le_mul_left hi0 (R.le_trans hB
      (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_succ B))))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc B)) (e2 := .mul (.const 1) (.const (invSucc B)))
    fun v => kns308_re3 B)) (R.le_trans (R.mul_le_mul_right_r a (R.ofQ_le (Q.invSucc_nonneg B))) (R.le_of_eqv ?_))
  exact RE.eqv [I] (e1 := .mul (.mul (.var 0) (.const (qn (B + 1)))) (.const (invSucc B))) (e2 := .var 0) fun v => kns308_re4 (v 0) B

theorem invSucc_mul_ge (a b : Nat) : Q.Le (invSucc ((a + 1) * (b + 1))) (invSucc a * invSucc b) := by
  show Z.Le (1 * (Z.ofNat (a + 1) * Z.ofNat (b + 1))) ((1 * 1) * Z.ofNat ((a + 1) * (b + 1) + 1))
  have e1 := Z.ofNat_mul (a + 1) (b + 1)
  generalize (a + 1) * (b + 1) = P at e1 ⊢
  generalize Z.ofNat (a + 1) = A at e1 ⊢
  generalize Z.ofNat (b + 1) = B at e1 ⊢
  show Z.Le (1 * (A * B)) ((1 * 1) * (Z.ofNat P + Z.ofNat 1))
  generalize Z.ofNat P = oP at e1 ⊢
  exact Z.le_of_sum (A := 0) (B := 1) (by decide) (Z.eqv_trans (show Z.Eqv ((1 * 1) * (oP + Z.ofNat 1) + 0) (oP + 1) by pring)
    (Z.eqv_trans (Z.add_respects e1 (Z.eqv_refl _)) (show Z.Eqv (A * B + 1) (1 * (A * B) + 1) by pring)))

/-- The dominance factor `Dd = 4·2ⁿ(n+1)`. -/
abbrev kDd (n : Nat) : Nat := 4 * (2 ^ n * (n + 1))

/-- The contraction exponent `eℓ = 2N + 1`, `N = G^{n(S+1)}`; `q = 1 − 1/(2(eℓ+1))`. -/
abbrev kEll (n : Nat) : Nat := 2 * (kGm (kDd n) + 1) ^ (n * (kS n + 1)) + 1

section Kn
variable {p : List C} {n e0 Bb : Nat}
  (hb0 : R.Le (R.ofQ (invSucc e0)) (normSq (pcoef p 0)))

/-- The weights `C_j = |b_j|²/|b₀|²`. -/
abbrev kC : Nat → R := fun j => normSq (pcoef p j) * R.inv (normSq (pcoef p 0)) (R.posBound_of_ge e0 hb0)

theorem kC_nonneg (j : Nat) : R.Le (R.ofQ 0) (kC hb0 j) :=
  R.mul_nonneg (normSq_nonneg _) (R.inv_nonneg _)

theorem kC_bound (hbig : ∀ j, j ≤ n → R.Le (normSq (pcoef p j)) (R.ofQ (qn Bb))) :
    ∀ j, j ≤ n → R.Le (kC hb0 j) (R.ofQ (qn (Bb * (e0 + 1)))) := fun j hj =>
  R.le_trans (rmul_le2 (hbig j hj) (inv_le_of_ge hb0) (R.ofQ_le (Q.ofNat_nonneg _)) (R.inv_nonneg _)) (R.le_of_eqv (qn_mul_eqv _ _))

theorem kC_top (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hbig : ∀ j, j ≤ n → R.Le (normSq (pcoef p j)) (R.ofQ (qn Bb))) : R.Le (R.ofQ (invSucc Bb)) (kC hb0 n) := by
  refine R.le_trans (inv_ge_of_le hb0 (hbig 0 (Nat.zero_le n))) (R.le_of_eqv ?_)
  refine R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_trans (normSq_respects hlead) normSq_oneK) (R.eqv_refl _)) ?_)
  exact RE.eqvQ [R.inv (normSq (pcoef p 0)) (R.posBound_of_ge e0 hb0)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
    (by decide +kernel)

/-- `A_j = |b₀|² · C_j τʲ`. -/
theorem kA_eq (j : Nat) (τ : R) :
    R.Eqv (normSq (pcoef p j) * R.pw τ j) (normSq (pcoef p 0) * (kC hb0 j * R.pw τ j)) := by
  have h := R.mul_inv (normSq (pcoef p 0)) (R.posBound_of_ge e0 hb0)
  show R.Eqv _ (normSq (pcoef p 0) * (normSq (pcoef p j) * R.inv (normSq (pcoef p 0)) (R.posBound_of_ge e0 hb0) * R.pw τ j))
  generalize R.inv (normSq (pcoef p 0)) (R.posBound_of_ge e0 hb0) = I at h ⊢
  refine R.eqv_trans (RE.eqvQ [normSq (pcoef p j), R.pw τ j] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.mul (.var 0) (.const 1)) (.var 1)) (by decide +kernel)) ?_
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm h)) (R.eqv_refl _)) ?_
  exact RE.eqvQ [normSq (pcoef p j), R.pw τ j, normSq (pcoef p 0), I]
    (e1 := .mul (.mul (.var 0) (.mul (.var 2) (.var 3))) (.var 1))
    (e2 := .mul (.var 2) (.mul (.mul (.var 0) (.var 3)) (.var 1))) (by decide +kernel)

end Kn

section Kn2
variable {p : List C} {n e0 Bb : Nat}
  (hb0 : R.Le (R.ofQ (invSucc e0)) (normSq (pcoef p 0)))

/-- The leader and the scale for `p`. -/
abbrev kKk (n Bb : Nat) : Nat := kk (kC hb0) n Bb (Bb * (e0 + 1)) (kDd n)
abbrev kTau (n Bb : Nat) : Q := kτ (kC hb0) n Bb (Bb * (e0 + 1)) (kDd n)

variable (hn : 1 ≤ n) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
  (hbig : ∀ j, j ≤ n → R.Le (normSq (pcoef p j)) (R.ofQ (qn Bb)))
include hn hlead hbig

theorem kn_facts :
    (1 ≤ kKk hb0 n Bb ∧ kKk hb0 n Bb ≤ n) ∧
    R.Le (R.ofQ (invSucc 1) * R.ofQ (kLow n (kDd n))) (kC hb0 (kKk hb0 n Bb) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb)) ∧
    R.Le (kC hb0 (kKk hb0 n Bb) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb)) (R.ofQ 1) ∧
    ∀ j, 1 ≤ j → j ≤ n → j ≠ kKk hb0 n Bb →
      R.Le (kC hb0 j * R.pw (R.ofQ (kTau hb0 n Bb)) j * R.ofQ (qn (kDd n + 1)))
        (kC hb0 (kKk hb0 n Bb) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb)) :=
  kscale_facts hn (kC_bound hb0 hbig) (kC_nonneg hb0) (kC_top hb0 hlead hbig)

/-- `A_K ≥ (1/(eℓ+1)) |b₀|²`. -/
theorem kn_A1 : R.Le (R.ofQ (invSucc (kEll n)) * normSq (pcoef p 0))
    (normSq (pcoef p (kKk hb0 n Bb)) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb)) := by
  have f := (kn_facts hb0 hn hlead hbig).2.1
  have hL : R.Le (R.ofQ (invSucc (kEll n))) (R.ofQ (invSucc 1) * R.ofQ (kLow n (kDd n))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (kEll n)))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc ((kGm (kDd n) + 1) ^ (n * (kS n + 1)))))) fun _ => by
        show Q.Eqv (invSucc (2 * (kGm (kDd n) + 1) ^ (n * (kS n + 1)) + 1)) (invSucc 1 * invSucc ((kGm (kDd n) + 1) ^ (n * (kS n + 1))))
        generalize (kGm (kDd n) + 1) ^ (n * (kS n + 1)) = N; pring))
      (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (R.le_trans (invSucc_le_gpow _ _) (R.le_of_eqv (pw_ofQ _ _))))
  refine R.le_trans (R.mul_le_mul_right_r (R.le_trans hL f) (normSq_nonneg _)) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (kA_eq hb0 _ _))

theorem kn_A2 : R.Le (normSq (pcoef p (kKk hb0 n Bb)) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb)) (normSq (pcoef p 0)) :=
  R.le_trans (R.le_of_eqv (kA_eq hb0 _ _)) (R.le_trans (R.mul_le_mul_left (normSq_nonneg _) (kn_facts hb0 hn hlead hbig).2.2.1)
    (R.le_of_eqv (RE.eqvQ [normSq (pcoef p 0)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))))

theorem kn_dom : ∀ j, 1 ≤ j → j ≤ n → j ≠ kKk hb0 n Bb →
    R.Le (normSq (pcoef p j) * R.pw (R.ofQ (kTau hb0 n Bb)) j * R.ofQ (qn (kDd n + 1)))
      (normSq (pcoef p (kKk hb0 n Bb)) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb)) := fun j h1 h2 h3 =>
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (kA_eq hb0 _ _) (R.eqv_refl _)) (R.mul_assoc _ _ _)))
    (R.le_trans (R.mul_le_mul_left (normSq_nonneg _) ((kn_facts hb0 hn hlead hbig).2.2.2 j h1 h2 h3))
      (R.le_of_eqv (R.eqv_symm (kA_eq hb0 _ _))))

/-- The index for `|b_K|²`. -/
abbrev kEb (e0 n Bb : Nat) : Nat := ((kEll n + 1) * (e0 + 1) + 1) * ((Bb + 1) ^ n + 1)

theorem kn_bk : R.Le (R.ofQ (invSucc (kEb e0 n Bb))) (normSq (pcoef p (kKk hb0 n Bb))) := by
  have hA1 := kn_A1 hb0 hn hlead hbig
  have hK := (kn_facts hb0 hn hlead hbig).1
  have hT1 : R.Le (R.ofQ 1) (R.ofQ (qn (Bb + 1))) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 Bb)))
  have hτK : R.Le (R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb)) (R.ofQ (qn ((Bb + 1) ^ n))) := by
    have h1 := R.pw_mono kτ_nonneg (kτ_le (C := kC hb0) (n := n) (e1 := Bb) (Bc := Bb * (e0 + 1)) (Dd := kDd n)) (kKk hb0 n Bb)
    have h2 := R.pw_mono_exp hT1 (kKk hb0 n Bb) (n - kKk hb0 n Bb)
    rw [naddsub hK.2] at h2
    exact R.le_trans h1 (R.le_trans h2 (R.le_of_eqv (pw_mq _ _)))
  have hx0 := normSq_nonneg (pcoef p (kKk hb0 n Bb))
  have hi : R.Le (R.ofQ (invSucc (kEll n)) * R.ofQ (invSucc e0)) (normSq (pcoef p (kKk hb0 n Bb)) * R.ofQ (qn ((Bb + 1) ^ n))) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hb0) (R.le_trans hA1 (R.mul_le_mul_left hx0 hτK))
  have hTi : R.Le (R.ofQ (qn ((Bb + 1) ^ n)) * R.ofQ (invSucc ((Bb + 1) ^ n))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le (by
      generalize (Bb + 1) ^ n = N
      exact Q.le_of_le_of_eqv (Q.ofNat_mul_invSucc_le (by rw [Nat.mul_one]; exact Nat.le_succ N)) (by decide)))
  have hq : R.Le (R.ofQ (invSucc (kEb e0 n Bb))) (R.ofQ (invSucc (kEll n)) * R.ofQ (invSucc e0) * R.ofQ (invSucc ((Bb + 1) ^ n))) := by
    refine R.le_trans (R.ofQ_le (invSucc_mul_ge _ _)) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _))
      (R.mul_le_mul_right_r (R.le_trans (R.ofQ_le (invSucc_mul_ge _ _)) (R.le_of_eqv (ofQ_mul2 _ _))) (R.ofQ_le (Q.invSucc_nonneg _))))
  refine R.le_trans hq (R.le_trans (R.mul_le_mul_right_r hi (R.ofQ_le (Q.invSucc_nonneg _))) (R.le_trans
    (R.le_of_eqv (R.mul_assoc _ _ _)) (R.le_trans (R.mul_le_mul_left hx0 hTi) (R.le_of_eqv (RE.eqv
      [normSq (pcoef p (kKk hb0 n Bb))] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => Q.mul_one (v 0))))))

/-- **`τⁿ ≤ |b₀|²`**, the step bound. -/
theorem kn_taun : R.Le (R.pw (R.ofQ (kTau hb0 n Bb)) n) (normSq (pcoef p 0)) := by
  have hA2 := kn_A2 hb0 hn hlead hbig
  have hdom := kn_dom hb0 hn hlead hbig
  have hbn : R.Eqv (normSq (pcoef p n) * R.pw (R.ofQ (kTau hb0 n Bb)) n) (R.pw (R.ofQ (kTau hb0 n Bb)) n) :=
    R.eqv_trans (R.mul_respects (R.eqv_trans (normSq_respects hlead) normSq_oneK) (R.eqv_refl _))
      (RE.eqvQ [R.pw (R.ofQ (kTau hb0 n Bb)) n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm hbn)) ?_
  by_cases hnk : n = kKk hb0 n Bb
  · have e := hA2; rw [← hnk] at e; exact e
  · have h0 := R.mul_nonneg (normSq_nonneg (pcoef p n)) (R.pw_nonneg (kτ_nonneg (C := kC hb0) (n := n) (e1 := Bb)
      (Bc := Bb * (e0 + 1)) (Dd := kDd n)) n)
    refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqvQ [normSq (pcoef p n) * R.pw (R.ofQ (kTau hb0 n Bb)) n] (e1 := .var 0)
      (e2 := .mul (.var 0) (.const 1)) (by decide +kernel))) (R.mul_le_mul_left h0 (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 _)))))) (R.le_trans (hdom n hn (Nat.le_refl n) hnk) hA2)

/-- The lower-bound indices for `τ` and `τᴷ`. -/
abbrev kEt (e0 n Bb : Nat) : Nat := (kGm (kDd n) + 1) ^ (ktmax n Bb (Bb * (e0 + 1)) + kS n)
abbrev kEtk (e0 n Bb : Nat) : Nat := (kGm (kDd n) + 1) ^ ((ktmax n Bb (Bb * (e0 + 1)) + kS n) * n)

/-- **Kneser's lemma**: a point where the monic polynomial is smaller by the factor `q_n < 1`, with
  `|z|²ⁿ ≤ |p(0)|²`. -/
def kneser (hlen : p.length ≤ n + 1) :
    {z : C // R.Le (normSq (peval p z)) ((R.ofQ 1 + -(R.ofQ (invSucc (kEll n)) * R.ofQ (invSucc 1))) * normSq (pcoef p 0)) ∧
      R.Le (R.pw (normSq z) n) (normSq (pcoef p 0))} :=
  have hK := (kn_facts hb0 hn hlead hbig).1
  have hm : kKk hb0 n Bb - 1 + 1 = kKk hb0 n Bb := nsub_one_le hK.1
  have hlow := kτ_low (C := kC hb0) (n := n) (e1 := Bb) (Bc := Bb * (e0 + 1)) (Dd := kDd n) (kC_bound hb0 hbig)
    (kC_nonneg hb0) hn (kC_top hb0 hlead hbig)
  have hbk : R.Le (R.ofQ (invSucc (kEb e0 n Bb))) (normSq (pcoef p (kKk hb0 n Bb - 1 + 1))) := by
    rw [hm]; exact kn_bk hb0 hn hlead hbig
  have hA1 : R.Le (R.ofQ (invSucc (kEll n)) * normSq (pcoef p 0))
      (normSq (pcoef p (kKk hb0 n Bb - 1 + 1)) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb - 1 + 1)) := by
    rw [hm]; exact kn_A1 hb0 hn hlead hbig
  have htk : R.Le (R.ofQ (invSucc (kEtk e0 n Bb))) (R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb - 1 + 1)) := by
    rw [hm]; exact hlow.2 _ hK.2
  have hA2 : R.Le (normSq (pcoef p (kKk hb0 n Bb - 1 + 1)) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb - 1 + 1))
      (normSq (pcoef p 0)) := by rw [hm]; exact kn_A2 hb0 hn hlead hbig
  have hdom : ∀ j, 1 ≤ j → j ≤ n → j ≠ kKk hb0 n Bb - 1 + 1 →
      R.Le (normSq (pcoef p j) * R.pw (R.ofQ (kTau hb0 n Bb)) j * R.ofQ (qn (kDd n + 1)))
        (normSq (pcoef p (kKk hb0 n Bb - 1 + 1)) * R.pw (R.ofQ (kTau hb0 n Bb)) (kKk hb0 n Bb - 1 + 1)) := by
    rw [hm]; exact kn_dom hb0 hn hlead hbig
  have hkn : kKk hb0 n Bb - 1 + 1 ≤ n := by rw [hm]; exact hK.2
  have hτ : Q.Le (invSucc (kEt e0 n Bb)) (kTau hb0 n Bb) := R.le_of_ofQ_le hlow.1
  let d := kn_descent (eℓ := kEll n) hb0 hbk hA1 htk (Dd := kDd n) hlen hkn hτ hA2 hdom (Nat.le_succ _)
  ⟨d.1, d.2.1, R.le_trans (R.pw_mono (normSq_nonneg _) d.2.2 n) (kn_taun hb0 hn hlead hbig)⟩

end Kn2

end C

end TDLean.PureReal

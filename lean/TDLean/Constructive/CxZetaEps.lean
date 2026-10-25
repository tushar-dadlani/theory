/-
  TDLean.Constructive.CxZetaEps -- **W414: `1/ζ ≪ T^ε` on the whole strip piece**.

  **`Cx.zeta_eps`**: under a uniform zero-free half-plane `Re s > σ₀`, for every `n` there is `C` with
  `|s − 1|² ≤ C·2^{log₂(T+7)/(n+1)}·|(s−1)ζ(s)|²` on `sLo₃ ≤ Re s ≤ 2`, `|Im s| ≤ T`: above height `3` by the
  three-circles chain (`Cx.zeta_eps_upper`), below `−3` by conjugation, and on `|Im s| ≤ 4` by the cover.
  Under RH (`σ₀ = 1/2`) this is `1/ζ(σ + it) ≪ |t|^ε` for every `σ > 1/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThreeEps

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem nsq_conj (z : Cx) : R.Eqv (normSq (conj z)) (normSq z) := by
  change R.Eqv (z.re * z.re + -z.im * -z.im) (z.re * z.re + z.im * z.im)
  exact RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qr2

theorem nsq_conj_sub1 (s : Cx) : R.Eqv (normSq (conj s + -ofR (R.ofQ 1))) (normSq (s + -ofR (R.ofQ 1))) := by
  change R.Eqv ((s.re + -R.ofQ 1) * (s.re + -R.ofQ 1) + (-s.im + -R.ofQ 0) * (-s.im + -R.ofQ 0))
    ((s.re + -R.ofQ 1) * (s.re + -R.ofQ 1) + (s.im + -R.ofQ 0) * (s.im + -R.ofQ 0))
  exact RE.eqv [s.re, s.im]
    (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1))))
      (.mul (.add (.neg (.var 1)) (.neg (.const 0))) (.add (.neg (.var 1)) (.neg (.const 0)))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1))))
      (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))) fun v => by qr2

theorem zeta1_conj_eqv {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs' : ZStrip j (conj s)) (hS' : R.Le (norm (conj s)) (R.ofQ (mq S))) :
    Eqv (zeta1 j S (conj s) hs' hS') (conj (zeta1 j S s hs hS)) :=
  eqv_symm (eqv_trans (G_conj_alg s _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eta_conj hs hS hs' hS'))))

/-- `|z| ≥ 1/(k+1)` gives `1 ≤ (2(k+1)² + 1)|z|²`. -/
theorem one_le_nsq {z : Cx} {k : Nat} (h : R.Le (R.ofQ (invSucc k)) (norm z)) :
    R.Le (R.ofQ 1) (R.ofQ (mq (2 * (k + 1) * (k + 1) + 1)) * normSq z) := by
  have hp : R.Le (R.ofQ (invSucc (2 * (k + 1) * (k + 1)))) (normSq z) := by
    refine R.le_trans ?_ (normSq_ge_half _)
    refine R.le_trans (R.ofQ_le (TChain.q_nsq_pos k)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) ?_)
    exact R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
      (rmul_le2 h h (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .mul (.const (mq (2 * (k + 1) * (k + 1) + 1))) (.const (invSucc (2 * (k + 1) * (k + 1))))) fun _ => by qrp))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hp)

/-- **Near the real axis** (`0 ≤ Re s ≤ 2`, `|Im s| ≤ 4`): `|s − 1|² ≤ 25(2(k+1)²+1)|G(s)|²` from `|G(s)| ≥ 1/(k+1)`. -/
theorem mid_bound {s G : Cx} {k : Nat} (h0 : R.Le (R.ofQ 0) s.re) (h2 : R.Le s.re (R.ofQ 2))
    (hi : R.Le (R.abs s.im) (R.ofQ 4)) (hG : R.Le (R.ofQ (invSucc k)) (norm G)) :
    R.Le (normSq (s + -ofR (R.ofQ 1))) (R.ofQ (mq (25 * (2 * (k + 1) * (k + 1) + 1))) * normSq G) := by
  have hre : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ 1) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 2) (.neg (.const 1))) (e2 := .const 1) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .neg (.add (.var 0) (.neg (.const 1))))
      (e2 := .add (.const 1) (.neg (.var 0))) fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h0))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide)))
  have him : R.Le (R.abs (s.im + -R.ofQ 0)) (R.ofQ 4) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qr2))) hi
  have hn : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ 5) :=
    R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 4)) (e2 := .const 5)
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
  have hs := R.le_trans (normSq_le_norm_sq _) (rmul_le2 hn hn (R.ofQ_le (by decide)) (norm_nonneg _))
  have h1 := one_le_nsq hG
  refine R.le_trans hs (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 5) (.const 5))
    (e2 := .mul (.const (mq 25)) (.const 1)) fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1) (R.le_of_eqv ?_)))
  exact RE.eqv [normSq G] (e1 := .mul (.const (mq 25)) (.mul (.const (mq (2 * (k + 1) * (k + 1) + 1))) (.var 0)))
    (e2 := .mul (.const (mq (25 * (2 * (k + 1) * (k + 1) + 1)))) (.var 0)) fun v => by qrp

abbrev q72 : Q := ⟨7, 2, by decide⟩
abbrev qm72 : Q := ⟨-7, 2, by decide⟩

theorem mq_mono_mul {A B : Nat} (h : A ≤ B) {X : R} (hX : R.Le (R.ofQ 0) X) :
    R.Le (R.ofQ (mq A) * X) (R.ofQ (mq B) * X) :=
  R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h))) hX

theorem sLo3_nonneg {σ0 : Q} {m0 m : Nat} (h0 : Q.Le 0 (σ0 + invSucc m0)) : Q.Le 0 (sLo3 σ0 m0 m) :=
  Q.le_trans h0 (Q.le_trans (le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
    (Q.le_trans (le_add_of_nonneg_right (q_th_nn m)) (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg _))
      (Q.le_trans (le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
        (le_add_of_nonneg_right (q_th_nn _))))))

theorem sLo_le_sLo3 {σ0 : Q} {m0 m : Nat} : Q.Le (sLo σ0 m0 m) (sLo3 σ0 m0 m) :=
  Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg _))
    (Q.le_trans (le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
      (le_add_of_nonneg_right (q_th_nn _)))

/-- **Step 3: `1/ζ ≪ T^ε`.** Under a uniform zero-free half-plane `Re s > σ₀` (`σ_L = σ₀ + 1/(m₀+1)`): for every
`n` there is `C` with **`|s − 1|² ≤ C·2^{log₂(T+7)/(n+1)}·|(s−1)ζ(s)|²`** on `sLo₃ ≤ Re s ≤ 2`, `|Im s| ≤ T`.
Under RH this is `|1/ζ(σ + it)| ≪ (|t|+7)^{1/(2n+2)}` for every `σ > 1/2` (choosing `m₀`, `m` with `sLo₃ ≤ σ`). -/
theorem zeta_eps {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) :
    ∃ C : Nat, ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq (C * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs' hS')) := by
  obtain ⟨Cu, hU⟩ := zeta_eps_upper hz hj h0 h1 hm n
  obtain ⟨K0, hK0⟩ := zeta_cover hz hj h0 h1 hm
  refine ⟨Cu + 25 * (2 * (K0 + kCov j m 4 + 1) * (K0 + kCov j m 4 + 1) + 1),
    fun T s j' S' hs' hS' hre hre2 hT => ?_⟩
  have hP : 1 ≤ 2 ^ (Nat.log2 (T + 7) / (n + 1)) := Nat.one_le_two_pow
  have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (sLo3_nonneg h0)) hre
  have hup : R.Le s.im (R.ofQ (mq T)) := R.le_trans (R.le_abs_self' _) hT
  have hdn : R.Le (-s.im) (R.ofQ (mq T)) := R.le_trans (R.neg_le_abs _) hT
  have hmono : Cu * 2 ^ (Nat.log2 (T + 7) / (n + 1)) ≤
      (Cu + 25 * (2 * (K0 + kCov j m 4 + 1) * (K0 + kCov j m 4 + 1) + 1)) * 2 ^ (Nat.log2 (T + 7) / (n + 1)) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have ey := R.abs_sub_seq s.im 1
  generalize s.im.seq 1 = y at ey
  rcases q_le_total q72 y with hy | hy
  · -- above height `3`
    have him : R.Le (R.ofQ 3) s.im := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 3 (q72 + -invSucc 1))
      (Q.add_le_add hy (Q.le_refl _)))) (lo_of_absQ ey)
    exact R.le_trans (hU T hs' hS' hre hre2 him hup) (mq_mono_mul hmono (nsq_nonneg _))
  rcases q_le_total y qm72 with hy' | hy'
  · -- below height `−3`, by conjugation
    have hc' : ZStrip j' (conj s) := hs'
    have hC' : R.Le (norm (conj s)) (R.ofQ (mq S')) := R.le_trans (R.le_of_eqv (cj_norm s)) hS'
    have him : R.Le s.im (R.ofQ (-3)) := R.le_trans (hi_of_absQ ey)
      (R.ofQ_le (Q.le_trans (Q.add_le_add hy' (Q.le_refl _)) (by decide : Q.Le (qm72 + invSucc 1) (-3))))
    have him' : R.Le (R.ofQ 3) (conj s).im := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 3)
      (e2 := .neg (.const (-3))) fun _ => by simp only [RE.ev]; decide)) (R.neg_le_neg him)
    have u := hU T hc' hC' hre hre2 him' hdn
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (nsq_conj_sub1 s))) (R.le_trans u (R.le_trans (R.le_of_eqv
      (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_respects (zeta1_conj_eqv hs' hS' hc' hC')) (nsq_conj _))))
      (mq_mono_mul hmono (nsq_nonneg _))))
  · -- near the real axis, by the cover
    have hi4 : R.Le (R.abs s.im) (R.ofQ 4) := by
      refine R.abs_le_of_both (R.le_trans (hi_of_absQ ey) (R.ofQ_le (Q.le_trans (Q.add_le_add hy (Q.le_refl _))
        (by decide : Q.Le (q72 + invSucc 1) 4)))) ?_
      refine R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (Q.add_le_add hy' (Q.le_refl (-invSucc 1)))) (lo_of_absQ ey)))
        (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (qm72 + -invSucc 1))) (e2 := .const 4) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; decide))
    have hc := hK0 4 hs' hS' (R.le_trans (R.ofQ_le sLo_le_sLo3) hre) (R.le_trans hi4 (R.ofQ_le (by decide)))
    refine R.le_trans (mid_bound hs0 hre2 hi4 hc) (mq_mono_mul ?_ (nsq_nonneg _))
    have := Nat.mul_le_mul_left (25 * (2 * (K0 + kCov j m 4 + 1) * (K0 + kCov j m 4 + 1) + 1)) hP
    rw [Nat.mul_one] at this
    exact Nat.le_trans this (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end Cx

end TDLean.Constructive

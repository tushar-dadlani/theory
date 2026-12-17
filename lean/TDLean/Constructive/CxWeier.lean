/-
  TDLean.Constructive.CxWeier -- **Weierstrass: the Cauchy formula passes to uniform limits** (practical Turing
  constants, part 23: the functional-equation route for `K₁`, step 2, generic part).

  * `Cx.cif_limit`: if `Fₙ → F` uniformly on the disc `DS z₀ m`, each `Fₙ` uniformly continuous and bounded there and
    satisfying the Cauchy formula, then `F` satisfies it (so `Cx.cif_holo` applies: `F` is differentiable).
  * `Cx.uc_of_approx`: a uniform limit of uniformly continuous functions is uniformly continuous.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMHolo
import TDLean.Constructive.CxPolyLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem wr_diff (a b c d : Cx) : Eqv (a * c * d + -(b * c * d)) ((a + -b) * c * d) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im, (d).re, (d).im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.neg (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 7)))))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im, (d).re, (d).im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.neg (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6))))))
      (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 6))))
      fun v => by qr2⟩

theorem wr_split (X c F G : Cx) : Eqv (X + -(c * F)) (X + -(c * G) + c * (G + -F)) :=
  ⟨RE.eqv [(X).re, (X).im, (c).re, (c).im, (F).re, (F).im, (G).re, (G).im]
      (e1 := (.add (.var 0) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.add (.var 0) (.neg (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 4)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 5))))))))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (c).re, (c).im, (F).re, (F).im, (G).re, (G).im]
      (e1 := (.add (.var 1) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := (.add (.add (.var 1) (.neg (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))) (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 5)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 4)))))))
      fun v => by qr2⟩

theorem wr_three (a b c d : Cx) : Eqv (a + -b) (a + -c + (c + -d) + (d + -b)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im, (d).re, (d).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 4) (.neg (.var 6)))) (.add (.var 6) (.neg (.var 2)))))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im, (d).re, (d).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 5) (.neg (.var 7)))) (.add (.var 7) (.neg (.var 3)))))
      fun v => by qr2⟩

theorem wr_neg (a b : Cx) : Eqv (b + -a) (-(a + -b)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.var 2) (.neg (.var 0))))
      (e2 := (.neg (.add (.var 0) (.neg (.var 2)))))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.var 3) (.neg (.var 1))))
      (e2 := (.neg (.add (.var 1) (.neg (.var 3)))))
      fun v => by qr2⟩


theorem wr_back (a b : Cx) : Eqv (a) (a + -b + b) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im]
      (e1 := (.var 0))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.var 2)))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (b).re, (b).im]
      (e1 := (.var 1))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.var 3)))
      fun v => by qr2⟩


/-- **A uniform limit of uniformly continuous functions is uniformly continuous** on `D`, with an explicit modulus. -/
theorem uc_of_approx {D : Cx → Prop} {F : Cx → Cx} {Fn : Nat → Cx → Cx} (N : Nat → Nat)
    (happ : ∀ k w, D w → R.Le (norm (F w + -Fn (N k) w)) (R.ofQ (invSucc k))) (Ω : Nat → Nat → Nat)
    (hn : ∀ n k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (Ω n k))) →
      R.Le (norm (Fn n z + -Fn n w)) (R.ofQ (invSucc k))) :
    ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (Ω (N (3 * k + 2)) (3 * k + 2)))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)) := by
  intro k z w hz hw hzw
  have a1 := happ (3 * k + 2) z hz
  have a3 := happ (3 * k + 2) w hw
  have a2 := hn (N (3 * k + 2)) (3 * k + 2) z w hz hw hzw
  have a3' : R.Le (norm (Fn (N (3 * k + 2)) w + -F w)) (R.ofQ (invSucc (3 * k + 2))) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (wr_neg _ _)) (norm_neg _)) a3
  refine R.le_of_eqv_of_le (norm_respects (wr_three _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add a1 a2)) a3') (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc (3 * k + 2))) (.const (invSucc (3 * k + 2))))
    (.const (invSucc (3 * k + 2)))) (e2 := .const (invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

/-- The integrand of the Cauchy formula. -/
abbrev cifI (F : Cx → Cx) (z0 : Cx) (m : Nat) (z : Cx) (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    (t : R) : Cx :=
  (F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t

/-- **Weierstrass for the Cauchy formula**: a uniform limit on `DS z₀ m` of functions satisfying the Cauchy formula
  (each uniformly continuous and bounded there) satisfies it. -/
theorem cif_limit {F : Cx → Cx} {Fn : Nat → Cx → Cx} {z0 : Cx} {m : Nat}
    (happ : ∀ k, ∃ n, ∀ w, DS z0 m w → R.Le (norm (F w + -Fn n w)) (R.ofQ (invSucc k)))
    (hn : ∀ n, ∃ (ω : Nat → Nat) (B : Nat), (∀ k z w, DS z0 m z → DS z0 m w →
      R.Le (norm (z + -w)) (R.ofQ (invSucc (ω k))) → R.Le (norm (Fn n z + -Fn n w)) (R.ofQ (invSucc k))) ∧
      (∀ w, DS z0 m w → R.Le (norm (Fn n w)) (R.ofQ (mq B))))
    (hcif : ∀ n z (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (ω : Nat → Nat)
      (hG : UC01 (cifI (Fn n) z0 m z (hz_half hz4)) ω), Eqv (int01 _ hG) (c2pi * Fn n z))
    {z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {ω : Nat → Nat}
    (hG : UC01 (cifI F z0 m z (hz_half hz4)) ω) : Eqv (int01 _ hG) (c2pi * F z) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  -- the precision
  obtain ⟨K, hK⟩ : ∃ K, K = (64 * (2 * m + 1 + 1) + 8) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨n, hA⟩ := happ K
  obtain ⟨ωn, Bn, hucn, hbn⟩ := hn n
  obtain ⟨_, hGn⟩ := uc_Gt (hz_half hz4) hucn hbn
  have cn := hcif n z hz4 _ hGn
  have hD := uc_add hG (uc_neg hGn)
  have eD := int01_add hG (uc_neg hGn) hD
  have eN := int01_neg hGn (uc_neg hGn)
  -- the integrand of the difference
  have hcv := fun t => civ_norm (hz_half hz4) t
  have hdp := fun t => norm_dpath_le (abs_rho_le m) t
  have hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq 1)) → R.Le (norm (cifI F z0 m z (hz_half hz4) y +
      -cifI (Fn n) z0 m z (hz_half hz4) y)) (R.ofQ (invSucc K * mq (2 * (2 * m + 1 + 1)) * mq (16 * 1))) := by
    intro y _
    refine R.le_of_eqv_of_le (norm_respects (wr_diff _ _ _ _)) (R.le_trans (norm_mul_le _ _) (R.le_trans
      (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 (hA _ (circ_mem z0 m y)) (hcv y) (R.ofQ_le (invSucc_nonneg _))
        (norm_nonneg _))) (hdp y) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
        (norm_nonneg _)) (R.le_of_eqv ?_)))
    exact R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (ofQ_mulE _ _)
  have hc0 : Q.Le 0 (invSucc K * mq (2 * (2 * m + 1 + 1)) * mq (16 * 1)) :=
    Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _)) (ofInt_nonneg _)
  have hI := int01_bound_q hD hc0 hB
  -- `∫ G_F − c2π F_n z`
  have h1 : R.Le (norm (int01 _ hG + -(c2pi * Fn n z))) (R.ofQ (invSucc K * mq (2 * (2 * m + 1 + 1)) * mq (16 * 1) +
      invSucc K * mq (2 * (2 * m + 1 + 1)) * mq (16 * 1))) := by
    have eX : Eqv (int01 _ hD) (int01 _ hG + -(c2pi * Fn n z)) :=
      eqv_trans eD (add_respects (eqv_refl _) (eqv_trans eN (neg_respects cn)))
    exact R.le_of_eqv_of_le (norm_respects (eqv_symm eX)) hI
  have h2 : R.Le (norm (c2pi * (Fn n z + -F z))) (R.ofQ (mq 8 * invSucc K)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 norm_c2pi_le (R.le_of_eqv_of_le (R.eqv_trans
      (norm_respects (wr_neg _ _)) (norm_neg _)) (hA z (z_mem (hz_half hz4)))) (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (R.le_of_eqv (ofQ_mulE _ _)))
  have hS : (64 * (2 * m + 1 + 1) + 8) * (k + 1) ≤ K + 1 := by rw [hK]; omega
  have hq : Q.Le (invSucc K * mq (2 * (2 * m + 1 + 1)) * mq (16 * 1) +
      invSucc K * mq (2 * (2 * m + 1 + 1)) * mq (16 * 1) + mq 8 * invSucc K) (ofInt ((1 : Nat) : Int) * invSucc k) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans (ofInt_mul_invSucc_le hS) (Q.le_of_eqv ?_))
    · unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
    · unfold Q.Eqv invSucc ofInt; simp only [mul_num, mul_den]; push_cast; iring
  refine R.le_of_eqv_of_le (norm_respects (wr_split _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv ?_)))))
  exact RE.eqv [] (e1 := .const (ofInt ((1 : Nat) : Int) * invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k))) fun v => by qr2

end Cx

end TDLean.Constructive

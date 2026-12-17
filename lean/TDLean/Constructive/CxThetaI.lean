/-
  TDLean.Constructive.CxThetaI -- **R4 (Hardy): θ near `i`**.

  Series split into even and odd terms (`Cx.split_eo`); `e^{−iπk²} = (−1)ᵏ` (`Cx.expI_lam`); hence for
  `e^{u′} = i + eᵘ`: `θ(e^{u′}) = 2θ(4eᵘ) − θ(eᵘ)` (`Cx.theta_shiftI`, `θ = 1 + 2ψ`), and with the complex θ
  transformation at `u`, `u + log 4` (`Cx.theta_cx'`): **`θ(i + δ) = δ^{−1/2}·2Σ_{n odd} e^{−πn²/(4δ)}`**
  (`Cx.theta_nearI_alg`), so `|θ(i + δ)| ≤ |δ|^{−1/2}·16e^{−Re(1/δ)/4}` (`Cx.theta_nearI`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem nat_half : ∀ N : Nat, N = 0 ∨ ∃ M, N = 2 * M + 1 ∨ N = 2 * M + 2
  | 0 => Or.inl rfl
  | N + 1 => match nat_half N with
    | Or.inl _ => Or.inr ⟨0, Or.inl (by omega)⟩
    | Or.inr ⟨M, Or.inl h⟩ => Or.inr ⟨M, Or.inr (by omega)⟩
    | Or.inr ⟨M, Or.inr h⟩ => Or.inr ⟨M + 1, Or.inl (by omega)⟩

theorem eo_alg (X Y Z p q : Cx) (h : Eqv X (Y + Z)) : Eqv (X + p + q) ((Y + p) + (Z + q)) :=
  eqv_trans (add_respects (add_respects h (eqv_refl _)) (eqv_refl _))
    ⟨RE.eqv [Y.re, Z.re, p.re, q.re] (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3))
        (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring,
      RE.eqv [Y.im, Z.im, p.im, q.im] (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3))
        (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring⟩

theorem eo_alg2 (X Y Z p : Cx) (h : Eqv X (Y + Z)) : Eqv (X + p) ((Y + p) + Z) :=
  eqv_trans (add_respects h (eqv_refl _))
    ⟨RE.eqv [Y.re, Z.re, p.re] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qring,
      RE.eqv [Y.im, Z.im, p.im] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qring⟩

/-- Partial sums split into even and odd terms. -/
theorem dsum_eo (a : Nat → Cx) : ∀ M, Eqv (dsum a (2 * M + 1))
    (dsum (fun i => a (2 * i)) M + dsum (fun i => a (2 * i + 1)) M)
  | 0 => eqv_refl _
  | M + 1 => by
    have e : 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 := by omega
    rw [e]; simp only [dsum]
    have h1 : a (2 * M + 1 + 1) = a (2 * (M + 1)) := congrArg a (by omega)
    have h2 : a (2 * M + 1 + 1 + 1) = a (2 * (M + 1) + 1) := congrArg a (by omega)
    rw [h1, h2]
    exact eo_alg _ _ _ _ _ (dsum_eo a M)

/-- **Even and odd terms**: `Σ aₙ = Σ a₂ᵢ + Σ a₂ᵢ₊₁`. -/
theorem split_eo {a : Nat → Cx} {K j Ke je Ko jo : Nat} (ha : DBound a K j) (he : DBound (fun i => a (2 * i)) Ke je)
    (ho : DBound (fun i => a (2 * i + 1)) Ko jo) : Eqv (dLim a ha) (dLim _ he + dLim _ ho) :=
  dLim_eqv_of ha (C := 4) (fun k => 2 * (dμ Ke je k + dμ Ko jo k) + 1) fun k N hN0 => by
    have hN : 2 * (dμ Ke je k + dμ Ko jo k) + 1 ≤ N := hN0
    rcases nat_half N with h0 | ⟨M, h1 | h2⟩
    · exact absurd hN (by rw [h0]; exact Nat.not_succ_le_zero _)
    · subst h1
      exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (dsum_eo a M) (eqv_refl _)) (addsub4_alg _ _ _ _)))
        (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (dLim_spec he k M (by omega)) (dLim_spec ho k M (by omega)))
          (R.le_of_eqv (four_k_eqv k))))
    · subst h2
      have e : Eqv (dsum a (2 * M + 2)) (dsum (fun i => a (2 * i)) (M + 1) + dsum (fun i => a (2 * i + 1)) M) := by
        show Eqv (dsum a (2 * M + 1) + a (2 * M + 1 + 1)) (dsum (fun i => a (2 * i)) M + a (2 * (M + 1)) +
          dsum (fun i => a (2 * i + 1)) M)
        have h1 : a (2 * M + 1 + 1) = a (2 * (M + 1)) := congrArg a (by omega)
        rw [h1]; exact eo_alg2 _ _ _ _ (dsum_eo a M)
      exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects e (eqv_refl _)) (addsub4_alg _ _ _ _)))
        (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (dLim_spec he k (M + 1) (by omega))
          (dLim_spec ho k M (by omega))) (R.le_of_eqv (four_k_eqv k))))

theorem abs_box {x : R} {d : Q} (h : R.Le (R.abs x) (R.ofQ d)) : R.Le (R.ofQ (-d)) x ∧ R.Le x (R.ofQ d) :=
  ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-d)) (e2 := .neg (.const d)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.neg_le_neg h) (R.neg_abs_le_self' x)), R.le_trans (R.le_abs_self' x) h⟩

theorem y1_le {y0 y1 : Q} {m : Nat} (hy1 : Q.Le (y1 + mq 4 * rho m) y0) : R.Le (R.ofQ y1) (R.ofQ y0) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const y1) (e2 := .add (.const y1) (.const 0)) fun v => by
      simp only [RE.ev]; qeq)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le h4)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const y1) (.const (mq 4 * rho m))) (e2 := .const (y1 + mq 4 * rho m)) fun _ => Q.eqv_refl _))
        (R.ofQ_le hy1)))

/-- **The complex θ transformation, unclamped**: for any convergence data of the two series,
  `e^{u/4}(1 + 2Σ e^{−λₙeᵘ}) = e^{−u/4}(1 + 2Σ e^{−λₙe^{−u}})`. -/
theorem theta_cx' (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
    (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
    (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A)
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {u : Cx} (hre : R.Le (R.abs u.re) (R.ofQ (mq A')))
    (him : R.Le (R.abs u.im) (R.ofQ y1)) {K1 j1 K2 j2 : Nat} (h1 : DBound (fun n => tmC n u) K1 j1)
    (h2 : DBound (fun n => tmC n (-u)) K2 j2) :
    Eqv (eq4 u * Th (dLim _ h1)) (eq4 (-u) * Th (dLim _ h2)) := by
  have t := theta_cx A hy0 hcos hy hm hA hy1 hre him
  have hA' : R.Le (R.abs u.re) (R.ofQ (mq A)) :=
    R.le_trans hre (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega))
  have hu : sBox A y0 u := ⟨abs_box hA', abs_box (R.le_trans him (y1_le hy1))⟩
  have p1 : Eqv (psiT A hy0 hcos u) (dLim _ h1) :=
    eqv_trans (psiT_eq A hy0 hcos hu) (dLim_congr _ _ (fun _ => eqv_refl _))
  have p2 : Eqv (psiT A hy0 hcos (-u)) (dLim _ h2) :=
    eqv_trans (psiT_eq A hy0 hcos (sBox_neg A hu)) (dLim_congr _ _ (fun _ => eqv_refl _))
  exact eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects (eqv_symm p1) (eqv_symm p1))))
    (eqv_trans t (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects p2 p2))))

/-! ### `e^{−iπk²} = (−1)ᵏ` -/

theorem cos_pin : ∀ n : Nat, R.Eqv (R.cos (R.pi * R.ofQ (mq n))) (R.ofQ (alt n)) ∧
    R.Eqv (R.sin (R.pi * R.ofQ (mq n))) (R.ofQ 0)
  | 0 => by
    have e : R.Eqv (R.pi * R.ofQ (mq 0)) (R.ofQ 0) :=
      RE.eqv [R.pi] (e1 := .mul (.var 0) (.const (mq 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; qeq
    exact ⟨R.eqv_trans (R.cos_respects e) R.cos_zero, R.eqv_trans (R.sin_respects e) R.sin_zero⟩
  | n + 1 => by
    obtain ⟨c, s⟩ := cos_pin n
    have e : R.Eqv (R.pi * R.ofQ (mq (n + 1))) (R.pi * R.ofQ (mq n) + R.pi) :=
      RE.eqv [R.pi] (e1 := .mul (.var 0) (.const (mq (n + 1)))) (e2 := .add (.mul (.var 0) (.const (mq n))) (.var 0))
        fun v => by simp only [RE.ev]; qeq
    exact ⟨R.eqv_trans (R.cos_respects e) (R.eqv_trans (R.cos_add_pi _) (R.eqv_trans (R.neg_respects c)
        (RE.eqv [] (e1 := .neg (.const (alt n))) (e2 := .const (alt (n + 1))) fun _ => Q.eqv_refl _))),
      R.eqv_trans (R.sin_respects e) (R.eqv_trans (R.sin_add_pi _) (R.eqv_trans (R.neg_respects s)
        (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))⟩

theorem alt_add2 (a : Nat) : ∀ b, R.Eqv (R.ofQ (alt (a + 2 * b))) (R.ofQ (alt a))
  | 0 => R.eqv_refl _
  | b + 1 => by
    have e : a + 2 * (b + 1) = (a + 2 * b) + 1 + 1 := by omega
    rw [e]
    exact R.eqv_trans (RE.eqv [] (e1 := .const (alt (a + 2 * b + 1 + 1))) (e2 := .const (alt (a + 2 * b)))
      fun v => by simp only [RE.ev, alt]; qeq) (alt_add2 a b)

theorem alt_sq : ∀ k : Nat, R.Eqv (R.ofQ (alt (k * k))) (R.ofQ (alt k))
  | 0 => R.eqv_refl _
  | k + 1 => by
    have e : (k + 1) * (k + 1) = (k * k + 1) + 2 * k := by iring
    rw [e]
    exact R.eqv_trans (alt_add2 _ k) (R.eqv_trans (RE.eqv [] (e1 := .const (alt (k * k + 1))) (e2 := .neg (.const (alt (k * k))))
      fun _ => Q.eqv_refl _) (R.eqv_trans (R.neg_respects (alt_sq k))
        (RE.eqv [] (e1 := .neg (.const (alt k))) (e2 := .const (alt (k + 1))) fun _ => Q.eqv_refl _)))

/-- **`e^{−iλₘ} = (−1)^{m+1}`**, `λₘ = π(m+1)²`. -/
theorem expI_lam (m : Nat) : Eqv (exp (-(ofR (lamN m)) * I)) (ofR (R.ofQ (alt (m + 1)))) := by
  have hl := R.exp_Lm m
  have hz : Eqv (-(ofR (lamN m)) * I) ⟨R.ofQ 0, -(R.pi * R.ofQ (mq ((m + 1) * (m + 1))))⟩ :=
    ⟨RE.eqv [lamN m] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.neg (.mul (.neg (.const 0)) (.const 1))))
        (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
      R.eqv_trans (RE.eqv [lamN m] (e1 := .add (.mul (.neg (.var 0)) (.const 1)) (.mul (.neg (.const 0)) (.const 0)))
        (e2 := .neg (.var 0)) fun v => by simp only [RE.ev]; qeq) (R.neg_respects (R.eqv_trans hl
          (RE.eqv [R.pi] (e1 := .mul (.var 0) (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))))
            (e2 := .mul (.var 0) (.const (mq ((m + 1) * (m + 1))))) fun v => by simp only [RE.ev]; qeq)))⟩
  obtain ⟨c, s⟩ := cos_pin ((m + 1) * (m + 1))
  refine eqv_trans (exp_respects hz) ⟨?_, ?_⟩
  · exact R.eqv_trans (R.mul_respects R.exp_zero (R.eqv_trans (R.cos_neg _) (R.eqv_trans c (alt_sq _))))
      (RE.eqv [] (e1 := .mul (.const 1) (.const (alt (m + 1)))) (e2 := .const (alt (m + 1))) fun v => by
        simp only [RE.ev]; qeq)
  · exact R.eqv_trans (R.mul_respects R.exp_zero (R.eqv_trans (R.sin_neg _) (R.neg_respects s)))
      (RE.eqv [] (e1 := .mul (.const 1) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)

/-- Subsequences keep the bound. -/
theorem dbound_sub {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (g : Nat → Nat) (hg : ∀ i, i ≤ g i) :
    DBound (fun i => f (g i)) K j := fun i =>
  R.le_trans (hf (g i)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono (R.neg_le_neg
    (R.mul_le_mul_left' (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (invSucc_nonneg _))))
      (R.lnat_le (hg i))))))

/-- **The shift by `i`**: `e^{−λₘ(i + eᵘ)} = (−1)^{m+1} e^{−λₘeᵘ}`. -/
theorem tmC_shiftI (m : Nat) {u u' : Cx} (he : Eqv (exp u') (I + exp u)) :
    Eqv (tmC m u') (ofR (R.ofQ (alt (m + 1))) * tmC m u) :=
  eqv_trans (exp_respects (eqv_trans (mul_respects (eqv_refl _) he) (mul_add _ _ _)))
    (eqv_trans (exp_add _ _) (mul_respects (expI_lam m) (eqv_refl _)))

/-- `log 4 = 2 log 2`. -/
abbrev L4 : R := R.lnat 1 + R.lnat 1

theorem exp_L4 : R.Eqv (R.exp L4) (R.ofQ (mq 4)) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat 1) (R.exp_lnat 1))
    (RE.eqv [] (e1 := .mul (.const (mq (1 + 1))) (.const (mq (1 + 1)))) (e2 := .const (mq 4)) fun v => by
      simp only [RE.ev]; decide))

/-- **Odd terms at `u` are the terms at `u + log 4`**: `λ_{2i+1} = 4λᵢ`. -/
theorem tmC_odd (i : Nat) (u : Cx) : Eqv (tmC (2 * i + 1) u) (tmC i (u + ofR L4)) := by
  have e4 : Eqv (exp (u + ofR L4)) (exp u * ofR (R.ofQ (mq 4))) :=
    eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (eqv_trans (exp_ofR _) (ofR_respects' exp_L4)))
  refine exp_respects (eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm e4)))
  have l1 := R.exp_Lm (2 * i + 1)
  have l2 := R.exp_Lm i
  have hl : R.Eqv (lamN (2 * i + 1)) (lamN i * R.ofQ (mq 4)) := R.eqv_trans l1 (R.eqv_trans (RE.eqv [R.pi]
    (e1 := .mul (.var 0) (.mul (.const (mq (2 * i + 1 + 1))) (.const (mq (2 * i + 1 + 1)))))
    (e2 := .mul (.mul (.var 0) (.mul (.const (mq (i + 1))) (.const (mq (i + 1))))) (.const (mq 4))) fun v => by
      simp only [RE.ev]; qeq) (R.mul_respects (R.eqv_symm l2) (R.eqv_refl _)))
  refine eqv_trans (mul_respects (neg_respects (eqv_trans (ofR_respects' hl) (ofR_mul' _ _))) (eqv_refl _)) ?_
  exact ⟨RE.eqv [lamN i, (exp u).re, (exp u).im]
      (e1 := .add (.mul (.neg (.add (.mul (.var 0) (.const (mq 4))) (.neg (.mul (.const 0) (.const 0))))) (.var 1))
        (.neg (.mul (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.const (mq 4))))) (.var 2))))
      (e2 := .add (.mul (.neg (.var 0)) (.add (.mul (.var 1) (.const (mq 4))) (.neg (.mul (.var 2) (.const 0)))))
        (.neg (.mul (.neg (.const 0)) (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const (mq 4)))))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [lamN i, (exp u).re, (exp u).im]
      (e1 := .add (.mul (.neg (.add (.mul (.var 0) (.const (mq 4))) (.neg (.mul (.const 0) (.const 0))))) (.var 2))
        (.mul (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.const (mq 4))))) (.var 1)))
      (e2 := .add (.mul (.neg (.var 0)) (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const (mq 4)))))
        (.mul (.neg (.const 0)) (.add (.mul (.var 1) (.const (mq 4))) (.neg (.mul (.var 2) (.const 0))))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem th_alg (E O : Cx) : Eqv (Th (-E + O)) ((Th O + Th O) + -Th (E + O)) :=
  ⟨RE.eqv [E.re, O.re] (e1 := .add (.const 1) (.add (.add (.neg (.var 0)) (.var 1)) (.add (.neg (.var 0)) (.var 1))))
      (e2 := .add (.add (.add (.const 1) (.add (.var 1) (.var 1))) (.add (.const 1) (.add (.var 1) (.var 1))))
        (.neg (.add (.const 1) (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))))) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [E.im, O.im] (e1 := .add (.const 0) (.add (.add (.neg (.var 0)) (.var 1)) (.add (.neg (.var 0)) (.var 1))))
      (e2 := .add (.add (.add (.const 0) (.add (.var 1) (.var 1))) (.add (.const 0) (.add (.var 1) (.var 1))))
        (.neg (.add (.const 0) (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))))) fun v => by simp only [RE.ev]; qeq⟩

theorem alt_even (i : Nat) : R.Eqv (R.ofQ (alt (2 * i))) (R.ofQ 1) := by
  have h := alt_add2 0 i
  rw [Nat.zero_add] at h
  exact R.eqv_trans h (R.eqv_refl _)

theorem one_mulC (z : Cx) : Eqv (ofR (R.ofQ 1) * z) z :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .var 0)
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [z.re, z.im] (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .var 1)
      fun v => by simp only [RE.ev]; qeq⟩

theorem negone_mulC (z : Cx) : Eqv (ofR (-R.ofQ 1) * z) (-z) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .neg (.var 0)) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [z.re, z.im] (e1 := .add (.mul (.neg (.const 1)) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .neg (.var 1))
      fun v => by simp only [RE.ev]; qeq⟩

/-- **`θ(i + δ) = 2θ(4δ) − θ(δ)`**, for `e^{u′} = i + eᵘ`, with any convergence data. -/
theorem theta_shiftI {u u' : Cx} (he : Eqv (exp u') (I + exp u)) {K j K' j' K4 j4 : Nat}
    (h : DBound (fun n => tmC n u) K j) (h' : DBound (fun n => tmC n u') K' j')
    (h4 : DBound (fun n => tmC n (u + ofR L4)) K4 j4) :
    Eqv (Th (dLim _ h')) ((Th (dLim _ h4) + Th (dLim _ h4)) + -Th (dLim _ h)) := by
  have ha : DBound (fun m => ofR (R.ofQ (alt (m + 1))) * tmC m u) K' j' := fun m =>
    R.le_of_eqv_of_le (norm_respects (eqv_symm (tmC_shiftI m he))) (h' m)
  have hae := dbound_sub ha (fun i => 2 * i) (fun i => show i ≤ 2 * i by omega)
  have hao := dbound_sub ha (fun i => 2 * i + 1) (fun i => show i ≤ 2 * i + 1 by omega)
  have hte := dbound_sub h (fun i => 2 * i) (fun i => show i ≤ 2 * i by omega)
  have hto := dbound_sub h (fun i => 2 * i + 1) (fun i => show i ≤ 2 * i + 1 by omega)
  have s1 : Eqv (dLim _ h') (dLim _ ha) := dLim_congr _ _ (fun m => tmC_shiftI m he)
  have s2 := split_eo ha hae hao
  have s3 : Eqv (dLim _ hae) (-dLim _ hte) := by
    refine eqv_trans (dLim_congr hae (DBound_neg hte) (fun i => ?_)) (dLim_neg hte (DBound_neg hte))
    show Eqv (ofR (R.ofQ (alt (2 * i + 1))) * tmC (2 * i) u) (-tmC (2 * i) u)
    refine eqv_trans (mul_respects (ofR_respects' ?_) (eqv_refl _)) (negone_mulC _)
    exact R.eqv_trans (RE.eqv [] (e1 := .const (alt (2 * i + 1))) (e2 := .neg (.const (alt (2 * i)))) fun _ => Q.eqv_refl _)
      (R.neg_respects (alt_even i))
  have s4 : Eqv (dLim _ hao) (dLim _ h4) := by
    refine dLim_congr hao h4 (fun i => ?_)
    show Eqv (ofR (R.ofQ (alt (2 * i + 1 + 1))) * tmC (2 * i + 1) u) (tmC i (u + ofR L4))
    have e : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
    rw [e]
    exact eqv_trans (mul_respects (ofR_respects' (alt_even (i + 1))) (eqv_refl _)) (eqv_trans (one_mulC _) (tmC_odd i u))
  have s5 := split_eo h hte hto
  have s6 : Eqv (dLim _ hto) (dLim _ h4) := dLim_congr _ _ (fun i => tmC_odd i u)
  have hp' : Eqv (dLim _ h') (-dLim _ hte + dLim _ h4) := eqv_trans s1 (eqv_trans s2 (add_respects s3 s4))
  have hp : Eqv (dLim _ h) (dLim _ hte + dLim _ h4) := eqv_trans s5 (add_respects (eqv_refl _) s6)
  have tr : ∀ {X Y : Cx}, Eqv X Y → Eqv (Th X) (Th Y) := fun e => add_respects (eqv_refl _) (add_respects e e)
  exact eqv_trans (tr hp') (eqv_trans (th_alg _ _) (add_respects (eqv_refl _) (neg_respects (tr (eqv_symm hp)))))

/-! ### The size of the odd terms -/

theorem rpow_anti (j : Nat) {a b : Nat} (h : a ≤ b) :
    R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) b) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) a) :=
  R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide)) (R.add_le_add
      (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (invSucc_nonneg _)))) (R.lnat_le h)))

theorem qN2 (N : Nat) (h : 1 ≤ N) : Q.Le (mq N) (mq (2 * N) + -1) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem lam_x_le (l x c : R) (hy : R.Le (R.ofQ 0) (l + -R.ofQ 1)) (hx1 : R.Le (R.ofQ 1) x) (hw : R.Le c x) :
    R.Le (c + (l + -R.ofQ 1)) (l * x) :=
  R.le_trans (R.add_le_add hw (R.le_trans (R.le_of_eqv (RE.eqv [l + -R.ofQ 1] (e1 := .var 0)
      (e2 := .mul (.var 0) (.const 1)) fun v => by simp only [RE.ev]; qeq)) (R.mul_le_mul_left' hy hx1)))
    (R.le_of_eqv (RE.eqv [l, x] (e1 := .add (.var 1) (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) fun v => by simp only [RE.ev]; qeq))

/-- **`‖e^{−λₙe^w}‖ ≤ 2e^{−c}(n+1)^{−2}`** when `Re e^w ≥ c ≥ 1`. -/
theorem tmC_big {w : Cx} {c : R} (hc1 : R.Le (R.ofQ 1) c) (hw : R.Le c (exp w).re) (n : Nat) :
    R.Le (norm (tmC n w)) ((R.ofQ (mq 2) * R.exp (-c)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hl := lamN_ge n
  have hN : 1 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (Nat.succ_pos n) (Nat.succ_pos n)
  -- `(n+1)² ≤ λ − 1`
  have hy0 : R.Le (R.ofQ (mq ((n + 1) * (n + 1)))) (lamN n + -R.ofQ 1) :=
    R.le_trans (R.ofQ_le (qN2 _ hN)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (2 * ((n + 1) * (n + 1))) + -1)) (e2 := .add (.const (mq (2 * ((n + 1) * (n + 1))))) (.neg (.const 1)))
      fun _ => Q.eqv_refl _)) (R.add_le_add hl (R.le_refl _)))
  have hy : R.Le (R.ofQ 0) (lamN n + -R.ofQ 1) := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hy0
  have hx1 : R.Le (R.ofQ 1) (exp w).re := R.le_trans hc1 hw
  -- `c + (λ − 1) ≤ λx`
  have hlx := lam_x_le (lamN n) (exp w).re c hy hx1 hw
  have e1 : R.Le (R.exp ((-(ofR (lamN n)) * exp w).re)) (R.exp (-c) * R.exp (-(lamN n + -R.ofQ 1))) :=
    R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv (re_negmul _ _)) (R.le_trans (R.neg_le_neg hlx)
      (R.le_of_eqv (RE.eqv [c, lamN n + -R.ofQ 1] (e1 := .neg (.add (.var 0) (.var 1)))
        (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by simp only [RE.ev]; qeq)))))
      (R.le_of_eqv (R.exp_add _ _))
  have e2 : R.Le (R.exp (-(lamN n + -R.ofQ 1))) (R.ofQ 1 * (R.ofQ (invSucc n) * R.ofQ (invSucc n))) :=
    div_sq n (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hy0) (exp_neg_mul_self hy))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans e1
    (R.mul_le_mul_left' (R.exp_nonneg _) e2))) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 n)))
  exact RE.eqv [R.exp (-c), R.ofQ (invSucc n) * R.ofQ (invSucc n)] (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.mul (.const 1) (.var 1))))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) fun v => by simp only [RE.ev]; qeq

/-! ### `θ(i + δ) = δ^{−1/2} · 2Σ_{n odd} e^{−πn²/(4δ)}` -/

theorem th_odd_alg (E O : Cx) : Eqv (Th (E + O) + -Th O) (E + E) :=
  ⟨RE.eqv [E.re, O.re] (e1 := .add (.add (.const 1) (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
      (.neg (.add (.const 1) (.add (.var 1) (.var 1))))) (e2 := .add (.var 0) (.var 0)) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [E.im, O.im] (e1 := .add (.add (.const 0) (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
      (.neg (.add (.const 0) (.add (.var 1) (.var 1))))) (e2 := .add (.var 0) (.var 0)) fun v => by simp only [RE.ev]; qeq⟩

/-- **`θ(y/4) − θ(y) = 2Σ_{n odd} e^{−πn²y/4}`**, with `e^w = y/4`. -/
theorem theta_odd {w : Cx} {K j K' j' : Nat} (h : DBound (fun n => tmC n w) K j)
    (h4 : DBound (fun n => tmC n (w + ofR L4)) K' j') :
    Eqv (Th (dLim _ h) + -Th (dLim _ h4)) (dLim _ (dbound_sub h (fun i => 2 * i) (fun i => show i ≤ 2 * i by omega)) +
      dLim _ (dbound_sub h (fun i => 2 * i) (fun i => show i ≤ 2 * i by omega))) := by
  have ho := dbound_sub h (fun i => 2 * i + 1) (fun i => show i ≤ 2 * i + 1 by omega)
  have s := split_eo h (dbound_sub h (fun i => 2 * i) (fun i => show i ≤ 2 * i by omega)) ho
  have s2 : Eqv (dLim _ ho) (dLim _ h4) := dLim_congr _ _ (fun i => tmC_odd i w)
  have tr : ∀ {X Y : Cx}, Eqv X Y → Eqv (Th X) (Th Y) := fun e => add_respects (eqv_refl _) (add_respects e e)
  exact eqv_trans (add_respects (tr (eqv_trans s (add_respects (eqv_refl _) s2))) (eqv_refl _)) (th_odd_alg _ _)

theorem eq4_add (a b : Cx) : Eqv (eq4 (a + b)) (eq4 a * eq4 b) :=
  eqv_trans (exp_respects (mul_add _ _ _)) (exp_add _ _)

theorem eq4_mul_neg (u : Cx) : Eqv (eq4 u * eq4 (-u)) (ofR (R.ofQ 1)) := by
  refine eqv_trans (eqv_symm (eq4_add _ _)) (eqv_trans (exp_respects ?_) (eqv_trans (exp_ofR _) (ofR_respects' R.exp_zero)))
  exact ⟨RE.eqv [u.re, u.im] (e1 := .add (.mul (.const (invSucc 3)) (.add (.var 0) (.neg (.var 0))))
      (.neg (.mul (.const 0) (.add (.var 1) (.neg (.var 1)))))) (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [u.re, u.im] (e1 := .add (.mul (.const (invSucc 3)) (.add (.var 1) (.neg (.var 1))))
      (.mul (.const 0) (.add (.var 0) (.neg (.var 0))))) (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩

theorem half_of_two {x : R} (h : R.Eqv (x * R.ofQ (mq 2)) (R.ofQ 1)) : R.Eqv x (R.ofQ (invSucc 1)) :=
  R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const (mq 2))) (.const (invSucc 1))) fun v => by
    simp only [RE.ev]; qeq) (R.eqv_trans (R.mul_respects h (R.eqv_refl _)) (RE.eqv []
      (e1 := .mul (.const 1) (.const (invSucc 1))) (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide))

/-- `e^{−(log 4)/4} · e^{−(log 4)/4} = 1/2`. -/
theorem eq4_L4_sq : Eqv (eq4 (-ofR L4) * eq4 (-ofR L4)) (ofR (R.ofQ (invSucc 1))) := by
  have e1 : Eqv (eq4 (-ofR L4)) (ofR (R.exp (R.ofQ (invSucc 3) * -L4))) :=
    eqv_trans (exp_respects (mul_respects (eqv_refl _) (neg_ofR' L4))) (eq4_real _)
  refine eqv_trans (mul_respects e1 e1) (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_))
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1]
    (e1 := .add (.mul (.const (invSucc 3)) (.neg (.add (.var 0) (.var 0)))) (.mul (.const (invSucc 3)) (.neg (.add (.var 0) (.var 0)))))
    (e2 := .neg (.var 0)) fun v => by simp only [RE.ev]; qeq)) (half_of_two ?_))
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_lnat 1))) (exp_neg_inv _)

theorem solve_mul {p P a A : Cx} (h1 : Eqv (p * P) (ofR (R.ofQ 1))) (h2 : Eqv (p * a) (P * A)) :
    Eqv a ((P * P) * A) :=
  eqv_trans (eqv_symm (one_mulC a)) (eqv_trans (mul_respects (eqv_trans (eqv_symm h1) (mul_comm _ _)) (eqv_refl _))
    (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) h2) (eqv_symm (mul_assoc _ _ _)))))

theorem thI_fin_alg (X B A : Cx) :
    Eqv (((X * ofR (R.ofQ (invSucc 1))) * B + (X * ofR (R.ofQ (invSucc 1))) * B) + -(X * A)) (X * (B + -A)) :=
  ⟨RE.eqv [X.re, X.im, B.re, B.im, A.re, A.im]
      (e1 := .add (.add (.add (.mul (.add (.mul (.var 0) (.const (invSucc 1))) (.neg (.mul (.var 1) (.const 0)))) (.var 2))
          (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (invSucc 1)))) (.var 3))))
        (.add (.mul (.add (.mul (.var 0) (.const (invSucc 1))) (.neg (.mul (.var 1) (.const 0)))) (.var 2))
          (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (invSucc 1)))) (.var 3)))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [X.re, X.im, B.re, B.im, A.re, A.im]
      (e1 := .add (.add (.add (.mul (.add (.mul (.var 0) (.const (invSucc 1))) (.neg (.mul (.var 1) (.const 0)))) (.var 3))
          (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (invSucc 1)))) (.var 2)))
        (.add (.mul (.add (.mul (.var 0) (.const (invSucc 1))) (.neg (.mul (.var 1) (.const 0)))) (.var 3))
          (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (invSucc 1)))) (.var 2))))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem sq_mul4 (a b : Cx) : Eqv ((a * b) * (a * b)) ((a * a) * (b * b)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
        (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))
        (.neg (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))))))
      fun v => by qring,
    RE.eqv [a.re, a.im, b.re, b.im]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
        (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))))
        (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))))
      fun v => by qring⟩

theorem negadd_cx (a b : Cx) : Eqv (-(a + b)) (-a + -b) :=
  ⟨RE.eqv [a.re, b.re] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring,
    RE.eqv [a.im, b.im] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring⟩

/-- **θ near `i`** (algebraic form): if `e^{u′} = i + eᵘ` and the θ transformation holds at `u` and `u + log 4`, then
  `θ(e^{u′}) = e^{−u/2} · 2Σᵢ e^{−λ₂ᵢ e^{−u}/4}`. -/
theorem theta_nearI_alg {u u' : Cx} (he : Eqv (exp u') (I + exp u)) {K j K' j' K4 j4 Km jm Kn jn : Nat}
    (h : DBound (fun n => tmC n u) K j) (h' : DBound (fun n => tmC n u') K' j')
    (h4 : DBound (fun n => tmC n (u + ofR L4)) K4 j4) (hm : DBound (fun n => tmC n (-u)) Km jm)
    (hn : DBound (fun n => tmC n (-(u + ofR L4))) Kn jn)
    (T1 : Eqv (eq4 u * Th (dLim _ h)) (eq4 (-u) * Th (dLim _ hm)))
    (T2 : Eqv (eq4 (u + ofR L4) * Th (dLim _ h4)) (eq4 (-(u + ofR L4)) * Th (dLim _ hn))) :
    Eqv (Th (dLim _ h')) ((eq4 (-u) * eq4 (-u)) *
      (dLim _ (dbound_sub hn (fun i => 2 * i) (fun i => show i ≤ 2 * i by omega)) +
        dLim _ (dbound_sub hn (fun i => 2 * i) (fun i => show i ≤ 2 * i by omega)))) := by
  have eS := theta_shiftI he h h' h4
  have a1 := solve_mul (eq4_mul_neg u) T1
  have a2 := solve_mul (eq4_mul_neg (u + ofR L4)) T2
  -- `e^{−(u+L4)/4}² = e^{−u/4}² · 1/2`
  have hq : Eqv (eq4 (-(u + ofR L4)) * eq4 (-(u + ofR L4))) ((eq4 (-u) * eq4 (-u)) * ofR (R.ofQ (invSucc 1))) := by
    have e : Eqv (eq4 (-(u + ofR L4))) (eq4 (-u) * eq4 (-ofR L4)) :=
      eqv_trans (exp_respects (mul_respects (eqv_refl _) (negadd_cx u (ofR L4)))) (eq4_add _ _)
    refine eqv_trans (mul_respects e e) (eqv_trans ?_ (mul_respects (eqv_refl _) eq4_L4_sq))
    exact sq_mul4 _ _
  have a2' : Eqv (Th (dLim _ h4)) (((eq4 (-u) * eq4 (-u)) * ofR (R.ofQ (invSucc 1))) * Th (dLim _ hn)) :=
    eqv_trans a2 (mul_respects hq (eqv_refl _))
  -- the odd sum at `w = −(u + L4)`
  have hw : ∀ n, Eqv (tmC n (-(u + ofR L4) + ofR L4)) (tmC n (-u)) := fun n => tmC_resp n
    ⟨RE.eqv [u.re, L4] (e1 := .add (.neg (.add (.var 0) (.var 1))) (.var 1)) (e2 := .neg (.var 0)) fun v => by
        simp only [RE.ev]; qeq,
      RE.eqv [u.im] (e1 := .add (.neg (.add (.var 0) (.const 0))) (.const 0)) (e2 := .neg (.var 0)) fun v => by
        simp only [RE.ev]; qeq⟩
  have hw4 : DBound (fun n => tmC n (-(u + ofR L4) + ofR L4)) Km jm := fun n =>
    R.le_of_eqv_of_le (norm_respects (hw n)) (hm n)
  have od := theta_odd hn hw4
  have od' : Eqv (Th (dLim _ hn) + -Th (dLim _ hm)) _ :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (add_respects (eqv_refl _)
      (add_respects (dLim_congr hm hw4 (fun n => eqv_symm (hw n))) (dLim_congr hm hw4 (fun n => eqv_symm (hw n))))))) od
  refine eqv_trans eS (eqv_trans (add_respects (add_respects a2' a2') (neg_respects a1))
    (eqv_trans (thI_fin_alg _ _ _) (mul_respects (eqv_refl _) od')))

/-- **The odd sum is `≤ 4e^{−c}`** when `Re e^w ≥ c ≥ 1`. -/
theorem odd_sum_bd {w : Cx} {c : R} (hc1 : R.Le (R.ofQ 1) c) (hw : R.Le c (exp w).re) {K j : Nat}
    (hs : DBound (fun i => tmC (2 * i) w) K j) :
    R.Le (norm (dLim _ hs)) ((R.ofQ (mq 2) * R.exp (-c)) * R.ofQ (mq (0 + 2))) := by
  have hb : ∀ i, R.Le (norm (tmC (2 * i) w)) ((R.ofQ (mq 2) * R.exp (-c)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) i) :=
    fun i => R.le_trans (tmC_big hc1 hw (2 * i)) (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _)) (rpow_anti 0 (show i ≤ 2 * i by omega)))
  have hec : R.Le (R.exp (-c)) (R.ofQ 1) := R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg (R.le_trans
    (R.ofQ_le (by unfold Q.Le; decide)) hc1)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide)))) (R.le_of_eqv R.exp_zero)
  have hs0 : DBound (fun i => tmC (2 * i) w) 2 0 := fun i => R.le_trans (hb i) (R.mul_le_mul_nonneg
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hec) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide)))
    (R.rpow_nonneg _ _))
  exact R.le_of_eqv_of_le (norm_respects (dLim_congr hs hs0 (fun _ => eqv_refl _)))
    (dLim_norm_real hs0 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) hb)

/-- **θ near `i`**: if `e^{u′} = i + eᵘ`, `|Re u|, |Re u + log 4| ≤ A′`, `|Im u| ≤ y₁`, and `Re e^{−u} ≥ 4c`, `c ≥ 1`, then
  `θ(e^{u′}) = e^{−u/2}·2Σ_{n odd} e^{−πn²e^{−u}/4}` and `|θ(e^{u′})| ≤ ‖e^{−u/4}‖² · 16 e^{−c}`. -/
theorem theta_nearI (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
    (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
    (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm3 : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    {u u' : Cx} (he : Eqv (exp u') (I + exp u)) (hre : R.Le (R.abs u.re) (R.ofQ (mq A')))
    (hre4 : R.Le (R.abs (u + ofR L4).re) (R.ofQ (mq A'))) (him : R.Le (R.abs u.im) (R.ofQ y1))
    {c : R} (hc1 : R.Le (R.ofQ 1) c) (hc : R.Le c (exp (-(u + ofR L4))).re)
    {K j K' j' K4 j4 Km jm Kn jn : Nat}
    (h : DBound (fun n => tmC n u) K j) (h' : DBound (fun n => tmC n u') K' j')
    (h4 : DBound (fun n => tmC n (u + ofR L4)) K4 j4) (hm : DBound (fun n => tmC n (-u)) Km jm)
    (hn : DBound (fun n => tmC n (-(u + ofR L4))) Kn jn) :
    R.Le (norm (Th (dLim _ h'))) (norm (eq4 (-u) * eq4 (-u)) *
      ((R.ofQ (mq 2) * R.exp (-c)) * R.ofQ (mq (0 + 2)) + (R.ofQ (mq 2) * R.exp (-c)) * R.ofQ (mq (0 + 2)))) := by
  have him4 : R.Le (R.abs (u + ofR L4).im) (R.ofQ y1) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; qeq))) him
  have T1 := theta_cx' A hy0 hcos hy hm3 hA hy1 hre him h hm
  have T2 := theta_cx' A hy0 hcos hy hm3 hA hy1 hre4 him4 h4 hn
  have f := theta_nearI_alg he h h' h4 hm hn T1 T2
  have b := odd_sum_bd hc1 hc (dbound_sub hn (fun i => 2 * i) (fun i => show i ≤ 2 * i by omega))
  exact R.le_of_eqv_of_le (norm_respects f) (R.le_trans (norm_mul_le _ _)
    (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans (norm_add_le _ _) (R.add_le_add b b))))

end Cx

end TDLean.Constructive

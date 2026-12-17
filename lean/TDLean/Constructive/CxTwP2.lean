/-
  TDLean.Constructive.CxTwP2 -- **W1336: twisted Poisson summation, part 2 — the shifted periodization and its
  Fourier coefficients** (Dirichlet L-function layer, rung L2b).

  UNCONDITIONAL. For a rational shift `0 < a < 1` and the Gaussian `g(u) = e^{−πxu²}` of `CxPoisson2`:
  * periodizations are periodic for any locally uniformly continuous `h` with tail decay (`Cx.perH_per`:
    `F(1) = F(0)`, `F(t) = Σₙ h(t + n)`), generalising `gPer_per`;
  * the shifted Gaussian `g_a(u) = g(u + a)` (`Cx.gGs`) and its periodization `F_a(t) = Σ_{n∈ℤ} g(t + n + a)`
    (`Cx.gPerS`), uniformly continuous and bounded on `[0, 1]`;
  * **`Cx.coefS`**: `∫₀¹ F_a(t) e(jt) e(−lt) dt = e((l − j)a) c_{|j−l|} A` — the translation of the line integral
    by `a` (`LInt_shiftQ`) moves the phase out;
  * **`Cx.int_FKS`**: `∫₀¹ F_a K_M = S^a_M A` with the twisted double sums of W1335.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTwP1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Periodizations are periodic -/

section
variable {h : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC h ω) {K : Nat} (hD : TDecay h K)

include hD in
theorem pdbA : DBound (fun n => h (R.ofQ (mq n))) K 0 := fun n => hD n _ (gG_abs_ge n)
include hD in
theorem pdbB : DBound (fun n => h (-R.ofQ (mq n))) K 0 := fun n => hD n _ (gG_abs_ge' n)
include hD in
theorem pdbA1 : DBound (fun n => h (R.ofQ (mq (n + 1)))) K 0 := fun n => hD n _ (gG_abs_ge1 n)
include hD in
theorem pdbB1 : DBound (fun n => h (-R.ofQ (mq (n + 1)))) K 0 := fun n => hD n _ (gG_abs_ge1' n)

include hU in
theorem perH_zero : Eqv (sum01 (pterm_dbound hD) (R.ofQ 0)) (dLim _ (pdbA hD) + dLim _ (pdbB1 hD)) := by
  have c0 := clamp_self (show Q.Le 0 0 from Q.le_refl _) (show Q.Le (0 : Q) 1 by unfold Q.Le; decide)
  refine eqv_trans (dLim_congr _ (DBound_add (pdbA hD) (pdbB1 hD)) fun n => add_respects
    (locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) c0) (RE.eqv [] (e1 := .add (.const
      (mq n)) (.const 0)) (e2 := .const (mq n)) fun v => by qr2)))
    (locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) c0) (RE.eqv [] (e1 := .add (.neg
      (.const (mq (n + 1)))) (.const 0)) (e2 := .neg (.const (mq (n + 1)))) fun v => by qr2))))
    (dLim_add _ _ _)

include hU in
theorem perH_one : Eqv (sum01 (pterm_dbound hD) (R.ofQ 1)) (dLim _ (pdbA1 hD) + dLim _ (pdbB hD)) := by
  have c1 := clamp_self (show Q.Le 0 1 by unfold Q.Le; decide) (show Q.Le (1 : Q) 1 from Q.le_refl _)
  refine eqv_trans (dLim_congr _ (DBound_add (pdbA1 hD) (pdbB hD)) fun n => add_respects
    (locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) c1) (R.eqv_symm (mq_succ_eqv n))))
    (locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) c1) (negmq_succ_eqv n))))
    (dLim_add _ _ _)

include hU in
/-- **Periodizations are periodic**: `F(1) = F(0)`. -/
theorem perH_per : Eqv (sum01 (pterm_dbound hD) (R.ofQ 1)) (sum01 (pterm_dbound hD) (R.ofQ 0)) := by
  refine eqv_trans (perH_one hU hD) (eqv_trans ?_ (eqv_symm (perH_zero hU hD)))
  have sA := dLim_succ (pdbA hD) (pdbA1 hD)
  have sB := dLim_succ (pdbB hD) (pdbB1 hD)
  have e0 : Eqv (h (-R.ofQ (mq 0))) (h (R.ofQ (mq 0))) :=
    locuc_respects hU (RE.eqv [] (e1 := .neg (.const (mq 0))) (e2 := .const (mq 0)) fun v => by qr2)
  refine eqv_trans (add_respects (eqv_refl _) sB) (eqv_trans (add_respects (eqv_refl _)
    (add_respects e0 (eqv_refl _))) (eqv_trans ?_ (add_respects (eqv_symm sA) (eqv_refl _))))
  generalize dLim _ (pdbA1 hD) = X
  generalize dLim _ (pdbB1 hD) = Y
  generalize h (R.ofQ (mq 0)) = g0
  exact ⟨RE.eqv [X.re, Y.re, g0.re] (e1 := .add (.var 0) (.add (.var 2) (.var 1)))
      (e2 := .add (.add (.var 2) (.var 0)) (.var 1)) fun v => by qring,
    RE.eqv [X.im, Y.im, g0.im] (e1 := .add (.var 0) (.add (.var 2) (.var 1)))
      (e2 := .add (.add (.var 2) (.var 0)) (.var 1)) fun v => by qring⟩

end

/-! ## The Gaussian times a character of the circle -/

section
variable (p' q : Nat)

/-- `g·φ_{jl}` is locally uniformly continuous and decays (by cases `j = l`, `j < l`, `j > l`). -/
theorem gphi_ld (j l : Nat) : ∃ (ω : Nat → Nat → Nat) (K : Nat),
    LocUC (fun u => gG p' q u * phiJL j l u) ω ∧ TDecay (fun u => gG p' q u * phiJL j l u) K := by
  by_cases hjl : j = l
  · subst hjl
    have pt : ∀ u, Eqv (gG p' q u) (gG p' q u * phiJL j j u) := fun u =>
      eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (fefc j j u) (eqv_trans
        (ee_respects (RE.eqv [R.ofQ (mq j), u] (e1 := .mul (.add (.var 0) (.neg (.var 0))) (.var 1))
          (e2 := .const 0) fun v => by qringc)) ee_zero))) (mul_one_eqv' _))
    exact ⟨_, _, locuc_congr pt (gG_locuc p' q), decay_congr pt (gG_tdecay p' q)⟩
  · by_cases hlt : j < l
    · obtain ⟨m, rfl⟩ : ∃ m, l = j + (m + 1) := ⟨l - j - 1, by omega⟩
      have hU' := gft_locuc p' q (m + 1) (hm := by omega)
      have hD' := gft_tdecay p' q (m + 1) (hm := by omega)
      have pt : ∀ u, Eqv (gHl (ga p' q) 0 u * ee (-(R.ofQ (mq (m + 1)) * u)))
          (gG p' q u * phiJL j (j + (m + 1)) u) := fun u =>
        eqv_symm (mul_respects (eqv_refl _) (eqv_trans (fefc _ _ u) (ee_respects (RE.eqv [u]
          (e1 := .mul (.add (.const (mq j)) (.neg (.const (mq (j + (m + 1)))))) (.var 0))
          (e2 := .neg (.mul (.const (mq (m + 1))) (.var 0))) fun v => by
            simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
            simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)))))
      exact ⟨_, _, locuc_congr pt hU', decay_congr pt hD'⟩
    · obtain ⟨m, rfl⟩ : ∃ m, j = l + (m + 1) := ⟨j - l - 1, by omega⟩
      have hU' := gft_locuc p' q (m + 1) (hm := by omega)
      have hD' := gft_tdecay p' q (m + 1) (hm := by omega)
      have hUn : LocUC (fun u => gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (mq (m + 1)) * -u))) _ :=
        fun A k x y hx hy hxy => locuc_neg hU' A k x y hx hy hxy
      have hDn : TDecay (fun u => gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (mq (m + 1)) * -u))) _ :=
        fun n u hu => decay_neg hD' n u hu
      have pt : ∀ u, Eqv (gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (mq (m + 1)) * -u)))
          (gG p' q u * phiJL (l + (m + 1)) l u) := fun u =>
        eqv_symm (mul_respects (eqv_symm (gG_even p' q u)) (eqv_trans (fefc _ _ u) (ee_respects
          (RE.eqv [u] (e1 := .mul (.add (.const (mq (l + (m + 1)))) (.neg (.const (mq l)))) (.var 0))
          (e2 := .neg (.mul (.const (mq (m + 1))) (.neg (.var 0)))) fun v => by
            simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
            simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)))))
      exact ⟨_, _, locuc_congr pt hUn, decay_congr pt hDn⟩

/-- The phase moves out: `e((l−j)a) φ_{jl}(u + a) = φ_{jl}(u)`. -/
theorem phi_phase (j l : Nat) (a : R) (u : R) :
    Eqv (ee ((R.ofQ (mq l) + -R.ofQ (mq j)) * a) * phiJL j l (u + a)) (phiJL j l u) := by
  refine eqv_trans (mul_respects (eqv_refl _) (fefc j l _)) (eqv_trans (ee_add _ _)
    (eqv_trans (ee_respects ?_) (eqv_symm (fefc j l u))))
  exact RE.eqv [R.ofQ (mq j), R.ofQ (mq l), a, u]
    (e1 := .add (.mul (.add (.var 1) (.neg (.var 0))) (.var 2))
      (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 3) (.var 2))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 3)) fun v => by qring

end

/-! ## The shifted Gaussian -/

section
variable (p' q : Nat) (a : Q) (ha0 : Q.Lt 0 a) (ha1 : Q.Lt a 1)

/-- `g_a(u) = e^{−πx(u+a)²}`. -/
abbrev gGs (u : R) : Cx := gG p' q (u + R.ofQ a)

include ha0 ha1 in
theorem shiftA_abs : R.Le (R.abs (R.ofQ a)) (R.ofQ (mq 1)) := R.abs_ofQ_le (q_abs_q ha0 ha1)

include ha0 ha1 in
theorem gGs_locuc : LocUC (gGs p' q a) (fun A k => gLip (4 * (p' + 1)) (A + 1 + 0) * (k + 1)) :=
  locuc_shift (gG_locuc p' q) (shiftA_abs a ha0 ha1)

include ha0 ha1 in
theorem gGs_tdecay : TDecay (gGs p' q a) (4 * gHK (4 * (p' + 1)) 0 q) :=
  decay_shift (gG_tdecay p' q) (shiftA_abs a ha0 ha1)

/-- **The shifted periodization** `F_a(t) = Σ_{n∈ℤ} e^{−πx(t + n + a)²}` on `[0, 1]`. -/
abbrev gPerS (t : R) : Cx := sum01 (pterm_dbound (gGs_tdecay p' q a ha0 ha1)) t

/-- The decay constant of the shifted periodization terms. -/
abbrev gKS : Nat := 4 * gHK (4 * (p' + 1)) 0 q + 4 * gHK (4 * (p' + 1)) 0 q

/-- The moduli of the shifted periodization terms. -/
abbrev gωs : Nat → Nat → Nat := fun n k =>
  gLip (4 * (p' + 1)) (n + 1 + 1 + 0) * (2 * k + 1 + 1) + gLip (4 * (p' + 1)) (n + 1 + 1 + 0) * (2 * k + 1 + 1)

/-- The modulus of the shifted periodization. -/
abbrev gPerSω : Nat → Nat := fun k => ωD (gωs p') (dμ (gKS p' q) 0 (5 * k + 4)) (5 * k + 4)

theorem gPerS_uc : UC01 (gPerS p' q a ha0 ha1) (gPerSω p' q) :=
  uc_sum01 (fun n => pterm_uc (gGs_locuc p' q a ha0 ha1) n) (pterm_dbound (gGs_tdecay p' q a ha0 ha1))

theorem gPerS_bd (t : R) :
    R.Le (norm (gPerS p' q a ha0 ha1 t))
      (R.ofQ (mq ((gKS p' q) * (0 + 2) + 2))) :=
  dLim_bd _

theorem gPerS_per : Eqv (gPerS p' q a ha0 ha1 (R.ofQ 1)) (gPerS p' q a ha0 ha1 (R.ofQ 0)) :=
  perH_per (gGs_locuc p' q a ha0 ha1) (gGs_tdecay p' q a ha0 ha1)

/-- **The Fourier coefficients of the shifted periodization**:
  `∫₀¹ F_a φ_{jl} = e((l − j)a) c_{|j−l|} A`. -/
theorem coefS (j l : Nat) {ωF : Nat → Nat} (hFφ : UC01 (fun t => gPerS p' q a ha0 ha1 t * phiJL j l t) ωF) :
    Eqv (int01 _ hFφ) (tww p' q (R.ofQ a) j l * gA p' q) := by
  obtain ⟨ω0, K0, hU0, hD0⟩ := gphi_ld p' q j l
  have habs := shiftA_abs a ha0 ha1
  have hg2s : ∀ u, R.Le (norm (gGs p' q a u)) (R.ofQ (mq 2)) := fun u => gHl0_bd (ga_nonneg p' q) _
  generalize hc : ee ((R.ofQ (mq l) + -R.ofQ (mq j)) * R.ofQ a) = c
  have hUf := locuc_cmul c hU0
  have hDf := decay_cmul c hD0
  have hUf' := locuc_shift hUf habs
  have hDf' := decay_shift hDf habs
  have pt : ∀ u, Eqv (c * (gG p' q (u + R.ofQ a) * phiJL j l (u + R.ofQ a)))
      (gGs p' q a u * phiJL j l u) := fun u => by
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (mul_comm _ _) (eqv_refl _))
      (eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) ?_)))
    rw [← hc]; exact phi_phase j l (R.ofQ a) u
  have hUh := locuc_congr pt hUf'
  have hDh := decay_congr pt hDf'
  have e1 := coefF (gGs_locuc p' q a ha0 ha1) (gGs_tdecay p' q a ha0 ha1) hg2s j l hFφ hUh hDh
  have e2 := LInt_congr hUh hDh hUf' hDf' (fun u => eqv_symm (pt u))
  have e3 := LInt_shiftQ hUf ha0 ha1 hDf hUf' hDf'
  have e4 := LInt_cmul c hU0 hD0 hUf hDf
  have e5 := coef_LInt p' q j l hU0 hD0
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4 (eqv_trans (mul_respects (eqv_refl _) e5)
    (eqv_symm (eqv_trans (mul_assoc _ _ _) ?_))))))
  rw [hc]; exact eqv_refl _

theorem gPhiS_uc (j l : Nat) : UC01 (fun t => gPerS p' q a ha0 ha1 t * phiJL j l t) (fun k =>
    gPerSω p' q ((2 * 2) * (2 * k + 1 + 1)) + (eeSω (j + l) 0 + (16 * (j + l) + 1) *
      (((gKS p' q) * (0 + 2) + 2) * (2 * k + 1 + 1) + 1))) := by
  have b1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (gPerS p' q a ha0 ha1 t)) (R.ofQ (mq ((gKS p' q) * (0 + 2) + 2))) :=
    fun t _ => gPerS_bd p' q a ha0 ha1 t
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (phiJL j l t)) (R.ofQ (mq (2 * 2))) :=
    fun t _ => phiJL_bd j l t
  have h := uc_mul (gPerS_uc p' q a ha0 ha1) (fefc_uc j l) b1 b2
  exact h

/-- **`∫₀¹ F_a K_M = S^a_M A`.** -/
theorem int_FKS (M : Nat) {ω : Nat → Nat} (hG : UC01 (fun u => gPerS p' q a ha0 ha1 u * (FS M u * FSc M u)) ω) :
    Eqv (int01 _ hG) (twS p' q (R.ofQ a) M * gA p' q) := by
  have hin : ∀ j, UC01 (fun u => esum (fun l => gPerS p' q a ha0 ha1 u * phiJL j l u) M) _ := fun j =>
    uc_esum (f := fun l u => gPerS p' q a ha0 ha1 u * phiJL j l u) (fun l => gPhiS_uc p' q a ha0 ha1 j l) M
  have hout := uc_esum (f := fun j u => esum (fun l => gPerS p' q a ha0 ha1 u * phiJL j l u) M) hin M
  have e1 := int01_congr hG hout fun u => eqv_trans (mul_respects (eqv_refl _)
    (esum_mul_esum (fun j => fe j u) (fun l => fc l u) M M)) (eqv_trans (mul_esum' _ _ M)
      (esum_respects' fun j _ => mul_esum' _ _ M))
  have e2 := int01_esum (f := fun j u => esum (fun l => gPerS p' q a ha0 ha1 u * phiJL j l u) M) hin M
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (esum_respects' fun j _ => ?_)
    (esum_mul_right _ _ M)))
  exact eqv_trans (int01_esum (f := fun l u => gPerS p' q a ha0 ha1 u * phiJL j l u)
    (fun l => gPhiS_uc p' q a ha0 ha1 j l) M) (eqv_trans (esum_respects' fun l _ => coefS p' q a ha0 ha1 j l _)
      (esum_mul_right _ _ M))

end

end Cx

end TDLean.Constructive

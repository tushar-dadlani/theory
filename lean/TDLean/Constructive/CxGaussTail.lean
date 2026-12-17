/-
  TDLean.Constructive.CxGaussTail -- **Exponential tails of `∫_0^∞`**.

  If `|f(u)| ≤ c (i+1)^{−2}` for `u ≥ N + 1 + i`, then `|∫_0^∞ f − ∫_0^{N+1} f| ≤ 4c` (`Cx.HInt_tail`): the tail
  is the series of the shifted pieces (`Cx.dLim_shiftM`). With the Gaussian bound this gives truncation errors
  `O(e^{−a(N+1)²})`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTrigSmall
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem tail_alg (H E D : Cx) (h : Eqv H (E + D)) (hE : Eqv E E) : Eqv (H + -E) D :=
  eqv_trans (add_respects h (eqv_refl _)) ⟨RE.eqv [E.re, D.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
    fun v => by qring, RE.eqv [E.im, D.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring⟩

theorem negsub_alg (D H : Cx) : Eqv (D + -H) (-(H + -D)) :=
  ⟨RE.eqv [D.re, H.re] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qring,
    RE.eqv [D.im, H.im] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qring⟩

/-- **The tail of `∫_0^∞`**. -/
theorem HInt_tail {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : RDecay f K) (N : Nat) {c : R}
    (hc : R.Le (R.ofQ 0) c) (hb : ∀ i u, R.Le (R.ofQ (mq (N + 1 + i))) u → R.Le (norm (f u)) (c * r2 i)) :
    R.Le (norm (HInt f hU hD + -dsum (hpiece f hU) N)) ((R.ofQ (mq 2) * c) * R.ofQ (mq (0 + 2))) := by
  have sh := dLim_shiftM (hpiece_bound hU hD) (N + 1)
  have e : Eqv (HInt f hU hD + -dsum (hpiece f hU) N) (dLim _ (DBound_shift (hpiece_bound hU hD) (N + 1))) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (dsum_esum _ N))) (tail_alg _ _ _ sh (eqv_refl _))
  refine R.le_of_eqv_of_le (norm_respects e) (dLim_norm_real _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hc) fun i => ?_)
  have hC : R.Le (R.ofQ 0) (c * r2 i) := R.mul_nonneg hc (R.rpow_nonneg _ _)
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => hb i _ (argR_ge (N + 1 + i) τ)) (R.le_of_eqv ?_)
  exact R.eqv_trans (q10_eqv _) (RE.eqv [c, r2 i] (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) fun v => by qring)

/-- **The tails of `∫_ℝ`**: `|∫_ℝ f − ∫_{−(N+1)}^{N+1} f| ≤ 8c`. -/
theorem LInt_tail {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : TDecay f K) (N : Nat) {c : R}
    (hc : R.Le (R.ofQ 0) c) (hb : ∀ i u, R.Le (R.ofQ (mq (N + 1 + i))) (R.abs u) → R.Le (norm (f u)) (c * r2 i)) :
    R.Le (norm (LInt f hU hD + -intI f (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))))
      ((R.ofQ (mq 2) * c) * R.ofQ (mq (0 + 2)) + (R.ofQ (mq 2) * c) * R.ofQ (mq (0 + 2))) := by
  have tR := HInt_tail hU (rdecay_of hD) N hc fun i u hu =>
    hb i u (R.le_trans hu (R.le_abs_self' u))
  have tL := HInt_tail (locuc_neg hU) (rdecay_neg hD) N hc fun i u hu =>
    hb i (-u) (R.le_trans hu (R.le_trans (R.le_abs_self' u) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u)))))
  have eR := hpiece_dsum hU N
  have eL := hpiece_dsum_neg hU N
  have hlt1 : Q.Lt (-mq (N + 1)) 0 := by
    unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hlt2 : Q.Lt 0 (mq (N + 1)) := by
    unfold Q.Lt mq ofInt; simp only [show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have sp := intI_split (hU (N + 1)) (fun _ _ e => locuc_respects hU e) (negmq_abs_le (N + 1))
    (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) hlt1 hlt2
  have hI := eqv_trans sp (add_respects (eqv_symm eL) (eqv_symm eR))
  unfold LInt
  refine R.le_of_eqv_of_le (norm_respects (trunc_alg _ _ _ _ _ hI)) (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_respects (negsub_alg _ _)) (norm_neg _))) tR)
      (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_respects (negsub_alg _ _)) (norm_neg _))) tL)))

theorem q_gauss_lin {E N : Nat} (hEN : E ≤ N) (i : Nat) :
    Q.Le (mq (2 * i)) (invSucc E * mq (2 * (N + 1) * i + i * i)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf
  have hE : (E : Int) ≤ N := Int.ofNat_le.mpr hEN
  have m1 := Int.mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg i)
  have := Int.natCast_nonneg (i ^ 2); push_cast at this
  iring_nf at m1
  omega

theorem q_gauss_exp {E N : Nat} (hEN : E ≤ N) (i : Nat) :
    R.Le (R.ofQ (invSucc E * (mq (N + 1) * mq (N + 1))) + R.ofQ (mq (2 * i))) (R.ofQ (invSucc E * (mq (N + 1 + i) * mq (N + 1 + i)))) := by
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (q_gauss_lin hEN i))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const (invSucc E * (mq (N + 1) * mq (N + 1)))) (.const (invSucc E * mq (2 * (N + 1) * i + i * i))))
    (e2 := .const (invSucc E * (mq (N + 1 + i) * mq (N + 1 + i)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- `e^{−2i}(i+1)² ≤ 4E₁`. -/
theorem exp_neg_two_i (i : Nat) : R.Le (R.exp (-R.ofQ (mq (2 * i)))) (R.ofQ (mq (4 * E1)) * r2 i) := by
  have hy : R.Le (R.ofQ 0) (R.ofQ (mq (i + 1))) := R.ofQ_le (ofInt_nonneg _)
  have s := exp_neg_sq hy
  have h1 : R.Le (R.exp (-R.ofQ (mq (2 * i)))) (R.exp (R.ofQ 1) * R.exp (-R.ofQ (mq (i + 1)))) :=
    R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg (R.ofQ_le (show Q.Le (mq (i + 1) + -1) (mq (2 * i)) by
      unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq (i + 1) + -1)))
          (e2 := .add (.const 1) (.neg (.const (mq (i + 1))))) fun v => by simp only [RE.ev]; qeq)))) (R.le_of_eqv (R.exp_add _ _))
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_nonneg exp_one_le_E1 (R.exp_nonneg _)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (div_sq i (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (RE.eqv [] (e1 := .const (mq ((i + 1) * (i + 1)))) (e2 := .mul (.const (mq (i + 1))) (.const (mq (i + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))) s))) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 i)))
  exact RE.eqv [R.ofQ (invSucc i) * R.ofQ (invSucc i)] (e1 := .mul (.const (mq E1)) (.mul (.const 4) (.var 0)))
    (e2 := .mul (.const (mq (4 * E1))) (.var 0)) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den,
      show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; push_cast; iring

/-! ### The truncated Gaussian transform -/

/-- `e^{−t²/(E+1)}e^{itx/2}`. -/
abbrev gPh (E : Nat) (x u : R) : Cx := gEa (R.ofQ (invSucc E)) u * phH u x

/-- `Y = −x(E+1)/4`, so that `−2aY = x/2` for `a = 1/(E+1)`. -/
abbrev gY (E : Nat) (x : R) : R := -(x * R.ofQ (mq (E + 1) * invSucc 3))

theorem gPh_canon (E : Nat) (x u : R) :
    Eqv (gPh E x u) (gHr (R.ofQ (invSucc E)) (R.ofQ 0) u * exp ⟨R.ofQ 0, -(R.ofQ 2 * R.ofQ (invSucc E) * gY E x * u)⟩) := by
  refine mul_respects (eqv_refl _) (exp_respects ⟨?_, ?_⟩)
  · exact RE.eqv [u, x] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq
  · exact RE.eqv [u, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
      (e2 := .neg (.mul (.mul (.mul (.const 2) (.const (invSucc E))) (.neg (.mul (.var 1) (.const (mq (E + 1) * invSucc 3))))) (.var 0)))
      fun v => by simp only [RE.ev]; qeq

/-- The tail constant `16E₁e^{−(N+1)²/(E+1)}`. -/
abbrev cG (E N : Nat) : R := R.ofQ (mq (16 * E1)) * R.exp (-R.ofQ (invSucc E * (mq (N + 1) * mq (N + 1))))

theorem cG_nonneg (E N : Nat) : R.Le (R.ofQ 0) (cG E N) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)

theorem gPh_tail {E N : Nat} (hEN : E ≤ N) (x : R) (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (N + 1 + i))) (R.abs u)) :
    R.Le (norm (gPh E x u)) (cG E N * r2 i) := by
  have g := gF_norm_le (R.ofQ (invSucc E)) u (R.ofQ 0)
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (N + 1 + i))) := R.ofQ_le (ofInt_nonneg _)
  have usq : R.Le (R.ofQ (mq (N + 1 + i)) * R.ofQ (mq (N + 1 + i))) (u * u) :=
    R.le_trans (rmul_le2 hu hu (R.le_trans hm0 hu) hm0) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _))
      (R.abs_of_nonneg (R.mul_self_nonneg _))))
  have ex : R.Le (R.exp (R.ofQ (invSucc E) * (R.ofQ 0 * R.ofQ 0) + -(R.ofQ (invSucc E) * (u * u))))
      (R.exp (-R.ofQ (invSucc E * (mq (N + 1) * mq (N + 1)))) * R.exp (-R.ofQ (mq (2 * i)))) := by
    refine R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_add _ _))
    have h2 : R.Le (R.ofQ (invSucc E * (mq (N + 1) * mq (N + 1))) + R.ofQ (mq (2 * i))) (R.ofQ (invSucc E) * (u * u)) :=
      R.le_trans (q_gauss_exp hEN i) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc E * (mq (N + 1 + i) * mq (N + 1 + i))))
        (e2 := .mul (.const (invSucc E)) (.mul (.const (mq (N + 1 + i))) (.const (mq (N + 1 + i))))) fun _ => Q.eqv_refl _))
        (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) usq))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc E) * (u * u)] (e1 := .add (.mul (.const (invSucc E)) (.mul (.const 0) (.const 0)))
      (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by simp only [RE.ev]; qeq)) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .neg (.add (.const (invSucc E * (mq (N + 1) * mq (N + 1)))) (.const (mq (2 * i)))))
      (e2 := .add (.neg (.const (invSucc E * (mq (N + 1) * mq (N + 1))))) (.neg (.const (mq (2 * i))))) fun v => by simp only [RE.ev]; qeq
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans g (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans ex (R.mul_le_mul_left' (R.exp_nonneg _) (exp_neg_two_i i))))) (phH_norm u x)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.exp_nonneg _) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))))
      (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-R.ofQ (invSucc E * (mq (N + 1) * mq (N + 1)))), r2 i]
    (e1 := .mul (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.const (mq (4 * E1))) (.var 1)))) (.const (mq 2)))
    (e2 := .mul (.mul (.const (mq (16 * E1))) (.var 0)) (.var 1)) fun v => by
      simp only [RE.ev]; generalize E1 = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem invE_norm (E : Nat) : R.Le (norm (ofR (R.ofQ (invSucc E)))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))))
    (R.le_trans (R.ofQ_le (invSucc_le_one E)) (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv 1 (mq 1) by unfold Q.Eqv mq ofInt; decide))))

/-- **The truncated Gaussian transform**: `|∫_{−(N+1)}^{N+1} e^{−t²/(E+1)}e^{itx/2} dt − e^{−aY²}∫e^{−at²}| ≤ 8·16E₁e^{−(N+1)²/(E+1)}`. -/
theorem gauss_window {E N : Nat} (hEN : E ≤ N) {x : R} {Yb : Nat} (hY : R.Le (R.abs (gY E x)) (R.ofQ (mq Yb)))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (gPh E x) ω) (hD : TDecay (gPh E x) K) :
    R.Le (norm (intI (gPh E x) (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) +
      -(ofR (R.exp (-(R.ofQ (invSucc E) * (gY E x * gY E x)))) *
        LInt (gHl (R.ofQ (invSucc E)) 0) (gHl_locuc (invE_norm E) (zero_abs_le 0)) (gHl_tdecay (R.le_refl _) (invE_norm E) (zero_abs_le 0)))))
      ((R.ofQ (mq 2) * cG E N) * R.ofQ (mq (0 + 2)) + (R.ofQ (mq 2) * cG E N) * R.ofQ (mq (0 + 2))) := by
  have hUc := locuc_congr (gPh_canon E x) hU
  have hDc : TDecay (fun u => gHr (R.ofQ (invSucc E)) (R.ofQ 0) u * exp ⟨R.ofQ 0, -(R.ofQ 2 * R.ofQ (invSucc E) * gY E x * u)⟩) K :=
    fun n u hu => R.le_of_eqv_of_le (norm_respects (eqv_symm (gPh_canon E x u))) (hD n u hu)
  have gft := gauss_ft_real (R.le_refl _) (invE_norm E) hY hUc hDc
  have tl := LInt_tail hU hD N (cG_nonneg E N) (fun i u hu => gPh_tail hEN x i u hu)
  have e : Eqv (LInt (gPh E x) hU hD) _ := eqv_trans (LInt_congr hU hD hUc hDc (gPh_canon E x)) gft
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e))))
    (R.eqv_trans (norm_respects (negsub_alg _ _)) (norm_neg _))) tl

end Cx

end TDLean.Constructive

/-
  TDLean.Millennium.BSD17LTwoCx4 -- **BSD rank 2: bounds for the terms of `I''(1)`** (choice-free, part 4).

  Generic in the shift `a` and in `c` with `CBd c B`; `λₘ = e^{LbA a m}`, `T_λ(k) = ∫_0^∞ e^{ku − λeᵘ} du`:
  * `one_add_le_exp'`: `1 + y ≤ eʸ` for every real `y` (sign split `R.le_cases`);
  * **`sq_le_Cexp`**: `t² ≤ C e^{(j+1)t}` for `t ≥ 0`, if `e^{−1} ≤ E` and `4E² ≤ (j+1)²C`;
  * **`termUB`**: if moreover `c(m+1) ≥ −t`, then `Re ∫ gD2A a c m ≥ −t C Re T_{λₘ}(j + 2)`;
  * **`term0LB`**: if `c(1) = 1` then `Re ∫ gD2A a c 0 ≥ 4e² Re T_{λ₀e²}(1)` (the pieces over `[0, 2]` are
    dropped, `HInt_re_shift2`, and `u² ≥ 4` beyond);
  * **`TT_up`**: `Re T(k+1) ≤ TU k U P` from `e^{−L} ≤ U`, `e^{−e^L} ≤ P` (the recursion `TT_rec`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD17LTwoCx3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## `1 + y ≤ eʸ` and `t² ≤ C e^{jt}` -/

/-- **`1 + y ≤ eʸ`** for every real `y`. -/
theorem one_add_le_exp' (y : R) : R.Le (R.ofQ 1 + y) (R.exp y) :=
  R.le_cases y (fun hy => by
    have h0 : R.Le (R.ofQ 0) (-y) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide)) (R.neg_le_neg hy)
    have h := R.one_sub_le_exp_neg h0
    have e : R.Eqv (-(-y)) y := RE.eqv [y] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc
    exact R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.eqv_symm e)))
      (R.le_trans h (R.le_of_eqv (R.exp_respects e))))
    (fun hy => R.one_add_le_exp hy)

/-- `1/j²`. -/
def invj2 (j : Nat) : Q := ⟨1, (j + 1) * (j + 1), Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j)⟩

/-- **`t² ≤ C e^{(j+1)t}`** for `t ≥ 0`, if `e^{−1} ≤ E` and `4E² ≤ (j+1)²C`. -/
theorem sq_le_Cexp {E C : Q} (j : Nat) (hE : R.Le (R.exp (-R.ofQ 1)) (R.ofQ E))
    (hC : Q.Le (mq 4 * (E * E)) (mq ((j + 1) * (j + 1)) * C)) {t : R} (ht : R.Le (R.ofQ 0) t) :
    R.Le (t * t) (R.ofQ C * R.exp (R.ofQ (mq (j + 1)) * t)) := by
  have hs0 : R.Le (R.ofQ 0) (R.ofQ (mq (j + 1) * invSucc 1) * t) :=
    R.mul_nonneg (R.ofQ_le (by
      unfold Q.Le mq ofInt invSucc
      simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; omega)) ht
  generalize hs : R.ofQ (mq (j + 1) * invSucc 1) * t = s at hs0
  -- `s ≤ e^{−1} e^s`
  have h1 : R.Le s (R.exp (-R.ofQ 1) * R.exp s) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .var 0)
      (e2 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) fun v => by qrc))
      (R.le_trans (one_add_le_exp' _) (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [s]
        (e1 := .add (.var 0) (.neg (.const 1))) (e2 := .add (.neg (.const 1)) (.var 0)) fun v => by qrc))
        (R.exp_add _ _))))
  have h2 : R.Le s (R.ofQ E * R.exp s) := R.le_trans h1 (R.mul_le_mul_nonneg hE (R.exp_nonneg _))
  have hE0 : R.Le (R.ofQ 0) (R.ofQ E) := R.le_trans (R.exp_nonneg _) hE
  have h3 : R.Le (s * s) ((R.ofQ E * R.exp s) * (R.ofQ E * R.exp s)) :=
    rmul_le2 h2 h2 (R.le_trans hs0 h2) hs0
  -- `e^s e^s = e^{(j+1)t}`
  have e2 : R.Eqv (R.exp s * R.exp s) (R.exp (R.ofQ (mq (j + 1)) * t)) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
    rw [← hs]
    exact RE.eqv [t] (e1 := .add (.mul (.const (mq (j + 1) * invSucc 1)) (.var 0))
      (.mul (.const (mq (j + 1) * invSucc 1)) (.var 0))) (e2 := .mul (.const (mq (j + 1))) (.var 0))
      fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring
  generalize R.exp (R.ofQ (mq (j + 1)) * t) = X at e2 ⊢
  have hX0 : R.Le (R.ofQ 0) X := R.le_of_le_of_eqv (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)) e2
  have h4 : R.Le (s * s) (R.ofQ (E * E) * X) :=
    R.le_trans h3 (R.le_of_eqv (R.eqv_trans (RE.eqv [R.ofQ E, R.exp s]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qrc)
      (R.mul_respects (RE.eqv [] (e1 := .mul (.const E) (.const E)) (e2 := .const (E * E))
        fun _ => Q.eqv_refl _) e2)))
  -- `t² = 4/(j+1)² s²`
  rw [← hs] at h4
  have h5 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (mq 4 * invj2 j) by
    unfold Q.Le mq ofInt invj2
    simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega)) h4
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h5 ?_)
  · exact RE.eqv [t] (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.const (mq 4 * invj2 j))
      (.mul (.mul (.const (mq (j + 1) * invSucc 1)) (.var 0)) (.mul (.const (mq (j + 1) * invSucc 1)) (.var 0))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc invj2
        simp only [mul_num, mul_den]; push_cast; ring
  · have hq : Q.Le (mq 4 * invj2 j * (E * E)) C := by
      have h := hC
      unfold Q.Le mq ofInt at h ⊢
      unfold invj2
      simp only [mul_num, mul_den] at h ⊢
      push_cast at h ⊢
      exact le_of_le_of_eq (le_of_eq_of_le (by ring) h) (by ring)
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))) (R.mul_le_mul_nonneg ?_ hX0)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 4 * invj2 j)) (.const (E * E)))
      (e2 := .const (mq 4 * invj2 j * (E * E))) fun _ => Q.eqv_refl _)) (R.ofQ_le hq)


/-! ## `Re ∫_0^∞` against a real multiple, and dropping `[0, 2]` -/

theorem re_ofR_mul (κ : R) (z : Cx) : R.Eqv (ofR κ * z).re (κ * z.re) :=
  RE.eqv [κ, z.re, z.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

/-- **`κ Re ∫ f ≤ Re ∫ g`** from `κ Re f ≤ Re g` on `[0, ∞)`. -/
theorem HInt_re_cmul_le {f g : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (hU' : LocUC g ω') (hD' : RDecay g K') (κ : R) (h : ∀ u, R.Le (R.ofQ 0) u → R.Le (κ * (f u).re) (g u).re) :
    R.Le (κ * (HInt f hU hD).re) (HInt g hU' hD').re := by
  have hUc := locuc_cmul (ofR κ) hU
  have hDc := rdecay_cmul' (ofR κ) hD
  have hm := HInt_re_mono hUc hDc hU' hD' fun u hu => R.le_of_eqv_of_le (re_ofR_mul κ (f u)) (h u hu)
  exact R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (HInt_cmul (ofR κ) hU hD hUc hDc).1 (re_ofR_mul _ _))) hm

theorem shift2_arg (i : Nat) (x : R) :
    R.Eqv (R.ofQ (mq (2 + i)) + x) ((R.ofQ (mq i) + x) + R.ofQ (mq 2)) :=
  RE.eqv [x] (e1 := .add (.const (mq (2 + i))) (.var 0))
    (e2 := .add (.add (.const (mq i)) (.var 0)) (.const (mq 2))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den]; push_cast; ring

/-- **Dropping `[0, 2]`**: `Re ∫_0^∞ f(u + 2) du ≤ Re ∫_0^∞ f` when `Re f ≥ 0` on `[0, ∞)`. -/
theorem HInt_re_shift2 {f : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (hU' : LocUC (fun u => f (u + R.ofQ (mq 2))) ω') (hD' : RDecay (fun u => f (u + R.ofQ (mq 2))) K')
    (h0 : ∀ u, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) (f u).re) :
    R.Le (HInt (fun u => f (u + R.ofQ (mq 2))) hU' hD').re (HInt f hU hD).re := by
  have sh := dLim_shiftM (hpiece_bound hU hD) 2
  have e2 : Eqv (dLim (fun i => hpiece f hU (2 + i)) (DBound_shift (hpiece_bound hU hD) 2))
      (HInt (fun u => f (u + R.ofQ (mq 2))) hU' hD') :=
    dLim_congr _ _ fun i => intI_congr _ _ _ _ _ _ fun τ => locuc_respects hU (shift2_arg i _)
  have hA : R.Le (R.ofQ 0) (esum (hpiece f hU) 2).re :=
    R.le_of_le_of_eqv (dsum_re_nonneg (fun n => intI_re_nonneg _ (Nat.le_refl 1) q_abs0 q_abs1
      (by unfold Q.Le; decide) fun y _ _ => h0 _ (argR_nonneg n y)) 1) (dsum_esum _ 1).1
  have e := eqv_trans sh (add_respects (eqv_refl _) e2)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e.1))
  generalize esum (hpiece f hU) 2 = A at hA ⊢
  generalize HInt (fun u => f (u + R.ofQ (mq 2))) hU' hD' = G
  exact R.le_trans (R.le_of_eqv (RE.eqv [G.re] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qrc)) (R.add_le_add hA (R.le_refl _))

/-! ## The terms -/

section TBA

variable (a : Nat)

/-- `λₘ ≥ 1/(a+1)`. -/
theorem hlamA (m : Nat) : R.Le (R.ofQ (invSucc a)) (R.exp (LbA a m)) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_neg_lnat a))) (R.exp_mono ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat a] (e1 := .neg (.var 0))
    (e2 := .add (.add (.const 0) (.neg (.var 0))) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.add_le_add lB_nonneg (R.le_refl _)) (R.lnat_nonneg m))

/-- `λ₀ e² ≥ 1/(a+1)`. -/
theorem hlamA2 : R.Le (R.ofQ (invSucc a)) (R.exp (LbA a 0 + R.ofQ (mq 2))) :=
  R.le_trans (hlamA a 0) (R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [LbA a 0] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _)
      (R.ofQ_le (ofInt_nonneg _)))))

theorem gDA_real (c : Nat → Int) (m : Nat) (u : R) :
    Eqv (gDA a c m u) (ofR (R.ofQ (ofInt (c (m + 1))) *
      (R.abs u * R.exp (R.abs u + -(R.exp (LbA a m) * R.exp (R.abs u)))))) := by
  have e1 : Eqv (thBA a oneB m (R.abs u)) (ofR (R.exp (R.abs u + -(R.exp (LbA a m) * R.exp (R.abs u))))) := by
    refine eqv_trans (exp_respects ⟨R.eqv_trans (thBA_re a oneB m (R.abs u)) ?_, ?_⟩) (exp_ofR _)
    · exact RE.eqv [R.abs u, R.exp (LbA a m) * R.exp (R.abs u)]
        (e1 := .add (.mul (.const (mq 1)) (.var 0)) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1)))
        fun v => by qrc
    · exact RE.eqv [R.abs u, R.exp (LbA a m) * R.exp (R.abs u)]
        (e1 := .add (.add (.mul (.const (mq 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.neg (.const 0)))
        (e2 := .const 0) fun v => by qrc
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)) ?_
  generalize R.exp (R.abs u + -(R.exp (LbA a m) * R.exp (R.abs u))) = X
  unfold ofZ
  exact ⟨RE.eqv [R.abs u, X]
      (e1 := .add (.mul (.var 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 1))))))
      (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.var 1))) fun v => by qrc,
    RE.eqv [R.abs u, X]
      (e1 := .add (.mul (.var 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 1))))
        (.mul (.const 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.var 1)) (.neg (.mul (.const 0) (.const 0))))))
      (e2 := .const 0) fun v => by qrc⟩

/-- **`Re gD2A c m u = c(m+1) |u|² e^{|u| − λₘe^{|u|}}`.** -/
theorem gD2A_re (c : Nat → Int) (m : Nat) (u : R) :
    R.Eqv (gD2A a c m u).re (R.ofQ (ofInt (c (m + 1))) *
      (R.abs u * (R.abs u * R.exp (R.abs u + -(R.exp (LbA a m) * R.exp (R.abs u)))))) := by
  have e := (mul_respects (eqv_refl (ofR (R.abs u))) (gDA_real a c m u)).1
  refine R.eqv_trans e ?_
  generalize R.exp (R.abs u + -(R.exp (LbA a m) * R.exp (R.abs u))) = X
  exact RE.eqv [R.abs u, X]
    (e1 := .add (.mul (.var 0) (.mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.var 1))))
      (.neg (.mul (.const 0) (.const 0))))
    (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.mul (.var 0) (.var 1)))) fun v => by qrc

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **The upper bound of a term**: if `c(m+1) ≥ −t`, `e^{−1} ≤ E` and `4E² ≤ (j+1)²C`, then
  `Re ∫ gD2A a c m ≥ −t C Re T_{λₘ}(j + 2)`. -/
theorem termUB (m t j : Nat) {E C : Q} (hct : -((t : Nat) : Int) ≤ c (m + 1))
    (hE : R.Le (R.exp (-R.ofQ 1)) (R.ofQ E)) (hC : Q.Le (mq 4 * (E * E)) (mq ((j + 1) * (j + 1)) * C)) :
    R.Le (R.ofQ (-(mq t * C)) * (TT (LbA a m) (hlamA a m) ((j + 2 : Nat) : Int)).re)
      (termD2 a c hc m).re := by
  refine HInt_re_cmul_le _ _ _ _ _ fun u hu => ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (eE_re_abs _ _ hu))
    (R.le_of_le_of_eqv ?_ (R.eqv_symm (gD2A_re a c m u)))
  have ht := R.abs_nonneg u
  have hsq := sq_le_Cexp j hE hC ht
  generalize R.abs u = s at ht hsq ⊢
  generalize R.exp (LbA a m) * R.exp s = Y
  have eE' : R.Eqv (R.exp (R.ofQ (ofInt ((j + 2 : Nat) : Int)) * s + -Y))
      (R.exp (R.ofQ (mq (j + 1)) * s) * R.exp (s + -Y)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [s, Y]
      (e1 := .add (.mul (.const (ofInt ((j + 2 : Nat) : Int))) (.var 0)) (.neg (.var 1)))
      (e2 := .add (.mul (.const (mq (j + 1))) (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring)) (R.exp_add _ _)
  rw [show ((j + 2 : Nat) : Int) = ((j + 2 : Nat) : Int) from rfl] at eE'
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) eE') ?_
  generalize R.exp (R.ofQ (mq (j + 1)) * s) = X at hsq ⊢
  have hE0 := R.exp_nonneg (s + -Y)
  generalize R.exp (s + -Y) = E0 at hE0 ⊢
  have hP0 : R.Le (R.ofQ 0) (s * (s * E0)) := R.mul_nonneg ht (R.mul_nonneg ht hE0)
  have hPle : R.Le (s * (s * E0)) (R.ofQ C * (X * E0)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [s, E0] (e1 := .mul (.var 0) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qrc)) (R.le_trans
        (R.mul_le_mul_nonneg hsq hE0) (R.le_of_eqv (RE.eqv [X, E0]
          (e1 := .mul (.mul (.const C) (.var 0)) (.var 1)) (e2 := .mul (.const C) (.mul (.var 0) (.var 1)))
          fun v => by qrc)))
  have hq : Q.Le (-mq t) (ofInt (c (m + 1))) := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  generalize s * (s * E0) = P at hP0 hPle ⊢
  generalize X * E0 = W at hPle ⊢
  refine R.le_trans ?_ (R.mul_le_mul_nonneg (R.ofQ_le hq) hP0)
  refine R.le_trans (R.le_of_eqv (RE.eqv [W] (e1 := .mul (.const (-(mq t * C))) (.var 0))
    (e2 := .neg (.mul (.const (mq t)) (.mul (.const C) (.var 0)))) fun v => by qrc))
    (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hPle)) (R.le_of_eqv
      (RE.eqv [P] (e1 := .neg (.mul (.const (mq t)) (.var 0))) (e2 := .mul (.const (-mq t)) (.var 0))
        fun v => by qrc)))

/-- **The first term**: if `c(1) = 1`, `Re ∫ gD2A a c 0 ≥ 4e² Re T_{λ₀e²}(1)`. -/
theorem term0LB (h1 : c 1 = 1) :
    R.Le ((R.ofQ (mq 4) * R.exp (R.ofQ (mq 2))) * (TT (LbA a 0 + R.ofQ (mq 2)) (hlamA2 a) 1).re)
      (termD2 a c hc 0).re := by
  have hU := gD2A_locuc a hc 0
  have hD := rdecay_m (gD2A_tpb a hc) 0
  have hU' := locuc_shift hU (C := 2) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg 2))))
  have hD' : RDecay (fun u => gD2A a c 0 (u + R.ofQ (mq 2))) (2 * B * KA a 3) := fun n u hu =>
    hD n _ (R.le_trans hu (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (ofInt_nonneg _)))))
  have h1' : c (0 + 1) = 1 := h1
  have hre : ∀ u, R.Eqv (gD2A a c 0 u).re (R.abs u * (R.abs u * R.exp (R.abs u +
      -(R.exp (LbA a 0) * R.exp (R.abs u))))) := fun u => by
    have e := gD2A_re a c 0 u
    rw [h1'] at e
    exact R.eqv_trans e (RE.eqv [R.abs u * (R.abs u * R.exp (R.abs u + -(R.exp (LbA a 0) * R.exp (R.abs u))))]
      (e1 := .mul (.const (ofInt 1)) (.var 0)) (e2 := .var 0) fun v => by qrc)
  have hsh := HInt_re_shift2 hU hD hU' hD' fun u _ => R.le_of_le_of_eqv (R.mul_nonneg (R.abs_nonneg u)
    (R.mul_nonneg (R.abs_nonneg u) (R.exp_nonneg _))) (R.eqv_symm (hre u))
  refine R.le_trans ?_ hsh
  refine HInt_re_cmul_le _ _ _ _ _ fun u hu => ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (eE_re_abs _ _ hu))
    (R.le_of_le_of_eqv ?_ (R.eqv_symm (hre _)))
  have hs : R.Eqv (R.abs (u + R.ofQ (mq 2))) (R.abs u + R.ofQ (mq 2)) :=
    R.eqv_trans (R.abs_of_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide)) (R.add_le_add hu (R.ofQ_le (ofInt_nonneg _)))))
      (R.add_respects (R.eqv_symm (R.abs_of_nonneg hu)) (R.eqv_refl _))
  have ht := R.abs_nonneg u
  generalize R.abs (u + R.ofQ (mq 2)) = S at hs ⊢
  generalize R.abs u = t at ht hs ⊢
  -- `e^{S − λ₀e^S} = e² e^{t − λ₀e² eᵗ}`
  have eS : R.Eqv (R.exp S) (R.exp (R.ofQ (mq 2)) * R.exp t) :=
    R.eqv_trans (R.exp_respects (R.eqv_trans hs (RE.eqv [t] (e1 := .add (.var 0) (.const (mq 2)))
      (e2 := .add (.const (mq 2)) (.var 0)) fun v => by qrc))) (R.exp_add _ _)
  have eL : R.Eqv (R.exp (LbA a 0 + R.ofQ (mq 2))) (R.exp (LbA a 0) * R.exp (R.ofQ (mq 2))) := R.exp_add _ _
  have eX : R.Eqv (R.exp (S + -(R.exp (LbA a 0) * R.exp S)))
      (R.exp (R.ofQ (mq 2)) * R.exp (R.ofQ (ofInt 1) * t + -(R.exp (LbA a 0 + R.ofQ (mq 2)) * R.exp t))) := by
    refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
    refine R.eqv_trans (R.add_respects hs (R.neg_respects (R.mul_respects (R.eqv_refl _) eS))) ?_
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.mul_respects (R.eqv_symm eL) (R.eqv_refl _)))))
    exact RE.eqv [t, R.exp (LbA a 0), R.exp (R.ofQ (mq 2)), R.exp t]
      (e1 := .add (.add (.var 0) (.const (mq 2))) (.neg (.mul (.var 1) (.mul (.var 2) (.var 3)))))
      (e2 := .add (.const (mq 2)) (.add (.mul (.const (ofInt 1)) (.var 0))
        (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3))))) fun v => by qrc
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm eX))))
  have hZ := R.exp_nonneg (R.ofQ (ofInt 1) * t + -(R.exp (LbA a 0 + R.ofQ (mq 2)) * R.exp t))
  generalize R.exp (R.ofQ (ofInt 1) * t + -(R.exp (LbA a 0 + R.ofQ (mq 2)) * R.exp t)) = Z at hZ ⊢
  have h2S : R.Le (R.ofQ (mq 2)) S := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2))
    (e2 := .add (.const 0) (.const (mq 2))) fun v => by simp only [RE.ev]; decide)) (R.add_le_add ht (R.le_refl _))) (R.le_of_eqv (R.eqv_symm hs))
  have hSS := rmul_le2 h2S h2S (R.le_trans (R.ofQ_le (ofInt_nonneg 2)) h2S) (R.ofQ_le (ofInt_nonneg 2))
  have hW0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq 2)) * Z) := R.mul_nonneg (R.exp_nonneg _) hZ
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (mq 2)), Z]
    (e1 := .mul (.mul (.const (mq 4)) (.var 0)) (.var 1))
    (e2 := .mul (.mul (.const (mq 2)) (.const (mq 2))) (.mul (.var 0) (.var 1))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg hSS hW0) (R.le_of_eqv ?_))
  exact RE.eqv [S, R.exp (R.ofQ (mq 2)) * Z] (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1))
    (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) fun v => by qrc

end TBA

/-! ## Upper bounds of the ray integrals -/

/-- `TU k U P`: `T(1) ≤ UP`, `T(k+2) ≤ U(P + (k+1) T(k+1))`. -/
def TU : Nat → Q → Q → Q
  | 0, U, P => U * P
  | k + 1, U, P => U * (P + mq (k + 1) * TU k U P)

theorem TT_nonneg (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) (k : Int) :
    R.Le (R.ofQ 0) (TT L hlam k).re := by
  have h := HInt_re_nonneg (eE_locuc (vZ k) (ofR (R.exp L))) (eE_rdecay (norm_le_cxM (vZ k)) hlam)
    fun u _ => R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm (eE_real k (R.exp L) u).1)
  exact h

theorem TU_nonneg {U P : Q} (hU : Q.Le 0 U) (hP : Q.Le 0 P) : ∀ k, Q.Le 0 (TU k U P)
  | 0 => Q.mul_nonneg hU hP
  | k + 1 => Q.mul_nonneg hU (Q.add_nonneg hP (Q.mul_nonneg (ofInt_nonneg _) (TU_nonneg hU hP k)))

/-- **`Re T(k+1) ≤ TU k U P`** from `e^{−L} ≤ U`, `e^{−e^L} ≤ P`. -/
theorem TT_up (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) {U P : Q}
    (hU : R.Le (R.exp (-L)) (R.ofQ U)) (hP : R.Le (R.exp (-R.exp L)) (R.ofQ P)) (hU0 : Q.Le 0 U)
    (hP0 : Q.Le 0 P) : ∀ k : Nat, R.Le (TT L hlam ((k + 1 : Nat) : Int)).re (R.ofQ (TU k U P))
  | 0 => by
    show R.Le (TT L hlam 1).re (R.ofQ (U * P))
    have h1 := TT1 L hlam
    exact R.le_trans (R.le_of_eqv h1) (R.le_trans (rmul_le2 hU hP (R.ofQ_le hU0) (R.exp_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const U) (.const P)) (e2 := .const (U * P)) fun _ => Q.eqv_refl _)))
  | k + 1 => by
    have ih := TT_up L hlam hU hP hU0 hP0 k
    have h := cancelE L (TT_rec L hlam ((k + 1 + 1 : Nat) : Int))
    have ek : ((k + 1 + 1 : Nat) : Int) - 1 = ((k + 1 : Nat) : Int) := by omega
    rw [ek] at h
    have hT0 := TT_nonneg L hlam ((k + 1 : Nat) : Int)
    generalize (TT L hlam ((k + 1 : Nat) : Int)).re = T at ih hT0 h
    have hk : R.Le (R.ofQ (ofInt ((k + 1 : Nat) : Int)) * T) (R.ofQ (mq (k + 1)) * R.ofQ (TU k U P)) :=
      R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ih
    have hs := R.add_le_add hP hk
    have hn : R.Le (R.ofQ 0) (R.exp (-R.exp L) + R.ofQ (ofInt ((k + 1 : Nat) : Int)) * T) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
        fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.exp_nonneg _)
          (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hT0))
    have hm := rmul_le2 hU hs (R.ofQ_le hU0) hn
    refine R.le_trans (R.le_of_eqv h) (R.le_trans hm (R.le_of_eqv ?_))
    show R.Eqv _ (R.ofQ (U * (P + mq (k + 1) * TU k U P)))
    exact RE.eqv [] (e1 := .mul (.const U) (.add (.const P) (.mul (.const (mq (k + 1))) (.const (TU k U P)))))
      (e2 := .const (U * (P + mq (k + 1) * TU k U P))) fun _ => Q.eqv_refl _

end TDLean.Millennium.BSD.MCx

/-
  TDLean.Millennium.BSD41LTwoCx -- **BSD rank 2, conductor 53792: the certificate `Re I''(1) ≥ 50`, generic in
  the coefficients** (choice-free).

  Shift `a = 40` (`Ψ(u) = Φ(u − log 41) = Σ cₙ e^{−2πn eᵘ/√53792}`), `λₘ = β(m+1)/41 ≈ 0.02709(m+1)`. For any `c`
  with
  * `c 1 = 1`,
  * `c n ≥ −tN41 n` for `2 ≤ n ≤ 250` (`tN41`: the twenty-three `n ≤ 250` with `c41 n < 0`, at `−c41 n`),
  * `CBd c 6` (`|c(n)| ≤ 6n`),
  **`IvC41''_one_ge`**: `Re I''(1) ≥ 50`, and **`LamTwo''_one_ge41`**: `Re Λ''(1) ≥ 100` for `Λ = LamTwo 40 c`.

  Since `λ₀` is small, the first term is bounded below after dropping `[0, 3]` (not `[0, 2]`):
  * `HInt_re_shift3`, **`term0LB3`**: `Re ∫ gD2A a c 0 ≥ 9e³ Re T_{λ₀e³}(1) = 9 e^{−L₀} e^{−λ₀e³}`, and
    `term0_ge41`: `≥ 9·41·0.90025·0.5802 ≈ 192.7` (`e³ ≤ 20.0856`, `e^{0.5442} ≤ 1/0.5802`);
  * the head `2 ≤ n ≤ 250`: `−tN41(n) C_j T_{λ}(j+2)` (`termUB`, `TT_up` with `e^{−λₘ} ≤ (37/38)^{m+1}`),
    `≈ −119.2` in all;
  * the tail `n > 250`: `−A (37/38)ⁿ`, `A = 6·4E²·2·41·0.90033`, `≈ −11.3` in all.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD17LTwoCx5

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Dropping `[0, 3]` -/

theorem shift3_arg (i : Nat) (x : R) :
    R.Eqv (R.ofQ (mq (3 + i)) + x) ((R.ofQ (mq i) + x) + R.ofQ (mq 3)) :=
  RE.eqv [x] (e1 := .add (.const (mq (3 + i))) (.var 0))
    (e2 := .add (.add (.const (mq i)) (.var 0)) (.const (mq 3))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den]; push_cast; ring

/-- **Dropping `[0, 3]`**: `Re ∫_0^∞ f(u + 3) du ≤ Re ∫_0^∞ f` when `Re f ≥ 0` on `[0, ∞)`. -/
theorem HInt_re_shift3 {f : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (hU' : LocUC (fun u => f (u + R.ofQ (mq 3))) ω') (hD' : RDecay (fun u => f (u + R.ofQ (mq 3))) K')
    (h0 : ∀ u, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) (f u).re) :
    R.Le (HInt (fun u => f (u + R.ofQ (mq 3))) hU' hD').re (HInt f hU hD).re := by
  have sh := dLim_shiftM (hpiece_bound hU hD) 3
  have e2 : Eqv (dLim (fun i => hpiece f hU (3 + i)) (DBound_shift (hpiece_bound hU hD) 3))
      (HInt (fun u => f (u + R.ofQ (mq 3))) hU' hD') :=
    dLim_congr _ _ fun i => intI_congr _ _ _ _ _ _ fun τ => locuc_respects hU (shift3_arg i _)
  have hA : R.Le (R.ofQ 0) (esum (hpiece f hU) 3).re :=
    R.le_of_le_of_eqv (dsum_re_nonneg (fun n => intI_re_nonneg _ (Nat.le_refl 1) q_abs0 q_abs1
      (by unfold Q.Le; decide) fun y _ _ => h0 _ (argR_nonneg n y)) 2) (dsum_esum _ 2).1
  have e := eqv_trans sh (add_respects (eqv_refl _) e2)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e.1))
  generalize esum (hpiece f hU) 3 = A at hA ⊢
  generalize HInt (fun u => f (u + R.ofQ (mq 3))) hU' hD' = G
  exact R.le_trans (R.le_of_eqv (RE.eqv [G.re] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qrc)) (R.add_le_add hA (R.le_refl _))

section T3

variable (a : Nat)

/-- `λ₀ e³ ≥ 1/(a+1)`. -/
theorem hlamA3 : R.Le (R.ofQ (invSucc a)) (R.exp (LbA a 0 + R.ofQ (mq 3))) :=
  R.le_trans (hlamA a 0) (R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [LbA a 0] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _)
      (R.ofQ_le (ofInt_nonneg _)))))

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **The first term, dropping `[0, 3]`**: if `c(1) = 1`, `Re ∫ gD2A a c 0 ≥ 9e³ Re T_{λ₀e³}(1)`. -/
theorem term0LB3 (h1 : c 1 = 1) :
    R.Le ((R.ofQ (mq 9) * R.exp (R.ofQ (mq 3))) * (TT (LbA a 0 + R.ofQ (mq 3)) (hlamA3 a) 1).re)
      (termD2 a c hc 0).re := by
  have hU := gD2A_locuc a hc 0
  have hD := rdecay_m (gD2A_tpb a hc) 0
  have hU' := locuc_shift hU (C := 3) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg 3))))
  have hD' : RDecay (fun u => gD2A a c 0 (u + R.ofQ (mq 3))) (2 * B * KA a 3) := fun n u hu =>
    hD n _ (R.le_trans hu (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (ofInt_nonneg _)))))
  have h1' : c (0 + 1) = 1 := h1
  have hre : ∀ u, R.Eqv (gD2A a c 0 u).re (R.abs u * (R.abs u * R.exp (R.abs u +
      -(R.exp (LbA a 0) * R.exp (R.abs u))))) := fun u => by
    have e := gD2A_re a c 0 u
    rw [h1'] at e
    exact R.eqv_trans e (RE.eqv [R.abs u * (R.abs u * R.exp (R.abs u + -(R.exp (LbA a 0) * R.exp (R.abs u))))]
      (e1 := .mul (.const (ofInt 1)) (.var 0)) (e2 := .var 0) fun v => by qrc)
  have hsh := HInt_re_shift3 hU hD hU' hD' fun u _ => R.le_of_le_of_eqv (R.mul_nonneg (R.abs_nonneg u)
    (R.mul_nonneg (R.abs_nonneg u) (R.exp_nonneg _))) (R.eqv_symm (hre u))
  refine R.le_trans ?_ hsh
  refine HInt_re_cmul_le _ _ _ _ _ fun u hu => ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (eE_re_abs _ _ hu))
    (R.le_of_le_of_eqv ?_ (R.eqv_symm (hre _)))
  have hs : R.Eqv (R.abs (u + R.ofQ (mq 3))) (R.abs u + R.ofQ (mq 3)) :=
    R.eqv_trans (R.abs_of_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide)) (R.add_le_add hu (R.ofQ_le (ofInt_nonneg _)))))
      (R.add_respects (R.eqv_symm (R.abs_of_nonneg hu)) (R.eqv_refl _))
  have ht := R.abs_nonneg u
  generalize R.abs (u + R.ofQ (mq 3)) = S at hs ⊢
  generalize R.abs u = t at ht hs ⊢
  have eS : R.Eqv (R.exp S) (R.exp (R.ofQ (mq 3)) * R.exp t) :=
    R.eqv_trans (R.exp_respects (R.eqv_trans hs (RE.eqv [t] (e1 := .add (.var 0) (.const (mq 3)))
      (e2 := .add (.const (mq 3)) (.var 0)) fun v => by qrc))) (R.exp_add _ _)
  have eL : R.Eqv (R.exp (LbA a 0 + R.ofQ (mq 3))) (R.exp (LbA a 0) * R.exp (R.ofQ (mq 3))) := R.exp_add _ _
  have eX : R.Eqv (R.exp (S + -(R.exp (LbA a 0) * R.exp S)))
      (R.exp (R.ofQ (mq 3)) * R.exp (R.ofQ (ofInt 1) * t + -(R.exp (LbA a 0 + R.ofQ (mq 3)) * R.exp t))) := by
    refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
    refine R.eqv_trans (R.add_respects hs (R.neg_respects (R.mul_respects (R.eqv_refl _) eS))) ?_
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.mul_respects (R.eqv_symm eL) (R.eqv_refl _)))))
    exact RE.eqv [t, R.exp (LbA a 0), R.exp (R.ofQ (mq 3)), R.exp t]
      (e1 := .add (.add (.var 0) (.const (mq 3))) (.neg (.mul (.var 1) (.mul (.var 2) (.var 3)))))
      (e2 := .add (.const (mq 3)) (.add (.mul (.const (ofInt 1)) (.var 0))
        (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3))))) fun v => by qrc
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm eX))))
  have hZ := R.exp_nonneg (R.ofQ (ofInt 1) * t + -(R.exp (LbA a 0 + R.ofQ (mq 3)) * R.exp t))
  generalize R.exp (R.ofQ (ofInt 1) * t + -(R.exp (LbA a 0 + R.ofQ (mq 3)) * R.exp t)) = Z at hZ ⊢
  have h3S : R.Le (R.ofQ (mq 3)) S := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 3))
    (e2 := .add (.const 0) (.const (mq 3))) fun v => by simp only [RE.ev]; decide)) (R.add_le_add ht (R.le_refl _))) (R.le_of_eqv (R.eqv_symm hs))
  have hSS := rmul_le2 h3S h3S (R.le_trans (R.ofQ_le (ofInt_nonneg 3)) h3S) (R.ofQ_le (ofInt_nonneg 3))
  have hW0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq 3)) * Z) := R.mul_nonneg (R.exp_nonneg _) hZ
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (mq 3)), Z]
    (e1 := .mul (.mul (.const (mq 9)) (.var 0)) (.var 1))
    (e2 := .mul (.mul (.const (mq 3)) (.const (mq 3))) (.mul (.var 0) (.var 1))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg hSS hW0) (R.le_of_eqv ?_))
  exact RE.eqv [S, R.exp (R.ofQ (mq 3)) * Z] (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1))
    (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) fun v => by qrc

end T3

/-! ## The constants for `a = 40` -/

def r41 : Q := ⟨37, 38, by decide⟩
def eps41 : Q := ⟨5802, 10000, by decide⟩
def x41 : Q := ⟨5442, 10000, by decide⟩
def e3hi41 : Q := ⟨200856, 10000, by decide⟩

theorem expLbA40 (m : Nat) :
    R.Eqv (R.exp (LbA 40 m)) (R.exp lB * (R.ofQ (invSucc 40) * R.ofQ (mq (m + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat 40))) (R.exp_lnat m)) (R.mul_assoc _ _ _))

theorem expLbA40_neg (m : Nat) :
    R.Eqv (R.exp (-LbA 40 m)) (R.exp (-lB) * (R.ofQ (mq 41) * R.ofQ (invSucc m))) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat 40, R.lnat m]
    (e1 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2)))
    (e2 := .add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) fun v => by qrc)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnat 40))) (R.exp_neg_lnat m)) ?_)
  exact RE.eqv [R.exp (-lB)] (e1 := .mul (.mul (.var 0) (.const (mq (40 + 1)))) (.const (invSucc m)))
    (e2 := .mul (.var 0) (.mul (.const (mq 41)) (.const (invSucc m)))) fun v => by qrc

/-- `ιₘ ≤ Uₘ = 0.90033·41/(m+1)`. -/
abbrev Um41 (m : Nat) : Q := iq17 * (mq 41 * invSucc m)

theorem Um41_nonneg (m : Nat) : Q.Le 0 (Um41 m) :=
  Q.mul_nonneg (by unfold iq17; decide) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))

theorem iotaU41 (m : Nat) : R.Le (R.exp (-LbA 40 m)) (R.ofQ (Um41 m)) :=
  R.le_trans (R.le_of_eqv (expLbA40_neg m)) (R.le_trans (R.mul_le_mul_nonneg iota0_le
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const iq17) (.mul (.const (mq 41)) (.const (invSucc m)))) (e2 := .const (Um41 m))
      fun _ => Q.eqv_refl _)))

/-- `q₀ = 1.1106/41`. -/
abbrev q041 : Q := blo17 * invSucc 40

theorem lam_ge41 (m : Nat) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ q041) (R.exp (LbA 40 m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const q041))
    (e2 := .mul (.const blo17) (.mul (.const (invSucc 40)) (.const (mq (m + 1))))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg beta_ge17 (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
      (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLbA40 m))))

/-- `(37/38)ᵏ`. -/
def pw41 : Nat → Q
  | 0 => 1
  | k + 1 => pw41 k * r41

theorem pw41_nonneg : ∀ k, Q.Le 0 (pw41 k)
  | 0 => by unfold pw41; decide
  | k + 1 => Q.mul_nonneg (pw41_nonneg k) (by unfold r41; decide)

/-- `e^{−k q₀}`. -/
abbrev Gk41 (k : Nat) : R := R.exp (-(R.ofQ (mq k) * R.ofQ q041))

theorem Gk41_one_le : R.Le (Gk41 1) (R.ofQ r41) := by
  have h : R.Le (R.ofQ ⟨38, 37, by decide⟩) (R.exp (R.ofQ q041)) :=
    R.le_trans (R.ofQ_le (by unfold q041 blo17 invSucc; decide +kernel)) (R.exp_ofQ_ge q041 (K := 16) (by decide))
  refine R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq 1)) (.const q041)))
    (e2 := .neg (.const q041)) fun v => by qrc))) (exp_neg_hi h (by unfold r41; decide) (by unfold r41; decide))

theorem Gk41_succ (k : Nat) : R.Eqv (Gk41 (k + 1)) (Gk41 k * Gk41 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq (k + 1))) (.const q041)))
    (e2 := .add (.neg (.mul (.const (mq k)) (.const q041))) (.neg (.mul (.const (mq 1)) (.const q041))))
    fun v => by
      simp only [RE.ev]; generalize q041 = q; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; ring)) (R.exp_add _ _)

theorem Gk41_le : ∀ k, R.Le (Gk41 k) (R.ofQ (pw41 k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq 0)) (.const q041)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, mul_num]; decide))
      R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (Gk41_succ k)) (R.le_trans (rmul_le2 (Gk41_le k) Gk41_one_le
      (R.ofQ_le (pw41_nonneg k)) (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (pw41 k)) (.const r41)) (e2 := .const (pw41 (k + 1))) fun _ => Q.eqv_refl _)))

/-- `e^{−λₘ} ≤ (37/38)^{m+1}`. -/
theorem epsU41 (m : Nat) : R.Le (R.exp (-R.exp (LbA 40 m))) (R.ofQ (pw41 (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (lam_ge41 m))) (Gk41_le (m + 1))

/-- `max(0, −c41 n)` for `n ≤ 250`. -/
def tN41 (n : Nat) : Nat :=
  if n = 5 then 2 else if n = 9 then 3 else if n = 13 then 6 else if n = 17 then 2 else if n = 25 then 1
  else if n = 37 then 2 else if n = 49 then 7 else if n = 53 then 14 else if n = 61 then 10
  else if n = 73 then 6 else if n = 89 then 10 else if n = 97 then 18 else if n = 109 then 6
  else if n = 113 then 14 else if n = 121 then 11 else if n = 145 then 20 else if n = 149 then 14
  else if n = 157 then 22 else if n = 173 then 26 else if n = 197 then 2 else if n = 229 then 30
  else if n = 233 then 26 else if n = 241 then 30 else 0

/-- The exponent used for the term `n` (`t² ≤ C_j e^{(j+1)t}`). -/
def jT41 (n : Nat) : Nat :=
  if n ≤ 17 then 0 else if n ≤ 53 then 1 else if n ≤ 97 then 2 else if n ≤ 145 then 3 else if n ≤ 173 then 4
  else 5

section Cert

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- The head bound of the term `m`. -/
def hdT41 (m : Nat) : Q :=
  -(mq (tN41 (m + 1)) * Cq17 (jT41 (m + 1)) * TU (jT41 (m + 1) + 1) (Um41 m) (pw41 (m + 1)))

/-- **The terms `1 ≤ m`**, from `c(m+1) ≥ −t`. -/
theorem termQ41 (m t j : Nat) (hct : -((t : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (-(mq t * Cq17 j * TU (j + 1) (Um41 m) (pw41 (m + 1))))) (termD2 40 c hc m).re := by
  have h := termUB 40 c hc m t j hct einv_le17 (Cq17_ok j)
  have hT := TT_up (LbA 40 m) (hlamA 40 m) (iotaU41 m) (epsU41 m) (Um41_nonneg m) (pw41_nonneg (m + 1)) (j + 1)
  have htC : Q.Le 0 (mq t * Cq17 j) := Q.mul_nonneg (ofInt_nonneg _) (Cq17_nonneg j)
  refine R.le_trans ?_ h
  generalize (TT (LbA 40 m) (hlamA 40 m) ((j + 2 : Nat) : Int)).re = T at hT ⊢
  generalize mq t * Cq17 j = k at htC ⊢
  generalize TU (j + 1) (Um41 m) (pw41 (m + 1)) = V at hT ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(k * V))) (e2 := .neg (.mul (.const k) (.const V)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le htC) hT))
      (R.le_of_eqv (RE.eqv [T] (e1 := .neg (.mul (.const k) (.var 0))) (e2 := .mul (.const (-k)) (.var 0))
        fun v => by qrc)))

/-- **The first term**: `Re ∫ gD2A 40 c 0 ≥ 9·41·0.90025·0.5802`. -/
theorem term0_ge41 (h1 : c 1 = 1) :
    R.Le (R.ofQ (mq 9 * (mq 41 * ilo17) * eps41)) (termD2 40 c hc 0).re := by
  refine R.le_trans ?_ (term0LB3 40 c hc h1)
  have hT := TT1 (LbA 40 0 + R.ofQ (mq 3)) (hlamA3 40)
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hT)))
  have e1 : R.Eqv (R.exp (R.ofQ (mq 3)) * R.exp (-(LbA 40 0 + R.ofQ (mq 3)))) (R.exp (-LbA 40 0)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [LbA 40 0]
      (e1 := .add (.const (mq 3)) (.neg (.add (.var 0) (.const (mq 3))))) (e2 := .neg (.var 0)) fun v => by qrc))
  have hi : R.Le (R.ofQ (mq 41 * ilo17)) (R.exp (-LbA 40 0)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 41 * ilo17))
      (e2 := .mul (.const ilo17) (.mul (.const (mq 41)) (.const (invSucc 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)) (R.mul_le_mul_nonneg iota0_ge
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))))
      (R.le_of_eqv (R.eqv_symm (expLbA40_neg 0)))
  have hL : R.Le (R.exp (LbA 40 0 + R.ofQ (mq 3))) (R.ofQ x41) := by
    refine R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.le_trans (rmul_le2 (R.le_trans (R.le_of_eqv (expLbA40 0))
      (R.mul_le_mul_nonneg expLB_le' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))))
      (R.le_trans (R.exp_ofQ_le (mq 3) (K := 30) (by decide)) (R.ofQ_le (show Q.Le _ e3hi41 by
        unfold e3hi41; decide +kernel)))
      (R.mul_nonneg (R.ofQ_le (by unfold qbU; decide)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
        (R.ofQ_le (ofInt_nonneg _)))) (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.mul (.const qbU) (.mul (.const (invSucc 40)) (.const (mq (0 + 1))))) (.const e3hi41))
          (e2 := .const (qbU * invSucc 40 * e3hi41)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
          (R.ofQ_le (by unfold qbU e3hi41 x41; decide +kernel))))
  have he : R.Le (R.ofQ eps41) (R.exp (-R.exp (LbA 40 0 + R.ofQ (mq 3)))) :=
    exp_neg_lo (R.le_trans (R.exp_mono hL) (R.exp_ofQ_le x41 (K := 16) (by decide)))
      (by unfold eps41 x41; decide +kernel) (by unfold eps41; decide)
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (mq 41 * ilo17)) := R.ofQ_le (by unfold ilo17; decide)
  have hm := rmul_le2 hi he (R.le_trans hi0 hi) (R.ofQ_le (by unfold eps41; decide))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 9)) hm)
    (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (mq 9 * (mq 41 * ilo17) * eps41))
      (e2 := .mul (.const (mq 9)) (.mul (.const (mq 41 * ilo17)) (.const eps41))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide
  · refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _))) ?_
    exact RE.eqv [R.exp (R.ofQ (mq 3)), R.exp (-(LbA 40 0 + R.ofQ (mq 3))), R.exp (-R.exp (LbA 40 0 + R.ofQ (mq 3)))]
      (e1 := .mul (.const (mq 9)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (e2 := .mul (.mul (.const (mq 9)) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qrc

/-! ## The sum -/

/-- The lower bounds of the partial sums, `N ≤ 249`. -/
def Lw41 : Nat → Q
  | 0 => mq 9 * (mq 41 * ilo17) * eps41
  | N + 1 => if tN41 (N + 1 + 1) = 0 then Lw41 N else Lw41 N + hdT41 (N + 1)

theorem head_sum41 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 250 → -((tN41 n : Nat) : Int) ≤ c n) :
    ∀ N, N ≤ 249 → R.Le (R.ofQ (Lw41 N)) (dsum (termD2 40 c hc) N).re
  | 0, _ => term0_ge41 c hc h1
  | N + 1, h => by
    have ih := head_sum41 h1 hneg N (by omega)
    have ht := termQ41 c hc (N + 1) (tN41 (N + 1 + 1)) (jT41 (N + 1 + 1)) (hneg _ (by omega) (by omega))
    show R.Le (R.ofQ (if tN41 (N + 1 + 1) = 0 then Lw41 N else Lw41 N + hdT41 (N + 1)))
      ((dsum (termD2 40 c hc) N).re + (termD2 40 c hc (N + 1)).re)
    by_cases h0 : tN41 (N + 1 + 1) = 0
    · rw [if_pos h0]
      rw [h0] at ht
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw41 N)) (e2 := .add (.const (Lw41 N)) (.const 0))
        fun v => by qrc)) (R.add_le_add ih (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
          (e2 := .const (-(mq 0 * Cq17 (jT41 (N + 1 + 1)) * TU (jT41 (N + 1 + 1) + 1) (Um41 (N + 1))
            (pw41 (N + 1 + 1))))) fun v => by
              simp only [RE.ev]; generalize Cq17 _ = x; generalize TU _ _ _ = y
              unfold Q.Eqv mq ofInt
              simp only [neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
                show (0 : Q).den = 1 from rfl]; push_cast; ring)) ht))
    · rw [if_neg h0]
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw41 N + hdT41 (N + 1)))
        (e2 := .add (.const (Lw41 N)) (.const (hdT41 (N + 1)))) fun _ => Q.eqv_refl _)) (R.add_le_add ih ht)

/-- `A = 6 · 4E² · 2 · 41 · 0.90033`. -/
abbrev A41 : Q := mq 6 * Cq17 0 * mq 2 * (mq 41 * iq17)

theorem keyA41 (m : Nat) (x : Q) :
    Q.Eqv (mq (6 * (m + 1)) * Cq17 0 * (mq 2 * (Um41 m * x))) (A41 * x) := by
  unfold A41 Um41 Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den]
  generalize Cq17 0 = C
  generalize iq17 = I
  push_cast
  ring

theorem Um41_le_one {m : Nat} (hm : 40 ≤ m) : R.Le (R.ofQ (Um41 m)) (R.ofQ 1) := by
  refine R.ofQ_le ?_
  unfold Um41 iq17 Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- **The tail terms**: `Re ∫ gD2A 40 c m ≥ −A (37/38)^{m+1}` for `m ≥ 40`, from `|c(n)| ≤ 6n`. -/
theorem tail_term41 (h6 : CBd c 6) {m : Nat} (hm : 40 ≤ m) :
    R.Le (-(R.ofQ A41 * R.ofQ (pw41 (m + 1)))) (termD2 40 c hc m).re := by
  have hct : -(((6 * (m + 1) : Nat)) : Int) ≤ c (m + 1) := by
    have h := h6 m
    generalize c (m + 1) = z at h ⊢
    rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = k at h ⊢ <;> push_cast <;> omega
  have h := termUB 40 c hc m (6 * (m + 1)) 0 hct einv_le17 (Cq17_ok 0)
  have hT := TT_up (LbA 40 m) (hlamA 40 m) (iotaU41 m) (epsU41 m) (Um41_nonneg m) (pw41_nonneg (m + 1)) 1
  have hU1 := Um41_le_one hm
  have hU0 := R.ofQ_le (Um41_nonneg m)
  have hP0 := R.ofQ_le (pw41_nonneg (m + 1))
  have hT2 : R.Le (TT (LbA 40 m) (hlamA 40 m) ((0 + 2 : Nat) : Int)).re
      (R.ofQ (mq 2) * (R.ofQ (Um41 m) * R.ofQ (pw41 (m + 1)))) := by
    refine R.le_trans hT (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (TU 1 (Um41 m) (pw41 (m + 1))))
      (e2 := .mul (.const (Um41 m)) (.add (.const (pw41 (m + 1))) (.mul (.const (mq 1))
        (.mul (.const (Um41 m)) (.const (pw41 (m + 1))))))) fun _ => Q.eqv_refl _)) ?_)
    refine R.le_trans (R.mul_le_mul_left' hU0 (R.add_le_add (R.le_refl _) (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg hU1 hP0)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ (Um41 m), R.ofQ (pw41 (m + 1))]
      (e1 := .mul (.var 0) (.add (.var 1) (.mul (.const (mq 1)) (.mul (.const 1) (.var 1)))))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc
  have htC : Q.Le 0 (mq (6 * (m + 1)) * Cq17 0) := Q.mul_nonneg (ofInt_nonneg _) (Cq17_nonneg 0)
  refine R.le_trans ?_ h
  generalize (TT (LbA 40 m) (hlamA 40 m) ((0 + 2 : Nat) : Int)).re = T at hT2 ⊢
  refine R.le_trans ?_ (R.le_trans (R.le_of_eqv (RE.eqv [T] (e1 := .neg (.mul (.const (mq (6 * (m + 1)) * Cq17 0))
    (.var 0))) (e2 := .mul (.const (-(mq (6 * (m + 1)) * Cq17 0))) (.var 0)) fun v => by qrc)) (R.le_refl _))
  refine R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le htC) hT2) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (pw41 (m + 1))]
    (e1 := .mul (.const (mq (6 * (m + 1)) * Cq17 0)) (.mul (.const (mq 2)) (.mul (.const (Um41 m)) (.var 0))))
    (e2 := .mul (.const A41) (.var 0)) fun v => by
      simp only [RE.ev]
      exact keyA41 m (v 0)

/-- `C = Lw 249 − 38 A (37/38)^{251}`. -/
def Cc41 : Q := Lw41 249 + -(mq 38 * A41 * pw41 251)

theorem tail_sum41 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 250 → -((tN41 n : Nat) : Int) ≤ c n) (h6 : CBd c 6) :
    ∀ d, R.Le (R.ofQ Cc41 + R.ofQ (mq 38 * A41) * R.ofQ (pw41 (249 + d + 2))) (dsum (termD2 40 c hc) (249 + d)).re
  | 0 => by
    have h := head_sum41 c hc h1 hneg 249 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ Cc41 + R.ofQ (mq 38 * A41) * R.ofQ (pw41 251)) (R.ofQ (Lw41 249)) := by
      unfold Cc41
      generalize Lw41 249 = x
      generalize pw41 251 = b
      generalize mq 38 * A41 = k
      exact RE.eqv [] (e1 := .add (.const (x + -(k * b))) (.mul (.const k) (.const b)))
        (e2 := .const x) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sum41 h1 hneg h6 d
    have hT : R.Le (-(R.ofQ A41 * R.ofQ (pw41 (249 + d + 2)))) (termD2 40 c hc (249 + d + 1)).re :=
      tail_term41 c hc h6 (m := 249 + d + 1) (by omega)
    have key : R.Eqv (R.ofQ Cc41 + R.ofQ (mq 38 * A41) * R.ofQ (pw41 (249 + d + 2) * r41))
        ((R.ofQ Cc41 + R.ofQ (mq 38 * A41) * R.ofQ (pw41 (249 + d + 2))) + -(R.ofQ A41 * R.ofQ (pw41 (249 + d + 2)))) := by
      generalize pw41 (249 + d + 2) = P
      generalize Cc41 = C
      generalize A41 = K
      exact RE.eqv [] (e1 := .add (.const C) (.mul (.const (mq 38 * K)) (.const (P * r41))))
        (e2 := .add (.add (.const C) (.mul (.const (mq 38 * K)) (.const P))) (.neg (.mul (.const K) (.const P))))
        fun v => by
          simp only [RE.ev]; unfold r41 Q.Eqv mq ofInt
          simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
          push_cast; ring
    have h := R.le_trans (R.le_of_eqv key) (R.add_le_add ih hT)
    exact h

set_option maxRecDepth 100000 in
theorem Cc41_ge : Q.Le (mq 50) Cc41 := by
  unfold Cc41; decide +kernel

/-- **`Re I''(1) ≥ 50`** for `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√53792}`, from `c 1 = 1`, `c n ≥ −tN41 n`
  (`2 ≤ n ≤ 250`) and `|c(n)| ≤ 6n`. -/
theorem IvC41''_one_ge (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 250 → -((tN41 n : Nat) : Int) ≤ c n)
    (h6 : CBd c 6) : R.Le (R.ofQ (mq 50)) (IvCA'' 40 c hc oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCA''_tsum 40 c hc).1))
  refine dLim_re_ge _ 249 fun N hN => ?_
  obtain ⟨d, rfl⟩ : ∃ d, N = 249 + d := ⟨N - 249, by omega⟩
  refine R.le_trans (R.ofQ_le Cc41_ge) (R.le_trans ?_ (tail_sum41 c hc h1 hneg h6 d))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const Cc41) (e2 := .add (.const Cc41) (.const 0))
    fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le hA) (R.ofQ_le (pw41_nonneg _))))
where
  hA : Q.Le 0 (mq 38 * A41) := Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg
    (ofInt_nonneg _) (Cq17_nonneg 0)) (ofInt_nonneg _)) (Q.mul_nonneg (ofInt_nonneg _) (by unfold iq17; decide)))

/-- **`Re Λ''(1) ≥ 100`** for `Λ = LamTwo 40 c` (`Λ''(1) = 2 I''(1)`). -/
theorem LamTwo''_one_ge41 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 250 → -((tN41 n : Nat) : Int) ≤ c n)
    (h6 : CBd c 6) : R.Le (R.ofQ (mq 100)) (LamTwo'' 40 c hc oneB).re := by
  have h := IvC41''_one_ge c hc h1 hneg h6
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 100))
    (e2 := .add (.const (mq 50)) (.const (mq 50))) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
    (R.add_le_add h h)) (R.le_of_eqv (R.eqv_symm (LamTwo''_one 40 c hc).1))

end Cert

end TDLean.Millennium.BSD.MCx

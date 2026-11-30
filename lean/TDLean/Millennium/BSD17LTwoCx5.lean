/-
  TDLean.Millennium.BSD17LTwoCx5 -- **BSD rank 2, conductor 9248: the certificate `Re I''(1) ≥ 10`, generic in
  the coefficients** (choice-free, part 5).

  Shift `a = 16` (`Ψ(u) = Φ(u − log 17) = Σ cₙ e^{−2πn eᵘ/√9248}`), `λₘ = β(m+1)/17`, `β = 2π/√32`. For any `c` with
  * `c 1 = 1`,
  * `c n ≥ −tN17 n` for `2 ≤ n ≤ 180` (`tN17`: the sixteen `n ≤ 180` with `aₙ(y² = x³ − 17x) < 0`, at `−aₙ`;
    in particular `c n ≥ 0` for every other `n ≤ 180`),
  * `CBd c 256` (`|c(n)| ≤ 256 n`),
  **`IvC17''_one_ge`**: `Re I''(1) ≥ 10`, and **`LamTwo''_one_ge`**: `Re Λ''(1) ≥ 20` for `Λ = LamTwo 16 c`.

  The numbers: `e^{−lB} ≤ 0.90033` (from `8β² = π²`, `π ≥ 3.1415926534`), `β ≤ 1.1108`, `e^{−1} ≤ 0.36788`,
  `e^{−β/17} ≤ 15/16`, `e² ≤ 7.3891`, `e^{0.483} ≤ 1.6207`:
  * the first term `≥ 4 e^{−L₀} e^{−λ₀e²} ≥ 4·17·0.90025·0.6169 ≈ 37.77` (`term0_ge17`);
  * the head `2 ≤ n ≤ 180`: `−tN17(n) C_j T_{λ}(j+2)` with `t² ≤ C_j e^{(j+1)t}` and `T` from its recursion
    (`head_term17`), `≈ −26.2` in all;
  * the tail `n > 180`: `−A (15/16)ⁿ`, `A = 256·4e^{−2}·2·17·0.90033` (`tail_term17`), `≤ 0.6` in all.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD17LTwoCx4
import TDLean.Millennium.BSD800LOneCx4

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The constants -/

def iq17 : Q := ⟨90033, 100000, by decide⟩
def ilo17 : Q := ⟨90025, 100000, by decide⟩
def blo17 : Q := ⟨11106, 10000, by decide⟩
def r17 : Q := ⟨15, 16, by decide⟩
def E117 : Q := ⟨36788, 100000, by decide⟩
def eps17 : Q := ⟨6169, 10000, by decide⟩
def x17 : Q := ⟨483, 1000, by decide⟩
def e2hi17 : Q := ⟨73891, 10000, by decide⟩
/-- `1/π_lo²`. -/
def kpi17 : Q := ⟨10000000000 * 10000000000, (31415926534 * 31415926534 : Nat), by decide⟩

/-- `e^{−lB} e^{−lB} π² = 8`. -/
theorem iota0_sq : R.Eqv (R.exp (-lB) * R.exp (-lB) * (R.pi * R.pi)) (R.ofQ (mq 8)) := by
  have hb : R.Eqv (R.exp lB * R.exp (-lB)) (R.ofQ 1) := R.exp_mul_exp_neg lB
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm expLB_sq)) ?_
  generalize R.exp lB = b at hb
  generalize R.exp (-lB) = i at hb ⊢
  refine R.eqv_trans (RE.eqv [i, b] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq 8))
    (.mul (.var 1) (.var 1)))) (e2 := .mul (.const (mq 8)) (.mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0))))
    fun v => by qrc) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hb hb)) ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 8)) (.mul (.const 1) (.const 1))) (e2 := .const (mq 8))
    fun v => by simp only [RE.ev]; decide

/-- **`e^{−lB} ≤ 0.90033`**. -/
theorem iota0_le : R.Le (R.exp (-lB)) (R.ofQ iq17) := by
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (ofInt_nonneg 3)) three_le_pi
  have hpp : R.Le (R.ofQ (qpiL + qpiL) * R.ofQ (qpiL + qpiL)) (R.pi * R.pi) :=
    rmul_le2 pi_ge_cert pi_ge_cert hpi0 (R.ofQ_le (by decide))
  have hii := R.mul_self_nonneg (R.exp (-lB))
  have h1 : R.Le (R.exp (-lB) * R.exp (-lB) * (R.ofQ (qpiL + qpiL) * R.ofQ (qpiL + qpiL))) (R.ofQ (mq 8)) :=
    R.le_trans (R.mul_le_mul_left' hii hpp) (R.le_of_eqv iota0_sq)
  refine R.le_of_sq_le_q (by decide) (R.exp_nonneg _) ?_
  generalize R.exp (-lB) * R.exp (-lB) = X at h1 hii ⊢
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold kpi17 Q.Le; decide)) h1)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const kpi17) (.const (mq 8))) (e2 := .const (kpi17 * mq 8))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le (show Q.Le (kpi17 * mq 8) (iq17 * iq17) by
        unfold kpi17 iq17 mq ofInt; decide +kernel)) (R.le_of_eqv (RE.eqv [] (e1 := .const (iq17 * iq17))
          (e2 := .mul (.const iq17) (.const iq17)) fun _ => Q.eqv_refl _)))))
  exact RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const kpi17) (.mul (.var 0) (.mul (.const (qpiL + qpiL))
    (.const (qpiL + qpiL))))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold kpi17 qpiL Q.Eqv
      simp only [mul_num, mul_den, add_num, add_den]; push_cast; ring

/-- `β ≥ 1.1106`. -/
theorem beta_ge17 : R.Le (R.ofQ blo17) (R.exp lB) :=
  R.le_trans (exp_neg_lo iota0_le (by unfold blo17 iq17; decide) (by unfold blo17; decide))
    (R.le_of_eqv (R.exp_respects (RE.eqv [lB] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc)))

/-- `e^{−lB} ≥ 0.90025`. -/
theorem iota0_ge : R.Le (R.ofQ ilo17) (R.exp (-lB)) :=
  exp_neg_lo expLB_le' (by unfold ilo17 qbU; decide) (by unfold ilo17; decide)

/-- `e^{−1} ≤ 0.36788`. -/
theorem einv_le17 : R.Le (R.exp (-R.ofQ 1)) (R.ofQ E117) :=
  exp_neg_hi (R.exp_ofQ_ge 1 (K := 20) (by decide)) (by unfold E117; decide +kernel) (by unfold E117; decide)

/-! ## `λₘ`, `ιₘ = 1/λₘ`, `e^{−λₘ}` -/

theorem expLbA16 (m : Nat) :
    R.Eqv (R.exp (LbA 16 m)) (R.exp lB * (R.ofQ (invSucc 16) * R.ofQ (mq (m + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat 16))) (R.exp_lnat m)) (R.mul_assoc _ _ _))

theorem expLbA16_neg (m : Nat) :
    R.Eqv (R.exp (-LbA 16 m)) (R.exp (-lB) * (R.ofQ (mq 17) * R.ofQ (invSucc m))) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat 16, R.lnat m]
    (e1 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2)))
    (e2 := .add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) fun v => by qrc)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnat 16))) (R.exp_neg_lnat m)) ?_)
  exact RE.eqv [R.exp (-lB)] (e1 := .mul (.mul (.var 0) (.const (mq (16 + 1)))) (.const (invSucc m)))
    (e2 := .mul (.var 0) (.mul (.const (mq 17)) (.const (invSucc m)))) fun v => by qrc

/-- `ιₘ ≤ Uₘ = 0.90033·17/(m+1)`. -/
abbrev Um17 (m : Nat) : Q := iq17 * (mq 17 * invSucc m)

theorem Um17_nonneg (m : Nat) : Q.Le 0 (Um17 m) :=
  Q.mul_nonneg (by unfold iq17; decide) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))

theorem iotaU17 (m : Nat) : R.Le (R.exp (-LbA 16 m)) (R.ofQ (Um17 m)) :=
  R.le_trans (R.le_of_eqv (expLbA16_neg m)) (R.le_trans (R.mul_le_mul_nonneg iota0_le
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const iq17) (.mul (.const (mq 17)) (.const (invSucc m)))) (e2 := .const (Um17 m))
      fun _ => Q.eqv_refl _)))

/-- `q₀ = 1.1106/17`. -/
abbrev q017 : Q := blo17 * invSucc 16

theorem lam_ge17 (m : Nat) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ q017) (R.exp (LbA 16 m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const q017))
    (e2 := .mul (.const blo17) (.mul (.const (invSucc 16)) (.const (mq (m + 1))))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg beta_ge17 (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
      (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLbA16 m))))

/-- `(15/16)ᵏ`. -/
def p16 : Nat → Q
  | 0 => 1
  | k + 1 => p16 k * r17

theorem p16_nonneg : ∀ k, Q.Le 0 (p16 k)
  | 0 => by unfold p16; decide
  | k + 1 => Q.mul_nonneg (p16_nonneg k) (by unfold r17; decide)

/-- `e^{−k q₀}`. -/
abbrev Gk (k : Nat) : R := R.exp (-(R.ofQ (mq k) * R.ofQ q017))

theorem Gk1_le : R.Le (Gk 1) (R.ofQ r17) := by
  have h : R.Le (R.ofQ ⟨16, 15, by decide⟩) (R.exp (R.ofQ q017)) :=
    R.le_trans (R.ofQ_le (by unfold q017 blo17 invSucc; decide +kernel)) (R.exp_ofQ_ge q017 (K := 16) (by decide))
  refine R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq 1)) (.const q017)))
    (e2 := .neg (.const q017)) fun v => by qrc))) (exp_neg_hi h (by unfold r17; decide) (by unfold r17; decide))

theorem Gk_succ (k : Nat) : R.Eqv (Gk (k + 1)) (Gk k * Gk 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq (k + 1))) (.const q017)))
    (e2 := .add (.neg (.mul (.const (mq k)) (.const q017))) (.neg (.mul (.const (mq 1)) (.const q017))))
    fun v => by
      simp only [RE.ev]; generalize q017 = q; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; ring)) (R.exp_add _ _)

theorem Gk_le : ∀ k, R.Le (Gk k) (R.ofQ (p16 k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq 0)) (.const q017)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, mul_num]; decide))
      R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (Gk_succ k)) (R.le_trans (rmul_le2 (Gk_le k) Gk1_le
      (R.ofQ_le (p16_nonneg k)) (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (p16 k)) (.const r17)) (e2 := .const (p16 (k + 1))) fun _ => Q.eqv_refl _)))

/-- `e^{−λₘ} ≤ (15/16)^{m+1}`. -/
theorem epsU17 (m : Nat) : R.Le (R.exp (-R.exp (LbA 16 m))) (R.ofQ (p16 (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (lam_ge17 m))) (Gk_le (m + 1))

/-! ## The constants `C_j` -/

/-- `C_j = 4 E² / (j+1)²` (`t² ≤ C_j e^{(j+1)t}`). -/
abbrev Cq17 (j : Nat) : Q := mq 4 * (E117 * E117) * invj2 j

theorem Cq17_ok (j : Nat) : Q.Le (mq 4 * (E117 * E117)) (mq ((j + 1) * (j + 1)) * Cq17 j) := by
  apply Q.le_of_eqv
  unfold Cq17 invj2 Q.Eqv mq ofInt
  simp only [mul_num, mul_den]
  generalize E117 = E
  push_cast; ring

theorem Cq17_nonneg (j : Nat) : Q.Le 0 (Cq17 j) :=
  Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (by unfold E117; decide))
    (by unfold invj2 Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega)

/-! ## The coefficient table -/

/-- `max(0, −aₙ)` for `y² = x³ − 17x`, `n ≤ 180`. -/
def tN17 (n : Nat) : Nat :=
  if n = 5 then 4 else if n = 9 then 3 else if n = 13 then 6 else if n = 29 then 4 else if n = 37 then 12
  else if n = 41 then 8 else if n = 49 then 7 else if n = 53 then 14 else if n = 61 then 12
  else if n = 73 then 16 else if n = 89 then 10 else if n = 109 then 20 else if n = 113 then 16
  else if n = 121 then 11 else if n = 125 then 24 else if n = 173 then 4 else 0

/-- The exponent used for the term `n` (`t² ≤ C_j e^{(j+1)t}`). -/
def jT17 (n : Nat) : Nat :=
  if n = 5 then 0 else if n = 9 then 1 else if n = 13 then 1 else if n ≤ 41 then 2 else if n ≤ 61 then 3
  else if n ≤ 73 then 4 else 5

section Cert

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- The head bound of the term `m`. -/
def hdT17 (m : Nat) : Q :=
  -(mq (tN17 (m + 1)) * Cq17 (jT17 (m + 1)) * TU (jT17 (m + 1) + 1) (Um17 m) (p16 (m + 1)))

/-- **The terms `1 ≤ m`**, from `c(m+1) ≥ −t`. -/
theorem termQ17 (m t j : Nat) (hct : -((t : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (-(mq t * Cq17 j * TU (j + 1) (Um17 m) (p16 (m + 1))))) (termD2 16 c hc m).re := by
  have h := termUB 16 c hc m t j hct einv_le17 (Cq17_ok j)
  have hT := TT_up (LbA 16 m) (hlamA 16 m) (iotaU17 m) (epsU17 m) (Um17_nonneg m) (p16_nonneg (m + 1)) (j + 1)
  have htC : Q.Le 0 (mq t * Cq17 j) := Q.mul_nonneg (ofInt_nonneg _) (Cq17_nonneg j)
  refine R.le_trans ?_ h
  generalize (TT (LbA 16 m) (hlamA 16 m) ((j + 2 : Nat) : Int)).re = T at hT ⊢
  generalize mq t * Cq17 j = k at htC ⊢
  generalize TU (j + 1) (Um17 m) (p16 (m + 1)) = V at hT ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(k * V))) (e2 := .neg (.mul (.const k) (.const V)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le htC) hT))
      (R.le_of_eqv (RE.eqv [T] (e1 := .neg (.mul (.const k) (.var 0))) (e2 := .mul (.const (-k)) (.var 0))
        fun v => by qrc)))

/-- **The first term**: `Re ∫ gD2A 16 c 0 ≥ 4·17·0.90025·0.6169`. -/
theorem term0_ge17 (h1 : c 1 = 1) :
    R.Le (R.ofQ (mq 4 * (mq 17 * ilo17) * eps17)) (termD2 16 c hc 0).re := by
  refine R.le_trans ?_ (term0LB 16 c hc h1)
  have hT := TT1 (LbA 16 0 + R.ofQ (mq 2)) (hlamA2 16)
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hT)))
  -- `e² e^{−(L₀+2)} = e^{−L₀}`
  have e1 : R.Eqv (R.exp (R.ofQ (mq 2)) * R.exp (-(LbA 16 0 + R.ofQ (mq 2)))) (R.exp (-LbA 16 0)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [LbA 16 0]
      (e1 := .add (.const (mq 2)) (.neg (.add (.var 0) (.const (mq 2))))) (e2 := .neg (.var 0)) fun v => by qrc))
  -- `e^{−L₀} ≥ 17·0.90025`
  have hi : R.Le (R.ofQ (mq 17 * ilo17)) (R.exp (-LbA 16 0)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 17 * ilo17))
      (e2 := .mul (.const ilo17) (.mul (.const (mq 17)) (.const (invSucc 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)) (R.mul_le_mul_nonneg iota0_ge
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))))
      (R.le_of_eqv (R.eqv_symm (expLbA16_neg 0)))
  -- `e^{−λ₀e²} ≥ 0.6169`
  have hL : R.Le (R.exp (LbA 16 0 + R.ofQ (mq 2))) (R.ofQ x17) := by
    refine R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.le_trans (rmul_le2 (R.le_trans (R.le_of_eqv (expLbA16 0))
      (R.mul_le_mul_nonneg expLB_le' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))))
      (R.le_trans (R.exp_ofQ_le (mq 2) (K := 20) (by decide)) (R.ofQ_le (show Q.Le _ e2hi17 by
        unfold e2hi17; decide +kernel)))
      (R.mul_nonneg (R.ofQ_le (by unfold qbU; decide)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
        (R.ofQ_le (ofInt_nonneg _)))) (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.mul (.const qbU) (.mul (.const (invSucc 16)) (.const (mq (0 + 1))))) (.const e2hi17))
          (e2 := .const (qbU * invSucc 16 * e2hi17)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
          (R.ofQ_le (by unfold qbU e2hi17 x17; decide +kernel))))
  have he : R.Le (R.ofQ eps17) (R.exp (-R.exp (LbA 16 0 + R.ofQ (mq 2)))) :=
    exp_neg_lo (R.le_trans (R.exp_mono hL) (R.exp_ofQ_le x17 (K := 16) (by decide)))
      (by unfold eps17 x17; decide +kernel) (by unfold eps17; decide)
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (mq 17 * ilo17)) := R.ofQ_le (by unfold ilo17; decide)
  have hm := rmul_le2 hi he (R.le_trans hi0 hi) (R.ofQ_le (by unfold eps17; decide))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) hm)
    (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (mq 4 * (mq 17 * ilo17) * eps17))
      (e2 := .mul (.const (mq 4)) (.mul (.const (mq 17 * ilo17)) (.const eps17))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide
  · refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _))) ?_
    exact RE.eqv [R.exp (R.ofQ (mq 2)), R.exp (-(LbA 16 0 + R.ofQ (mq 2))), R.exp (-R.exp (LbA 16 0 + R.ofQ (mq 2)))]
      (e1 := .mul (.const (mq 4)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (e2 := .mul (.mul (.const (mq 4)) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qrc

/-! ## The sum -/

/-- The lower bounds of the partial sums, `N ≤ 179`. -/
def Lw17 : Nat → Q
  | 0 => mq 4 * (mq 17 * ilo17) * eps17
  | N + 1 => if tN17 (N + 1 + 1) = 0 then Lw17 N else Lw17 N + hdT17 (N + 1)

theorem head_sum17 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 180 → -((tN17 n : Nat) : Int) ≤ c n) :
    ∀ N, N ≤ 179 → R.Le (R.ofQ (Lw17 N)) (dsum (termD2 16 c hc) N).re
  | 0, _ => term0_ge17 c hc h1
  | N + 1, h => by
    have ih := head_sum17 h1 hneg N (by omega)
    have ht := termQ17 c hc (N + 1) (tN17 (N + 1 + 1)) (jT17 (N + 1 + 1)) (hneg _ (by omega) (by omega))
    show R.Le (R.ofQ (if tN17 (N + 1 + 1) = 0 then Lw17 N else Lw17 N + hdT17 (N + 1)))
      ((dsum (termD2 16 c hc) N).re + (termD2 16 c hc (N + 1)).re)
    by_cases h0 : tN17 (N + 1 + 1) = 0
    · rw [if_pos h0]
      rw [h0] at ht
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw17 N)) (e2 := .add (.const (Lw17 N)) (.const 0))
        fun v => by qrc)) (R.add_le_add ih (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
          (e2 := .const (-(mq 0 * Cq17 (jT17 (N + 1 + 1)) * TU (jT17 (N + 1 + 1) + 1) (Um17 (N + 1))
            (p16 (N + 1 + 1))))) fun v => by
              simp only [RE.ev]; generalize Cq17 _ = x; generalize TU _ _ _ = y
              unfold Q.Eqv mq ofInt
              simp only [neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
                show (0 : Q).den = 1 from rfl]; push_cast; ring)) ht))
    · rw [if_neg h0]
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw17 N + hdT17 (N + 1)))
        (e2 := .add (.const (Lw17 N)) (.const (hdT17 (N + 1)))) fun _ => Q.eqv_refl _)) (R.add_le_add ih ht)

/-- `A = 256 · 4E² · 2 · 17 · 0.90033`. -/
abbrev A17 : Q := mq 256 * Cq17 0 * mq 2 * (mq 17 * iq17)

theorem keyA17 (m : Nat) (x : Q) :
    Q.Eqv (mq (256 * (m + 1)) * Cq17 0 * (mq 2 * (Um17 m * x))) (A17 * x) := by
  unfold A17 Um17 Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den]
  generalize Cq17 0 = C
  generalize iq17 = I
  push_cast
  ring

theorem Um17_le_one {m : Nat} (hm : 16 ≤ m) : R.Le (R.ofQ (Um17 m)) (R.ofQ 1) := by
  refine R.ofQ_le ?_
  unfold Um17 iq17 Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- **The tail terms**: `Re ∫ gD2A 16 c m ≥ −A (15/16)^{m+1}` for `m ≥ 16`, from `|c(n)| ≤ 256 n`. -/
theorem tail_term17 (h256 : CBd c 256) {m : Nat} (hm : 16 ≤ m) :
    R.Le (-(R.ofQ A17 * R.ofQ (p16 (m + 1)))) (termD2 16 c hc m).re := by
  have hct : -(((256 * (m + 1) : Nat)) : Int) ≤ c (m + 1) := by
    have h := h256 m
    generalize c (m + 1) = z at h ⊢
    rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = k at h ⊢ <;> push_cast <;> omega
  have h := termUB 16 c hc m (256 * (m + 1)) 0 hct einv_le17 (Cq17_ok 0)
  have hT := TT_up (LbA 16 m) (hlamA 16 m) (iotaU17 m) (epsU17 m) (Um17_nonneg m) (p16_nonneg (m + 1)) 1
  have hU1 := Um17_le_one hm
  have hU0 := R.ofQ_le (Um17_nonneg m)
  have hP0 := R.ofQ_le (p16_nonneg (m + 1))
  have hT2 : R.Le (TT (LbA 16 m) (hlamA 16 m) ((0 + 2 : Nat) : Int)).re
      (R.ofQ (mq 2) * (R.ofQ (Um17 m) * R.ofQ (p16 (m + 1)))) := by
    refine R.le_trans hT (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (TU 1 (Um17 m) (p16 (m + 1))))
      (e2 := .mul (.const (Um17 m)) (.add (.const (p16 (m + 1))) (.mul (.const (mq 1))
        (.mul (.const (Um17 m)) (.const (p16 (m + 1))))))) fun _ => Q.eqv_refl _)) ?_)
    refine R.le_trans (R.mul_le_mul_left' hU0 (R.add_le_add (R.le_refl _) (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg hU1 hP0)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ (Um17 m), R.ofQ (p16 (m + 1))]
      (e1 := .mul (.var 0) (.add (.var 1) (.mul (.const (mq 1)) (.mul (.const 1) (.var 1)))))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc
  have htC : Q.Le 0 (mq (256 * (m + 1)) * Cq17 0) := Q.mul_nonneg (ofInt_nonneg _) (Cq17_nonneg 0)
  refine R.le_trans ?_ h
  generalize (TT (LbA 16 m) (hlamA 16 m) ((0 + 2 : Nat) : Int)).re = T at hT2 ⊢
  refine R.le_trans ?_ (R.le_trans (R.le_of_eqv (RE.eqv [T] (e1 := .neg (.mul (.const (mq (256 * (m + 1)) * Cq17 0))
    (.var 0))) (e2 := .mul (.const (-(mq (256 * (m + 1)) * Cq17 0))) (.var 0)) fun v => by qrc)) (R.le_refl _))
  refine R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le htC) hT2) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (p16 (m + 1))]
    (e1 := .mul (.const (mq (256 * (m + 1)) * Cq17 0)) (.mul (.const (mq 2)) (.mul (.const (Um17 m)) (.var 0))))
    (e2 := .mul (.const A17) (.var 0)) fun v => by
      simp only [RE.ev]
      exact keyA17 m (v 0)

/-- `C = Lw 179 − 16 A (15/16)^{181}`. -/
def Cc17 : Q := Lw17 179 + -(mq 16 * A17 * p16 181)

theorem tail_sum17 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 180 → -((tN17 n : Nat) : Int) ≤ c n) (h256 : CBd c 256) :
    ∀ d, R.Le (R.ofQ Cc17 + R.ofQ (mq 16 * A17) * R.ofQ (p16 (179 + d + 2))) (dsum (termD2 16 c hc) (179 + d)).re
  | 0 => by
    have h := head_sum17 c hc h1 hneg 179 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ Cc17 + R.ofQ (mq 16 * A17) * R.ofQ (p16 181)) (R.ofQ (Lw17 179)) := by
      unfold Cc17
      generalize Lw17 179 = x
      generalize p16 181 = b
      generalize mq 16 * A17 = k
      exact RE.eqv [] (e1 := .add (.const (x + -(k * b))) (.mul (.const k) (.const b)))
        (e2 := .const x) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sum17 h1 hneg h256 d
    have hT : R.Le (-(R.ofQ A17 * R.ofQ (p16 (179 + d + 2)))) (termD2 16 c hc (179 + d + 1)).re :=
      tail_term17 c hc h256 (m := 179 + d + 1) (by omega)
    have key : R.Eqv (R.ofQ Cc17 + R.ofQ (mq 16 * A17) * R.ofQ (p16 (179 + d + 2) * r17))
        ((R.ofQ Cc17 + R.ofQ (mq 16 * A17) * R.ofQ (p16 (179 + d + 2))) + -(R.ofQ A17 * R.ofQ (p16 (179 + d + 2)))) := by
      generalize p16 (179 + d + 2) = P
      generalize Cc17 = C
      generalize A17 = K
      exact RE.eqv [] (e1 := .add (.const C) (.mul (.const (mq 16 * K)) (.const (P * r17))))
        (e2 := .add (.add (.const C) (.mul (.const (mq 16 * K)) (.const P))) (.neg (.mul (.const K) (.const P))))
        fun v => by
          simp only [RE.ev]; unfold r17 Q.Eqv mq ofInt
          simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
          push_cast; ring
    have h := R.le_trans (R.le_of_eqv key) (R.add_le_add ih hT)
    exact h

set_option maxRecDepth 100000 in
theorem Cc17_ge : Q.Le (mq 10) Cc17 := by
  unfold Cc17; decide +kernel

/-- **`Re I''(1) ≥ 10`** for `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√9248}`, from `c 1 = 1`, `c n ≥ −tN17 n` (`2 ≤ n ≤ 180`)
  and `|c(n)| ≤ 256 n`. -/
theorem IvC17''_one_ge (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 180 → -((tN17 n : Nat) : Int) ≤ c n)
    (h256 : CBd c 256) : R.Le (R.ofQ (mq 10)) (IvCA'' 16 c hc oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCA''_tsum 16 c hc).1))
  refine dLim_re_ge _ 179 fun N hN => ?_
  obtain ⟨d, rfl⟩ : ∃ d, N = 179 + d := ⟨N - 179, by omega⟩
  refine R.le_trans (R.ofQ_le Cc17_ge) (R.le_trans ?_ (tail_sum17 c hc h1 hneg h256 d))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const Cc17) (e2 := .add (.const Cc17) (.const 0))
    fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le hA) (R.ofQ_le (p16_nonneg _))))
where
  hA : Q.Le 0 (mq 16 * A17) := Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg
    (ofInt_nonneg _) (Cq17_nonneg 0)) (ofInt_nonneg _)) (Q.mul_nonneg (ofInt_nonneg _) (by unfold iq17; decide)))

/-- **`Re Λ''(1) ≥ 20`** for `Λ = LamTwo 16 c` (`Λ''(1) = 2 I''(1)`). -/
theorem LamTwo''_one_ge (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 180 → -((tN17 n : Nat) : Int) ≤ c n)
    (h256 : CBd c 256) : R.Le (R.ofQ (mq 20)) (LamTwo'' 16 c hc oneB).re := by
  have h := IvC17''_one_ge c hc h1 hneg h256
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 20))
    (e2 := .add (.const (mq 10)) (.const (mq 10))) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
    (R.add_le_add h h)) (R.le_of_eqv (R.eqv_symm (LamTwo''_one 16 c hc).1))

end Cert

end TDLean.Millennium.BSD.MCx

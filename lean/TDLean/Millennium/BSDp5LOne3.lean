/-
  TDLean.Millennium.BSDp5LOne3 -- **BSD rank 1 for `E₁₃ : y² = x³ − 169x`: the certificate `Re I'(1) ≥ 8`,
  generic in the coefficients** (choice-free `L'(E₁₃, 1) ≠ 0`, part 3).

  `p = 13`: `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√5408}`, `λₘ = β(m+1)/13 = e^{LbP 13 m}`, `β = 2π/√32`. For any `c` with
  * `c 1 = 1`,
  * `c n ≥ −tN13 n` for `2 ≤ n ≤ 73` (`tN13`: the seven `n ≤ 73` with `aₙ(E₁₃) < 0`, at `−aₙ`;
    in particular `c n ≥ 0` for every other `n ≤ 73`),
  * `CBd c 6` (`|c(n)| ≤ 6n`),
  **`IvCP'_one_ge13`**: `Re I'(1) ≥ 8`, and **`LamPD_one_ge13`**: `Re Λ'(1) ≥ 16` for the root number `−1`.

  The numbers (`e^{−lB} ≤ 0.90033`, `e^{−lB} ≥ 0.90025`, `β ≤ 1.1108`, `e^{−1} ≤ 0.36788`, `e² ≤ 7.3891`,
  `e^{−β/13} ≤ 12/13`, `e^{−λ₀} ≥ 0.918`):
  * the first term `≥ (3/2)·T(1) − ½e²·T(−1) ≥ (3/2)·13·0.90025·0.918 − ½·7.3891·(12/13) ≈ 12.70` (`term0_ge13`,
    from `u ≥ 3/2 − ½e^{2−2u}`);
  * the head `2 ≤ n ≤ 73`: `−tN13(n) e^{−1} T_λ(2)` (from `u ≤ e^{u−1}`), `T(2) ≤ ι(ε + ιε)` (`head_sum13`),
    `≈ −1.94` in all;
  * the tail `n > 73`: `−A (12/13)ⁿ`, `A = 6·e^{−1}·2·13·0.90033` (`tail_term13`), `≈ −1.80` in all; so `Re I′(1) ≥ 12.70 − 1.94 − 1.80 ≥ 8`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5LOne2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The constants -/

def r1213 : Q := ⟨12, 13, by decide⟩
def eps13 : Q := ⟨918, 1000, by decide⟩
def x13 : Q := ⟨8545, 100000, by decide⟩

/-! ## `λₘ`, `ιₘ = 1/λₘ`, `e^{−λₘ}` -/

theorem expLbP13 (m : Nat) :
    R.Eqv (R.exp (LbP 13 m)) (R.exp lB * (R.ofQ (invSucc 12) * R.ofQ (mq (m + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat 12))) (R.exp_lnat m)) (R.mul_assoc _ _ _))

theorem expLbP13_neg (m : Nat) :
    R.Eqv (R.exp (-LbP 13 m)) (R.exp (-lB) * (R.ofQ (mq 13) * R.ofQ (invSucc m))) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat 12, R.lnat m]
    (e1 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2)))
    (e2 := .add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) fun v => by qrc)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnat 12))) (R.exp_neg_lnat m)) ?_)
  exact RE.eqv [R.exp (-lB)] (e1 := .mul (.mul (.var 0) (.const (mq (12 + 1)))) (.const (invSucc m)))
    (e2 := .mul (.var 0) (.mul (.const (mq 13)) (.const (invSucc m)))) fun v => by qrc

/-- `ιₘ ≤ Uₘ = 0.90033·13/(m+1)`. -/
abbrev Um13 (m : Nat) : Q := iq17 * (mq 13 * invSucc m)

theorem Um13_nonneg (m : Nat) : Q.Le 0 (Um13 m) :=
  Q.mul_nonneg (by unfold iq17; decide) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))

theorem iotaU13 (m : Nat) : R.Le (R.exp (-LbP 13 m)) (R.ofQ (Um13 m)) :=
  R.le_trans (R.le_of_eqv (expLbP13_neg m)) (R.le_trans (R.mul_le_mul_nonneg iota0_le
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const iq17) (.mul (.const (mq 13)) (.const (invSucc m)))) (e2 := .const (Um13 m))
      fun _ => Q.eqv_refl _)))

/-- `q₀ = 1.1106/13`. -/
abbrev q013 : Q := blo17 * invSucc 12

theorem lam_ge13 (m : Nat) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ q013) (R.exp (LbP 13 m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const q013))
    (e2 := .mul (.const blo17) (.mul (.const (invSucc 12)) (.const (mq (m + 1))))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg beta_ge17 (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
      (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLbP13 m))))

/-- `(12/13)ᵏ`. -/
def p13 : Nat → Q
  | 0 => 1
  | k + 1 => p13 k * r1213

theorem p13_nonneg : ∀ k, Q.Le 0 (p13 k)
  | 0 => by unfold p13; decide
  | k + 1 => Q.mul_nonneg (p13_nonneg k) (by unfold r1213; decide)

/-- `e^{−k q₀}`. -/
abbrev Gk13 (k : Nat) : R := R.exp (-(R.ofQ (mq k) * R.ofQ q013))

theorem Gk13_1_le : R.Le (Gk13 1) (R.ofQ r1213) := by
  have h : R.Le (R.ofQ ⟨13, 12, by decide⟩) (R.exp (R.ofQ q013)) :=
    R.le_trans (R.ofQ_le (by unfold q013 blo17 invSucc; decide +kernel)) (R.exp_ofQ_ge q013 (K := 16) (by decide))
  refine R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq 1)) (.const q013)))
    (e2 := .neg (.const q013)) fun v => by qrc))) (exp_neg_hi h (by unfold r1213; decide) (by unfold r1213; decide))

theorem Gk13_succ (k : Nat) : R.Eqv (Gk13 (k + 1)) (Gk13 k * Gk13 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq (k + 1))) (.const q013)))
    (e2 := .add (.neg (.mul (.const (mq k)) (.const q013))) (.neg (.mul (.const (mq 1)) (.const q013))))
    fun v => by
      simp only [RE.ev]; generalize q013 = q; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; ring)) (R.exp_add _ _)

theorem Gk13_le : ∀ k, R.Le (Gk13 k) (R.ofQ (p13 k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq 0)) (.const q013)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, mul_num]; decide))
      R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (Gk13_succ k)) (R.le_trans (rmul_le2 (Gk13_le k) Gk13_1_le
      (R.ofQ_le (p13_nonneg k)) (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (p13 k)) (.const r1213)) (e2 := .const (p13 (k + 1))) fun _ => Q.eqv_refl _)))

/-- `e^{−λₘ} ≤ (12/13)^{m+1}`. -/
theorem epsU13 (m : Nat) : R.Le (R.exp (-R.exp (LbP 13 m))) (R.ofQ (p13 (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (lam_ge13 m))) (Gk13_le (m + 1))

/-! ## The coefficient table -/

/-- `max(0, −aₙ)` for `y² = x³ − 169x`, `n ≤ 73`. -/
def tN13 (n : Nat) : Nat :=
  if n = 9 then 3 else if n = 25 then 1 else if n = 29 then 10 else if n = 41 then 10 else if n = 45 then 6
  else if n = 49 then 7 else if n = 61 then 10 else 0

section Cert13

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- The head bound of the term `m`. -/
def hdT13 (m : Nat) : Q := -(mq (tN13 (m + 1)) * E117 * TU 1 (Um13 m) (p13 (m + 1)))

/-- **The terms `1 ≤ m`**, from `c(m+1) ≥ −t`. -/
theorem termQ13 (m t : Nat) (hct : -((t : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (-(mq t * E117 * TU 1 (Um13 m) (p13 (m + 1))))) (termDP 13 c hc m).re := by
  have h := termBtE 13 c hc m t einv_le17 hct
  have hT : R.Le (TT (LbP 13 m) (hlamP 13 m) 2).re (R.ofQ (TU 1 (Um13 m) (p13 (m + 1)))) :=
    TT_up (LbP 13 m) (hlamP 13 m) (iotaU13 m) (epsU13 m) (Um13_nonneg m) (p13_nonneg (m + 1)) 1
  have htC : Q.Le 0 (mq t * E117) := Q.mul_nonneg (ofInt_nonneg _) (by unfold E117; decide)
  refine R.le_trans ?_ h
  generalize (TT (LbP 13 m) (hlamP 13 m) 2).re = T at hT ⊢
  generalize mq t * E117 = k at htC ⊢
  generalize TU 1 (Um13 m) (p13 (m + 1)) = V at hT ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(k * V))) (e2 := .neg (.mul (.const k) (.const V)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le htC) hT))
      (R.le_of_eqv (RE.eqv [T] (e1 := .neg (.mul (.const k) (.var 0))) (e2 := .mul (.const (-k)) (.var 0))
        fun v => by qrc)))

/-- The lower bound of the first term. -/
def F013 : Q := (1 + qhf5) * (mq 13 * ilo17 * eps13) + -((qhf5 * e2hi17) * p13 1)

/-- **The first term**: `Re ∫ gDP 13 c 0 ≥ (3/2)·13·0.90025·0.918 − ½·7.3891·(12/13)`. -/
theorem term0_ge13 (h1 : c 1 = 1) : R.Le (R.ofQ F013) (termDP 13 c hc 0).re := by
  refine R.le_trans ?_ (term0P 13 c hc h1 (R.ofQ 1))
  -- `T(1) = e^{−L₀} e^{−λ₀} ≥ 13·0.90025·0.918`
  have hT1 := TT1 (LbP 13 0) (hlamP 13 0)
  have hi : R.Le (R.ofQ (mq 13 * ilo17)) (R.exp (-LbP 13 0)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 13 * ilo17))
      (e2 := .mul (.const ilo17) (.mul (.const (mq 13)) (.const (invSucc 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)) (R.mul_le_mul_nonneg iota0_ge
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))))
      (R.le_of_eqv (R.eqv_symm (expLbP13_neg 0)))
  have hL : R.Le (R.exp (LbP 13 0)) (R.ofQ x13) := by
    refine R.le_trans (R.le_of_eqv (expLbP13 0)) (R.le_trans (R.mul_le_mul_nonneg expLB_le'
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const qbU) (.mul (.const (invSucc 12)) (.const (mq (0 + 1)))))
        (e2 := .const (qbU * invSucc 12)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
        (R.ofQ_le (by unfold qbU x13; decide +kernel))))
  have he : R.Le (R.ofQ eps13) (R.exp (-R.exp (LbP 13 0))) :=
    exp_neg_lo (R.le_trans (R.exp_mono hL) (R.exp_ofQ_le x13 (K := 16) (by decide)))
      (by unfold eps13 x13; decide +kernel) (by unfold eps13; decide)
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (mq 13 * ilo17)) := R.ofQ_le (by unfold ilo17; decide)
  have hm := rmul_le2 hi he (R.le_trans hi0 hi) (R.ofQ_le (by unfold eps13; decide))
  have hA : R.Le (R.ofQ (mq 13 * ilo17 * eps13)) (TT (LbP 13 0) (hlamP 13 0) 1).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 13 * ilo17 * eps13))
      (e2 := .mul (.const (mq 13 * ilo17)) (.const eps13)) fun _ => Q.eqv_refl _))
      (R.le_trans hm (R.le_of_eqv (R.eqv_symm hT1)))
  -- `T(−1) ≤ e^{−λ₀} ≤ 12/13`
  have hB : R.Le (TT (LbP 13 0) (hlamP 13 0) (-1)).re (R.ofQ (p13 1)) :=
    R.le_trans (TTm1_le (LbP 13 0) (hlamP 13 0)) (epsU13 0)
  have hB0 := TT_nonneg (LbP 13 0) (hlamP 13 0) (-1)
  -- `e² ≤ 7.3891`
  have hE2 : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ 1)) (R.ofQ e2hi17) :=
    R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1))
      (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))
      (R.le_trans (R.exp_ofQ_le (mq 2) (K := 20) (by decide)) (R.ofQ_le (show Q.Le _ e2hi17 by
        unfold e2hi17; decide +kernel)))
  have hS := rmul_le2 (R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 qhf5 by decide)) hE2) hB
    (R.mul_nonneg (R.ofQ_le (show Q.Le 0 qhf5 by decide)) (R.ofQ_le (show Q.Le 0 e2hi17 by unfold e2hi17; decide))) hB0
  have hS' : R.Le ((R.ofQ qhf5 * R.exp (R.ofQ (mq 2) * R.ofQ 1)) * (TT (LbP 13 0) (hlamP 13 0) (-1)).re)
      (R.ofQ (qhf5 * e2hi17) * R.ofQ (p13 1)) :=
    R.le_trans hS (R.mul_le_mul_nonneg (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const qhf5) (.const e2hi17))
      (e2 := .const (qhf5 * e2hi17)) fun _ => Q.eqv_refl _)) (R.ofQ_le (p13_nonneg 1)))
  have h32 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ qhf5) := R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0)
    (e2 := .const 0) fun _ => Q.eqv_refl _) (R.le_trans (R.ofQ_le (show Q.Le 0 (1 + qhf5) by decide))
      (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + qhf5)) (e2 := .add (.const 1) (.const qhf5))
        fun _ => Q.eqv_refl _)))
  refine R.le_trans ?_ (R.add_le_add (R.mul_le_mul_left' h32 hA) (R.neg_le_neg hS'))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const F013)
    (e2 := .add (.mul (.add (.const 1) (.const qhf5)) (.const (mq 13 * ilo17 * eps13)))
      (.neg (.mul (.const (qhf5 * e2hi17)) (.const (p13 1))))) fun _ => by unfold F013; exact Q.eqv_refl _)

/-! ## The sum -/

/-- The lower bounds of the partial sums, `N ≤ 72`. -/
def Lw13 : Nat → Q
  | 0 => F013
  | N + 1 => if tN13 (N + 1 + 1) = 0 then Lw13 N else Lw13 N + hdT13 (N + 1)

theorem head_sum13 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 73 → -((tN13 n : Nat) : Int) ≤ c n) :
    ∀ N, N ≤ 72 → R.Le (R.ofQ (Lw13 N)) (dsum (termDP 13 c hc) N).re
  | 0, _ => term0_ge13 c hc h1
  | N + 1, h => by
    have ih := head_sum13 h1 hneg N (by omega)
    have ht := termQ13 c hc (N + 1) (tN13 (N + 1 + 1)) (hneg _ (by omega) (by omega))
    show R.Le (R.ofQ (if tN13 (N + 1 + 1) = 0 then Lw13 N else Lw13 N + hdT13 (N + 1)))
      ((dsum (termDP 13 c hc) N).re + (termDP 13 c hc (N + 1)).re)
    by_cases h0 : tN13 (N + 1 + 1) = 0
    · rw [if_pos h0]
      rw [h0] at ht
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw13 N)) (e2 := .add (.const (Lw13 N)) (.const 0))
        fun v => by qrc)) (R.add_le_add ih (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
          (e2 := .const (-(mq 0 * E117 * TU 1 (Um13 (N + 1)) (p13 (N + 1 + 1))))) fun v => by
              simp only [RE.ev]; generalize TU _ _ _ = y
              unfold Q.Eqv mq ofInt E117
              simp only [neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
                show (0 : Q).den = 1 from rfl]; push_cast; ring)) ht))
    · rw [if_neg h0]
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw13 N + hdT13 (N + 1)))
        (e2 := .add (.const (Lw13 N)) (.const (hdT13 (N + 1)))) fun _ => Q.eqv_refl _)) (R.add_le_add ih ht)

/-- `A = 6 · E · 2 · 13 · 0.90033`. -/
abbrev A13 : Q := mq 6 * E117 * mq 2 * (mq 13 * iq17)

theorem keyA13 (m : Nat) (x : Q) :
    Q.Eqv (mq (6 * (m + 1)) * E117 * (mq 2 * (Um13 m * x))) (A13 * x) := by
  unfold A13 Um13 Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den]
  generalize E117 = C
  generalize iq17 = I
  push_cast
  ring

theorem Um13_le_one {m : Nat} (hm : 11 ≤ m) : R.Le (R.ofQ (Um13 m)) (R.ofQ 1) := by
  refine R.ofQ_le ?_
  unfold Um13 iq17 Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

theorem neg6_le (h6 : CBd c 6) (m : Nat) : -(((6 * (m + 1) : Nat)) : Int) ≤ c (m + 1) := by
  have h := h6 m
  generalize c (m + 1) = z at h ⊢
  rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = k at h ⊢ <;> push_cast <;> omega

/-- **The tail terms**: `Re ∫ gDP 13 c m ≥ −A (12/13)^{m+1}` for `m ≥ 11`, from `|c(n)| ≤ 6n`. -/
theorem tail_term13 (h6 : CBd c 6) {m : Nat} (hm : 11 ≤ m) :
    R.Le (-(R.ofQ A13 * R.ofQ (p13 (m + 1)))) (termDP 13 c hc m).re := by
  have h := termBtE 13 c hc m (6 * (m + 1)) einv_le17 (neg6_le c h6 m)
  have hT : R.Le (TT (LbP 13 m) (hlamP 13 m) 2).re (R.ofQ (TU 1 (Um13 m) (p13 (m + 1)))) :=
    TT_up (LbP 13 m) (hlamP 13 m) (iotaU13 m) (epsU13 m) (Um13_nonneg m) (p13_nonneg (m + 1)) 1
  have hU1 := Um13_le_one hm
  have hU0 := R.ofQ_le (Um13_nonneg m)
  have hP0 := R.ofQ_le (p13_nonneg (m + 1))
  have hT2 : R.Le (TT (LbP 13 m) (hlamP 13 m) 2).re
      (R.ofQ (mq 2) * (R.ofQ (Um13 m) * R.ofQ (p13 (m + 1)))) := by
    refine R.le_trans hT (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (TU 1 (Um13 m) (p13 (m + 1))))
      (e2 := .mul (.const (Um13 m)) (.add (.const (p13 (m + 1))) (.mul (.const (mq 1))
        (.mul (.const (Um13 m)) (.const (p13 (m + 1))))))) fun _ => Q.eqv_refl _)) ?_)
    refine R.le_trans (R.mul_le_mul_left' hU0 (R.add_le_add (R.le_refl _) (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg hU1 hP0)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ (Um13 m), R.ofQ (p13 (m + 1))]
      (e1 := .mul (.var 0) (.add (.var 1) (.mul (.const (mq 1)) (.mul (.const 1) (.var 1)))))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc
  have htC : Q.Le 0 (mq (6 * (m + 1)) * E117) := Q.mul_nonneg (ofInt_nonneg _) (by unfold E117; decide)
  refine R.le_trans ?_ h
  generalize (TT (LbP 13 m) (hlamP 13 m) 2).re = T at hT2 ⊢
  refine R.le_trans ?_ (R.le_trans (R.le_of_eqv (RE.eqv [T] (e1 := .neg (.mul (.const (mq (6 * (m + 1)) * E117))
    (.var 0))) (e2 := .mul (.const (-(mq (6 * (m + 1)) * E117))) (.var 0)) fun v => by qrc)) (R.le_refl _))
  refine R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le htC) hT2) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (p13 (m + 1))]
    (e1 := .mul (.const (mq (6 * (m + 1)) * E117)) (.mul (.const (mq 2)) (.mul (.const (Um13 m)) (.var 0))))
    (e2 := .mul (.const A13) (.var 0)) fun v => by
      simp only [RE.ev]
      exact keyA13 m (v 0)

/-- `C = Lw 72 − 13 A (12/13)^{74}`. -/
def Cc13 : Q := Lw13 72 + -(mq 13 * A13 * p13 74)

theorem tail_sum13 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 73 → -((tN13 n : Nat) : Int) ≤ c n) (h6 : CBd c 6) :
    ∀ d, R.Le (R.ofQ Cc13 + R.ofQ (mq 13 * A13) * R.ofQ (p13 (72 + d + 2))) (dsum (termDP 13 c hc) (72 + d)).re
  | 0 => by
    have h := head_sum13 c hc h1 hneg 72 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ Cc13 + R.ofQ (mq 13 * A13) * R.ofQ (p13 74)) (R.ofQ (Lw13 72)) := by
      unfold Cc13
      generalize Lw13 72 = x
      generalize p13 74 = b
      generalize mq 13 * A13 = k
      exact RE.eqv [] (e1 := .add (.const (x + -(k * b))) (.mul (.const k) (.const b)))
        (e2 := .const x) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sum13 h1 hneg h6 d
    have hT : R.Le (-(R.ofQ A13 * R.ofQ (p13 (72 + d + 2)))) (termDP 13 c hc (72 + d + 1)).re :=
      tail_term13 c hc h6 (m := 72 + d + 1) (by omega)
    have key : R.Eqv (R.ofQ Cc13 + R.ofQ (mq 13 * A13) * R.ofQ (p13 (72 + d + 2) * r1213))
        ((R.ofQ Cc13 + R.ofQ (mq 13 * A13) * R.ofQ (p13 (72 + d + 2))) + -(R.ofQ A13 * R.ofQ (p13 (72 + d + 2)))) := by
      generalize p13 (72 + d + 2) = P
      generalize Cc13 = C
      generalize A13 = K
      exact RE.eqv [] (e1 := .add (.const C) (.mul (.const (mq 13 * K)) (.const (P * r1213))))
        (e2 := .add (.add (.const C) (.mul (.const (mq 13 * K)) (.const P))) (.neg (.mul (.const K) (.const P))))
        fun v => by
          simp only [RE.ev]; unfold r1213 Q.Eqv mq ofInt
          simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
          push_cast; ring
    have h := R.le_trans (R.le_of_eqv key) (R.add_le_add ih hT)
    exact h

set_option maxRecDepth 100000 in
theorem Cc13_ge : Q.Le (mq 8) Cc13 := by
  unfold Cc13; decide +kernel

theorem A13_nonneg : Q.Le 0 (mq 13 * A13) := Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg
  (Q.mul_nonneg (ofInt_nonneg _) (by unfold E117; decide)) (ofInt_nonneg _))
  (Q.mul_nonneg (ofInt_nonneg _) (by unfold iq17; decide)))

/-- **`Re I'(1) ≥ 8`** for `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√5408}`, from `c 1 = 1`, `c n ≥ −tN13 n` (`2 ≤ n ≤ 73`)
  and `|c(n)| ≤ 6n`. -/
theorem IvCP'_one_ge13 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 73 → -((tN13 n : Nat) : Int) ≤ c n)
    (h6 : CBd c 6) : R.Le (R.ofQ (mq 8)) (IvCP' 13 c hc oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCP'_tsum 13 c hc).1))
  refine dLim_re_ge _ 72 fun N hN => ?_
  obtain ⟨d, rfl⟩ : ∃ d, N = 72 + d := ⟨N - 72, by omega⟩
  refine R.le_trans (R.ofQ_le Cc13_ge) (R.le_trans ?_ (tail_sum13 c hc h1 hneg h6 d))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const Cc13) (e2 := .add (.const Cc13) (.const 0))
    fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le A13_nonneg) (R.ofQ_le (p13_nonneg _))))

/-- **`Re Λ'(1) ≥ 16`** for `Λ = LamP 13 (−1) c` (`Λ'(1) = 2 I'(1)`). -/
theorem LamPD_one_ge13 (h1 : c 1 = 1) (hneg : ∀ n, 2 ≤ n → n ≤ 73 → -((tN13 n : Nat) : Int) ≤ c n)
    (h6 : CBd c 6) : R.Le (R.ofQ (mq 16)) (LamPD 13 (-1) c hc oneB).re := by
  have h := IvCP'_one_ge13 c hc h1 hneg h6
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 16))
    (e2 := .add (.const (mq 8)) (.const (mq 8))) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
    (R.add_le_add h h)) (R.le_of_eqv (R.eqv_symm (LamPD_one 13 c hc).1))

end Cert13

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.term0_ge13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0_ge13

/-- info: 'TDLean.Millennium.BSD.MCx.Cc13_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc13_ge

/-- info: 'TDLean.Millennium.BSD.MCx.IvCP'_one_ge13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCP'_one_ge13

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD_one_ge13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD_one_ge13

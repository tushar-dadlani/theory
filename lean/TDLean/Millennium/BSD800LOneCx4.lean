/-
  TDLean.Millennium.BSD800LOneCx4 -- **BSD, conductor 800: `Re Λ'(1) ≥ 1`** (choice-free `L'(E, 1) ≠ 0`,
  part 4).

  For `c800 n = χ₅(n) aₙ(32a2) = aₙ(y² = x³ − 25x)`, `λₘ = (β/5)(m+1) = e^{Lb8 m}`, `β = 2π/√32`:
  * the coefficients: `c800(1) = 1`; `c800(n) = 0` unless `n ≡ 1 (4)` and `5 ∤ n` (`c8_mod4`, `c8_mod5`); the
    fourteen remaining `n ≤ 73` by `decide` (`cT`, `cA_le`);
  * `λₘ ≥ (m+1)/5`, `e^{−Lb8 m} ≤ 5/(m+1)`, `e^{−λₘ} ≤ (5/6)^{m+1}` (`e^{1/5} ≥ 6/5`), so
    `Re T_{λₘ}(2) ≤ Uₘ = u p + u(u p)`, `u = 5/(m+1)`, `p = (5/6)^{m+1}` (`t2_le`);
  * the first term: `β ≤ 1.1108` (`8β² = π²`, `π ≤ 3.1415926536`), so `λ₀ ≤ 0.2222`, `e^{−λ₀} ≥ 4/5`, and
    `Re ∫ gD 0 ≥ e^{−Lb8 0} Re T(−1) ≥ 8/5` (`term0_ge`, from `TT10`, `TTm_ge`);
  * the partial sums: `Re Σ_{m≤N} ≥ Lw N` for `N ≤ 72` (`head_sum`), then a geometric tail with `|c(n)| ≤ 256n`
    (`tail_sum`), and `Lw 72 − 15360 (5/6)^{74} ≥ 1/2` (`decide`);
  * **`IvC8'_one_ge`**: `Re I₈'(1) ≥ 1/2`, and **`Lam800'_one_ge`**: `Re Λ'(1) ≥ 1` for `Λ = Lam800 c800`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD800LOneCx3
import TDLean.Millennium.BSDLOneCx2
import TDLean.Constructive.CxPiCert

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The coefficients -/

theorem tcS_zero' (f : Nat → Int) (h : ∀ i, f i = 0) : ∀ N, CF.tcS f N = 0
  | 0 => rfl
  | N + 1 => by show CF.tcS f N + f N = 0; rw [tcS_zero' f h N, h N]; rfl

theorem tcTerm_zero {n : Nat} (hn : n % 4 ≠ 1) (a c : Int) : CF.tcTerm n a c = 0 := by
  unfold CF.tcTerm
  rw [if_neg]
  intro ⟨ha, hN⟩
  have ea : a = 4 * (a / 4) + 1 := by omega
  generalize a / 4 = q at ea
  have e : a ^ 2 + 4 * c ^ 2 = 4 * (4 * q * q + 2 * q + c * c) + 1 := by rw [ea]; ring
  rw [e] at hN
  generalize 4 * q * q + 2 * q + c * c = X at hN
  omega

theorem c8_mod4 {n : Nat} (hn : n % 4 ≠ 1) : CF.c8 n = 0 := by
  unfold CF.c8 CF.thetaCoeff
  rw [tcS_zero' _ (fun i => tcS_zero' _ (fun j => tcTerm_zero hn _ _) _) _, Int.mul_zero]

theorem c8_mod5 {n : Nat} (hn : n % 5 = 0) : CF.c8 n = 0 := by
  unfold CF.c8 CF.w8c
  rw [hn, show chi5v 0 = 0 from rfl, Int.zero_mul]

/-- `|c800(n)|` for `n ≤ 73`. -/
def cT (n : Nat) : Nat :=
  if n = 9 then 3 else if n = 13 then 6 else if n = 17 then 2 else if n = 29 then 10 else if n = 37 then 2
  else if n = 41 then 10 else if n = 49 then 7 else if n = 53 then 14 else if n = 61 then 10
  else if n = 73 then 6 else 0

theorem n_cases : ∀ n, n < 74 → (2 ≤ n ∧ n % 4 = 1 ∧ ¬ n % 5 = 0) →
    n = 9 ∨ n = 13 ∨ n = 17 ∨ n = 21 ∨ n = 29 ∨ n = 33 ∨ n = 37 ∨ n = 41 ∨ n = 49 ∨ n = 53 ∨ n = 57 ∨
      n = 61 ∨ n = 69 ∨ n = 73 := by decide

set_option maxRecDepth 100000 in
theorem c8v9 : (CF.c8 9).natAbs = 3 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v13 : (CF.c8 13).natAbs = 6 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v17 : (CF.c8 17).natAbs = 2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v21 : (CF.c8 21).natAbs = 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v29 : (CF.c8 29).natAbs = 10 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v33 : (CF.c8 33).natAbs = 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v37 : (CF.c8 37).natAbs = 2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v41 : (CF.c8 41).natAbs = 10 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v49 : (CF.c8 49).natAbs = 7 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v53 : (CF.c8 53).natAbs = 14 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v57 : (CF.c8 57).natAbs = 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v61 : (CF.c8 61).natAbs = 10 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v69 : (CF.c8 69).natAbs = 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8v73 : (CF.c8 73).natAbs = 6 := by decide +kernel

/-- **`|c800(n)| ≤ cT(n)`** for `2 ≤ n ≤ 73`. -/
theorem cA_le {m : Nat} (h1 : 1 ≤ m) (h72 : m ≤ 72) : (c800 (m + 1)).natAbs ≤ cT (m + 1) := by
  rw [c800_c8]
  by_cases h4 : (m + 1) % 4 = 1
  · by_cases h5 : (m + 1) % 5 = 0
    · rw [c8_mod5 h5]; exact Nat.zero_le _
    · rcases n_cases (m + 1) (by omega) ⟨by omega, h4, h5⟩ with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h]
      · exact Nat.le_of_eq c8v9
      · exact Nat.le_of_eq c8v13
      · exact Nat.le_of_eq c8v17
      · exact Nat.le_of_eq c8v21
      · exact Nat.le_of_eq c8v29
      · exact Nat.le_of_eq c8v33
      · exact Nat.le_of_eq c8v37
      · exact Nat.le_of_eq c8v41
      · exact Nat.le_of_eq c8v49
      · exact Nat.le_of_eq c8v53
      · exact Nat.le_of_eq c8v57
      · exact Nat.le_of_eq c8v61
      · exact Nat.le_of_eq c8v69
      · exact Nat.le_of_eq c8v73
  · rw [c8_mod4 h4]; exact Nat.zero_le _

theorem c800_one : c800 1 = 1 := by
  rw [show (1 : Nat) = 0 + 1 from rfl, c800_c8]; decide

/-! ## `λₘ`, `e^{−Lb8 m}`, `e^{−λₘ}` -/

theorem expLb8 (m : Nat) :
    R.Eqv (R.exp (Lb8 m)) (R.exp lB * (R.ofQ (invSucc 4) * R.ofQ (mq (m + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat 4))) (R.exp_lnat m)) (R.mul_assoc _ _ _))

theorem expLb8_neg (m : Nat) :
    R.Eqv (R.exp (-Lb8 m)) (R.exp (-lB) * (R.ofQ (mq 5) * R.ofQ (invSucc m))) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat 4, R.lnat m]
    (e1 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2)))
    (e2 := .add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) fun v => by qrc)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnat 4))) (R.exp_neg_lnat m)) ?_)
  exact RE.eqv [R.exp (-lB)] (e1 := .mul (.mul (.var 0) (.const (mq (4 + 1)))) (.const (invSucc m)))
    (e2 := .mul (.var 0) (.mul (.const (mq 5)) (.const (invSucc m)))) fun v => by qrc

/-- `5/(m+1)`. -/
abbrev uQ (m : Nat) : Q := mq 5 * invSucc m

theorem iota_le (m : Nat) : R.Le (R.exp (-Lb8 m)) (R.ofQ (uQ m)) := by
  have h1 : R.Le (R.exp (-lB)) (R.ofQ 1) := R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg lB_nonneg)
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))))
    (R.le_of_eqv R.exp_zero)
  refine R.le_trans (R.le_of_eqv (expLb8_neg m)) (R.le_trans (R.mul_le_mul_nonneg h1
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const 1) (.mul (.const (mq 5)) (.const (invSucc m)))) (e2 := .const (uQ m))
    fun v => by simp only [RE.ev]; unfold uQ; generalize invSucc m = a; generalize mq 5 = b
                unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
                  show (1 : Q).den = 1 from rfl]; push_cast; ring

theorem lam_ge (m : Nat) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ (invSucc 4)) (R.exp (Lb8 m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const (invSucc 4)))
    (e2 := .mul (.const 1) (.mul (.const (invSucc 4)) (.const (mq (m + 1))))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg (R.one_le_exp lB_nonneg) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
      (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLb8 m))))

/-- `5/6`. -/
def q56 : Q := ⟨5, 6, by decide⟩

/-- `(5/6)ᵏ`. -/
def p56 : Nat → Q
  | 0 => 1
  | k + 1 => p56 k * q56

theorem p56_nonneg : ∀ k, Q.Le 0 (p56 k)
  | 0 => by unfold p56; decide
  | k + 1 => by
    show Q.Le 0 (p56 k * q56)
    have h := p56_nonneg k
    generalize p56 k = a at h ⊢
    unfold Q.Le at h ⊢; unfold q56
    simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h ⊢
    push_cast at h ⊢
    have : (0 : Int) ≤ a.num * 5 := Int.mul_nonneg (by omega) (by decide)
    omega

/-- `e^{−k/5}`. -/
abbrev Fk (k : Nat) : R := R.exp (-(R.ofQ (mq k) * R.ofQ (invSucc 4)))

theorem Fk1_le : R.Le (Fk 1) (R.ofQ q56) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq 1) * R.ofQ (invSucc 4)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))
  refine exp_neg_hi (L0 := ⟨6, 5, by decide⟩) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const ⟨6, 5, by decide⟩) (e2 := .add (.const 1) (.mul (.const (mq 1)) (.const (invSucc 4))))
    fun v => by simp only [RE.ev]; decide)) (R.one_add_le_exp h0)) (by unfold q56; decide) (by unfold q56; decide)

theorem Fk_succ (k : Nat) : R.Eqv (Fk (k + 1)) (Fk k * Fk 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq (k + 1))) (.const (invSucc 4))))
    (e2 := .add (.neg (.mul (.const (mq k)) (.const (invSucc 4)))) (.neg (.mul (.const (mq 1)) (.const (invSucc 4)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; ring)) (R.exp_add _ _)

theorem Fk_le : ∀ k, R.Le (Fk k) (R.ofQ (p56 k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq 0)) (.const (invSucc 4))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (Fk_succ k)) (R.le_trans (rmul_le2 (Fk_le k) Fk1_le
      (R.ofQ_le (p56_nonneg k)) (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (p56 k)) (.const q56)) (e2 := .const (p56 (k + 1))) fun _ => Q.eqv_refl _)))

theorem eps_le (m : Nat) : R.Le (R.exp (-R.exp (Lb8 m))) (R.ofQ (p56 (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (lam_ge m))) (Fk_le (m + 1))

/-- `Uₘ = u p + u (u p)`. -/
def Um (m : Nat) : Q := uQ m * p56 (m + 1) + uQ m * (uQ m * p56 (m + 1))

theorem uQ_nonneg (m : Nat) : R.Le (R.ofQ 0) (R.ofQ (uQ m)) :=
  R.ofQ_le (by
    unfold uQ Q.Le mq ofInt invSucc
    simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega)

/-- **`Re T_{λₘ}(2) ≤ Uₘ`.** -/
theorem t2_le (m : Nat) : R.Le (TT (Lb8 m) (hlam8 m) 2).re (R.ofQ (Um m)) := by
  have hi := iota_le m
  have he := eps_le m
  have hi0 := R.exp_nonneg (-Lb8 m)
  have he0 := R.exp_nonneg (-R.exp (Lb8 m))
  have hp := R.ofQ_le (p56_nonneg (m + 1))
  have hu := uQ_nonneg m
  have h1 := rmul_le2 hi he hu he0
  refine R.le_trans (R.le_of_eqv (TT2 (Lb8 m) (hlam8 m))) (R.le_trans (R.add_le_add h1
    (rmul_le2 hi h1 hu (R.mul_nonneg hi0 he0))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (uQ m)) (.const (p56 (m + 1))))
      (.mul (.const (uQ m)) (.mul (.const (uQ m)) (.const (p56 (m + 1))))))
    (e2 := .const (Um m)) fun _ => Q.eqv_refl _

/-! ## The terms of `c800` -/

/-- **The head terms**: `Re ∫ gD m ≥ −cT(m+1) Uₘ` for `1 ≤ m ≤ 72`. -/
theorem head_term {m : Nat} (h1 : 1 ≤ m) (h72 : m ≤ 72) :
    R.Le (-R.ofQ (mq (cT (m + 1)) * Um m)) (termD c800 c800_bd m).re := by
  refine R.le_trans (R.neg_le_neg ?_) (termB c800 c800_bd m)
  exact R.le_trans (rmul_le2 (mq_cast_le (cA_le h1 h72)) (t2_le m) (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 0))
      (e2 := .mul (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
      (R.le_trans (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 0)) (R.ofQ_le (ofInt_nonneg 0)))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 0) (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; decide)) (TTm_nonneg' m))))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (cT (m + 1)))) (.const (Um m)))
      (e2 := .const (mq (cT (m + 1)) * Um m)) fun _ => Q.eqv_refl _))
where
  TTm_nonneg' (m : Nat) : R.Le (R.ofQ 0) (TT (Lb8 m) (hlam8 m) 2).re := by
    have h := HInt_re_nonneg (eE_locuc (vZ 2) (ofR (R.exp (Lb8 m))))
      (eE_rdecay (lam := ofR (R.exp (Lb8 m))) (norm_le_cxM (vZ 2)) (hlam8 m))
      fun u _ => R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm (eE_real 2 (R.exp (Lb8 m)) u).1)
    exact h

theorem key8 (m : Nat) (x : Q) : Q.Eqv (mq (256 * (m + 1)) * (mq 2 * (uQ m * x))) (mq 2560 * x) := by
  unfold uQ Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den]
  generalize x.num = a
  generalize x.den = b
  push_cast
  ring

theorem uQ_le_one {m : Nat} (hm : 4 ≤ m) : R.Le (R.ofQ (uQ m)) (R.ofQ 1) := by
  refine R.ofQ_le ?_
  unfold uQ Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- **The tail terms**: `Re ∫ gD m ≥ −2560 (5/6)^{m+1}` for `m ≥ 4` (`|c800(m+1)| ≤ 256(m+1)`). -/
theorem tail_term {m : Nat} (hm : 4 ≤ m) :
    R.Le (-(R.ofQ (mq 2560) * R.ofQ (p56 (m + 1)))) (termD c800 c800_bd m).re := by
  refine R.le_trans (R.neg_le_neg ?_) (termB c800 c800_bd m)
  have hi := iota_le m
  have he := eps_le m
  have hi0 := R.exp_nonneg (-Lb8 m)
  have he0 := R.exp_nonneg (-R.exp (Lb8 m))
  have hu := uQ_nonneg m
  have h1 := rmul_le2 hi he hu he0
  have hT0 := head_term.TTm_nonneg' m
  have ht2 : R.Le (TT (Lb8 m) (hlam8 m) 2).re (R.ofQ (mq 2) * (R.ofQ (uQ m) * R.ofQ (p56 (m + 1)))) := by
    refine R.le_trans (R.le_of_eqv (TT2 (Lb8 m) (hlam8 m))) (R.le_trans (R.add_le_add h1
      (rmul_le2 (R.le_trans hi (uQ_le_one hm)) h1 (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg hi0 he0)))
      (R.le_of_eqv ?_))
    exact RE.eqv [R.ofQ (uQ m) * R.ofQ (p56 (m + 1))] (e1 := .add (.var 0) (.mul (.const 1) (.var 0)))
      (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc
  refine R.le_trans (rmul_le2 (mq_cast_le (c800_bd m)) ht2 (R.ofQ_le (ofInt_nonneg _)) hT0) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (p56 (m + 1))]
    (e1 := .mul (.const (mq (256 * (m + 1)))) (.mul (.const (mq 2)) (.mul (.const (uQ m)) (.var 0))))
    (e2 := .mul (.const (mq 2560)) (.var 0)) fun v => by simp only [RE.ev]; exact key8 m (v 0)

/-! ## The first term -/

/-- `β ≤ 1.1108`. -/
def qbU : Q := ⟨11108, 10000, by decide⟩

theorem expLB_le' : R.Le (R.exp lB) (R.ofQ qbU) := by
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (ofInt_nonneg 3)) three_le_pi
  have hpp : R.Le (R.pi * R.pi) (R.ofQ (qpiU + qpiU) * R.ofQ (qpiU + qpiU)) :=
    rmul_le2 pi_le_cert pi_le_cert (R.ofQ_le (by decide)) hpi0
  have h8 : R.Le (R.ofQ (mq 8) * (R.exp lB * R.exp lB)) (R.ofQ (qpiU + qpiU) * R.ofQ (qpiU + qpiU)) :=
    R.le_trans (R.le_of_eqv expLB_sq) hpp
  have hq := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 ⟨1, 8, by decide⟩ by unfold Q.Le; decide)) h8
  refine R.le_of_sq_le_q (by decide) (R.exp_nonneg _) (R.le_trans (R.le_of_eqv ?_) (R.le_trans hq
    (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.ofQ_le (show Q.Le (⟨1, 8, by decide⟩ * ((qpiU + qpiU) * (qpiU + qpiU)))
      (qbU * qbU) by decide)) (R.le_of_eqv ?_)))))
  · exact RE.eqv [R.exp lB] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.const ⟨1, 8, by decide⟩) (.mul (.const (mq 8)) (.mul (.var 0) (.var 0)))) fun v => by qrc
  · generalize qpiU + qpiU = P
    generalize (⟨1, 8, by decide⟩ : Q) = c
    exact RE.eqv [] (e1 := .mul (.const c) (.mul (.const P) (.const P)))
      (e2 := .const (c * (P * P))) fun _ => Q.eqv_refl _
  · exact RE.eqv [] (e1 := .const (qbU * qbU)) (e2 := .mul (.const qbU) (.const qbU)) fun _ => Q.eqv_refl _

/-- `λ₀ ≤ 0.2222`. -/
def qEU : Q := ⟨1111, 5000, by decide⟩

theorem lam0_le : R.Le (R.exp (Lb8 0)) (R.ofQ qEU) :=
  R.le_trans (R.le_of_eqv (expLb8 0)) (R.le_trans (R.mul_le_mul_nonneg expLB_le'
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const qbU) (.mul (.const (invSucc 4)) (.const (mq (0 + 1))))) (e2 := .const (qbU * invSucc 4))
      fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by unfold qbU qEU; decide))))

theorem eps0_ge : R.Le (R.ofQ ⟨4, 5, by decide⟩) (R.exp (-R.exp (Lb8 0))) :=
  exp_neg_lo (H := ⟨5, 4, by decide⟩) (R.le_trans (R.exp_mono lam0_le)
    (R.le_trans (R.exp_ofQ_le _ (K := 20) (by decide)) (R.ofQ_le (by unfold qEU; decide +kernel))))
    (by decide) (by decide)

/-- `K = λ_U (λ_U + 2)` and `1/K`. -/
def qK : Q := qEU * (qEU + mq 2)
def qKi : Q := ⟨25000000, 12344321, by decide⟩

/-- **The first term**: `Re ∫ gD 0 ≥ 8/5`. -/
theorem term0_ge : R.Le (R.ofQ ⟨8, 5, by decide⟩) (termD c800 c800_bd 0).re := by
  have hb := term0B c800 c800_bd c800_one
  have e10 := TT10 (Lb8 0) (hlam8 0)
  have hm := TTm_ge (Lb8 0) (hlam8 0)
  have hm0 := TTm_nonneg (Lb8 0) (hlam8 0)
  have hE := lam0_le
  have he := eps0_ge
  have hι : R.Eqv (R.exp (Lb8 0) * R.exp (-Lb8 0)) (R.ofQ 1) := R.exp_mul_exp_neg _
  have hi0 := R.exp_nonneg (-Lb8 0)
  refine R.le_trans ?_ (R.le_of_eqv_of_le (R.eqv_symm e10) hb)
  generalize (TT (Lb8 0) (hlam8 0) (-1)).re = t at hm hm0 ⊢
  generalize R.exp (-Lb8 0) = ι at hι hi0 ⊢
  generalize R.exp (-R.exp (Lb8 0)) = ε at hm he
  generalize R.exp (Lb8 0) = E at hm hE hι
  -- `1 ≤ λ_U ι` and `4/5 ≤ (λ_U + 2) t`
  have h1 : R.Le (R.ofQ 1) (R.ofQ qEU * ι) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm hι)) (R.mul_le_mul_nonneg hE hi0)
  have h2 : R.Le (R.ofQ ⟨4, 5, by decide⟩) ((R.ofQ qEU + R.ofQ (mq 2)) * t) :=
    R.le_trans he (R.le_trans hm (R.mul_le_mul_nonneg (R.add_le_add hE (R.le_refl _)) hm0))
  have h3 := rmul_le2 h1 h2 (R.mul_nonneg (R.ofQ_le (by unfold qEU Q.Le; decide)) hi0)
    (R.ofQ_le (by decide))
  have h4 : R.Le (R.ofQ qKi * (R.ofQ 1 * R.ofQ ⟨4, 5, by decide⟩)) (ι * t) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold qKi Q.Le; decide)) h3) (R.le_of_eqv ?_)
    exact RE.eqv [ι, t] (e1 := .mul (.const qKi) (.mul (.mul (.const qEU) (.var 0))
        (.mul (.add (.const qEU) (.const (mq 2))) (.var 1))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold qKi qEU
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; ring
  refine R.le_trans (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv []
    (e1 := .const (qKi * (1 * ⟨4, 5, by decide⟩))) (e2 := .mul (.const qKi) (.mul (.const 1) (.const ⟨4, 5, by decide⟩)))
    fun _ => Q.eqv_refl _))) h4
  unfold qKi; decide

/-! ## The sum -/

/-- The lower bounds of the partial sums, `N ≤ 72`. -/
def Lw : Nat → Q
  | 0 => ⟨8, 5, by decide⟩
  | N + 1 => Lw N + -(mq (cT (N + 1 + 1)) * Um (N + 1))

theorem head_sum : ∀ N, N ≤ 72 → R.Le (R.ofQ (Lw N)) (dsum (termD c800 c800_bd) N).re
  | 0, _ => term0_ge
  | N + 1, h => by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw (N + 1)))
      (e2 := .add (.const (Lw N)) (.neg (.const (mq (cT (N + 1 + 1)) * Um (N + 1))))) fun _ => Q.eqv_refl _))
      (R.add_le_add (head_sum N (by omega)) (head_term (by omega) h))

/-- `A = 15360`. -/
abbrev tA8 : Nat := 15360

/-- `C = Lw 72 − A (5/6)^{74}`. -/
def C8 : Q := Lw 72 + -(mq tA8 * p56 74)

theorem tail_sum : ∀ d, R.Le (R.ofQ C8 + R.ofQ (mq tA8) * R.ofQ (p56 (72 + d + 2)))
    (dsum (termD c800 c800_bd) (72 + d)).re
  | 0 => by
    have h := head_sum 72 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ C8 + R.ofQ (mq tA8) * R.ofQ (p56 74)) (R.ofQ (Lw 72)) := by
      unfold C8
      generalize Lw 72 = a
      generalize p56 74 = b
      exact RE.eqv [] (e1 := .add (.const (a + -(mq tA8 * b))) (.mul (.const (mq tA8)) (.const b)))
        (e2 := .const a) fun v => by
          simp only [RE.ev]; generalize mq tA8 = c
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sum d
    have hT : R.Le (-(R.ofQ (mq 2560) * R.ofQ (p56 (72 + d + 2)))) (termD c800 c800_bd (72 + d + 1)).re :=
      tail_term (m := 72 + d + 1) (by omega)
    have key : R.Eqv (R.ofQ C8 + R.ofQ (mq tA8) * R.ofQ (p56 (72 + d + 2) * q56))
        ((R.ofQ C8 + R.ofQ (mq tA8) * R.ofQ (p56 (72 + d + 2))) + -(R.ofQ (mq 2560) * R.ofQ (p56 (72 + d + 2)))) := by
      generalize p56 (72 + d + 2) = P
      generalize C8 = C
      exact RE.eqv [] (e1 := .add (.const C) (.mul (.const (mq tA8)) (.const (P * q56))))
        (e2 := .add (.add (.const C) (.mul (.const (mq tA8)) (.const P))) (.neg (.mul (.const (mq 2560)) (.const P))))
        fun v => by
          simp only [RE.ev]; unfold q56 Q.Eqv mq ofInt
          simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
          generalize C.num = a; generalize C.den = b; generalize P.num = x; generalize P.den = y
          push_cast; ring
    have h := R.le_trans (R.le_of_eqv key) (R.add_le_add ih hT)
    exact h

set_option maxRecDepth 100000 in
theorem C8_ge : Q.Le (invSucc 1) C8 := by
  unfold C8; decide +kernel

/-- **`Re I₈'(1) ≥ 1/2`** for `c800`. -/
theorem IvC8'_one_ge : R.Le (R.ofQ (invSucc 1)) (IvC8' c800 c800_bd oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvC8'_tsum c800 c800_bd).1))
  refine dLim_re_ge _ 72 fun N hN => ?_
  obtain ⟨d, rfl⟩ : ∃ d, N = 72 + d := ⟨N - 72, by omega⟩
  refine R.le_trans (R.ofQ_le C8_ge) (R.le_trans ?_ (tail_sum d))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const C8) (e2 := .add (.const C8) (.const 0))
    fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.ofQ_le (p56_nonneg _))))

/-- **`Re Λ'(1) ≥ 1`** for `Λ = Lam800 c800` (`Λ'(1) = 2 I₈'(1)`). -/
theorem Lam800'_one_ge : R.Le (R.ofQ (invSucc 0)) (Lam800' c800 c800_bd oneB).re :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
    (e2 := .add (.const (invSucc 1)) (.const (invSucc 1))) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add IvC8'_one_ge IvC8'_one_ge)) (R.le_of_eqv (R.eqv_symm (Lam800'_one c800 c800_bd).1))

end TDLean.Millennium.BSD.MCx

/-
  TDLean.Millennium.BSDLOneCx2 -- **BSD-3: `Λ(y² = x³ − x, 1) ≥ 1/4`** (choice-free `L(E, 1) ≠ 0`, part 2).

  The certificate, with explicit rationals; `ρₘ = e^{−β(m+1)}/(β(m+1))`, `Eₖ = e^{−k}`:
  * `β ≤ 3/2` (`8β² = π² ≤ 16`, `expLB_le`), so `ρ₀ ≥ e^{−3/2} · 2/3 ≥ 2/9 · 2/3 = 4/27` (`rho0_ge`,
    `e^{3/2} ≤ 9/2` from the Taylor enclosure);
  * `ρₘ ≤ e^{−(m+1)}/(m+1)` (`β ≥ 1`, `rho_le`), `e^{−1} ≤ 3/8` (`e ≥ T₃(1) = 8/3`), `Eₖ ≤ (3/8)ᵏ`;
  * `a₁ = 1`, `a₅ = −2`, `a₉ = −3`, and `aₙ = 0` for the other `n ≤ 11` (`thetaCoeff`, by `decide`), so the
    first eleven terms of `I(1) = Σ aₙ ρ_{n−1}` are `≥ L₀ = 4/27 − 2(3/8)⁵/5 − 3(3/8)⁹/9` (`dsum10_ge`);
  * the tail: `|aₙ| ≤ 256n` gives `Re(aₙ ρ_{n−1}) ≥ −256 Eₙ`, and the partial sums stay above
    `L₀ − 512(3/8)¹² + 512 E_{N+2}` (`dsum_inv`, since `512 E_{N+3} ≤ 192 E_{N+2}`);
  * hence **`I1_ge`**: `Re I(1) ≥ L₀ − 512(3/8)¹² ≥ 1/8` (`≈ 0.1412`), `Im I(1) = 0`, and
    **`LamE_one_ge`**: `Re Λ_E(1) ≥ 1/4`, `Im Λ_E(1) = 0`; `Λ_E(1)` is apart from `0` (`LamE_one_apart`).
  * **`L_W32_rank0`**: the entire continuation and functional equation of `L(E, s)` (`L_W32_continuation`)
    together with `Λ_E(1) = 2 Σ aₙ e^{−βn}/(βn) ≥ 1/4` — the analytic rank of `E` is `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDLOneCx1
import TDLean.Constructive.CxTheta1
import TDLean.Constructive.CxExpFix
import TDLean.Constructive.CxEulerEnc
import TDLean.Constructive.CxPolyLow
import TDLean.Constructive.CxExpCert

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## `β ≤ 3/2` and the first term -/

/-- `3/2`. -/
def q32B : Q := ⟨3, 2, by decide⟩

theorem expLB_le : R.Le (R.exp lB) (R.ofQ q32B) := by
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (ofInt_nonneg 3)) three_le_pi
  have hpp : R.Le (R.pi * R.pi) (R.ofQ 4 * R.ofQ 4) :=
    rmul_le2 R.pi_le_four R.pi_le_four (R.ofQ_le (by unfold Q.Le; decide)) hpi0
  have h8 : R.Le (R.ofQ (mq 8) * (R.exp lB * R.exp lB)) (R.ofQ 4 * R.ofQ 4) :=
    R.le_trans (R.le_of_eqv expLB_sq) hpp
  have hq : R.Le (R.ofQ ⟨1, 8, by decide⟩ * (R.ofQ (mq 8) * (R.exp lB * R.exp lB)))
      (R.ofQ ⟨1, 8, by decide⟩ * (R.ofQ 4 * R.ofQ 4)) :=
    R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) h8
  refine R.le_of_sq_le_q (by decide) (R.exp_nonneg _) (R.le_trans (R.le_of_eqv ?_) (R.le_trans hq
    (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.ofQ_le (show Q.Le 2 (q32B * q32B) by decide)) (R.le_of_eqv ?_)))))
  · exact RE.eqv [R.exp lB] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.const ⟨1, 8, by decide⟩) (.mul (.const (mq 8)) (.mul (.var 0) (.var 0)))) fun v => by qrc
  · exact RE.eqv [] (e1 := .mul (.const ⟨1, 8, by decide⟩) (.mul (.const 4) (.const 4))) (e2 := .const 2)
      fun v => by simp only [RE.ev]; decide
  · exact RE.eqv [] (e1 := .const (q32B * q32B)) (e2 := .mul (.const q32B) (.const q32B))
      fun v => by simp only [RE.ev]; decide

theorem expLb0_le : R.Le (R.exp (Lb 0)) (R.ofQ q32B) :=
  R.le_trans (R.le_of_eqv (expLb 0)) (R.le_trans (R.le_of_eqv (RE.eqv [R.exp lB]
    (e1 := .mul (.var 0) (.const (mq (0 + 1)))) (e2 := .var 0) fun v => by qrc)) expLB_le)

/-- `e^{3/2} ≤ 9/2`. -/
theorem exp32_le : R.Le (R.exp (R.ofQ q32B)) (R.ofQ ⟨9, 2, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 20) (by decide)) (R.ofQ_le (by decide +kernel))

/-- **`ρ₀ = e^{−β}/β ≥ 4/27`**. -/
theorem rho0_ge : R.Le (R.ofQ ⟨4, 27, by decide⟩) (rhoB 0) := by
  have h1 : R.Le (R.ofQ ⟨2, 9, by decide⟩) (R.exp (-R.exp (Lb 0))) :=
    exp_neg_lo (R.le_trans (R.exp_mono expLb0_le) exp32_le) (by decide) (by decide)
  have h2 : R.Le (R.ofQ ⟨2, 3, by decide⟩) (R.exp (-Lb 0)) := exp_neg_lo expLb0_le (by decide) (by decide)
  refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 h1 h2 (R.exp_nonneg _) (R.ofQ_le (by decide)))
  exact RE.eqv [] (e1 := .const ⟨4, 27, by decide⟩) (e2 := .mul (.const ⟨2, 9, by decide⟩) (.const ⟨2, 3, by decide⟩))
    fun v => by simp only [RE.ev]; decide

/-! ## `e^{−k} ≤ (3/8)ᵏ` and `ρₘ ≤ e^{−(m+1)}/(m+1)` -/

/-- `Eₖ = e^{−k}`. -/
abbrev EkB (k : Nat) : R := R.exp (-R.ofQ (mq k))

/-- `3/8`. -/
def q38B : Q := ⟨3, 8, by decide⟩

/-- `(3/8)ᵏ`. -/
def p38 : Nat → Q
  | 0 => 1
  | k + 1 => p38 k * q38B

/-- `e^{−1} ≤ 3/8`, from `e ≥ 1 + 1 + 1/2 + 1/6 = 8/3`. -/
theorem expm1_le : R.Le (EkB 1) (R.ofQ q38B) :=
  exp_neg_hi (tay_le_exp (a := mq 1) (ofInt_nonneg _) 3) (by decide) (by decide)

theorem EkB_succ (k : Nat) : R.Eqv (EkB (k + 1)) (EkB k * EkB 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (k + 1))))
    (e2 := .add (.neg (.const (mq k))) (.neg (.const (mq 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]
      push_cast; ring)) (R.exp_add _ _)

theorem EkB_le : ∀ k, R.Le (EkB k) (R.ofQ (p38 k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq 0))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide)) R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (EkB_succ k)) (R.le_trans (rmul_le2 (EkB_le k) expm1_le
      (R.le_trans (R.exp_nonneg _) (EkB_le k)) (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (p38 k)) (.const q38B)) (e2 := .const (p38 (k + 1))) fun _ => Q.eqv_refl _)))

theorem rhoB_nonneg (m : Nat) : R.Le (R.ofQ 0) (rhoB m) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)

/-- **`ρₘ ≤ e^{−(m+1)}/(m+1)`** (`β ≥ 1`). -/
theorem rho_le (m : Nat) : R.Le (rhoB m) (EkB (m + 1) * R.ofQ (invSucc m)) := by
  have h1 : R.Le (R.ofQ (mq (m + 1))) (R.exp (Lb m)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1)))
      (e2 := .mul (.const 1) (.const (mq (m + 1)))) fun v => by qrc))
      (R.le_trans (R.mul_le_mul_nonneg (R.one_le_exp lB_nonneg) (R.ofQ_le (ofInt_nonneg _)))
        (R.le_of_eqv (R.eqv_symm (expLb m))))
  have hE : R.Le (R.exp (-R.exp (Lb m))) (EkB (m + 1)) := R.exp_mono (R.neg_le_neg h1)
  have hL : R.Le (R.exp (-Lb m)) (R.ofQ (invSucc m)) :=
    R.le_trans (R.exp_mono (R.neg_le_neg (Lb_ge m))) (R.le_of_eqv (R.exp_neg_lnat m))
  exact rmul_le2 hE hL (R.exp_nonneg _) (R.exp_nonneg _)

theorem rho_le_q (m : Nat) : R.Le (rhoB m) (R.ofQ (p38 (m + 1) * invSucc m)) :=
  R.le_trans (rho_le m) (R.le_trans (rmul_le2 (EkB_le (m + 1)) (R.le_refl _)
    (R.le_trans (R.exp_nonneg _) (EkB_le _)) (R.ofQ_le (invSucc_nonneg m))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (p38 (m + 1))) (.const (invSucc m))) (e2 := .const (p38 (m + 1) * invSucc m))
      fun _ => Q.eqv_refl _)))

/-! ## The terms are real -/

theorem re_rhoT (c : Nat → Int) (m : Nat) : R.Eqv (rhoT c m).re (R.ofQ (ofInt (c (m + 1))) * rhoB m) :=
  RE.eqv [rhoB m] (e1 := .add (.mul (.const (ofInt (c (m + 1)))) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
    (e2 := .mul (.const (ofInt (c (m + 1)))) (.var 0)) fun v => by qrc

theorem im_rhoT (c : Nat → Int) (m : Nat) : R.Eqv (rhoT c m).im (R.ofQ 0) :=
  RE.eqv [rhoB m] (e1 := .add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 0)))
    (e2 := .const 0) fun v => by qrc

theorem re_val {c : Nat → Int} {m : Nat} {z : Int} (h : c (m + 1) = z) :
    R.Eqv (rhoT c m).re (R.ofQ (ofInt z) * rhoB m) := by
  have e := re_rhoT c m
  rw [h] at e
  exact e

/-- **The tail terms**: `Re(aₙ ρ_{n−1}) ≥ −256 e^{−n}` from `|aₙ| ≤ 256 n`. -/
theorem re_tail (m : Nat) : R.Le (-(R.ofQ (mq 256) * EkB (m + 1))) (rhoT (CF.aN CF.W32) m).re := by
  have hb := aN_W32_bd m
  have hz : Q.Le (-mq (256 * (m + 1))) (ofInt (CF.aN CF.W32 (m + 1))) := by
    unfold Q.Le mq ofInt
    simp only [neg_num, neg_den]
    generalize CF.aN CF.W32 (m + 1) = z at hb ⊢
    rcases Int.natAbs_eq z with h | h
    · generalize z.natAbs = k at h hb; subst h; push_cast; omega
    · generalize z.natAbs = k at h hb; subst h; push_cast; omega
  have h0 := rhoB_nonneg m
  have h1 : R.Le (R.ofQ (mq (256 * (m + 1))) * rhoB m) (R.ofQ (mq 256) * EkB (m + 1)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rho_le m)) (R.le_of_eqv (RE.eqv [EkB (m + 1)]
      (e1 := .mul (.const (mq (256 * (m + 1)))) (.mul (.var 0) (.const (invSucc m))))
      (e2 := .mul (.const (mq 256)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den]; push_cast; ring))
  refine R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (RE.eqv [rhoB m]
    (e1 := .neg (.mul (.const (mq (256 * (m + 1)))) (.var 0)))
    (e2 := .mul (.const (-mq (256 * (m + 1)))) (.var 0)) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hz) h0) (R.le_of_eqv (R.eqv_symm (re_rhoT _ m)))))


/-! ## The first eleven terms -/

/-- `L₀ = 4/27 − 2(3/8)⁵/5 − 3(3/8)⁹/9`. -/
def L0B : Q := (⟨4, 27, by decide⟩ + -(mq 2 * (p38 5 * invSucc 4))) + -(mq 3 * (p38 9 * invSucc 8))

/-- **The first eleven terms**: `Σ_{n≤11} aₙ e^{−βn}/(βn) = ρ₀ − 2ρ₄ − 3ρ₈ ≥ L₀`. -/
theorem dsum10_ge : R.Le (R.ofQ L0B) (dsum (rhoT (CF.aN CF.W32)) 10).re := by
  have a1 : CF.aN CF.W32 (0 + 1) = 1 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a2 : CF.aN CF.W32 (1 + 1) = 0 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a3 : CF.aN CF.W32 (2 + 1) = 0 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a4 : CF.aN CF.W32 (3 + 1) = 0 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a5 : CF.aN CF.W32 (4 + 1) = -2 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a6 : CF.aN CF.W32 (5 + 1) = 0 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a7 : CF.aN CF.W32 (6 + 1) = 0 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a8 : CF.aN CF.W32 (7 + 1) = 0 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a9 : CF.aN CF.W32 (8 + 1) = -3 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a10 : CF.aN CF.W32 (9 + 1) = 0 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have a11 : CF.aN CF.W32 (10 + 1) = 0 := by rw [CF.aN_W32_eq _ (by decide)]; decide
  have e : R.Eqv (dsum (rhoT (CF.aN CF.W32)) 10).re
      (R.ofQ (ofInt 1) * rhoB 0 + R.ofQ (ofInt 0) * rhoB 1 + R.ofQ (ofInt 0) * rhoB 2 + R.ofQ (ofInt 0) * rhoB 3
        + R.ofQ (ofInt (-2)) * rhoB 4 + R.ofQ (ofInt 0) * rhoB 5 + R.ofQ (ofInt 0) * rhoB 6
        + R.ofQ (ofInt 0) * rhoB 7 + R.ofQ (ofInt (-3)) * rhoB 8 + R.ofQ (ofInt 0) * rhoB 9
        + R.ofQ (ofInt 0) * rhoB 10) :=
    R.add_respects (R.add_respects (R.add_respects (R.add_respects (R.add_respects (R.add_respects
      (R.add_respects (R.add_respects (R.add_respects (R.add_respects (re_val a1) (re_val a2)) (re_val a3))
        (re_val a4)) (re_val a5)) (re_val a6)) (re_val a7)) (re_val a8)) (re_val a9)) (re_val a10)) (re_val a11)
  have e2 : R.Eqv (dsum (rhoT (CF.aN CF.W32)) 10).re
      (rhoB 0 + -(R.ofQ (mq 2) * rhoB 4) + -(R.ofQ (mq 3) * rhoB 8)) := by
    refine R.eqv_trans e ?_
    exact RE.eqv [rhoB 0, rhoB 1, rhoB 2, rhoB 3, rhoB 4, rhoB 5, rhoB 6, rhoB 7, rhoB 8, rhoB 9, rhoB 10]
      (e1 := .add (.add (.add (.add (.add (.add (.add (.add (.add (.add
        (.mul (.const (ofInt 1)) (.var 0)) (.mul (.const (ofInt 0)) (.var 1)))
        (.mul (.const (ofInt 0)) (.var 2))) (.mul (.const (ofInt 0)) (.var 3)))
        (.mul (.const (ofInt (-2))) (.var 4))) (.mul (.const (ofInt 0)) (.var 5)))
        (.mul (.const (ofInt 0)) (.var 6))) (.mul (.const (ofInt 0)) (.var 7)))
        (.mul (.const (ofInt (-3))) (.var 8))) (.mul (.const (ofInt 0)) (.var 9)))
        (.mul (.const (ofInt 0)) (.var 10)))
      (e2 := .add (.add (.var 0) (.neg (.mul (.const (mq 2)) (.var 4)))) (.neg (.mul (.const (mq 3)) (.var 8))))
      fun v => by qrc
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.add_le_add rho0_ge
    (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (rho_le_q 4))))
    (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 3)) (rho_le_q 8)))) (R.le_of_eqv (R.eqv_symm e2)))
  unfold L0B
  exact RE.eqv [] (e1 := .const ((⟨4, 27, by decide⟩ + -(mq 2 * (p38 5 * invSucc 4))) +
      -(mq 3 * (p38 9 * invSucc 8))))
    (e2 := .add (.add (.const ⟨4, 27, by decide⟩) (.neg (.mul (.const (mq 2)) (.const (p38 (4 + 1) * invSucc 4)))))
      (.neg (.mul (.const (mq 3)) (.const (p38 (8 + 1) * invSucc 8))))) fun _ => Q.eqv_refl _


/-! ## The tail -/

/-- `C = L₀ − 512 (3/8)¹²`. -/
def CqB : Q := L0B + -(mq 512 * p38 12)

theorem inv_step (C : Q) {E E' : R} (hE0 : R.Le (R.ofQ 0) E) (hE : R.Le E' (E * R.ofQ q38B)) :
    R.Le (R.ofQ C + R.ofQ (mq 512) * E') ((R.ofQ C + R.ofQ (mq 512) * E) + -(R.ofQ (mq 256) * E)) := by
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE))
    (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ C))
      (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (mq 192) (mq 256) by decide)) hE0)) (R.le_of_eqv ?_)))
  · exact RE.eqv [E] (e1 := .add (.const C) (.mul (.const (mq 512)) (.mul (.var 0) (.const q38B))))
      (e2 := .add (.const C) (.mul (.const (mq 192)) (.var 0))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt q38B
        simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring
  · exact RE.eqv [E] (e1 := .add (.const C) (.mul (.const (mq 256)) (.var 0)))
      (e2 := .add (.add (.const C) (.mul (.const (mq 512)) (.var 0))) (.neg (.mul (.const (mq 256)) (.var 0))))
      fun v => by qrc

/-- **The partial sums** stay above `C + 512 e^{−(N+2)}` from `N = 10` on. -/
theorem dsum_inv : ∀ d, R.Le (R.ofQ CqB + R.ofQ (mq 512) * EkB (10 + d + 2))
    (dsum (rhoT (CF.aN CF.W32)) (10 + d)).re
  | 0 => by
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (EkB_le 12))) (R.le_trans (R.le_of_eqv ?_) dsum10_ge)
    unfold CqB
    exact RE.eqv [] (e1 := .add (.const (L0B + -(mq 512 * p38 12))) (.mul (.const (mq 512)) (.const (p38 12))))
      (e2 := .const L0B) fun v => by
        simp only [RE.ev]; generalize L0B = a; generalize p38 12 = b; generalize mq 512 = c
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
  | d + 1 => by
    have hE : R.Le (EkB (10 + d + 1 + 2)) (EkB (10 + d + 2) * R.ofQ q38B) :=
      R.le_trans (R.le_of_eqv (EkB_succ (10 + d + 2))) (R.mul_le_mul_left' (R.exp_nonneg _) expm1_le)
    exact R.le_trans (inv_step CqB (R.exp_nonneg _) hE) (R.add_le_add (dsum_inv d) (re_tail (10 + d + 1)))

/-- `1/8 ≤ C` (`C ≈ 0.1412`). -/
theorem CqB_ge : Q.Le (invSucc 7) CqB := by
  unfold CqB L0B p38 q38B; decide

/-- **`Re I_E(1) ≥ 1/8`.** -/
theorem I1_ge : R.Le (R.ofQ (invSucc 7)) (IvC (CF.aN CF.W32) aN_W32_bd oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm I1_W32.1))
  refine dLim_re_ge (rhoT_dbound _ aN_W32_bd) 10 fun N hN => ?_
  obtain ⟨d, rfl⟩ : ∃ d, N = 10 + d := ⟨N - 10, by omega⟩
  refine R.le_trans (R.ofQ_le CqB_ge) (R.le_trans ?_ (dsum_inv d))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const CqB) (e2 := .add (.const CqB) (.const 0))
    fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))

/-- **`Im I_E(1) = 0`.** -/
theorem I1_im : R.Eqv (IvC (CF.aN CF.W32) aN_W32_bd oneB).im (R.ofQ 0) :=
  R.eqv_trans I1_W32.2 (dLim_im_zero _ fun n => im_rhoT _ n)


/-! ## `Λ_E(1) ≥ 1/4` -/

/-- **`Re Λ_E(1) ≥ 1/4`**: `Λ_E(1) = 2 I_E(1)`. -/
theorem LamE_one_ge : R.Le (R.ofQ (invSucc 3)) (LamE oneB).re :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
    (e2 := .add (.const (invSucc 7)) (.const (invSucc 7))) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add I1_ge I1_ge)) (R.le_of_eqv (R.eqv_symm LamE_one.1))

/-- **`Im Λ_E(1) = 0`.** -/
theorem LamE_one_im : R.Eqv (LamE oneB).im (R.ofQ 0) :=
  R.eqv_trans LamE_one.2 (R.eqv_trans (R.add_respects I1_im I1_im) (RE.eqv []
    (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))

/-- **`‖Λ_E(1)‖ ≥ 1/4`.** -/
theorem LamE_one_norm : R.Le (R.ofQ (invSucc 3)) (norm (LamE oneB)) :=
  R.le_trans LamE_one_ge (R.le_trans (R.le_abs_self' _) (abs_re_le _))

/-- **`Λ_E(1)` is apart from `0`.** -/
def LamE_one_apart : Apart0 (LamE oneB) := ⟨3, LamE_one_norm⟩

/-- **The analytic rank of `y² = x³ − x` is `0`, choice-free**: `Λ_E(w) = I_E(w) + I_E(2 − w)` is holomorphic
  on every disk, `Λ_E(2 − w) = Λ_E(w)`, `Λ_E(w) = (√32/2π)^w Γ(w) L(E, w)` on `Re w ≥ 3 + 1/(j+1)`, and at the
  centre `Λ_E(1) = 2 Σ_{n≥1} aₙ e^{−βn}/(βn)` is real with `Λ_E(1) ≥ 1/4` (so `L(E, 1) = (2π/√32) Λ_E(1) ≠ 0`). -/
theorem L_W32_rank0 :
    ((∀ S : Nat, HoloOn (Ball S) (fun w _ => LamE w)) ∧ (∀ w : Cx, Eqv (LamE (two + -w)) (LamE w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamE w) ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * CF.Lsharp CF.W32 0 0 (zsharp_of hσ))) ∧
    Eqv (LamE oneB) (IvC (CF.aN CF.W32) aN_W32_bd oneB + IvC (CF.aN CF.W32) aN_W32_bd oneB) ∧
    Eqv (IvC (CF.aN CF.W32) aN_W32_bd oneB) (dLim (rhoT (CF.aN CF.W32)) (rhoT_dbound _ aN_W32_bd)) ∧
    R.Le (R.ofQ (invSucc 3)) (LamE oneB).re ∧ R.Eqv (LamE oneB).im (R.ofQ 0) ∧
    R.Le (R.ofQ (invSucc 3)) (norm (LamE oneB)) :=
  ⟨L_W32_continuation, LamE_one, I1_W32, LamE_one_ge, LamE_one_im, LamE_one_norm⟩

end TDLean.Millennium.BSD.MCx


/-
  TDLean.Constructive.CxOddM1 -- **W1359: the Mellin transform of a weighted twisted theta series**
  (Dirichlet L-function layer, odd characters, rung L3i).

  UNCONDITIONAL, generic in a table `c : ℕ → ℤ` bounded by 1:
  * `Cx.thTo c w m u = c(m+1) (m+1) e^{wu − π(m+1)²e^u}`;
  * the key estimate (`oexp_key`): `log(m+1) + σu − λe^u ≤ (σ−½)ℓ₂ + (σ−½)(u−ℓ₂) − λe^{u−ℓ₂}` with `ℓ₂ = log 2`,
    `λ = π(m+1)²` — the weight is absorbed by halving `λe^u`, i.e. by shifting `u` by `log 2` and `σ` by `½`;
  * **`Cx.thTo_tpb`**: the product bound for `Re w ≥ 1 + 1/(j+1)` (`Cx.SigO`), from the even estimates at `w − ½`;
  * **`Cx.mellin_psio`**: `∫_ℝ Σ_{m≥1} c(m) m e^{wu − πm²e^u} du = π^{−w} Γ(w) L_c(2w − 1)`;
  * **`Cx.mellin_psio_N`**: the same in the reflection variable, with `N^w`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddR2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Real estimates -/

/-- The `θ`-term estimate for a real exponent `σ`. -/
theorem thexp_half {j S m n : Nat} {σ u : R} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) σ)
    (hσS : R.Le σ (R.ofQ (mq S))) (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (R.exp (σ * u + -(R.exp (R.Lm m) * R.exp u)))
      ((R.ofQ (mq (6 * fact (S + 4) + 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) * Cx.r2 n) := by
  have hA := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc j)) m
  have hB := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  refine R.le_cases u (fun hneg => ?_) (fun hpos => ?_)
  · have hun : R.Le u (-R.ofQ (mq n)) := R.le_trans (R.le_of_eqv (RE.eqv [u]
      (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring))
      (R.neg_le_neg (R.le_trans hu (R.le_of_eqv (Cx.abs_of_nonpos' hneg))))
    refine Cx.prod_up hA hB (c := 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1)) ?_ (by omega)
    refine R.le_trans (thexp_left hσ hun) (R.le_trans (R.mul_le_mul_left' hA
      (Cx.exp_neg_lin_le (2 * j + 1) n)) (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m,
        Cx.r2 n] (e1 := .mul (.var 0) (.mul (.const (mq (6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))))
          (.var 1))) (e2 := .mul (.const (mq (6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))))
            (.mul (.var 0) (.var 1))) fun v => by qring)))
  · have hun : R.Le (R.ofQ (mq n)) u := R.le_trans hu (R.le_of_eqv (R.abs_of_nonneg hpos))
    have r2A : R.Le (Cx.r2 m) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) :=
      R.rpow_anti (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_anti (Nat.zero_le j)))) m
    refine Cx.prod_up hA hB (c := 6 * fact (S + 4)) ?_ (by omega)
    refine R.le_trans (thexp_right hσS hun) (R.le_trans (R.mul_le_mul_left'
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hB) (R.le_trans (Cx.exp_neg_lin_le 0 m)
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) r2A))) (R.le_of_eqv ?_))
    exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m, Cx.r2 n]
      (e1 := .mul (.mul (.const (mq (fact (S + 4)))) (.var 1))
        (.mul (.const (mq (6 * (0 + 1) * (0 + 1)))) (.var 0)))
      (e2 := .mul (.const (mq (6 * fact (S + 4)))) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize fact (S + 4) = F
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The key estimate**: `l + σu − F ≤ (σ−½)ℓ + ((σ−½)(u−ℓ) − E)` when `2l ≤ L`, `L + u ≤ F = 2E`. -/
theorem oexp_key {l Lm u σ ℓ F E : R} (hL : R.Le (l + l) Lm) (hX : R.Le (Lm + u) F)
    (hF : R.Eqv F (R.ofQ 2 * E)) :
    R.Le (l + (σ * u + -F))
      ((σ + -R.ofQ (invSucc 1)) * ℓ + ((σ + -R.ofQ (invSucc 1)) * (u + -ℓ) + -E)) := by
  have k : R.Le (l + l + u) (R.ofQ 2 * E) :=
    R.le_trans (R.add_le_add hL (R.le_refl u)) (R.le_trans hX (R.le_of_eqv hF))
  have k2 : R.Le (R.ofQ (invSucc 1) * (l + l + u)) (R.ofQ (invSucc 1) * (R.ofQ 2 * E)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) k
  refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
    (R.neg_respects hF)))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [l, u, σ, ℓ, E]
      (e1 := .add (.var 0) (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.const 2) (.var 4)))))
      (e2 := .add (.add (.mul (.add (.var 2) (.neg (.const (invSucc 1)))) (.var 3))
          (.add (.mul (.add (.var 2) (.neg (.const (invSucc 1)))) (.add (.var 1) (.neg (.var 3))))
            (.neg (.var 4))))
        (.add (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.var 0)) (.var 1)))
          (.neg (.mul (.const (invSucc 1)) (.mul (.const 2) (.var 4)))))) fun v => by qrw)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add k2 (R.le_refl _))) (R.le_of_eqv ?_)
  exact RE.eqv [(σ + -R.ofQ (invSucc 1)) * ℓ + ((σ + -R.ofQ (invSucc 1)) * (u + -ℓ) + -E),
      R.ofQ (invSucc 1) * (R.ofQ 2 * E)]
    (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 1)))) (e2 := .var 0) fun v => by qrv

namespace Cx

/-- `|u + c| ≥ n − C` from `|u| ≥ n`, `|c| ≤ C`. -/
theorem abs_shift_ge {u c : R} {n C : Nat} (hc : R.Le (R.abs c) (R.ofQ (mq C)))
    (hn : R.Le (R.ofQ (mq n)) (R.abs u)) : R.Le (R.ofQ (mq (n - C))) (R.abs (u + c)) := by
  rcases Nat.le_total n C with h | h
  · rw [Nat.sub_eq_zero_of_le h]; exact R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg _)
  · obtain ⟨d, rfl⟩ : ∃ d, n = C + d := ⟨n - C, by omega⟩
    rw [show C + d - C = d by omega]
    have h1 : R.Le (R.abs u) (R.abs (u + c) + R.ofQ (mq C)) :=
      R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u, c] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qring)))
        (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _)
          (R.le_of_eqv_of_le (R.abs_neg_eqv c) hc)))
    have h3 : R.Le (R.ofQ (mq C) + R.ofQ (mq d)) (R.abs (u + c) + R.ofQ (mq C)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq C)) (.const (mq d)))
        (e2 := .const (mq (C + d))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))
        (R.le_trans hn h1)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq d))
      (e2 := .add (.add (.const (mq C)) (.const (mq d))) (.neg (.const (mq C)))) fun v => by qrh))
      (R.le_trans (R.add_le_add h3 (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.abs (u + c)]
        (e1 := .add (.add (.var 0) (.const (mq C))) (.neg (.const (mq C)))) (e2 := .var 0)
        fun v => by qring)))

/-- `(n)^{−2} ≤ 4 (n+1)^{−2}`. -/
theorem r2_pred (n : Nat) : R.Le (r2 (n - 1)) (R.ofQ (mq 4) * r2 n) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (inv_sq_rpow _))) (R.le_trans (R.ofQ_le (sq_le_shift n 1))
    (R.le_of_eqv (R.eqv_trans (ofQ_mulO _ _) (R.mul_respects (R.eqv_refl _) (inv_sq_rpow n)))))

/-! ## The weighted terms -/

/-- `c(m+1) (m+1) e^{wu − π(m+1)²e^u}`. -/
abbrev thTo (c : Nat → Int) (w : Cx) (m : Nat) (u : R) : Cx :=
  ofZ (c (m + 1)) * (ofR (R.ofQ (mq (m + 1))) * thT w m u)

/-- The abscissa `1 + 1/(j+1)`, written as `σ' + 1/(2j+2) + ½`. -/
abbrev SigO (j : Nat) : Q := sigP j + invSucc (2 * j + 1) + invSucc 1

abbrev thoH (j S : Nat) : Nat := 6 * fact (S + 4) + 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1)
abbrev thoK (j S : Nat) : Nat := 2 * (eB S * (thoH j S * 4))

theorem sigO_shift {j : Nat} {σ : R} (h : R.Le (R.ofQ (SigO j)) σ) :
    R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) (σ + -R.ofQ (invSucc 1)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (sigP j + invSucc (2 * j + 1)))
    (e2 := .add (.const (SigO j)) (.neg (.const (invSucc 1)))) fun v => by
      simp only [RE.ev]; unfold SigO sigP Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
    (R.add_le_add h (R.le_refl _))

theorem sub_half_le (σ : R) : R.Le (σ + -R.ofQ (invSucc 1)) σ :=
  R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_nonneg 1))))
    (R.le_of_eqv (RE.eqv [σ] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrv))

theorem sigO_base {j : Nat} {σ : R} (h : R.Le (R.ofQ (SigO j)) σ) :
    R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) σ :=
  R.le_trans (sigO_shift h) (sub_half_le σ)

/-- `(m+1) e^{σu − λe^u} ≤ e^S · H (m+1)^{−1−δ} n^{−2}` for `|u| ≥ n`, `σ ≥ SigO j`. -/
theorem wexp_bound {j S m n : Nat} {σ u : R} (hσ : R.Le (R.ofQ (SigO j)) σ) (hσS : R.Le σ (R.ofQ (mq S)))
    (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * u + -(R.exp (R.Lm m) * R.exp u)))
      (R.ofQ (mq (eB S)) * ((R.ofQ (mq (thoH j S)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) *
        (R.ofQ (mq 4) * r2 n))) := by
  have hσ' := sigO_shift hσ
  have hσ'S : R.Le (σ + -R.ofQ (invSucc 1)) (R.ofQ (mq S)) := R.le_trans (sub_half_le σ) hσS
  have hσ'0 : R.Le (R.ofQ 0) (σ + -R.ofQ (invSucc 1)) :=
    R.le_trans (R.ofQ_le (add_nonneg (sigP_facts j).1 (invSucc_nonneg _))) hσ'
  have hl0 : R.Le (R.ofQ 0) (R.lnat 1) := R.lnat_nonneg 1
  have hl1 : R.Le (R.lnat 1) (R.ofQ (mq 1)) := R.lnat_le_nat 1
  have hu' : R.Le (R.ofQ (mq (n - 1))) (R.abs (u + -R.lnat 1)) :=
    abs_shift_ge (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_of_nonneg hl0) hl1)) hu
  have hb := thexp_half (m := m) hσ' hσ'S hu'
  have he : R.Le (R.exp ((σ + -R.ofQ (invSucc 1)) * R.lnat 1)) (R.ofQ (mq (eB S))) :=
    rexp_le_eB' (R.le_trans (R.mul_le_mul_left' hσ'0 hl1) (R.le_trans (R.le_of_eqv
      (RE.eqv [σ + -R.ofQ (invSucc 1)] (e1 := .mul (.var 0) (.const (mq 1))) (e2 := .var 0) fun v => by qrv))
      hσ'S))
  have e_u : R.Eqv (R.exp u) (R.exp (u + -R.lnat 1) * R.ofQ (mq 2)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [u, R.lnat 1] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qrv))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat 1)))
  have hF : R.Eqv (R.exp (R.Lm m) * R.exp u) (R.ofQ 2 * (R.exp (R.Lm m) * R.exp (u + -R.lnat 1))) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) e_u) (RE.eqv [R.exp (R.Lm m), R.exp (u + -R.lnat 1)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq 2)))) (e2 := .mul (.const 2) (.mul (.var 0) (.var 1)))
      fun v => by qrw)
  have hX : R.Le (R.Lm m + u) (R.exp (R.Lm m) * R.exp u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.Lm m + u] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qrv)) (R.le_trans (R.sig_le_exp (R.ofQ_le (by unfold Q.Le; decide))
        (R.le_refl _) (R.Lm m + u)) (R.le_of_eqv (R.exp_add _ _)))
  have hk := oexp_key (l := R.lnat m) (σ := σ) (ℓ := R.lnat 1) (Lm_ge m) hX hF
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_lnat m)) (R.eqv_refl _))
    (R.eqv_symm (R.exp_add _ _)))) (R.le_trans (R.exp_mono hk) (R.le_trans (R.le_of_eqv (R.exp_add _ _))
      (R.le_trans (R.mul_le_mul_nonneg he (R.exp_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_trans hb (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
          (R.rpow_nonneg _ _)) (r2_pred n)))))))

/-- **The product bound for the weighted `θ`-terms** on `Re w ≥ 1 + 1/(j+1)`, `‖w‖ ≤ S`. -/
theorem thTo_tpb {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j S : Nat} {w : Cx}
    (hσ : R.Le (R.ofQ (SigO j)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) : TPB (thTo c w) (thoK j S) j := by
  intro m n u hu
  have hre : R.Eqv (w * ofR u + -ofR (R.exp (R.Lm m) * R.exp u)).re
      (w.re * u + -(R.exp (R.Lm m) * R.exp u)) :=
    RE.eqv [w.re, w.im, u, R.exp (R.Lm m) * R.exp u]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have n1 : R.Le (norm (ofR (R.ofQ (mq (m + 1))) * thT w m u))
      (R.ofQ (mq 2) * (R.ofQ (mq (m + 1)) * R.exp (w.re * u + -(R.exp (R.Lm m) * R.exp u)))) := by
    refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg
      (R.le_of_eqv (R.abs_of_nonneg hA0)) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' hA0
        (R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
          (R.le_of_eqv (R.exp_respects hre))))) (R.le_of_eqv ?_)))
    exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (w.re * u + -(R.exp (R.Lm m) * R.exp u))]
      (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1))) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1)))
      fun v => by qring
  have hw := wexp_bound (j := j) (m := m) hσ (re_le_S hS) hu
  refine R.le_trans (norm_mul_le_of (ofZ_le1 (hc (m + 1)).1 (hc (m + 1)).2)) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans n1 (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) hw))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m, r2 n]
    (e1 := .mul (.const (mq 1)) (.mul (.const (mq 2)) (.mul (.const (mq (eB S)))
      (.mul (.mul (.const (mq (thoH j S))) (.var 0)) (.mul (.const (mq 4)) (.var 1))))))
    (e2 := .mul (.mul (.const (mq (thoK j S))) (.var 0)) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold thoK
      generalize thoH j S = H; generalize eB S = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- Local uniform continuity of the weighted terms. -/
theorem thTo_locuc (c : Nat → Int) (w : Cx) (m : Nat) :
    LocUC (thTo c w m) (fun A k => thTω w m A (cxM (ofR (R.ofQ (mq (m + 1)))) *
      (cxM (ofZ (c (m + 1))) * (k + 1) + 1))) :=
  locuc_cmul (g := fun u => ofR (R.ofQ (mq (m + 1))) * thT w m u)
    (ω := fun A k => thTω w m A (cxM (ofR (R.ofQ (mq (m + 1)))) * (k + 1))) (ofZ (c (m + 1)))
    (locuc_cmul (g := thT w m) (ω := thTω w m) (ofR (R.ofQ (mq (m + 1)))) (thT_locuc w m))

/-! ## The Mellin transform -/

theorem zhalf_odd {j : Nat} {w : Cx} (hσ : R.Le (R.ofQ (SigO j)) w.re) :
    ZHalf j (w + w + -ofR (R.ofQ 1)) := by
  have h := zhalf_of (w := w + -ofR (R.ofQ (invSucc 1))) (R.le_trans (sigO_shift hσ) (R.le_of_eqv
    (RE.eqv [w.re] (e1 := .add (.var 0) (.neg (.const (invSucc 1))))
      (e2 := .add (.var 0) (.neg (.const (invSucc 1)))) fun v => by qrv)))
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [w.re] (e1 := .add (.add (.var 0) (.neg (.const (invSucc 1))))
      (.add (.var 0) (.neg (.const (invSucc 1)))))
    (e2 := .add (.add (.var 0) (.var 0)) (.neg (.const 1))) fun v => by qrv

/-- `(m+1) (m+1)^{−2w} = (m+1)^{−(2w−1)}`. -/
theorem npow_wt (w : Cx) (m : Nat) :
    Eqv (ofR (R.ofQ (mq (m + 1))) * npow (w + w) m) (npow (w + w + -ofR (R.ofQ 1)) m) := by
  unfold npow
  refine eqv_trans (mul_respects (eqv_symm (eqv_trans (exp_ofR _) (ofR_respects' (R.exp_lnat m))))
    (eqv_refl _)) (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects ?_))
  exact CE.eqv [w, ofR (R.lnat m)] (e1 := .add (.var 1) (.neg (.mul (.add (.var 0) (.var 0)) (.var 1))))
    (e2 := .neg (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem lmo_alg (a X n G : Cx) (h : Eqv X (G * n)) (A : Cx) :
    Eqv (a * (A * X)) (G * (a * (A * n))) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) h))
    (CE.eqv [a, A, G, n] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))) (fun v => by cering) (fun v => by cering))

/-- **The Mellin transform of the weighted twisted `ψ`**: for `Re w ≥ 1 + 1/(j+1)`,
  `∫_ℝ Σ_{m ≥ 1} c(m) m e^{wu − πm² e^u} du = π^{−w} Γ(w) L_c(2w − 1)`. -/
theorem mellin_psio {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j S : Nat} {w : Cx}
    (hσ : R.Le (R.ofQ (SigO j)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (tsumF (thTo c w) (thTo_tpb hc hσ hS))
        (locuc_tsum (fun m => thTo_locuc c w m) (thTo_tpb hc hσ hS)) (tdecay_tsum (thTo_tpb hc hσ hS)))
      ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of (sigO_base hσ)) hS) * Lw c hc (zhalf_odd hσ)) := by
  have hP := thTo_tpb hc hσ hS
  have hP0 := thT_tpb (sigO_base hσ) hS
  have eT := LInt_tsum (fun m => thTo_locuc c w m) hP
  have hN := dbound_ofZ_mul (z := fun i => c (i + 1)) (fun i => hc (i + 1)) (npow_dbound (zhalf_odd hσ))
  have term : ∀ m, Eqv (LInt (thTo c w m) (thTo_locuc c w m) (tdecay_m hP m))
      ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of (sigO_base hσ)) hS) *
        (ofZ (c (m + 1)) * npow (w + w + -ofR (R.ofQ 1)) m)) := by
    intro m
    have hD1 := tdecay_cmul (ofR (R.ofQ (mq (m + 1)))) (tdecay_m hP0 m)
    have hU1 := locuc_cmul (g := thT w m) (ω := thTω w m) (ofR (R.ofQ (mq (m + 1)))) (thT_locuc w m)
    have i1 := LInt_cmul (ofZ (c (m + 1))) hU1 hD1 (thTo_locuc c w m) (tdecay_m hP m)
    have i2 := LInt_cmul (ofR (R.ofQ (mq (m + 1)))) (thT_locuc w m) (tdecay_m hP0 m) hU1 hD1
    have i3 := thT_LInt (zstrip_of (sigO_base hσ)) hS m (thT_locuc w m) (tdecay_m hP0 m)
    refine eqv_trans i1 (eqv_trans (mul_respects (eqv_refl _) i2) (eqv_trans (lmo_alg _ _ _ _ i3 _)
      (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (npow_wt w m)))))
  have hC := dLim_congr (lint_dbound (fun m => thTo_locuc c w m) hP)
    (DBound_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of (sigO_base hσ)) hS) hN) term
  have hM := dLim_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of (sigO_base hσ)) hS) hN
    (DBound_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of (sigO_base hσ)) hS) hN)
  exact eqv_trans eT (eqv_trans hC hM)

/-- **The weighted Mellin transform in the reflection variable**: with `ℓ = log N`,
  `∫_ℝ e^{wℓ} G_w(u − ℓ) du = N^w π^{−w} Γ(w) L_c(2w − 1)`, `G_w(t) = Σ c(m) m e^{wt − πm²e^t}`. -/
theorem mellin_psio_N {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j S : Nat} {w : Cx}
    (hσ : R.Le (R.ofQ (SigO j)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) (P : Nat) :
    Eqv (LInt (fun u => exp (w * ofR (R.lnat P)) * tsumF (thTo c w) (thTo_tpb hc hσ hS) (u + -R.lnat P))
        (locuc_cmul _ (locuc_shift (locuc_tsum (fun m => thTo_locuc c w m) (thTo_tpb hc hσ hS))
          (lnat_abs_neg P)))
        (tdecay_cmul _ (decay_shiftC (tdecay_tsum (thTo_tpb hc hσ hS)) (lnat_abs_neg P))))
      (exp (w * ofR (R.lnat P)) *
        ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of (sigO_base hσ)) hS) * Lw c hc (zhalf_odd hσ))) := by
  have hP := thTo_tpb hc hσ hS
  have hU := locuc_tsum (fun m => thTo_locuc c w m) hP
  have hD := tdecay_tsum hP
  have hU1 := locuc_shift hU (lnat_abs_neg P)
  have hD1 := decay_shiftC hD (lnat_abs_neg P)
  exact eqv_trans (LInt_cmul _ hU1 hD1 _ _) (mul_respects (eqv_refl _) (eqv_trans
    (LInt_shiftNeg hU hD (R.lnat_nonneg P) (lnat_le_pow P) hU1 hD1) (mellin_psio hc hσ hS)))

end Cx

end TDLean.Constructive

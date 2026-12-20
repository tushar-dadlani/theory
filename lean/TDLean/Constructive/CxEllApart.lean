/-
  TDLean.Constructive.CxEllApart -- **C3-7, part 1: a lower bound for `θ₁`** (docs/c3_scoping.md §4,
  "Apartness"), choice-free.

  Notation of `CxEllTheta`: `θ₁(x) = −i Σ_n (−1)ⁿ q^{(n+½)²} e^{i(2n+1)x}`, `q = e^{−π}`. Put `u = e^{ix}` and
  `D(x) = u − u⁻¹ = 2i sin x` (`Cx.apD`).
  * **Factorisation of the pairs** (`Cx.ap_bzt`, `Cx.ap_fact`): the two-sided sum pairs the terms `n` and
    `−n−1`, and `u^k − u^{−k} = D·P_k`, `P_k = Σ_{j<k} u^{k−1−2j}` (telescoping), so the `m`-th pair is
    `(−1)^m q^{(m+½)²}·D·P_{2m+1}`.
  * **Tail estimate** on `|Im x| ≤ π/2`: `‖q^{(m+½)²}u^n‖ ≤ 2e^{−π/4}e^{−3m}` for `|n| ≤ 2m` (`Cx.ap_ph_bd`,
    using `π ≥ 3`), so the pairs `m ≥ 1` are bounded by `‖D‖·b_m` with `b_{m+1} ≤ b_m/2` and
    `2b₁ ≤ (3/4)e^{−π/4}` (`e³ ≥ 16`).
  * **`Cx.ap_th1_D`**: `‖θ₁(x)‖ ≥ (1/12)·‖D(x)‖` for `|Im x| ≤ π/2` (with `e^{−π/4} ≥ 1/3`).
  * **`Cx.ap_D_box`**: at `x = π(r + si)` with rational `|r|, |s| ≤ ½`,
    `‖D‖ = |cos πr|·|e^{−πs} − e^{πs}| + |sin πr|·(e^{−πs} + e^{πs}) ≥ (|r| + |s|)/4`.
  * **`Cx.ap_th1_box`**: hence `‖θ₁(π(A + Bi)/(N+1))‖ ≥ (|A| + |B|)/(48(N+1))` for integers with
    `2|A|, 2|B| ≤ N + 1`, and **`Cx.ap_th1_apart`**: `θ₁(π(A + Bi)/(N+1))` is apart from `0` (rate
    `48(N+1)`) unless `A = B = 0`.
  `‖·‖` is the `L¹` norm `|Re| + |Im|` of `CxDeriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllCM
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.show false

namespace Cx

local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)

/-! ## The factorisation `u^k − u^{−k} = D·P_k` -/

/-- `D(x) = e^{ix} − e^{−ix}`. -/
abbrev apD (x : Cx) : Cx := ellPh 1 x + -ellPh (-1) x

theorem ap_phmul (a b : Int) (x : Cx) : Eqv (ellPh a x * ellPh b x) (ellPh (a + b) x) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans
    (CE.eqv [ofZ a, ofZ b, x] (e1 := .add (.mul (.var 0) (.mul .ci (.var 2))) (.mul (.var 1) (.mul .ci (.var 2))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.mul .ci (.var 2))) (fun v => by cering) (fun v => by cering))
    (mul_respects (ofZ_add a b) (eqv_refl _))))

theorem ap_Dmul (n : Int) (x : Cx) : Eqv (apD x * ellPh n x) (ellPh (n + 1) x + -ellPh (n - 1) x) :=
  eqv_trans (CE.eqv [ellPh 1 x, ellPh (-1) x, ellPh n x] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering))
    (add_respects (eqv_trans (ap_phmul _ _ _) (ellPh_idx x (by omega)))
      (neg_respects (eqv_trans (ap_phmul _ _ _) (ellPh_idx x (by omega)))))

theorem ap_tele (f : Nat → Cx) : ∀ n, Eqv (esum (fun j => f j + -f (j + 1)) n) (f 0 + -f n)
  | 0 => CE.eqv [f 0] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)
  | n + 1 => eqv_trans (add_respects (ap_tele f n) (eqv_refl _))
      (CE.eqv [f 0, f n, f (n + 1)] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
        (e2 := .add (.var 0) (.neg (.var 2))) (fun v => by cering) (fun v => by cering))

theorem ap_mul_esum (c : Cx) (g : Nat → Cx) : ∀ n, Eqv (c * esum g n) (esum (fun j => c * g j) n)
  | 0 => CE.eqv [c] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  | n + 1 => eqv_trans (CE.eqv [c, esum g n, g n] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering))
      (add_respects (ap_mul_esum c g n) (eqv_refl _))

/-- `P_k(x) = Σ_{j<k} e^{i(k−1−2j)x}`. -/
abbrev apP (k : Nat) (x : Cx) : Cx := esum (fun j => ellPh ((k : Int) - 1 - 2 * (j : Int)) x) k

/-- **`u^k − u^{−k} = D·P_k`.** -/
theorem ap_fact (k : Nat) (x : Cx) : Eqv (apD x * apP k x) (ellPh (k : Int) x + -ellPh (-(k : Int)) x) := by
  refine eqv_trans (ap_mul_esum _ _ k) (eqv_trans (esum_congr (n := k)
    (g := fun j => (fun j : Nat => ellPh ((k : Int) - 2 * (j : Int)) x) j + -(fun j : Nat => ellPh ((k : Int) - 2 * (j : Int)) x) (j + 1))
    (fun t _ => ?_) k (Nat.le_refl k)) ?_)
  · exact eqv_trans (ap_Dmul _ x) (add_respects (ellPh_idx x (by omega)) (neg_respects (ellPh_idx x (by push_cast; omega))))
  · exact eqv_trans (ap_tele _ k) (add_respects (ellPh_idx x (by omega)) (neg_respects (ellPh_idx x (by omega))))

/-- The weight `q^{(m+½)²} = e^{−π(2m+1)²/4}`. -/
abbrev apG (m : Nat) : Cx := gq (R.ofQ (invSucc 3)) (1 * ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)))

theorem ap_ofZ_neg (a : Int) : Eqv (ofZ (-a)) (-ofZ a) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (-a))) (e2 := .neg (.const (ofInt a))) fun v => by qrell,
   RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrell⟩

theorem ap_bsgn (m : Nat) : bsgn (Int.negSucc m) = -bsgn (m : Int) := by
  simp only [bsgn]; rw [Int.negSucc_eq]; omega

/-- **The `m`-th pair** `θ₁`-term: `(−1)^m q^{(m+½)²}(u^{2m+1} − u^{−2m−1})`. -/
theorem ap_bzt (x : Cx) (m : Nat) : Eqv (bzt (ell1t x) m)
    (ofZ (bsgn (m : Int)) * (apG m * (ellPh (2 * (m : Int) + 1) x + -ellPh (-(2 * (m : Int) + 1)) x))) := by
  have hs : Eqv (ofZ (bsgn (Int.negSucc m))) (-ofZ (bsgn (m : Int))) := by
    rw [ap_bsgn]; exact ap_ofZ_neg _
  have hg : Eqv (gq (R.ofQ (invSucc 3)) (1 * ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1)))) (apG m) :=
    gq_congr _ (by rw [Int.negSucc_eq]; iring)
  have hp : Eqv (ellPh (2 * Int.negSucc m + 1) x) (ellPh (-(2 * (m : Int) + 1)) x) :=
    ellPh_idx x (by rw [Int.negSucc_eq]; iring)
  show Eqv (ofZ (bsgn (m : Int)) * (apG m * ellPh (2 * (m : Int) + 1) x) +
    ofZ (bsgn (Int.negSucc m)) * (gq (R.ofQ (invSucc 3)) (1 * ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1))) *
      ellPh (2 * Int.negSucc m + 1) x)) _
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects hs (mul_respects hg hp))) ?_
  exact CE.eqv [ofZ (bsgn (m : Int)), apG m, ellPh (2 * (m : Int) + 1) x, ellPh (-(2 * (m : Int) + 1)) x]
    (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.neg (.var 0)) (.mul (.var 1) (.var 3))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) (fun v => by cering) (fun v => by cering)

/-- The pair as `D` times the rest. -/
theorem ap_bzt_D (x : Cx) (m : Nat) : Eqv (bzt (ell1t x) m)
    (apD x * (ofZ (bsgn (m : Int)) * (apG m * apP (2 * m + 1) x))) := by
  have hf := ap_fact (2 * m + 1) x
  have e : Eqv (ellPh (2 * (m : Int) + 1) x + -ellPh (-(2 * (m : Int) + 1)) x) (apD x * apP (2 * m + 1) x) :=
    eqv_symm (eqv_trans hf (add_respects (ellPh_idx x (by push_cast; iring)) (neg_respects (ellPh_idx x (by push_cast; iring)))))
  refine eqv_trans (ap_bzt x m) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e)) ?_)
  exact CE.eqv [ofZ (bsgn (m : Int)), apG m, apD x, apP (2 * m + 1) x]
    (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))) (fun v => by cering) (fun v => by cering)

/-! ## The tail estimate -/

/-- `e^{−π/4}` (the weight of the pair `m = 0`). -/
abbrev apg0 : R := R.exp (-(R.pi * R.ofQ (ofInt 1) * R.ofQ (invSucc 3)))

/-- `e^{−3}`. -/
abbrev apE3 : R := R.exp (-(R.ofQ (mq 3)))

theorem ap_pi3 : R.Le (R.ofQ (mq 3)) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) pi_ge_cert

theorem ap_absn {n : Int} {m : Nat} (hn1 : -(2 * (m : Int)) ≤ n) (hn2 : n ≤ 2 * (m : Int)) :
    R.Le (R.abs (R.ofQ (ofInt n))) (R.ofQ (mq (2 * m))) := by
  refine abs_ofQ_le ?_
  unfold Q.Le Q.abs ofInt mq
  show (n.natAbs : Int) * 1 ≤ ((2 * m : Nat) : Int) * 1
  rw [show ((2 * m : Nat) : Int) = 2 * (m : Int) by omega]
  rcases Int.natAbs_eq n with h | h <;> omega

theorem ap_mm (m : Nat) : (m : Int) ≤ (m : Int) * (m : Int) := by
  have h := Int.ofNat_le.mpr (Nat.le_mul_self m); rw [Int.natCast_mul] at h; exact h

/-- **The exponent estimate**: `−π(2m+1)²/4 − nt ≤ −π/4 − 3m` for `|n| ≤ 2m`, `|t| ≤ π/2`. -/
theorem ap_expo (m : Nat) (n : Int) (hn1 : -(2 * (m : Int)) ≤ n) (hn2 : n ≤ 2 * (m : Int)) {t : R}
    (ht : R.Le (R.abs t) (R.pi * R.ofQ (invSucc 1))) :
    R.Le (-(R.pi * R.ofQ (ofInt (1 * ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)))) * R.ofQ (invSucc 3)) + -(R.ofQ (ofInt n) * t))
      (-(R.pi * R.ofQ (ofInt 1) * R.ofQ (invSucc 3)) + -(R.ofQ (mq m) * R.ofQ (mq 3))) := by
  have h1 : R.Le (-(R.ofQ (ofInt n) * t)) (R.ofQ (mq (2 * m)) * (R.pi * R.ofQ (invSucc 1))) :=
    R.le_trans (R.neg_le_abs _) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans
      (R.mul_le_mul_nonneg (ap_absn hn1 hn2) (R.abs_nonneg t)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ht)))
  have h2 : R.Le (R.ofQ 0) ((R.pi + -R.ofQ (mq 3)) * R.ofQ (mq (m * m))) :=
    R.mul_nonneg (R.sub_nonneg ap_pi3) (R.ofQ_le (ofInt_nonneg _))
  have hmm := ap_mm m
  have h3 : R.Le (R.ofQ 0) (R.ofQ (ofInt (3 * ((m : Int) * (m : Int) - (m : Int))))) :=
    R.ofQ_le (ell_ofInt_nn (by omega))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn (ell_add_nn (R.sub_nonneg h1) h2) h3) ?_)
  exact RE.eqv [R.pi, t]
    (e1 := .add (.add (.add (.mul (.const (mq (2 * m))) (.mul (.var 0) (.const (invSucc 1))))
        (.neg (.neg (.mul (.const (ofInt n)) (.var 1)))))
      (.mul (.add (.var 0) (.neg (.const (mq 3)))) (.const (mq (m * m)))))
      (.const (ofInt (3 * ((m : Int) * (m : Int) - (m : Int))))))
    (e2 := .add (.add (.neg (.mul (.mul (.var 0) (.const (ofInt 1))) (.const (invSucc 3))))
        (.neg (.mul (.const (mq m)) (.const (mq 3)))))
      (.neg (.add (.neg (.mul (.mul (.var 0) (.const (ofInt (1 * ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)))))) (.const (invSucc 3))))
        (.neg (.mul (.const (ofInt n)) (.var 1)))))) fun v => by qrell

/-- **The phase bound**: `‖q^{(m+½)²}e^{inx}‖ ≤ 2e^{−π/4}(e^{−3})^m` for `|n| ≤ 2m`, `|Im x| ≤ π/2`. -/
theorem ap_ph_bd {x : Cx} (hx : R.Le (R.abs x.im) (R.pi * R.ofQ (invSucc 1))) (m : Nat) (n : Int)
    (hn1 : -(2 * (m : Int)) ≤ n) (hn2 : n ≤ 2 * (m : Int)) :
    R.Le (norm (apG m * ellPh n x)) (R.ofQ (mq 2) * (apg0 * R.pw apE3 m)) := by
  have ex := ap_expo m n hn1 hn2 hx
  generalize hA : -(R.pi * R.ofQ (ofInt (1 * ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)))) * R.ofQ (invSucc 3)) = A at ex
  have hG : apG m = ofR (R.exp A) := by rw [← hA]
  rw [hG]
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _))
    (R.eqv_refl _))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (norm_exp_le2 _)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp A, R.exp (ofZ n * (cI * x)).re]
      (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1))) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1)))
      fun v => by qrell) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono
    (R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (ell_re n x)) ex))) ?_
  exact R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_neg_mq_mul (R.ofQ (mq 3)) m))))

/-- The majorant `b_m = (2m+1)·2e^{−π/4}(e^{−3})^m`. -/
abbrev apb (m : Nat) : R := R.ofQ (mq (2 * m + 1)) * (R.ofQ (mq 2) * (apg0 * R.pw apE3 m))

theorem ap_P_bd {x : Cx} (hx : R.Le (R.abs x.im) (R.pi * R.ofQ (invSucc 1))) (m : Nat) :
    R.Le (norm (apG m * apP (2 * m + 1) x)) (apb m) :=
  R.le_of_eqv_of_le (norm_respects (ap_mul_esum _ _ _)) (bth_esum_le (2 * m + 1) fun i hi =>
    ap_ph_bd hx m _ (by push_cast; omega) (by push_cast; omega))

/-- **The `m`-th pair** is bounded by `‖D‖·b_m`. -/
theorem ap_term_bd {x : Cx} (hx : R.Le (R.abs x.im) (R.pi * R.ofQ (invSucc 1))) (m : Nat) :
    R.Le (norm (bzt (ell1t x) m)) (norm (apD x) * apb m) :=
  R.le_of_eqv_of_le (norm_respects (ap_bzt_D x m)) (R.le_trans (norm_mul_le _ _)
    (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans (ell_sgn_le _ _) (ap_P_bd hx m))))

theorem ap_E3_le : R.Le apE3 (R.ofQ (invSucc 15)) := by
  have h := R.exp_mul_exp_neg (R.ofQ (mq 3))
  refine R.le_trans (R.le_of_eqv (RE.eqv [apE3] (e1 := .var 0) (e2 := .mul (.const (invSucc 15)) (.mul (.const (mq 16)) (.var 0)))
    fun v => by qrell)) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 15) (R.le_trans
      (R.mul_le_mul_nonneg e3_ge16 (R.exp_nonneg _)) (R.le_of_eqv h))) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc 15)) (.const 1)) (e2 := .const (invSucc 15)) fun v => by qrell)))

theorem ap_W_nn (m : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (apg0 * R.pw apE3 m)) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_nonneg (R.exp_nonneg _) (R.pw_nonneg (R.exp_nonneg _) m))

theorem ap_b_nn (m : Nat) : R.Le (R.ofQ 0) (apb m) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (ap_W_nn m)

/-- **`b_{m+1} ≤ b_m/2`.** -/
theorem ap_b_ratio (m : Nat) : R.Le (apb (m + 1) + apb (m + 1)) (apb m) := by
  have hW := ap_W_nn m
  have h1 : R.Le (R.ofQ 0) ((R.ofQ (mq 2) * (apg0 * R.pw apE3 m)) * (R.ofQ (mq (14 * m + 5)) * R.ofQ (invSucc 7))) :=
    R.mul_nonneg hW (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg 7)))
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (2 * m + 3))) * ((R.ofQ (mq 2) * (apg0 * R.pw apE3 m)) * (R.ofQ (invSucc 15) + -apE3))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg hW (R.sub_nonneg ap_E3_le))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn h1 h2) ?_)
  show R.Eqv _ (R.ofQ (mq (2 * m + 1)) * (R.ofQ (mq 2) * (apg0 * R.pw apE3 m)) +
    -(R.ofQ (mq (2 * (m + 1) + 1)) * (R.ofQ (mq 2) * (apg0 * (R.pw apE3 m * apE3))) +
      R.ofQ (mq (2 * (m + 1) + 1)) * (R.ofQ (mq 2) * (apg0 * (R.pw apE3 m * apE3)))))
  exact RE.eqv [apg0, R.pw apE3 m, apE3]
    (e1 := .add (.mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.mul (.const (mq (14 * m + 5))) (.const (invSucc 7))))
      (.mul (.const (mq (2 * (2 * m + 3)))) (.mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.add (.const (invSucc 15)) (.neg (.var 2))))))
    (e2 := .add (.mul (.const (mq (2 * m + 1))) (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))))
      (.neg (.add (.mul (.const (mq (2 * (m + 1) + 1))) (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.var 1) (.var 2)))))
        (.mul (.const (mq (2 * (m + 1) + 1))) (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.var 1) (.var 2)))))))) fun v => by qrell

/-- **`2b₁ ≤ (3/4)e^{−π/4}`.** -/
theorem ap_b1 : R.Le (apb 1 + apb 1) (R.ofQ (mq 3 * invSucc 3) * apg0) := by
  have h : R.Le (R.ofQ 0) (R.ofQ (mq 12) * (apg0 * (R.ofQ (invSucc 15) + -apE3))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.exp_nonneg _) (R.sub_nonneg ap_E3_le))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv h ?_)
  show R.Eqv _ (R.ofQ (mq 3 * invSucc 3) * apg0 + -(R.ofQ (mq (2 * 1 + 1)) * (R.ofQ (mq 2) * (apg0 * (R.ofQ 1 * apE3))) +
    R.ofQ (mq (2 * 1 + 1)) * (R.ofQ (mq 2) * (apg0 * (R.ofQ 1 * apE3)))))
  exact RE.eqv [apg0, apE3]
    (e1 := .mul (.const (mq 12)) (.mul (.var 0) (.add (.const (invSucc 15)) (.neg (.var 1)))))
    (e2 := .add (.mul (.const (mq 3 * invSucc 3)) (.var 0)) (.neg (.add
      (.mul (.const (mq (2 * 1 + 1))) (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.const 1) (.var 1)))))
      (.mul (.const (mq (2 * 1 + 1))) (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.const 1) (.var 1)))))))) fun v => by qrell

/-- Partial sums under a halving majorant: `‖Σ_{n≤M} fₙ‖ + β_M ≤ 2β₀`. -/
theorem ap_geo {f : Nat → Cx} {β : Nat → R} (hf : ∀ n, R.Le (norm (f n)) (β n))
    (hβ : ∀ n, R.Le (β (n + 1) + β (n + 1)) (β n)) : ∀ M, R.Le (norm (dsum f M) + β M) (β 0 + β 0)
  | 0 => R.add_le_add (hf 0) (R.le_refl _)
  | M + 1 => by
    have ih := ap_geo hf hβ M
    refine R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (hf (M + 1)))) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (dsum f M), β (M + 1)]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 1)) (e2 := .add (.var 0) (.add (.var 1) (.var 1))) fun v => by qrell)) ?_
    exact R.le_trans (R.add_le_add (R.le_refl _) (hβ M)) ih

/-- A limit of partial sums bounded by `G` is bounded by `G`. -/
theorem ap_dLim_le {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {G : R} (h : ∀ M, R.Le (norm (dsum f M)) G) :
    R.Le (norm (dLim f hf)) G := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (dlsub_alg (dsum f (dμ K j k)) _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (h _) (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv (R.add_respects (R.eqv_refl _) (two_k_eqv k)))))

/-! ## The lower bound `‖θ₁(x)‖ ≥ ‖D(x)‖/12` -/

theorem ap_bzt0 (x : Cx) : Eqv (bzt (ell1t x) 0) (ofR apg0 * apD x) := by
  refine eqv_trans (ap_bzt x 0) ?_
  have h1 : Eqv (ofZ (bsgn ((0 : Nat) : Int))) c1 := eqv_trans (eqv_refl (ofZ 1)) ofZ_one
  have h2 : Eqv (apG 0) (ofR apg0) := gq_congr _ (by decide)
  refine eqv_trans (mul_respects h1 (mul_respects h2 (add_respects (ellPh_idx (b := 1) x (by decide))
    (neg_respects (ellPh_idx (b := -1) x (by decide)))))) ?_
  exact CE.eqv [ofR apg0, apD x] (e1 := .mul (.const 1) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem ap_split_alg (S B T : Cx) (h : Eqv S (B + T)) : Eqv B (S + -T) :=
  eqv_trans (CE.eqv [B, T] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    (fun v => by cering) (fun v => by cering)) (add_respects (eqv_symm h) (eqv_refl _))

/-- **`‖θ₁(x)‖ ≥ ¼e^{−π/4}‖D(x)‖`** on `|Im x| ≤ π/2`. -/
theorem ap_add0 (Y : R) : R.Eqv Y (Y + R.ofQ 0) :=
  RE.eqv [Y] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrell

theorem ap_dist2 (Y a : R) : R.Eqv (Y * a + Y * a) (Y * (a + a)) :=
  RE.eqv [Y, a] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.add (.var 1) (.var 1)))
    fun v => by qrell

theorem ap_tail_bd {x : Cx} (hx : R.Le (R.abs x.im) (R.pi * R.ofQ (invSucc 1))) {K j : Nat}
    (hf' : DBound (fun n => bzt (ell1t x) (n + 1)) K j) :
    R.Le (norm (dLim (fun n => bzt (ell1t x) (n + 1)) hf')) (norm (apD x) * (R.ofQ (mq 3 * invSucc 3) * apg0)) := by
  refine ap_dLim_le hf' fun M => ?_
  have g := ap_geo (f := fun n => bzt (ell1t x) (n + 1)) (β := fun n => norm (apD x) * apb (n + 1))
    (fun n => ap_term_bd hx (n + 1)) (fun n => R.le_of_eqv_of_le (ap_dist2 _ _) (R.mul_le_mul_left' (norm_nonneg _) (ap_b_ratio (n + 1)))) M
  have hb := R.mul_nonneg (norm_nonneg (apD x)) (ap_b_nn (M + 1))
  refine R.le_trans (R.le_trans (R.le_of_eqv (ap_add0 _)) (R.add_le_add (R.le_refl _) hb)) ?_
  refine R.le_trans g (R.le_trans (R.le_of_eqv (ap_dist2 _ _)) (R.mul_le_mul_left' (norm_nonneg _) ap_b1))

theorem ap_dLim_g0 {x : Cx} (hx : R.Le (R.abs x.im) (R.pi * R.ofQ (invSucc 1))) {K j : Nat}
    (hf : DBound (bzt (ell1t x)) K j) :
    R.Le (R.ofQ (invSucc 3) * (apg0 * norm (apD x))) (norm (dLim (bzt (ell1t x)) hf)) := by
  have hf' := dbound_succ hf
  have hsplit := dLim_succ hf hf'
  have hTb := ap_tail_bd hx hf'
  have h0 : R.Eqv (norm (bzt (ell1t x) 0)) (apg0 * norm (apD x)) :=
    R.eqv_trans (norm_respects (ap_bzt0 x)) (R.eqv_trans (norm_ofR_mul _ _)
      (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _)))
  generalize dLim (bzt (ell1t x)) hf = S at hsplit ⊢
  generalize dLim (fun n => bzt (ell1t x) (n + 1)) hf' = T at hsplit hTb
  have hle : R.Le (apg0 * norm (apD x)) (norm S + norm T) :=
    R.le_of_eqv_of_le (R.eqv_symm h0) (R.le_of_eqv_of_le (norm_respects (ap_split_alg _ _ _ hsplit))
      (R.le_trans (norm_add_le _ _) (R.le_of_eqv (R.add_respects (R.eqv_refl _) (norm_neg _)))))
  have hfin : R.Le (R.ofQ (invSucc 3) * (apg0 * norm (apD x))) (norm S) := by
    have hh := R.add_le_add hle (R.neg_le_neg hTb)
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hh (R.le_of_eqv ?_))
    · exact RE.eqv [apg0, norm (apD x)] (e1 := .mul (.const (invSucc 3)) (.mul (.var 0) (.var 1)))
        (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 1) (.mul (.const (mq 3 * invSucc 3)) (.var 0)))))
        fun v => by qrell
    · exact RE.eqv [norm S, norm T] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0)
        fun v => by qrell
  exact hfin

theorem ap_th1_cI (S : Cx) : R.Le (norm S) (norm (-(cI * S))) :=
  R.le_of_eqv_of_le (norm_respects (CE.eqv [S] (e1 := .var 0) (e2 := .mul (.neg (.mul .ci (.var 0))) .ci)
    (fun v => by cering) (fun v => by cering))) (norm_mul_cI _)

theorem ap_th1_g0 {x : Cx} (hx : R.Le (R.abs x.im) (R.pi * R.ofQ (invSucc 1))) :
    R.Le (R.ofQ (invSucc 3) * (apg0 * norm (apD x))) (norm (ellTh1 x)) :=
  R.le_trans (ap_dLim_g0 hx _) (ap_th1_cI _)

/-! ## `e^{−π/4} ≥ 1/3`, and `‖θ₁‖ ≥ ‖D‖/12` -/

theorem ap_e1_le3 : R.Le (R.exp (R.ofQ 1)) (R.ofQ (mq 3)) :=
  R.le_trans (R.exp_ofQ_le 1 (K := 20) (by decide)) (R.ofQ_le (by decide +kernel))

theorem ap_g0_ge : R.Le (R.ofQ (invSucc 2)) apg0 := by
  have h := R.exp_mul_exp_neg (R.ofQ 1)
  have hm : R.Le (R.exp (-(R.ofQ 1))) apg0 := R.exp_mono (R.neg_le_neg (R.le_trans (R.mul_le_mul_nonneg
    (R.le_of_le_of_eqv (R.mul_le_mul_nonneg R.pi_le_four (R.ofQ_le (ofInt_nonneg 1)))
      (RE.eqv [] (e1 := .mul (.const 4) (.const (ofInt 1))) (e2 := .const 4) fun v => by qrell))
    (R.ofQ_le (invSucc_nonneg 3))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 4) (.const (invSucc 3))) (e2 := .const 1)
      fun v => by qrell))))
  refine R.le_trans ?_ hm
  have h3 : R.Le (R.ofQ 1) (R.ofQ (mq 3) * R.exp (-(R.ofQ 1))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm h)) (R.mul_le_mul_nonneg ap_e1_le3 (R.exp_nonneg _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 2)) (e2 := .mul (.const (invSucc 2)) (.const 1))
    fun v => by qrell)) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 2) h3) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-(R.ofQ 1))] (e1 := .mul (.const (invSucc 2)) (.mul (.const (mq 3)) (.var 0))) (e2 := .var 0)
    fun v => by qrell

/-- **`‖θ₁(x)‖ ≥ ‖D(x)‖/12`** on `|Im x| ≤ π/2`. -/
theorem ap_th1_D {x : Cx} (hx : R.Le (R.abs x.im) (R.pi * R.ofQ (invSucc 1))) :
    R.Le (R.ofQ (invSucc 11) * norm (apD x)) (norm (ellTh1 x)) := by
  refine R.le_trans ?_ (ap_th1_g0 hx)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (apD x)] (e1 := .mul (.const (invSucc 11)) (.var 0))
    (e2 := .mul (.const (invSucc 3)) (.mul (.const (invSucc 2)) (.var 0))) fun v => by qrell)) ?_
  exact R.mul_le_mul_ofQ (invSucc_nonneg 3) (R.mul_le_mul_nonneg ap_g0_ge (norm_nonneg _))

/-! ## The components of `D` -/

theorem ap_phim (j : Int) (x : Cx) : R.Eqv (ofZ j * (cI * x)).im (R.ofQ (ofInt j) * x.re) :=
  RE.eqv [R.ofQ (ofInt j), x.re, x.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 1))))
      (.mul (.const 0) (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.const 1) (.var 2))))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qrell

theorem ap_one_mul (t : R) : R.Eqv (R.ofQ (ofInt 1) * t) t :=
  RE.eqv [t] (e1 := .mul (.const (ofInt 1)) (.var 0)) (e2 := .var 0) fun v => by qrell

theorem ap_m1_mul (t : R) : R.Eqv (R.ofQ (ofInt (-1)) * t) (-t) :=
  RE.eqv [t] (e1 := .mul (.const (ofInt (-1))) (.var 0)) (e2 := .neg (.var 0)) fun v => by qrell

/-- `Re D = cos(Re x)·(e^{−Im x} − e^{Im x})`. -/
theorem ap_D_re (x : Cx) : R.Eqv (apD x).re (R.cos x.re * (R.exp (-x.im) + -R.exp x.im)) := by
  have a1 : R.Eqv (ellPh 1 x).re (R.exp (-x.im) * R.cos x.re) :=
    R.mul_respects (R.exp_respects (R.eqv_trans (ell_re 1 x) (R.neg_respects (ap_one_mul _))))
      (R.cos_respects (R.eqv_trans (ap_phim 1 x) (ap_one_mul _)))
  have a2 : R.Eqv (ellPh (-1) x).re (R.exp x.im * R.cos x.re) :=
    R.mul_respects (R.exp_respects (R.eqv_trans (ell_re (-1) x) (R.eqv_trans (R.neg_respects (ap_m1_mul _))
      (RE.eqv [x.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrell))))
      (R.eqv_trans (R.cos_respects (R.eqv_trans (ap_phim (-1) x) (ap_m1_mul _))) (R.cos_neg _))
  refine R.eqv_trans (R.add_respects a1 (R.neg_respects a2)) ?_
  exact RE.eqv [R.exp (-x.im), R.exp x.im, R.cos x.re]
    (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
    (e2 := .mul (.var 2) (.add (.var 0) (.neg (.var 1)))) fun v => by qrell

/-- `Im D = sin(Re x)·(e^{−Im x} + e^{Im x})`. -/
theorem ap_D_im (x : Cx) : R.Eqv (apD x).im (R.sin x.re * (R.exp (-x.im) + R.exp x.im)) := by
  have a1 : R.Eqv (ellPh 1 x).im (R.exp (-x.im) * R.sin x.re) :=
    R.mul_respects (R.exp_respects (R.eqv_trans (ell_re 1 x) (R.neg_respects (ap_one_mul _))))
      (R.sin_respects (R.eqv_trans (ap_phim 1 x) (ap_one_mul _)))
  have a2 : R.Eqv (ellPh (-1) x).im (R.exp x.im * -R.sin x.re) :=
    R.mul_respects (R.exp_respects (R.eqv_trans (ell_re (-1) x) (R.eqv_trans (R.neg_respects (ap_m1_mul _))
      (RE.eqv [x.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrell))))
      (R.eqv_trans (R.sin_respects (R.eqv_trans (ap_phim (-1) x) (ap_m1_mul _))) (R.sin_neg _))
  refine R.eqv_trans (R.add_respects a1 (R.neg_respects a2)) ?_
  exact RE.eqv [R.exp (-x.im), R.exp x.im, R.sin x.re]
    (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.neg (.var 2)))))
    (e2 := .mul (.var 2) (.add (.var 0) (.var 1))) fun v => by qrell

/-- `F(t, u) = |cos t·(e^{−u} − e^u)| + |sin t·(e^{−u} + e^u)|` (`= ‖D‖` at `t + iu`). -/
abbrev apF (t u : R) : R := R.abs (R.cos t * (R.exp (-u) + -R.exp u)) + R.abs (R.sin t * (R.exp (-u) + R.exp u))

theorem ap_D_F (x : Cx) : R.Eqv (norm (apD x)) (apF x.re x.im) :=
  R.add_respects (R.abs_respects (ap_D_re x)) (R.abs_respects (ap_D_im x))

theorem apF_respects {t t' u u' : R} (ht : R.Eqv t t') (hu : R.Eqv u u') : R.Eqv (apF t u) (apF t' u') :=
  R.add_respects (R.abs_respects (R.mul_respects (R.cos_respects ht) (R.add_respects (R.exp_respects (R.neg_respects hu))
    (R.neg_respects (R.exp_respects hu))))) (R.abs_respects (R.mul_respects (R.sin_respects ht)
      (R.add_respects (R.exp_respects (R.neg_respects hu)) (R.exp_respects hu))))

theorem ap_abs_negmul (X Y : R) : R.Eqv (R.abs (-X * Y)) (R.abs (X * Y)) :=
  R.eqv_trans (R.abs_respects (RE.eqv [X, Y] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
    fun v => by qrell)) (R.abs_neg_eqv _)

theorem apF_negt (t u : R) : R.Eqv (apF (-t) u) (apF t u) :=
  R.add_respects (R.abs_respects (R.mul_respects (R.cos_neg t) (R.eqv_refl _)))
    (R.eqv_trans (R.abs_respects (R.mul_respects (R.sin_neg t) (R.eqv_refl _))) (ap_abs_negmul _ _))

theorem apF_negu (t u : R) : R.Eqv (apF t (-u)) (apF t u) := by
  have hnn : R.Eqv (R.exp (-(-u))) (R.exp u) := R.exp_respects (RE.eqv [u] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
    fun v => by qrell)
  refine R.add_respects ?_ (R.abs_respects (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.add_respects hnn (R.eqv_refl _))
    (RE.eqv [R.exp u, R.exp (-u)] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qrell))))
  refine R.eqv_trans (R.abs_respects (R.mul_respects (R.eqv_refl _) (R.add_respects hnn (R.eqv_refl _)))) ?_
  refine R.eqv_trans (R.abs_respects (RE.eqv [R.cos t, R.exp u, R.exp (-u)]
    (e1 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (e2 := .neg (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
    fun v => by qrell)) (R.abs_neg_eqv _)

theorem apF_pm {t u T U : R} (ht : R.Eqv t T ∨ R.Eqv t (-T)) (hu : R.Eqv u U ∨ R.Eqv u (-U)) :
    R.Eqv (apF t u) (apF T U) := by
  have h1 : R.Eqv (apF t u) (apF T u) := by
    rcases ht with h | h
    · exact apF_respects h (R.eqv_refl _)
    · exact R.eqv_trans (apF_respects h (R.eqv_refl _)) (apF_negt _ _)
  refine R.eqv_trans h1 ?_
  rcases hu with h | h
  · exact apF_respects (R.eqv_refl _) h
  · exact R.eqv_trans (apF_respects (R.eqv_refl _) h) (apF_negu _ _)

theorem ap_abs_pm {u U : R} (hU : R.Le (R.ofQ 0) U) (hu : R.Eqv u U ∨ R.Eqv u (-U)) : R.Eqv (R.abs u) U := by
  rcases hu with h | h
  · exact R.eqv_trans (R.abs_respects h) (R.abs_of_nonneg hU)
  · exact R.eqv_trans (R.abs_respects h) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg hU))

/-! ## The lower bound for `F` on the box -/

/-- The rational `A/(N+1)`. -/
abbrev apq (A : Int) (N : Nat) : Q := ⟨A, N + 1, Nat.succ_pos N⟩

theorem ap_absmul_ge {c e X Y : R} (he : R.Le (R.ofQ 0) e) (hX : R.Le c (R.abs X))
    (hY : R.Le e (R.abs Y)) : R.Le (c * e) (R.abs (X * Y)) :=
  R.le_of_le_of_eqv (R.le_trans (R.mul_le_mul_nonneg hX he) (R.mul_le_mul_left' (R.abs_nonneg X) hY))
    (R.eqv_symm (R.abs_mul_eqv X Y))

/-- The exponential facts at `u = πs ≥ 0`: `e^{−u} + e^u ≥ 1` and `|e^{−u} − e^u| ≥ 2s`. -/
theorem ap_exp_facts {s : R} (hs : R.Le (R.ofQ 0) s) :
    R.Le (R.ofQ 1) (R.abs (R.exp (-(R.pi * s)) + R.exp (R.pi * s))) ∧
    R.Le (R.ofQ 2 * s) (R.abs (R.exp (-(R.pi * s)) + -R.exp (R.pi * s))) := by
  have hu : R.Le (R.ofQ 0) (R.pi * s) := R.mul_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi) hs
  have e1 := R.one_add_le_exp hu
  have e2 : R.Le (R.exp (-(R.pi * s))) (R.ofQ 1) :=
    R.le_trans (R.exp_mono (R.le_of_le_of_eqv (R.neg_le_neg hu) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by qrell))) (R.le_of_eqv R.exp_zero)
  have e3 := R.exp_nonneg (-(R.pi * s))
  have h2s : R.Le (R.ofQ 2 * s) (R.pi * s) := R.mul_le_mul_nonneg R.two_le_pi hs
  constructor
  · refine R.le_trans ?_ (R.le_abs_self' _)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.add (.const 1) (.const 0)))
      fun v => by qrell)) (R.add_le_add e3 (R.le_trans (R.add_le_add (R.le_refl _) hu) e1))
  · refine R.le_trans ?_ (R.neg_le_abs _)
    refine R.le_trans h2s (R.le_trans (R.le_of_eqv (RE.eqv [R.pi * s] (e1 := .var 0)
      (e2 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) fun v => by qrell))
      (R.le_trans (R.add_le_add e1 (R.neg_le_neg e2)) (R.le_of_eqv ?_)))
    exact RE.eqv [R.exp (R.pi * s), R.exp (-(R.pi * s))] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qrell


theorem ap_q_nn (a N : Nat) : Q.Le 0 (apq (a : Int) N) := by
  unfold Q.Le; show (0 : Int) * ((N + 1 : Nat) : Int) ≤ (a : Int) * 1; push_cast; omega

theorem ap_cq_le (c a N : Nat) (h : c * a ≤ N + 1) :
    R.Le (R.ofQ (mq c) * R.ofQ (apq (a : Int) N)) (R.ofQ 1) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq c)) (.const (apq (a : Int) N)))
    (e2 := .const (apq ((c * a : Nat) : Int) N)) fun v => by qrell)) (R.ofQ_le ?_)
  unfold Q.Le; show ((c * a : Nat) : Int) * ((1 : Nat) : Int) ≤ (1 : Int) * ((N + 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.one_mul]; exact Int.ofNat_le.mpr h

theorem ap_half_le (a N : Nat) (h : N + 1 ≤ 4 * a) :
    R.Le (R.ofQ qhalf) (R.ofQ (mq 2) * R.ofQ (apq (a : Int) N)) := by
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv [] (e2 := .mul (.const (mq 2)) (.const (apq (a : Int) N)))
    (e1 := .const (apq ((2 * a : Nat) : Int) N)) fun v => by qrell))
  unfold Q.Le qhalf; show (1 : Int) * ((N + 1 : Nat) : Int) ≤ ((2 * a : Nat) : Int) * ((2 : Nat) : Int)
  push_cast; omega

/-- **`F ≥ (r + s)/4`** at `t = πa/(N+1)`, `u = πb/(N+1)`, `0 ≤ 2a, 2b ≤ N + 1`. -/
theorem ap_F_box (a b N : Nat) (ha : 2 * a ≤ N + 1) (hb : 2 * b ≤ N + 1) :
    R.Le (R.ofQ (invSucc 3) * R.ofQ (apq ((a + b : Nat) : Int) N))
      (apF (R.pi * R.ofQ (apq (a : Int) N)) (R.pi * R.ofQ (apq (b : Int) N))) := by
  have hr0 : R.Le (R.ofQ 0) (R.ofQ (apq (a : Int) N)) := R.ofQ_le (ap_q_nn a N)
  have hs0 : R.Le (R.ofQ 0) (R.ofQ (apq (b : Int) N)) := R.ofQ_le (ap_q_nn b N)
  have hrs : R.Eqv (R.ofQ (apq ((a + b : Nat) : Int) N)) (R.ofQ (apq (a : Int) N) + R.ofQ (apq (b : Int) N)) :=
    RE.eqv [] (e1 := .const (apq ((a + b : Nat) : Int) N)) (e2 := .add (.const (apq (a : Int) N)) (.const (apq (b : Int) N)))
      fun v => by qrell
  have hab1 : R.Le (R.ofQ (mq 1) * R.ofQ (apq ((a + b : Nat) : Int) N)) (R.ofQ 1) := ap_cq_le 1 (a + b) N (by omega)
  have hr2 := ap_cq_le 2 a N ha
  have ef := ap_exp_facts hs0
  have hpi2 : R.Le (R.ofQ 2) R.pi := R.two_le_pi
  have h2r : R.Le (R.ofQ (mq 2) * R.ofQ (apq (a : Int) N)) (R.pi * R.ofQ (apq (a : Int) N)) :=
    R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv; decide))) hpi2) hr0
  rcases Nat.lt_or_ge (N + 1) (4 * a) with h4 | h4
  · -- `r > 1/4`: `sin(πr) ≥ 1/4`.
    have hq := ap_half_le a N (Nat.le_of_lt h4)
    generalize R.ofQ (apq ((a + b : Nat) : Int) N) = q at hrs hab1 ⊢
    generalize R.ofQ (apq (a : Int) N) = r at hr0 hrs hr2 hq h2r ⊢
    generalize R.ofQ (apq (b : Int) N) = s at hs0 hrs ef ⊢
    have h1 : R.Le (R.ofQ qhalf) (R.pi * r) := R.le_trans hq h2r
    have h2 : R.Le (R.pi * r) (R.pi + -R.ofQ qhalf) := by
      have hr1 : R.Le r (R.ofQ 1) := R.le_trans (R.le_of_sub_nonneg (R.le_of_le_of_eqv hr0 (RE.eqv [r] (e1 := .var 0)
        (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.var 0))) fun v => by qrell))) hr2
      refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn (ell_add_nn (R.mul_nonneg (R.sub_nonneg hpi2)
        (R.sub_nonneg hr1)) (R.sub_nonneg hr2)) (R.ofQ_le (show Q.Le 0 qhalf by unfold Q.Le qhalf; decide))) ?_)
      exact RE.eqv [R.pi, r]
        (e1 := .add (.add (.mul (.add (.var 0) (.neg (.const 2))) (.add (.const 1) (.neg (.var 1))))
          (.add (.const 1) (.neg (.mul (.const (mq 2)) (.var 1))))) (.const qhalf))
        (e2 := .add (.add (.var 0) (.neg (.const qhalf))) (.neg (.mul (.var 0) (.var 1)))) fun v => by unfold qhalf; qrell
    have hsin := R.sin_ge_mid (show Q.Le 0 qhalf by unfold Q.Le qhalf; decide) (show Q.Le qhalf qhalf by unfold Q.Le qhalf; decide) h1 h2
    have t2 := ap_absmul_ge (R.ofQ_le (show Q.Le 0 1 by unfold Q.Le; decide)) (R.le_trans hsin (R.le_abs_self' _)) ef.1
    refine R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 3) (R.le_trans (R.le_of_eqv (RE.eqv [q] (e1 := .var 0)
      (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qrell)) hab1)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const 1))
      (e2 := .add (.const 0) (.mul (.const (qhalf * qhalf)) (.const 1))) fun v => by unfold qhalf; qrell)) ?_
    exact R.add_le_add (R.abs_nonneg _) t2
  · -- `r ≤ 1/4`: `cos(πr) ≥ 1/2`, `sin(πr) ≥ r`.
    have hr4 := ap_cq_le 4 a N h4
    have ht0 : R.Le (R.ofQ 0) (R.pi * R.ofQ (apq (a : Int) N)) :=
      R.mul_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi2) hr0
    have ht1 : R.Le (R.pi * R.ofQ (apq (a : Int) N)) (R.ofQ 1) := R.le_trans (R.mul_le_mul_nonneg (R.le_trans R.pi_le_four
      (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv; decide)))) hr0) hr4
    have hq0 : Q.Le 0 (mq 2 * apq (a : Int) N) := by
      unfold Q.Le; show (0 : Int) * ((1 * (N + 1) : Nat) : Int) ≤ (2 * (a : Int)) * 1; omega
    have hq1 : Q.Le (mq 2 * apq (a : Int) N) 1 := by
      unfold Q.Le; show (2 * (a : Int)) * ((1 : Nat) : Int) ≤ (1 : Int) * ((1 * (N + 1) : Nat) : Int); push_cast; omega
    have hsin : R.Le (R.ofQ (apq (a : Int) N)) (R.sin (R.pi * R.ofQ (apq (a : Int) N))) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (apq (a : Int) N)) (e2 := .const ((mq 2 * apq (a : Int) N) * qhalf))
        fun v => by unfold qhalf; qrell)) (R.sin_ge_half_real hq0 hq1 (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .const (mq 2 * apq (a : Int) N)) (e2 := .mul (.const (mq 2)) (.const (apq (a : Int) N))) fun v => by qrell)) h2r) ht1)
    generalize R.ofQ (apq ((a + b : Nat) : Int) N) = q at hrs hab1 ⊢
    generalize R.ofQ (apq (a : Int) N) = r at hr0 hrs hr2 hr4 h2r ht0 ht1 hsin ⊢
    generalize R.ofQ (apq (b : Int) N) = s at hs0 hrs ef ⊢
    have hcos := R.cos_ge_quad (M := 1) (Nat.le_refl 1) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg ht0))
      (R.le_trans ht1 (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv; decide)))))
    have htt : R.Le ((R.pi * r) * (R.pi * r)) (R.ofQ 1) := R.le_trans (R.mul_le_mul_nonneg ht1 ht0)
      (R.le_trans (R.le_of_eqv (RE.eqv [R.pi * r] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrell)) ht1)
    have hc2 : R.Le (R.ofQ (invSucc 1)) (R.cos (R.pi * r)) := by
      refine R.le_trans ?_ hcos
      refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.sub_nonneg htt)) ?_)
      exact RE.eqv [(R.pi * r) * (R.pi * r)] (e1 := .mul (.const (invSucc 1)) (.add (.const 1) (.neg (.var 0))))
        (e2 := .add (.add (.const 1) (.neg (.mul (.const (invSucc 1)) (.var 0)))) (.neg (.const (invSucc 1)))) fun v => by qrell
    have t1 := ap_absmul_ge (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hs0) (R.le_trans hc2 (R.le_abs_self' _)) ef.2
    have t2 := ap_absmul_ge (R.ofQ_le (show Q.Le 0 1 by unfold Q.Le; decide)) (R.le_trans hsin (R.le_abs_self' _)) ef.1
    refine R.le_trans ?_ (R.add_le_add t1 t2)
    refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (mq 3 * invSucc 3) by
      unfold Q.Le; decide)) hr0) (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (mq 3 * invSucc 3) by unfold Q.Le; decide)) hs0)) ?_)
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hrs))))
    exact RE.eqv [r, s] (e1 := .add (.mul (.const (mq 3 * invSucc 3)) (.var 0)) (.mul (.const (mq 3 * invSucc 3)) (.var 1)))
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.mul (.const 2) (.var 1))) (.mul (.var 0) (.const 1)))
        (.neg (.mul (.const (invSucc 3)) (.add (.var 0) (.var 1))))) fun v => by qrell

/-! ## The bound at rational points of the box -/

theorem ap_q_pm (A : Int) (N : Nat) :
    R.Eqv (R.pi * R.ofQ (apq A N)) (R.pi * R.ofQ (apq (A.natAbs : Int) N)) ∨
    R.Eqv (R.pi * R.ofQ (apq A N)) (-(R.pi * R.ofQ (apq (A.natAbs : Int) N))) := by
  have h0 := Int.natAbs_eq A
  generalize A.natAbs = n at h0
  rcases h0 with h | h <;> subst h
  · exact Or.inl (R.eqv_refl _)
  · refine Or.inr (R.eqv_trans (R.mul_respects (R.eqv_refl _) (RE.eqv [] (e1 := .const (apq (-(n : Int)) N))
      (e2 := .neg (.const (apq (n : Int) N))) fun v => by qrell)) ?_)
    exact RE.eqv [R.pi, R.ofQ (apq (n : Int) N)] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1)))
      fun v => by qrell

/-- The lattice point `(A + Bi)/(N+1)`. -/
abbrev apz (A B : Int) (N : Nat) : Cx := ofR (R.ofQ (apq A N)) + cI * ofR (R.ofQ (apq B N))

theorem ap_z_re (A B : Int) (N : Nat) : R.Eqv (ofR R.pi * apz A B N).re (R.pi * R.ofQ (apq A N)) :=
  RE.eqv [R.pi, R.ofQ (apq A N), R.ofQ (apq B N)]
    (e1 := .add (.mul (.var 0) (.add (.var 1) (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 1) (.const 0))))))
      (.neg (.mul (.const 0) (.add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 2)))))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qrell

theorem ap_z_im (A B : Int) (N : Nat) : R.Eqv (ofR R.pi * apz A B N).im (R.pi * R.ofQ (apq B N)) :=
  RE.eqv [R.pi, R.ofQ (apq A N), R.ofQ (apq B N)]
    (e1 := .add (.mul (.var 0) (.add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 2)))))
      (.mul (.const 0) (.add (.var 1) (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 1) (.const 0)))))))
    (e2 := .mul (.var 0) (.var 2)) fun v => by qrell

/-- **`‖θ₁(π(A + Bi)/(N+1))‖ ≥ (|A| + |B|)/(48(N+1))`** for `2|A|, 2|B| ≤ N + 1`. -/
theorem ap_th1_box (A B : Int) (N : Nat) (hA : 2 * A.natAbs ≤ N + 1) (hB : 2 * B.natAbs ≤ N + 1) :
    R.Le (R.ofQ (invSucc 47) * R.ofQ (apq ((A.natAbs + B.natAbs : Nat) : Int) N))
      (norm (ellTh1 (ofR R.pi * apz A B N))) := by
  have hpa := ap_q_pm A N
  have hpb := ap_q_pm B N
  have hre := ap_z_re A B N
  have him := ap_z_im A B N
  have hF := ap_F_box A.natAbs B.natAbs N hA hB
  have hTb0 : R.Le (R.ofQ 0) (R.pi * R.ofQ (apq (B.natAbs : Int) N)) :=
    R.mul_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi) (R.ofQ_le (ap_q_nn _ N))
  have hTb1 : R.Le (R.pi * R.ofQ (apq (B.natAbs : Int) N)) (R.pi * R.ofQ (invSucc 1)) := by
    refine R.mul_le_mul_left' (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi) (R.ofQ_le ?_)
    unfold Q.Le invSucc; show (B.natAbs : Int) * ((1 + 1 : Nat) : Int) ≤ (1 : Int) * ((N + 1 : Nat) : Int)
    generalize B.natAbs = nb at hB ⊢; push_cast; omega
  have ht : R.Eqv (ofR R.pi * apz A B N).re (R.pi * R.ofQ (apq (A.natAbs : Int) N)) ∨
      R.Eqv (ofR R.pi * apz A B N).re (-(R.pi * R.ofQ (apq (A.natAbs : Int) N))) := by
    rcases hpa with h | h
    · exact Or.inl (R.eqv_trans hre h)
    · exact Or.inr (R.eqv_trans hre h)
  have hu : R.Eqv (ofR R.pi * apz A B N).im (R.pi * R.ofQ (apq (B.natAbs : Int) N)) ∨
      R.Eqv (ofR R.pi * apz A B N).im (-(R.pi * R.ofQ (apq (B.natAbs : Int) N))) := by
    rcases hpb with h | h
    · exact Or.inl (R.eqv_trans him h)
    · exact Or.inr (R.eqv_trans him h)
  have hx : R.Le (R.abs (ofR R.pi * apz A B N).im) (R.pi * R.ofQ (invSucc 1)) :=
    R.le_of_eqv_of_le (ap_abs_pm hTb0 hu) hTb1
  refine R.le_trans ?_ (ap_th1_D hx)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (apq ((A.natAbs + B.natAbs : Nat) : Int) N)]
    (e1 := .mul (.const (invSucc 47)) (.var 0)) (e2 := .mul (.const (invSucc 11)) (.mul (.const (invSucc 3)) (.var 0)))
    fun v => by qrell)) ?_
  exact R.mul_le_mul_ofQ (invSucc_nonneg 11) (R.le_of_le_of_eqv hF (R.eqv_symm (R.eqv_trans (ap_D_F _) (apF_pm ht hu))))

theorem ap_rate_q (n N : Nat) (h1 : 1 ≤ n) : Q.Le (invSucc (48 * N + 47)) (invSucc 47 * apq (n : Int) N) := by
  unfold Q.Le
  show (1 : Int) * ((47 + 1) * (N + 1) : Nat) ≤ (1 * (n : Int)) * ((48 * N + 47 + 1 : Nat) : Int)
  have h := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ 48 * (N : Int) + 48 by omega)
  rw [show (1 * (n : Int)) * ((48 * N + 47 + 1 : Nat) : Int) = (n : Int) * (48 * (N : Int) + 48) by push_cast; iring,
    show (1 : Int) * (((47 + 1) * (N + 1) : Nat) : Int) = 1 * (48 * (N : Int) + 48) by push_cast; iring]
  exact h

/-- **`θ₁(π(A + Bi)/(N+1))` is apart from `0`**, with the explicit rate `‖θ₁‖ ≥ 1/(48(N+1))`, for integers with
`2|A|, 2|B| ≤ N + 1`, not both `0`. -/
def ap_th1_apart (A B : Int) (N : Nat) (hA : 2 * A.natAbs ≤ N + 1) (hB : 2 * B.natAbs ≤ N + 1)
    (h1 : 1 ≤ A.natAbs + B.natAbs) : Apart0 (ellTh1 (ofR R.pi * apz A B N)) :=
  ⟨48 * N + 47, R.le_trans (R.le_trans (R.ofQ_le (ap_rate_q _ N h1)) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 47 * apq ((A.natAbs + B.natAbs : Nat) : Int) N))
    (e2 := .mul (.const (invSucc 47)) (.const (apq ((A.natAbs + B.natAbs : Nat) : Int) N))) fun v => by qrell)))
    (ap_th1_box A B N hA hB)⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxFamSum -- **W1294: the error term of the family average, `E ≤ 2√N log N (1/q + 1/(q−2))`**
  (family track F1).

  STATEMENTS ABOUT EXPLICIT-FORMULA FUNCTIONALS ON THE ARITHMETIC SIDE, NOT ABOUT ZEROS; RH and GRH are open.
  Elementary estimates for the error `E = famES (famCf q) M = Σ_{n ≤ N} Λ(n) n^{−½} |c_q(n)|` of `Cx.fam_F1`
  (`N = M + 1`, `q = p + 3`):
  * `Cx.famSq d = √(d+1)` (`exp(½ log(d+1))`), **`Cx.fam_nh_tele`**: `n^{−½} ≤ 2(√n − √(n−1))` (AM–GM), hence
    **`Cx.fam_sum_nh`**: `Σ_{n ≤ N} n^{−½} ≤ 2√N`;
  * **`Cx.fam_prog`**: for a nonincreasing `φ ≥ 0`, `q·Σ_{1 ≤ d ≤ M, q | d} φ(d) ≤ Σ_{d ≤ M} φ(d)` (the invariant
    `q·S(D) + (D mod q)·φ(D) ≤ T(D)`), used for the progression `n ≡ 1 (mod q)`, `n = d + 1`;
  * `Cx.fam_cf_abs`: `|c_q(n)| ≤ [n ≡ 1, n ≥ 2] + 1/(q−2)` for `n ≥ 2`; `Λ(n) ≤ log n ≤ log N`;
  * **`Cx.fam_ES_le`**: `E ≤ log N · 2√N · (1/q + 1/(q−2))`. With `N ≤ e^{2a}` this is `≤ 8 a e^a/(q−2)`, so the
    memo's `2E ≤ 16 a e^a/(q−2)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFamAvg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

local macro "fq" : tactic =>
  `(tactic| ((try simp only [RE.ev]); unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## Finite sums -/

theorem famRS_mono {g h : Nat → R} : ∀ M, (∀ d, d ≤ M → R.Le (g d) (h d)) → R.Le (famRS g M) (famRS h M)
  | 0, H => H 0 (Nat.le_refl 0)
  | M + 1, H => R.add_le_add (famRS_mono M fun d hd => H d (Nat.le_succ_of_le hd)) (H (M + 1) (Nat.le_refl _))

theorem famRS_add (g h : Nat → R) : ∀ M, R.Eqv (famRS (fun d => g d + h d) M) (famRS g M + famRS h M)
  | 0 => R.eqv_refl _
  | M + 1 => by
    show R.Eqv (famRS (fun d => g d + h d) M + (g (M + 1) + h (M + 1))) (famRS g M + g (M + 1) + (famRS h M + h (M + 1)))
    refine R.eqv_trans (R.add_respects (famRS_add g h M) (R.eqv_refl _)) ?_
    exact RE.eqv [famRS g M, famRS h M, g (M + 1), h (M + 1)] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qrc

theorem famRS_cmul (c : R) (g : Nat → R) : ∀ M, R.Eqv (famRS (fun d => c * g d) M) (c * famRS g M)
  | 0 => R.eqv_refl _
  | M + 1 => by
    show R.Eqv (famRS (fun d => c * g d) M + c * g (M + 1)) (c * (famRS g M + g (M + 1)))
    refine R.eqv_trans (R.add_respects (famRS_cmul c g M) (R.eqv_refl _)) ?_
    exact RE.eqv [c, famRS g M, g (M + 1)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qrc

theorem famRS_nn {g : Nat → R} (h : ∀ d, R.Le (R.ofQ 0) (g d)) : ∀ M, R.Le (R.ofQ 0) (famRS g M)
  | 0 => h 0
  | M + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by fq))
      (R.add_le_add (famRS_nn h M) (h (M + 1)))

/-! ## `Σ n^{−½} ≤ 2√N` -/

/-- `√(d+1)`. -/
abbrev famSq (d : Nat) : R := R.exp (R.lnat d * R.ofQ (invSucc 1))

theorem famSq_sq (d : Nat) : R.Eqv (famSq d * famSq d) (R.ofQ (mq (d + 1))) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat d]
    (e1 := .add (.mul (.var 0) (.const (invSucc 1))) (.mul (.var 0) (.const (invSucc 1)))) (e2 := .var 0) fun v => by qrc))
    (R.exp_lnat d))

theorem fam_nh_sq (d : Nat) : R.Eqv (famNh d * famSq d) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat d]
    (e1 := .add (.neg (.mul (.var 0) (.const (invSucc 1)))) (.mul (.var 0) (.const (invSucc 1)))) (e2 := .const 0) fun v => by qrc))
    R.exp_zero)

/-- **`n^{−½} ≤ 2(√n − √(n−1))`**, `n = d + 2`. -/
theorem fam_nh_tele (d : Nat) : R.Le (famNh (d + 1)) (R.ofQ (mq 2) * (famSq (d + 1) + -famSq d)) := by
  have hA := famSq_sq (d + 1)
  have hB := famSq_sq d
  have hN := fam_nh_sq (d + 1)
  have hn0 : R.Le (R.ofQ 0) (famNh (d + 1)) := R.exp_nonneg _
  generalize famSq (d + 1) = A at hA hN ⊢
  generalize famSq d = B at hB ⊢
  generalize famNh (d + 1) = X at hN hn0 ⊢
  have id1 : R.Eqv (A * (R.ofQ (mq 2) * (A + -B))) ((A * A + -(B * B)) + (A + -B) * (A + -B)) :=
    RE.eqv [A, B] (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
        (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))) fun v => by qrc
  have d1 : R.Eqv (A * A + -(B * B)) (R.ofQ 1) :=
    R.eqv_trans (R.add_respects hA (R.neg_respects hB)) (RE.eqv [] (e1 := .add (.const (mq (d + 1 + 1))) (.neg (.const (mq (d + 1)))))
      (e2 := .const 1) fun v => by fq)
  have key : R.Le (R.ofQ 1) (A * (R.ofQ (mq 2) * (A + -B))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by fq))
      (R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_symm d1)) (R.mul_self_nonneg (A + -B))) (R.le_of_eqv (R.eqv_symm id1)))
  have h2 := R.mul_le_mul_left' hn0 key
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc))
    (R.le_trans h2 (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [X, A, B] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const (mq 2)) (.add (.var 1) (.neg (.var 2))))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.add (.var 1) (.neg (.var 2))))) fun v => by qrc)
    (R.eqv_trans (R.mul_respects hN (R.eqv_refl _)) ?_)
  exact RE.eqv [A, B] (e1 := .mul (.const 1) (.mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))))
    (e2 := .mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc

theorem fam_nh0 : R.Le (famNh 0) (R.ofQ (mq 2) * famSq 0) := by
  have h1 : R.Eqv (famNh 0) (R.ofQ 1) := R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (R.mul_respects R.lnat_zero
    (R.eqv_refl _))) (RE.eqv [] (e1 := .neg (.mul (.const 0) (.const (invSucc 1)))) (e2 := .const 0) fun v => by fq))) R.exp_zero
  have h2 : R.Eqv (famSq 0) (R.ofQ 1) := R.eqv_trans (R.exp_respects (R.eqv_trans (R.mul_respects R.lnat_zero
    (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const 0) (.const (invSucc 1))) (e2 := .const 0) fun v => by fq))) R.exp_zero
  refine R.le_trans (R.le_of_eqv h1) (R.le_trans (R.ofQ_le (show Q.Le 1 (mq 2 * 1) by decide)) (R.le_of_eqv ?_))
  exact R.eqv_trans (RE.eqv [] (e1 := .const (mq 2 * 1)) (e2 := .mul (.const (mq 2)) (.const 1)) fun v => by qrc)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm h2))

/-- **`Σ_{n ≤ N} n^{−½} ≤ 2√N`** (`N = M + 1`). -/
theorem fam_sum_nh : ∀ M, R.Le (famRS (fun d => famNh d) M) (R.ofQ (mq 2) * famSq M)
  | 0 => fam_nh0
  | M + 1 => by
    have ih := fam_sum_nh M
    have t := fam_nh_tele M
    show R.Le (famRS (fun d => famNh d) M + famNh (M + 1)) _
    refine R.le_trans (R.add_le_add ih t) (R.le_of_eqv ?_)
    exact RE.eqv [famSq M, famSq (M + 1)] (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.add (.var 1) (.neg (.var 0)))))
      (e2 := .mul (.const (mq 2)) (.var 1)) fun v => by qrc

theorem famNh_anti (d : Nat) : R.Le (famNh (d + 1)) (famNh d) :=
  R.exp_mono (R.neg_le_neg (R.mul_le_mul_nonneg (R.lnat_le (Nat.le_succ d)) (R.ofQ_le (invSucc_nonneg 1))))

/-! ## The progression `n ≡ 1 (mod q)` -/

/-- `[q | d, d ≥ 1]` (`n = d + 1 ≡ 1 mod q`, `n ≥ 2`). -/
def famInd (q d : Nat) : Q := if d % q = 0 ∧ 0 < d then 1 else 0

theorem famInd_nn (q d : Nat) : Q.Le 0 (famInd q d) := by
  unfold famInd; split
  · decide
  · exact Q.le_refl 0

theorem fam_mod_step (q D : Nat) (hq : 0 < q) :
    ((D + 1) % q = 0 ∧ D % q + 1 = q) ∨ (D + 1) % q = D % q + 1 := by
  have hr := Nat.mod_lt D hq
  have e0 := Nat.mod_add_div D q
  have e : D + 1 = (D % q + 1) + q * (D / q) := by
    generalize D % q = r at e0 ⊢; generalize q * (D / q) = t at e0 ⊢; omega
  rw [e, Nat.add_mul_mod_self_left]
  generalize D % q = r at hr ⊢
  by_cases hlt : r + 1 < q
  · exact Or.inr (Nat.mod_eq_of_lt hlt)
  · have hq' : r + 1 = q := by omega
    refine Or.inl ⟨?_, hq'⟩
    rw [hq']; exact Nat.mod_self q

theorem fam_mq_succ (r : Nat) : R.Eqv (R.ofQ (mq (r + 1))) (R.ofQ (mq r) + R.ofQ 1) :=
  RE.eqv [] (e1 := .const (mq (r + 1))) (e2 := .add (.const (mq r)) (.const 1)) fun v => by fq

theorem fam_prog_core (q r S T P P' X : R) (hr : R.Le (R.ofQ 0) r) (hm : R.Le P' P) (ih : R.Le (q * S + r * P) T)
    (hX : R.Eqv X (q * S + r * P' + P')) : R.Le X (T + P') :=
  R.le_trans (R.le_of_eqv hX) (R.add_le_add (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' hr hm)) ih) (R.le_refl _))

/-- **The progression bound**: for `φ ≥ 0` nonincreasing, `q·Σ_{d ≤ D} [q | d, d ≥ 1] φ(d) + (D mod q)·φ(D) ≤ Σ_{d ≤ D} φ(d)`. -/
theorem fam_prog (q : Nat) (hq : 0 < q) (φ : Nat → R) (h0 : ∀ d, R.Le (R.ofQ 0) (φ d)) (hm : ∀ d, R.Le (φ (d + 1)) (φ d)) :
    ∀ D, R.Le (R.ofQ (mq q) * famRS (fun d => R.ofQ (famInd q d) * φ d) D + R.ofQ (mq (D % q)) * φ D) (famRS φ D)
  | 0 => by
    have hi : famInd q 0 = 0 := if_neg (fun h => Nat.lt_irrefl 0 h.2)
    show R.Le (R.ofQ (mq q) * (R.ofQ (famInd q 0) * φ 0) + R.ofQ (mq (0 % q)) * φ 0) (φ 0)
    rw [hi, Nat.zero_mod]
    refine R.le_trans (R.le_of_eqv ?_) (h0 0)
    exact RE.eqv [φ 0] (e1 := .add (.mul (.const (mq q)) (.mul (.const 0) (.var 0))) (.mul (.const (mq 0)) (.var 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  | D + 1 => by
    have ih := fam_prog q hq φ h0 hm D
    have hmD := hm D
    show R.Le (R.ofQ (mq q) * (famRS (fun d => R.ofQ (famInd q d) * φ d) D + R.ofQ (famInd q (D + 1)) * φ (D + 1)) +
      R.ofQ (mq ((D + 1) % q)) * φ (D + 1)) (famRS φ D + φ (D + 1))
    have hr0 : R.Le (R.ofQ 0) (R.ofQ (mq (D % q))) := R.ofQ_le (ofInt_nonneg _)
    rcases fam_mod_step q D hq with ⟨h1, h2⟩ | h1
    · have hi : famInd q (D + 1) = 1 := if_pos ⟨h1, Nat.succ_pos D⟩
      rw [hi, h1]
      have hqq : R.Eqv (R.ofQ (mq q)) (R.ofQ (mq (D % q)) + R.ofQ 1) := by
        have e : mq q = mq (D % q + 1) := by rw [h2]
        rw [e]; exact fam_mq_succ _
      generalize famRS (fun d => R.ofQ (famInd q d) * φ d) D = S at ih ⊢
      generalize famRS φ D = T at ih ⊢
      generalize φ (D + 1) = P' at hmD ⊢
      generalize φ D = P at ih hmD
      generalize R.ofQ (mq (D % q)) = r at ih hqq hr0
      generalize R.ofQ (mq q) = Qq at ih hqq ⊢
      refine fam_prog_core Qq r S T P P' _ hr0 hmD ih ?_
      refine R.eqv_trans (RE.eqv [Qq, S, P'] (e1 := .add (.mul (.var 0) (.add (.var 1) (.mul (.const 1) (.var 2)))) (.mul (.const (mq 0)) (.var 2)))
        (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects hqq (R.eqv_refl _))) ?_)
      exact RE.eqv [Qq, S, P', r] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.add (.var 3) (.const 1)) (.var 2)))
        (e2 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 2))) (.var 2)) fun v => by qrc
    · have hi : famInd q (D + 1) = 0 := if_neg (fun h => by rw [h1] at h; exact Nat.succ_ne_zero _ h.1)
      rw [hi, h1]
      have hs := fam_mq_succ (D % q)
      generalize famRS (fun d => R.ofQ (famInd q d) * φ d) D = S at ih ⊢
      generalize famRS φ D = T at ih ⊢
      generalize φ (D + 1) = P' at hmD ⊢
      generalize φ D = P at ih hmD
      generalize R.ofQ (mq (D % q + 1)) = r1 at hs ⊢
      generalize R.ofQ (mq (D % q)) = r at ih hs hr0
      generalize R.ofQ (mq q) = Qq at ih ⊢
      refine fam_prog_core Qq r S T P P' _ hr0 hmD ih ?_
      refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects hs (R.eqv_refl _))) ?_
      exact RE.eqv [Qq, S, P', r] (e1 := .add (.mul (.var 0) (.add (.var 1) (.mul (.const 0) (.var 2)))) (.mul (.add (.var 3) (.const 1)) (.var 2)))
        (e2 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 2))) (.var 2)) fun v => by qrc

/-! ## The error bound -/

theorem fam_mod1 (p d : Nat) (h : (d + 1) % (p + 3) = 1) : d % (p + 3) = 0 := by
  rcases fam_mod_step (p + 3) d (Nat.succ_pos _) with ⟨h1, _⟩ | h1
  · rw [h1] at h; exact absurd h (by decide)
  · rw [h1] at h; omega

theorem fam_cf_abs (p d : Nat) (hd : 0 < d) : Q.Le (Q.abs (famCf (p + 3) (d + 1))) (famInd (p + 3) d + invSucc p) := by
  unfold famCf
  by_cases h1 : (d + 1) % (p + 3) = 1
  · rw [if_pos h1]
    have hi : famInd (p + 3) d = 1 := if_pos ⟨fam_mod1 p d h1, hd⟩
    rw [hi]
    exact Q.le_trans (Q.le_of_eqv (show Q.Eqv (Q.abs 1) 1 by decide)) (Q.le_add_of_nonneg_right (invSucc_nonneg p))
  · rw [if_neg h1]
    by_cases h0 : (d + 1) % (p + 3) = 0
    · rw [if_pos h0]
      exact Q.le_trans (Q.le_of_eqv (show Q.Eqv (Q.abs 0) 0 by decide)) (Q.add_nonneg (famInd_nn _ _) (invSucc_nonneg p))
    · rw [if_neg h0]
      exact Q.le_add_of_nonneg_left (famInd_nn _ _)

theorem fam_ew_le (p M d : Nat) (hd : d ≤ M) :
    R.Le (famEw (famCf (p + 3)) d)
      (R.lnat M * (R.ofQ (famInd (p + 3) d) * famNh d) + R.lnat M * R.ofQ (invSucc p) * famNh d) := by
  have hn0 : R.Le (R.ofQ 0) (famNh d) := R.exp_nonneg _
  have hL0 : R.Le (R.ofQ 0) (R.lnat M) := R.lnat_nonneg M
  have hRHS : R.Le (R.ofQ 0) (R.lnat M * (R.ofQ (famInd (p + 3) d) * famNh d) + R.lnat M * R.ofQ (invSucc p) * famNh d) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by fq))
      (R.add_le_add (R.mul_nonneg hL0 (R.mul_nonneg (R.ofQ_le (famInd_nn _ _)) hn0))
        (R.mul_nonneg (R.mul_nonneg hL0 (R.ofQ_le (invSucc_nonneg p))) hn0))
  unfold famEw
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    have hv : R.Le (R.vonM (0 + 1)) (R.ofQ 0) := R.le_trans (R.vonM_le (by decide)) (R.le_of_eqv R.lg_one)
    refine R.le_trans ?_ hRHS
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hv hn0) (R.ofQ_le (Q.abs_nonneg _))) (R.le_of_eqv ?_)
    exact RE.eqv [famNh 0, R.ofQ (Q.abs (famCf (p + 3) (0 + 1)))] (e1 := .mul (.mul (.const 0) (.var 0)) (.var 1)) (e2 := .const 0)
      fun v => by qrc
  · have hv : R.Le (R.vonM (d + 1)) (R.lnat M) :=
      R.le_trans (R.vonM_le (Nat.succ_pos d)) (R.lnat_le hd)
    have hc := R.ofQ_le (fam_cf_abs p d h)
    have := rmul_le2 (R.mul_le_mul_nonneg hv hn0) hc (R.mul_nonneg hL0 hn0) (R.ofQ_le (Q.abs_nonneg _))
    refine R.le_trans this (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm R.ofQ_add)) ?_
    exact RE.eqv [R.lnat M, famNh d, R.ofQ (famInd (p + 3) d)] (e1 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.const (invSucc p))))
      (e2 := .add (.mul (.var 0) (.mul (.var 2) (.var 1))) (.mul (.mul (.var 0) (.const (invSucc p))) (.var 1))) fun v => by qrc

/-- **The error bound**: `E = Σ_{n ≤ M+1} Λ(n) n^{−½} |c_q(n)| ≤ log(M+1)·2√(M+1)·(1/q + 1/(q−2))`, `q = p + 3`. -/
theorem fam_ES_le (p M : Nat) :
    R.Le (famES (famCf (p + 3)) M) (R.lnat M * (R.ofQ (mq 2) * famSq M) * R.ofQ (invSucc (p + 2) + invSucc p)) := by
  have h1 := famRS_mono M (fun d hd => fam_ew_le p M d hd)
  have h2 := famRS_add (fun d => R.lnat M * (R.ofQ (famInd (p + 3) d) * famNh d)) (fun d => R.lnat M * R.ofQ (invSucc p) * famNh d) M
  have h3 := famRS_cmul (R.lnat M) (fun d => R.ofQ (famInd (p + 3) d) * famNh d) M
  have h4 := famRS_cmul (R.lnat M * R.ofQ (invSucc p)) (fun d => famNh d) M
  have hp := fam_prog (p + 3) (Nat.succ_pos _) (fun d => famNh d) (fun d => R.exp_nonneg _) famNh_anti M
  have hT := fam_sum_nh M
  have hL0 : R.Le (R.ofQ 0) (R.lnat M) := R.lnat_nonneg M
  have hrem : R.Le (R.ofQ 0) (R.ofQ (mq (M % (p + 3))) * famNh M) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  unfold famES
  generalize famRS (famEw (famCf (p + 3))) M = E at h1 ⊢
  generalize famRS (fun d => R.lnat M * (R.ofQ (famInd (p + 3) d) * famNh d) + R.lnat M * R.ofQ (invSucc p) * famNh d) M = X at h1 h2
  generalize famRS (fun d => R.lnat M * (R.ofQ (famInd (p + 3) d) * famNh d)) M = X1 at h2 h3
  generalize famRS (fun d => R.lnat M * R.ofQ (invSucc p) * famNh d) M = X2 at h2 h4
  generalize famRS (fun d => R.ofQ (famInd (p + 3) d) * famNh d) M = S at h3 hp
  generalize famRS (fun d => famNh d) M = T at h4 hp hT
  generalize R.ofQ (mq (M % (p + 3))) * famNh M = Rm at hp hrem
  generalize famSq M = Q2 at hT ⊢
  generalize R.lnat M = L at h3 h4 hL0 ⊢
  -- `S ≤ T/q`
  have hS : R.Le S (R.ofQ (invSucc (p + 2)) * T) := by
    have a1 : R.Le (R.ofQ (mq (p + 3)) * S) T :=
      R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (p + 3)) * S] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
        (R.add_le_add (R.le_refl _) hrem)) hp
    have a2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg (p + 2))) a1
    refine R.le_trans (R.le_of_eqv ?_) a2
    exact RE.eqv [S] (e1 := .var 0) (e2 := .mul (.const (invSucc (p + 2))) (.mul (.const (mq (p + 3))) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  have e12 : R.Eqv X (L * S + L * R.ofQ (invSucc p) * T) := R.eqv_trans h2 (R.add_respects h3 h4)
  have b1 : R.Le (L * S) (L * (R.ofQ (invSucc (p + 2)) * T)) := R.mul_le_mul_left' hL0 hS
  have b3 : R.Le (L * T * R.ofQ (invSucc (p + 2) + invSucc p)) (L * (R.ofQ (mq 2) * Q2) * R.ofQ (invSucc (p + 2) + invSucc p)) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_left' hL0 hT) (R.ofQ_le (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv e12) (R.le_trans (R.add_le_add b1 (R.le_refl _)) (R.le_trans (R.le_of_eqv ?_) b3)))
  exact RE.eqv [L, T] (e1 := .add (.mul (.var 0) (.mul (.const (invSucc (p + 2))) (.var 1))) (.mul (.mul (.var 0) (.const (invSucc p))) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (invSucc (p + 2) + invSucc p))) fun v => by qrc

end Cx

end TDLean.Constructive

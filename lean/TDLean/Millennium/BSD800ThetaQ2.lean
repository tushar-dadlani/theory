import TDLean.Millennium.BSD800ThetaQ1
import TDLean.Millennium.BSDThetaGlue

/-!
# BSD-800: weighted theta factors as power series in `q`, choice-free

For real `λ ≥ 1/(L+1)` and `q^n = e^{−nλ}` (`CF.qe`), with `g8S c λ n = c(n) q^n`:

* **`q8_fac`**: `(p(0) + 2 Σ_n q8A p n qⁿ) · Σ_n q8B q n qⁿ = Σ_n q8T p q n qⁿ` for weights `|p|, |q| ≤ 1`
  (the Cauchy product `Cx.cmul_lim` with the coefficient convolution `q8C`);
* `g8S_sparse`: a series `Σ_m g(m)` with `g(m) = c(σ m) q^{σ m}` and `c = 0` off the range of `σ` is `Σ_n c(n) qⁿ`;
* `g8S_lin5`: five-term linearity of `Σ_n c(n) qⁿ` in `c`;
* `qtL`: the exponent identity `π(m+1)² e^{x + log(c+1)} = N λ` for `(c+1)(m+1)² = 2N`, `x = u − (5/2)log 2`,
  `λ = e^{lB} eᵘ`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- The terms `c(n) qⁿ` of a power series in `q = e^{−λ}`. -/
abbrev g8S (c : Nat → Int) (lam : R) (n : Nat) : Cx := ofZ (c n) * CF.qe lam n

/-! ## The Cauchy product of a weighted pair -/

theorem aconv_q8 (lam : R) (p q : Nat → Int) (n : Nat) :
    Eqv (aconv (g8S (CF.q8A p) lam) (g8S (CF.q8B q) lam) n) (g8S (CF.q8C p q) lam n) := by
  have hT : ∀ d e, Eqv (cond (decide (d + e = n)) (g8S (CF.q8A p) lam d * g8S (CF.q8B q) lam e)
      (ofR (R.ofQ 0))) (ofZ (if d + e = n then CF.q8A p d * CF.q8B q e else 0) * CF.qe lam n) := by
    intro d e
    by_cases h : d + e = n
    · rw [decide_eq_true h, if_pos h]
      show Eqv (g8S _ lam d * g8S _ lam e) _
      subst h
      exact eqv_trans (CF.mm_alg _ _ _ _) (mul_respects (eqv_symm (ofZ_mul _ _)) (CF.qe_mul lam d e))
    · rw [decide_eq_false h, if_neg h]
      exact eqv_symm (CF.ofZ_zero_mul _)
  unfold aconv
  refine eqv_trans (esum_congr (fun d _ => esum_congr (fun e _ => hT d e) _ (Nat.le_refl _)) _
    (Nat.le_refl _)) ?_
  refine eqv_trans (esum_congr (fun d _ => CF.esum_ofZ _ _ _) _ (Nat.le_refl _)) ?_
  exact CF.esum_ofZ _ _ _

theorem g8T_split (lam : R) (p q : Nat → Int) (n : Nat) :
    Eqv (g8S (CF.q8T p q) lam n) (ofZ (p 0) * g8S (CF.q8B q) lam n + ofZ 2 * g8S (CF.q8C p q) lam n) := by
  show Eqv (ofZ (p 0 * CF.q8B q n + 2 * CF.q8C p q n) * CF.qe lam n) _
  refine eqv_trans (mul_respects (eqv_trans (eqv_symm (ofZ_add _ _))
    (add_respects (ofZ_mul _ _) (ofZ_mul _ _))) (eqv_refl _)) ?_
  exact CE.eqv [ofZ (p 0), ofZ (CF.q8B q n), ofZ 2, ofZ (CF.q8C p q n), CF.qe lam n]
    (e1 := .mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.var 4))
    (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.mul (.var 3) (.var 4))))
    (fun v => by cering) (fun v => by cering)

/-- **A weighted theta factor times a weighted `Ψ` factor**, as one power series in `q`. -/
theorem q8_fac (L : Nat) {lam : R} (hl : R.Le (R.ofQ (invSucc L)) lam) (p q : Nat → Int)
    (hp : ∀ c, (p c).natAbs ≤ 1) (hq : ∀ k, (q k).natAbs ≤ 1)
    {K1 j1 K2 j2 K3 j3 : Nat} (hA : DBound (g8S (CF.q8A p) lam) K1 j1)
    (hB : DBound (g8S (CF.q8B q) lam) K2 j2) (hT : DBound (g8S (CF.q8T p q) lam) K3 j3) :
    Eqv ((ofZ (p 0) + ofZ 2 * dLim _ hA) * dLim _ hB) (dLim _ hT) := by
  have hsA : DBound (g8S (CF.q8A p) lam) _ 0 := CF.qe_dbound L hl (CF.q8A_bd p hp) (CF.q8A_zero p)
  have hsB : DBound (g8S (CF.q8B q) lam) _ 0 := CF.qe_dbound L hl (CF.q8B_bd q hq) (CF.q8B_zero q)
  have hsC : DBound (g8S (CF.q8C p q) lam) _ 0 :=
    CF.qe_dbound L hl (CF.q8C_bd p q hp hq) (CF.q8C_zero p q)
  have hC : DBound (aconv (g8S (CF.q8A p) lam) (g8S (CF.q8B q) lam)) _ 0 :=
    CF.dbound_of_eqv hsC (aconv_q8 lam p q)
  have eA : Eqv (dLim _ hA) (dLim _ hsA) := dLim_congr _ _ fun n => eqv_refl _
  have eB : Eqv (dLim _ hB) (dLim _ hsB) := dLim_congr _ _ fun n => eqv_refl _
  have eP : Eqv (dLim _ hsA * dLim _ hsB) (dLim _ hC) := cmul_lim hsA hsB hC
  have eC : Eqv (dLim _ hC) (dLim _ hsC) := dLim_congr _ _ (aconv_q8 lam p q)
  have h1 := DBound_cmul (ofZ (p 0)) hsB
  have h2 := DBound_cmul (ofZ 2) hsC
  have h12 := DBound_add h1 h2
  have eT : Eqv (dLim _ hT) (dLim _ h12) := dLim_congr _ _ (g8T_split lam p q)
  have e1 := dLim_cmul (ofZ (p 0)) hsB h1
  have e2 := dLim_cmul (ofZ 2) hsC h2
  have eS := dLim_add h1 h2 h12
  refine eqv_trans (mul_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) eA)) eB) ?_
  refine eqv_trans (CE.eqv [ofZ (p 0), ofZ 2, dLim _ hsA, dLim _ hsB]
    (e1 := .mul (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
    (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects (eqv_symm e1) (mul_respects (eqv_refl _) (eqv_trans eP eC))) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm e2)) ?_
  exact eqv_trans (eqv_symm eS) (eqv_symm eT)

/-! ## Sparse series and linear combinations -/

/-- **Sparse reindexing to a power series**. -/
theorem g8S_sparse {c : Nat → Int} {σ : Nat → Nat} (hσ : ∀ m, σ m < σ (m + 1)) {lam : R} {g : Nat → Cx}
    {K j K' j' : Nat} (hg : DBound g K j) (hc : DBound (g8S c lam) K' j')
    (hgc : ∀ m, Eqv (g m) (g8S c lam (σ m))) (hz : ∀ n, (∀ m, σ m ≠ n) → c n = 0) :
    Eqv (dLim g hg) (dLim (g8S c lam) hc) :=
  dLim_sparse hσ hc hg hgc fun n hn => by
    show Eqv (ofZ (c n) * _) _
    rw [hz n hn]; exact CF.ofZ_zero_mul _

theorem sig8 (s : Nat) (hs : 0 < s) (m : Nat) : s * (m + 1) ^ 2 < s * (m + 1 + 1) ^ 2 :=
  Nat.mul_lt_mul_of_pos_left (CF.sigB_lt m) hs

theorem oz_add8 (x y : Int) (Q : Cx) : Eqv (ofZ (x + y) * Q) (ofZ x * Q + ofZ y * Q) :=
  eqv_trans (mul_respects (eqv_symm (ofZ_add _ _)) (eqv_refl _)) (rd_alg _ _ _)

theorem oz_mul8 (a c : Int) (Q : Cx) : Eqv (ofZ (a * c) * Q) (ofZ a * (ofZ c * Q)) :=
  eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)

/-- **Five-term linearity** of power series. -/
theorem g8S_lin5 (lam : R) (a1 a2 a3 a4 a5 : Int) {c1 c2 c3 c4 c5 : Nat → Int} {K1 K2 K3 K4 K5 K j : Nat}
    (h1 : DBound (g8S c1 lam) K1 0) (h2 : DBound (g8S c2 lam) K2 0) (h3 : DBound (g8S c3 lam) K3 0)
    (h4 : DBound (g8S c4 lam) K4 0) (h5 : DBound (g8S c5 lam) K5 0)
    (h : DBound (g8S (fun n => a1 * c1 n + a2 * c2 n + a3 * c3 n + a4 * c4 n + a5 * c5 n) lam) K j) :
    Eqv (ofZ a1 * dLim _ h1 + ofZ a2 * dLim _ h2 + ofZ a3 * dLim _ h3 + ofZ a4 * dLim _ h4 +
      ofZ a5 * dLim _ h5) (dLim _ h) := by
  have d1 := DBound_cmul (ofZ a1) h1
  have d2 := DBound_cmul (ofZ a2) h2
  have d3 := DBound_cmul (ofZ a3) h3
  have d4 := DBound_cmul (ofZ a4) h4
  have d5 := DBound_cmul (ofZ a5) h5
  have d12 := DBound_add d1 d2
  have d123 := DBound_add d12 d3
  have d1234 := DBound_add d123 d4
  have d12345 := DBound_add d1234 d5
  have e : Eqv (dLim _ h) (dLim _ d12345) := dLim_congr _ _ fun n =>
    eqv_trans (oz_add8 _ _ _) (add_respects (eqv_trans (oz_add8 _ _ _) (add_respects (eqv_trans
      (oz_add8 _ _ _) (add_respects (eqv_trans (oz_add8 _ _ _) (add_respects (oz_mul8 _ _ _)
        (oz_mul8 _ _ _))) (oz_mul8 _ _ _))) (oz_mul8 _ _ _))) (oz_mul8 _ _ _))
  refine eqv_symm (eqv_trans e ?_)
  refine eqv_trans (dLim_add d1234 d5 d12345) (add_respects ?_ (dLim_cmul _ h5 d5))
  refine eqv_trans (dLim_add d123 d4 d1234) (add_respects ?_ (dLim_cmul _ h4 d4))
  refine eqv_trans (dLim_add d12 d3 d123) (add_respects ?_ (dLim_cmul _ h3 d3))
  exact eqv_trans (dLim_add d1 d2 d12) (add_respects (dLim_cmul _ h1 d1) (dLim_cmul _ h2 d2))

/-! ## The exponent identity -/

/-- **`π(m+1)² e^{x + log(c+1)} = N λ`** for `(c+1)(m+1)² = 2N`. -/
theorem qtL (u : R) (c m N : Nat) (h : (c + 1) * (m + 1) ^ 2 = 2 * N) :
    Eqv (qt (xU u + R.lnat c) m) (CF.qe (lamU u) N) := by
  have hc := core_exp u m
  have h1 : R.Eqv (R.exp (xU u + R.lnat c)) (R.exp (xU u) * R.ofQ (mq (c + 1))) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat c))
  have h2 : R.Eqv (R.exp (xU u + R.lnat 1)) (R.exp (xU u) * R.ofQ (mq 2)) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat 1))
  have hZ : (((c + 1) * (m + 1) ^ 2 : Nat) : Int) = ((2 * N : Nat) : Int) := congrArg _ h
  push_cast at hZ
  refine ofR_respects' (R.exp_respects (R.neg_respects ?_))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) h1) ?_
  refine R.eqv_trans ?_ (R.eqv_trans (R.mul_respects (R.eqv_refl (R.ofQ (mq (c + 1) * invSucc 1)))
    (R.eqv_trans (R.mul_respects (R.eqv_refl (R.exp (R.Lm m))) (R.eqv_symm h2)) hc)) ?_)
  · exact RE.eqv [R.exp (R.Lm m), R.exp (xU u)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq (c + 1)))))
      (e2 := .mul (.const (mq (c + 1) * invSucc 1)) (.mul (.var 0) (.mul (.var 1) (.const (mq 2)))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = X; generalize v 1 = Y
        unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den]; push_cast; ring
  · exact RE.eqv [lamU u] (e1 := .mul (.const (mq (c + 1) * invSucc 1)) (.mul (.const (mq ((m + 1) ^ 2)))
      (.var 0))) (e2 := .mul (.const (mq N)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = X
        unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den]; push_cast
        linear_combination (X.num * X.den) * hZ

end TDLean.Millennium.BSD.MCx

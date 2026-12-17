/-
  TDLean.Constructive.CxStirTel -- **the Gauss term as an exponential, and its telescoping**.

  With `z_k = w + k` and `ℓ_k = log z_k`:
  * `∏_{k ≤ N} 1/z_k = exp(−Σ_{k ≤ N} ℓ_k)` (`Cx.IP_exp`) and `(n+1)! = exp(Σ_{m ≤ n} log(m+1))`
    (`Cx.fact_exp`), so the Gauss term is `exp(w log(n+1) + Σ log(m+1) − Σ ℓ_k)` (`Cx.gauss_exp`);
  * with `φ(z) = (z − ½)log z − z` and `r_k = (z_k + ½)(ℓ_{k+1} − ℓ_k) − 1`:
    `Σ_{k ≤ N} ℓ_k = φ(z_{N+1}) − φ(z_0) − Σ_{k ≤ N} r_k` (`Cx.tel_sum`), and `r_k = r(z_k)`
    (`Cx.rk_eqv`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirR
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qrhq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show qhalf.num = 1 from rfl, show qhalf.den = 2 from rfl]; first | iring | (push_cast; iring)))

theorem R.inv_resp {x x' : R} (hx : R.PosBound x) (hx' : R.PosBound x') (h : R.Eqv x x') :
    R.Eqv (R.inv x hx) (R.inv x' hx') := by
  have e1 := R.mul_inv x hx
  have e2 := R.mul_inv x' hx'
  generalize R.inv x hx = a at e1 ⊢
  generalize R.inv x' hx' = b at e2 ⊢
  refine R.eqv_trans (RE.eqv [a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm e2)) ?_)
  refine R.eqv_trans (RE.eqv [a, x', b] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qring)
    (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_symm h) (R.eqv_refl _)) (R.eqv_refl _))
      (R.eqv_trans (R.mul_respects e1 (R.eqv_refl _)) (RE.eqv [b] (e1 := .mul (.const 1) (.var 0))
        (e2 := .var 0) fun v => by qringc)))

namespace Cx

/-- **`log` respects equality.** -/
theorem log_resp {z z' : Cx} (hz : R.PosBound z.re) (hz' : R.PosBound z'.re) (h : Eqv z z') :
    Eqv (Cx.log z hz) (Cx.log z' hz') := by
  refine ⟨R.mul_respects (R.eqv_refl _) (R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log _ _)
    (R.eqv_trans (R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2))
      (R.eqv_symm (R.exp_log _ _))))), R.arctan_respects (R.mul_respects h.2 (R.inv_resp _ _ h.1))⟩

/-- `z_k = w + k`. -/
abbrev wk (w : Cx) (k : Nat) : Cx := w + ofR (R.ofQ (mq k))

/-- `ℓ_k = log(w + k)`. -/
abbrev lzk {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) : Cx :=
  lz (wk w k) (re_shift hd k)

theorem wk_zero (w : Cx) : Eqv (wk w 0) w :=
  ⟨RE.eqv [w.re] (e1 := .add (.var 0) (.const (mq 0))) (e2 := .var 0) fun v => by qrh2,
    RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2⟩

theorem wk_succ (w : Cx) (k : Nat) : Eqv (wk w (k + 1)) (wk w k + ofR (R.ofQ 1)) :=
  ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) (mq_succ_eqv' k)) (RE.eqv [w.re, R.ofQ (mq k)]
      (e1 := .add (.var 0) (.add (.var 1) (.const 1))) (e2 := .add (.add (.var 0) (.var 1)) (.const 1))
      fun v => by qring),
    RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .add (.add (.var 0) (.const 0)) (.const 0))
      fun v => by qr2⟩

/-- **`∏_{k ≤ N} 1/(w+k) = exp(−Σ_{k ≤ N} log(w+k))`.** -/
theorem IP_exp {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    ∀ N, Eqv (IP w hd N) (exp (-(dsum (lzk w hd) N)))
  | 0 => eqv_symm (eqv_trans (exp_neg_log _ _ (apart_of_re (re_shift hd 0)))
      (inv_resp (wk_zero w) _ _))
  | N + 1 => by
    have e1 := IP_exp hd N
    have e2 : Eqv (inv (w + ofR (R.ofQ (mq (N + 1)))) (apart_of_re (re_shift hd (N + 1))))
        (exp (-lzk w hd (N + 1))) := eqv_symm (exp_neg_log _ _ _)
    show Eqv (IP w hd N * inv (w + ofR (R.ofQ (mq (N + 1)))) (apart_of_re (re_shift hd (N + 1))))
      (exp (-(dsum (lzk w hd) N + lzk w hd (N + 1))))
    refine eqv_trans (mul_respects e1 e2) (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects ?_))
    generalize dsum (lzk w hd) N = A
    generalize lzk w hd (N + 1) = B
    exact ⟨RE.eqv [A.re, B.re] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
        (e2 := .neg (.add (.var 0) (.var 1))) fun v => by qring,
      RE.eqv [A.im, B.im] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
        (e2 := .neg (.add (.var 0) (.var 1))) fun v => by qring⟩

/-- **`(n+1)! = exp(Σ_{m ≤ n} log(m+1))`.** -/
theorem fact_exp : ∀ n, Eqv (ofR (R.ofQ (mq (fact (n + 1))))) (exp (dsum (fun m => ofR (R.lnat m)) n))
  | 0 => eqv_symm (eqv_trans (exp_ofR _) (ofR_respects' (R.eqv_trans (R.exp_lnat 0)
      (R.ofQ_eqv (by unfold Q.Eqv mq ofInt fact; decide)))))
  | n + 1 => by
    refine eqv_symm (eqv_trans (exp_add _ _) (eqv_trans (mul_respects (eqv_symm (fact_exp n))
      (eqv_trans (exp_ofR _) (ofR_respects' (R.exp_lnat (n + 1))))) (eqv_trans (eqv_symm
        (ofR_mul_real _ _)) (ofR_respects' ?_))))
    exact RE.eqv [] (e1 := .mul (.const (mq (fact (n + 1)))) (.const (mq (n + 1 + 1))))
      (e2 := .const (mq (fact (n + 1 + 1)))) fun v => by
        simp only [RE.ev]; rw [show fact (n + 1 + 1) = (n + 1 + 1) * fact (n + 1) from rfl]
        generalize fact (n + 1) = F; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]
        first | iring | (push_cast; iring)

/-- **The Gauss term is an exponential**:
  `(n+1)^w (n+1)!/(w⋯(w+n+1)) = exp(w log(n+1) + Σ_{m ≤ n} log(m+1) − Σ_{k ≤ n+1} log(w+k))`. -/
theorem gauss_exp {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (n : Nat) :
    Eqv (exp (w * ofR (R.lnat n)) * Pc w hd (n + 1))
      (exp (w * ofR (R.lnat n) + dsum (fun m => ofR (R.lnat m)) n + -dsum (lzk w hd) (n + 1))) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects (fact_exp n) (IP_exp hd (n + 1))))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (exp_add _ _))) (eqv_trans (eqv_symm (exp_add _ _))
      (exp_respects (eqv_symm (add_assoc' _ _ _)))))

/-- `φ(z) = (z − ½)L − z` for a logarithm `L` of `z`. -/
abbrev phS (z L : Cx) : Cx := (z + -ofR (R.ofQ qhalf)) * L + -z

abbrev phk {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) : Cx :=
  phS (wk w k) (lzk w hd k)

/-- `r_k = (z_k + ½)(ℓ_{k+1} − ℓ_k) − 1`. -/
abbrev rk {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) : Cx :=
  (wk w k + ofR (R.ofQ qhalf)) * (lzk w hd (k + 1) + -lzk w hd k) + -ofR (R.ofQ 1)

theorem ts_alg (Z L Lp : Cx) :
    Eqv L (((Z + ofR (R.ofQ 1)) + -ofR (R.ofQ qhalf)) * Lp + -(Z + ofR (R.ofQ 1)) +
      -((Z + -ofR (R.ofQ qhalf)) * L + -Z) + -((Z + ofR (R.ofQ qhalf)) * (Lp + -L) + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [Z.re, Z.im, L.re, L.im, Lp.re, Lp.im]
      (e1 := (.var 2))
      (e2 := (.add (.add (.add (.add (.mul (.add (.add (.var 0) (.const 1)) (.neg (.const qhalf))) (.var 4)) (.neg (.mul (.add (.add (.var 1) (.const 0)) (.neg (.const 0))) (.var 5)))) (.neg (.add (.var 0) (.const 1)))) (.neg (.add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 3)))) (.neg (.var 0))))) (.neg (.add (.add (.mul (.add (.var 0) (.const qhalf)) (.add (.var 4) (.neg (.var 2)))) (.neg (.mul (.add (.var 1) (.const 0)) (.add (.var 5) (.neg (.var 3)))))) (.neg (.const 1)))))) fun v => by qrhq,
    RE.eqv [Z.re, Z.im, L.re, L.im, Lp.re, Lp.im]
      (e1 := (.var 3))
      (e2 := (.add (.add (.add (.add (.mul (.add (.add (.var 0) (.const 1)) (.neg (.const qhalf))) (.var 5)) (.mul (.add (.add (.var 1) (.const 0)) (.neg (.const 0))) (.var 4))) (.neg (.add (.var 1) (.const 0)))) (.neg (.add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 3)) (.mul (.add (.var 1) (.neg (.const 0))) (.var 2))) (.neg (.var 1))))) (.neg (.add (.add (.mul (.add (.var 0) (.const qhalf)) (.add (.var 5) (.neg (.var 3)))) (.mul (.add (.var 1) (.const 0)) (.add (.var 4) (.neg (.var 2))))) (.neg (.const 0)))))) fun v => by qrhq⟩

theorem tsum_alg (P1 P0 RN P2 r : Cx) :
    Eqv ((P1 + -P0 + -RN) + (P2 + -P1 + -r)) (P2 + -P0 + -(RN + r)) :=
  ⟨RE.eqv [P1.re, P1.im, P0.re, P0.im, RN.re, RN.im, P2.re, P2.im, r.re, r.im]
      (e1 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))) (.add (.add (.var 6) (.neg (.var 0))) (.neg (.var 8)))))
      (e2 := (.add (.add (.var 6) (.neg (.var 2))) (.neg (.add (.var 4) (.var 8))))) fun v => by qringc,
    RE.eqv [P1.re, P1.im, P0.re, P0.im, RN.re, RN.im, P2.re, P2.im, r.re, r.im]
      (e1 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))) (.add (.add (.var 7) (.neg (.var 1))) (.neg (.var 9)))))
      (e2 := (.add (.add (.var 7) (.neg (.var 3))) (.neg (.add (.var 5) (.var 9))))) fun v => by qringc⟩

theorem tel_step {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    Eqv (lzk w hd k) (phk w hd (k + 1) + -phk w hd k + -rk w hd k) := by
  have e := wk_succ w k
  refine eqv_trans (ts_alg (wk w k) (lzk w hd k) (lzk w hd (k + 1))) ?_
  exact add_respects (add_respects (add_respects (mul_respects (add_respects (eqv_symm e) (eqv_refl _))
    (eqv_refl _)) (neg_respects (eqv_symm e))) (eqv_refl _)) (eqv_refl _)

/-- **Telescoping**: `Σ_{k ≤ N} ℓ_k = φ(z_{N+1}) − φ(z_0) − Σ_{k ≤ N} r_k`. -/
theorem tel_sum {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    ∀ N, Eqv (dsum (lzk w hd) N) (phk w hd (N + 1) + -phk w hd 0 + -dsum (rk w hd) N)
  | 0 => tel_step hd 0
  | N + 1 => eqv_trans (add_respects (tel_sum hd N) (tel_step hd (N + 1))) (tsum_alg _ _ _ _ _)

/-- **`r_k = r(z_k)`.** -/
theorem rk_eqv {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    Eqv (rk w hd k) (rS (wk w k) (re_shift hd k)) :=
  add_respects (mul_respects (eqv_refl _) (add_respects (log_resp _ _ (wk_succ w k)) (eqv_refl _)))
    (eqv_refl _)

end Cx

end TDLean.Constructive

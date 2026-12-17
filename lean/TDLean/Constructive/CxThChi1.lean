/-
  TDLean.Constructive.CxThChi1 -- **W1340: tools for the theta function of a character** (Dirichlet L-function
  layer, rung L2f).

  UNCONDITIONAL, generic:
  * **`Cx.gG_eq_of`**: two Gaussians `e^{−πx₂s²}`, `e^{−πxt²}` at rational points agree when `x₂s² = xt²`; with
    `x₂ = x/N²` (`Cx.qSq`: `q₂ + 1 = (q+1)N²`) this identifies `e^{−πx(k + ρ/N)²}` with `e^{−π(x/N²)(Nk+ρ)²}`
    (`Cx.gG_resR`, `Cx.gG_resL` for the two halves of the periodization);
  * **`Cx.esum_dLim`**: finitely many dominated series add termwise;
  * `Cx.eQ_phase`: `e(m · ρ/N) = e_N(mρ)`; `Cx.half_eqvC`: `X + X = Y + Y ⇒ X = Y`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRegroup
import TDLean.Constructive.CxTwP3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rescaling Gaussians -/

theorem gG_re_alg (π' : R) (x s : Q) :
    R.Eqv ((π' * R.ofQ x) * (R.ofQ s * R.ofQ s + -(R.ofQ 0 * R.ofQ 0)) +
      -(R.ofQ 0 * (R.ofQ s * R.ofQ 0 + R.ofQ 0 * R.ofQ s))) (π' * R.ofQ (x * (s * s))) :=
  RE.eqv [π'] (e1 := .add (.mul (.mul (.var 0) (.const x)) (.add (.mul (.const s) (.const s))
      (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.const s) (.const 0))
        (.mul (.const 0) (.const s))))))
    (e2 := .mul (.var 0) (.const (x * (s * s)))) fun v => by qringc

theorem gG_im_alg (π' : R) (x s : Q) :
    R.Eqv ((π' * R.ofQ x) * (R.ofQ s * R.ofQ 0 + R.ofQ 0 * R.ofQ s) +
      R.ofQ 0 * (R.ofQ s * R.ofQ s + -(R.ofQ 0 * R.ofQ 0))) (R.ofQ 0) :=
  RE.eqv [π'] (e1 := .add (.mul (.mul (.var 0) (.const x)) (.add (.mul (.const s) (.const 0))
      (.mul (.const 0) (.const s)))) (.mul (.const 0) (.add (.mul (.const s) (.const s))
        (.neg (.mul (.const 0) (.const 0))))))
    (e2 := .const 0) fun v => by qringc

/-- **Gaussians at rational points agree when `x₂s² = xt²`.** -/
theorem gG_eq_of (p' q q2 : Nat) (s t : Q) (h : Q.Eqv (gx p' q2 * (s * s)) (gx p' q * (t * t))) :
    Eqv (gG p' q2 (R.ofQ s)) (gG p' q (R.ofQ t)) :=
  exp_respects (neg_respects ⟨R.eqv_trans (gG_re_alg R.pi (gx p' q2) s) (R.eqv_trans
      (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv h)) (R.eqv_symm (gG_re_alg R.pi (gx p' q) t))),
    R.eqv_trans (gG_im_alg R.pi (gx p' q2) s) (R.eqv_symm (gG_im_alg R.pi (gx p' q) t))⟩)

/-- `q₂` with `q₂ + 1 = (q+1)(P+1)²`. -/
abbrev qSq (q P : Nat) : Nat := q * (P + 1) * (P + 1) + P * (P + 2)

theorem qSq_succ (q P : Nat) : qSq q P + 1 = (q + 1) * (P + 1) * (P + 1) := by
  unfold qSq; iring

/-- `e^{−πx(k + ρ/N)²} = e^{−π(x/N²)(Nk + ρ)²}`. -/
theorem gG_resR (p' q P k ρ : Nat) :
    Eqv (gG p' (qSq q P) (R.ofQ (mq ((P + 1) * k + ρ))))
      (gG p' q (R.ofQ (mq k + mq ρ * invSucc P))) := by
  refine gG_eq_of p' q (qSq q P) _ _ ?_
  unfold gx qr qSq Q.Eqv mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
  push_cast; iring

/-- `e^{−πx(−(k+1) + (r+1)/N)²} = e^{−π(x/N²)(Nk + P − r)²}` for `r ≤ P`. -/
theorem gG_resL (p' q P k r : Nat) (hr : r ≤ P) :
    Eqv (gG p' (qSq q P) (R.ofQ (mq ((P + 1) * k + (P - r)))))
      (gG p' q (R.ofQ (-mq (k + 1) + mq (r + 1) * invSucc P))) := by
  refine gG_eq_of p' q (qSq q P) _ _ ?_
  obtain ⟨d, rfl⟩ : ∃ d, P = r + d := ⟨P - r, by omega⟩
  rw [show r + d - r = d by omega]
  unfold gx qr qSq Q.Eqv mq ofInt invSucc
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
  push_cast; iring

/-! ## Finite sums of series -/

theorem dsum_zeroC {f : Nat → Cx} (h : ∀ n, Eqv (f n) (ofR (R.ofQ 0))) : ∀ N, Eqv (dsum f N) (ofR (R.ofQ 0))
  | 0 => h 0
  | N + 1 => eqv_trans (add_respects (dsum_zeroC h N) (h _)) (zero_add' _)

theorem dbound_esum {f : Nat → Nat → Cx} {K j : Nat} (hf : ∀ r, DBound (f r) K j) :
    ∀ n, DBound (fun i => esum (fun r => f r i) n) (n * K) j
  | 0 => fun i => R.le_trans norm_zero_le' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
  | n + 1 => by
    rw [Nat.succ_mul]
    exact DBound_add (dbound_esum hf n) (hf n)

/-- **Finitely many dominated series add termwise.** -/
theorem esum_dLim {f : Nat → Nat → Cx} {K j : Nat} (hf : ∀ r, DBound (f r) K j) : ∀ n,
    Eqv (esum (fun r => dLim (f r) (hf r)) n) (dLim (fun i => esum (fun r => f r i) n) (dbound_esum hf n))
  | 0 => eqv_symm (dLim_eqv_of (dbound_esum hf 0) (C := 0) (fun _ => 0) fun k N _ =>
      R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (dsum_zeroC (fun _ => eqv_refl _) N)
        (eqv_refl _)) (sub_self_zero _)))) (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
          (e2 := .const (ofInt ((0 : Nat) : Int) * invSucc k)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
            simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
            push_cast; iring)))
  | n + 1 => by
    have hs : DBound (fun i => esum (fun r => f r i) n + f n i) (n * K + K) j := DBound_add (dbound_esum hf n) (hf n)
    refine eqv_trans (add_respects (esum_dLim hf n) (eqv_refl _)) (eqv_trans
      (eqv_symm (dLim_add (dbound_esum hf n) (hf n) hs)) (dLim_congr _ _ fun i => eqv_refl _))

/-! ## Small algebra -/

/-- `e(m · ρ/N) = e_N(mρ)`. -/
theorem eQ_phase (P m ρ : Nat) : Eqv (ee (R.ofQ (mq m) * R.ofQ (mq ρ * invSucc P))) (eQ P (m * ρ)) :=
  ee_respects (RE.eqv [] (e1 := .mul (.const (mq m)) (.const (mq ρ * invSucc P)))
    (e2 := .const (mq (m * ρ) * invSucc P)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]
      push_cast; iring)

theorem half_eqvC {X Y : Cx} (h : Eqv (X + X) (Y + Y)) : Eqv X Y :=
  ⟨R.eqv_trans (RE.eqv [X.re] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring) (R.eqv_trans (R.mul_respects (R.eqv_refl _) h.1) (RE.eqv [Y.re]
        (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)),
    R.eqv_trans (RE.eqv [X.im] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring) (R.eqv_trans (R.mul_respects (R.eqv_refl _) h.2) (RE.eqv [Y.im]
        (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))⟩

end Cx

end TDLean.Constructive

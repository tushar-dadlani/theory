/-
  TDLean.Constructive.CxRegroup -- **W1339: regrouping a dominated series by residue classes**
  (Dirichlet L-function layer, rung L2e).

  UNCONDITIONAL, generic. For terms `‖f n‖ ≤ K (n+1)^{−1−δ}` (`DBound f K j`) and a modulus `N = P + 1`:
  * every residue subsequence `k ↦ f(Nk + ρ)` is dominated with the same constants (`Cx.dbound_res`);
  * `Σ_{n < NM} f n = Σ_{ρ<N} Σ_{k<M} f(Nk + ρ)` (`Cx.esum_regroup`, finite);
  * **`Cx.dLim_regroup`**: `Σ_n f n = Σ_{ρ<N} Σ_k f(Nk + ρ)`.
  Used to assemble the theta function of a character from its residue classes.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGaussSum
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem dbound_res {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (P ρ : Nat) :
    DBound (fun k => f ((P + 1) * k + ρ)) K j := fun k =>
  R.le_trans (hf _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_mono_n (rpowj_nonneg' j) (by
      have : k ≤ (P + 1) * k := Nat.le_mul_of_pos_left _ (Nat.succ_pos P)
      omega)))

/-- **Finite regrouping**: `Σ_{n < NM} f n = Σ_{ρ<N} Σ_{k<M} f(Nk + ρ)`. -/
theorem esum_regroup (f : Nat → Cx) (P : Nat) : ∀ M,
    Eqv (esum f ((P + 1) * M)) (esum (fun ρ => esum (fun k => f ((P + 1) * k + ρ)) M) (P + 1))
  | 0 => eqv_symm (esum_zeroN (P + 1) fun _ _ => eqv_refl _)
  | M + 1 => by
    rw [Nat.mul_succ]
    refine eqv_trans (esum_add _ _ _) (eqv_trans (add_respects (esum_regroup f P M) (eqv_refl _))
      (eqv_symm (esum_add2 _ _ _)))

theorem esum_sub' (a b : Nat → Cx) : ∀ n, Eqv (esum (fun i => a i + -b i) n) (esum a n + -esum b n)
  | 0 => ⟨RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by qr2,
      RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by qr2⟩
  | n + 1 => by
    refine eqv_trans (add_respects (esum_sub' a b n) (eqv_refl _)) ?_
    change Eqv (esum a n + -esum b n + (a n + -b n)) (esum a n + a n + -(esum b n + b n))
    generalize esum a n = A; generalize esum b n = B; generalize a n = x; generalize b n = y
    exact ⟨RE.eqv [A.re, B.re, x.re, y.re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3))))
        (e2 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) fun v => by qring,
      RE.eqv [A.im, B.im, x.im, y.im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3))))
        (e2 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) fun v => by qring⟩

theorem esum_le_const {g : Nat → Cx} {c : Q} : ∀ n, (∀ i, i < n → R.Le (norm (g i)) (R.ofQ c)) →
    R.Le (norm (esum g n)) (R.ofQ (mq n * c))
  | 0, _ => R.le_trans norm_zero_le' (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .const (mq 0 * c))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))
  | n + 1, h => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (esum_le_const n fun i hi => h i (by omega))
      (h n (by omega))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq n * c)) (.const c))
        (e2 := .const (mq (n + 1) * c)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]
          push_cast; iring)))

theorem rgp_alg (Sn SL T X : Cx) : Eqv (Sn + -X) (-(SL + -Sn) + ((SL + -T) + (T + -X))) :=
  ⟨RE.eqv [Sn.re, SL.re, T.re, X.re] (e1 := .add (.var 0) (.neg (.var 3)))
      (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.add (.var 1) (.neg (.var 2)))
        (.add (.var 2) (.neg (.var 3))))) fun v => by qring,
    RE.eqv [Sn.im, SL.im, T.im, X.im] (e1 := .add (.var 0) (.neg (.var 3)))
      (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.add (.var 1) (.neg (.var 2)))
        (.add (.var 2) (.neg (.var 3))))) fun v => by qring⟩

/-- **Regrouping by residues**: `Σ_n f n = Σ_{ρ<N} Σ_k f(Nk + ρ)`, `N = P + 1`. -/
theorem dLim_regroup {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (P : Nat) :
    Eqv (dLim f hf) (esum (fun ρ => dLim (fun k => f ((P + 1) * k + ρ)) (dbound_res hf P ρ)) (P + 1)) := by
  refine dLim_eqv_of hf (C := 1 + 2 * (P + 1)) (fun k => dμ K j k) fun k n hn => ?_
  have hL : (P + 1) * (n + 1) = ((P + 1) * (n + 1) - 1) + 1 := by
    have : 1 ≤ (P + 1) * (n + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hnL : n ≤ (P + 1) * (n + 1) - 1 := by
    have : n + 1 ≤ (P + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos P)
    omega
  -- the finite identity at `L = N(n+1) − 1`
  have fin : Eqv (dsum f ((P + 1) * (n + 1) - 1))
      (esum (fun ρ => dsum (fun k => f ((P + 1) * k + ρ)) n) (P + 1)) := by
    refine eqv_trans (dsum_esum _ _) ?_
    rw [← hL]
    exact eqv_trans (esum_regroup f P (n + 1)) (esum_respects' fun ρ _ => eqv_symm (dsum_esum _ _))
  have d1 := R.le_trans (dclose hf hnL) (derr hn)
  have d2 : R.Le (norm (esum (fun ρ => dsum (fun k => f ((P + 1) * k + ρ)) n) (P + 1) +
      -esum (fun ρ => dLim (fun k => f ((P + 1) * k + ρ)) (dbound_res hf P ρ)) (P + 1)))
      (R.ofQ (mq (P + 1) * (invSucc k + invSucc k))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (esum_sub' _ _ _))) (esum_le_const _ fun ρ _ =>
      dLim_spec (dbound_res hf P ρ) k n hn)
  refine R.le_of_eqv_of_le (norm_respects (rgp_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) d1) (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects fin (eqv_refl _))
        (sub_self_zero _)))) d2))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k)) (.add (.const 0) (.const (mq (P + 1) * (invSucc k + invSucc k)))))
    (e2 := .const (ofInt ((1 + 2 * (P + 1) : Nat) : Int) * invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_add, Int.natCast_mul]; push_cast; iring

end Cx

end TDLean.Constructive

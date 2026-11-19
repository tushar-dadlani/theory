/-
  TDLean.Constructive.CxLiIdent -- **W1050: `λ_n` are Li's coefficients of the tower's `ξ`** (move 14, L1(a)).

  The identification of `Cx.liL` with Li's `λ_n`, in three statements:

  1. `Cx.li_xi_ser` (W1044): `ξ(1+u) = Σ_j a_j u^j` (`a_j = Cx.xiA j`) on every disc, geometric remainder.
  2. **`Cx.li_phi_ser`**: for `u(1 − z) = z` (i.e. `s = 1 + u = 1/(1−z)`, `w = s/2 = 1/2 + u/2`),
     `‖ξ(1/(1−z)) − Σ_{k ≤ K+2} c_k z^k‖ ≤ lxC_U 2^{−(K+1)} + ‖z^{K+3}‖·(1+U)·2Aβ(1+β)^{K+2}`, so
     `φ(z) = ξ(1/(1−z)) = Σ_k c_k z^k` (`c_k = Cx.cPhi k`) wherever `‖zⁿ‖ ≤ Cρⁿ` with `ρ(1+β) < 1`
     (in particular on every disc `|z| ≤ r < 1`, choosing `β` small, `Cx.lr_pow`).
  3. **`Cx.li_unique`**: `λ_{n+1} = Cx.liL (n+1)` is the **unique** sequence with
     `(n+1)c_{n+1} = Σ_{j ≤ n} λ_{j+1} c_{n−j}` for all `n` (`Cx.li_conv_rec`), i.e. with `φ′ = (Σ_n λ_{n+1}zⁿ)·φ`
     as power series: `λ_n` is the coefficient of `z^{n−1}` in `φ′/φ` (Li 1997, (1.3)).

  So `Cx.li_pos_100` and `Cx.li_rh` are statements about Li's `λ_n` for the tower's `ξ`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiZero

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`φ(z) = ξ(1/(1−z)) = Σ c_k z^k`**, with an explicit remainder (`Xi w = ξ(2w)`, `w = 1/2 + u/2 = 1/(2(1−z))`). -/
theorem li_phi_ser (p : Nat) {z u : Cx} {U : Nat} (hzu : Eqv (u * (ofR (R.ofQ 1) + -z)) z)
    (hU : R.Le (norm u) (R.ofQ (mq U))) (hbU : R.Le (R.ofQ (lcB p) * R.ofQ (mq U)) (R.ofQ (invSucc 1))) (K : Nat) :
    R.Le (norm (Xi (hf + lxP u) + -lzPhi z (K + 2)))
      (R.ofQ (lxC U * liPq (invSucc 1) (K + 1)) + norm (pow z (K + 2 + 1)) * (R.ofQ (mq (1 + U)) *
        (R.ofQ (mq 2 * lcA p * lcB p) * R.pw (R.ofQ 1 + R.ofQ (lcB p)) (K + 2)))) := by
  refine R.le_of_eqv_of_le (norm_respects (CE.eqv [Xi (hf + lxP u), dsum (fun j => ofR (xiA j) * pow u j) (K + 2),
    lzPhi z (K + 2)] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add (li_xi_ser u hU K) (lp_comp p hzu hU hbU (K + 2))))

theorem lu_half {x y : R} (h : R.Eqv (x * R.ofQ (invSucc 1)) (y * R.ofQ (invSucc 1))) : R.Eqv x y :=
  R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const (invSucc 1))) (.const (mq 2)))
    fun v => by qrc) (R.eqv_trans (R.mul_respects h (R.eqv_refl _)) (RE.eqv [y]
      (e1 := .mul (.mul (.var 0) (.const (invSucc 1))) (.const (mq 2))) (e2 := .var 0) fun v => by qrc))

theorem lu_zadd {a b : R} (h : R.Eqv (R.ofQ 0 + a) (R.ofQ 0 + b)) : R.Eqv a b :=
  R.eqv_trans (RE.eqv [a] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc) (R.eqv_trans h
    (RE.eqv [b] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qrc))

/-- **Uniqueness**: the only `g` with `(g ∗ c)_n = (n+1)c_{n+1}` for all `n` is `g_n = λ_{n+1}`. -/
theorem li_unique {g : Nat → R} (hg : ∀ n, R.Eqv (conv g cPhi n) (R.ofQ (mq (n + 1)) * cPhi (n + 1))) :
    ∀ n, R.Eqv (g n) (liL (n + 1)) := by
  have key : ∀ n, ∀ i, i ≤ n → R.Eqv (g i) (liL (i + 1)) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [Nat.le_zero.mp hi]
      have e := R.eqv_trans (hg 0) (R.eqv_symm (li_conv_rec 0))
      rw [conv_last, conv_last, Nat.sub_self] at e
      exact lu_half (lu_zadd e)
    | succ n ih =>
      intro i hi
      by_cases hin : i ≤ n
      · exact ih i hin
      rw [show i = n + 1 by omega]
      have e := R.eqv_trans (hg (n + 1)) (R.eqv_symm (li_conv_rec (n + 1)))
      rw [conv_last, conv_last, Nat.sub_self] at e
      have hs : R.Eqv (liSum (fun i => g i * cPhi (n + 1 - i)) (n + 1)) (liSum (fun i => liGs i * cPhi (n + 1 - i)) (n + 1)) :=
        liSum_congrE _ fun j hj => R.mul_respects (ih j (by omega)) (R.eqv_refl _)
      have e' : R.Eqv (g (n + 1) * R.ofQ (invSucc 1)) (liGs (n + 1) * R.ofQ (invSucc 1)) := by
        have e2 := R.eqv_trans (R.eqv_symm (R.add_respects hs (R.eqv_refl (g (n + 1) * cPhi 0)))) e
        exact R.eqv_trans (RE.eqv [liSum (fun i => liGs i * cPhi (n + 1 - i)) (n + 1), g (n + 1) * R.ofQ (invSucc 1)]
          (e1 := .var 1) (e2 := .add (.neg (.var 0)) (.add (.var 0) (.var 1))) fun v => by qring)
          (R.eqv_trans (R.add_respects (R.eqv_refl _) e2) (RE.eqv [liSum (fun i => liGs i * cPhi (n + 1 - i)) (n + 1),
            liGs (n + 1) * R.ofQ (invSucc 1)] (e1 := .add (.neg (.var 0)) (.add (.var 0) (.var 1))) (e2 := .var 1)
            fun v => by qring))
      exact lu_half e'
  exact fun n => key n n (Nat.le_refl n)

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxLiInv -- **W1045: the reciprocal series `1/φ` and its majorant** (move 14, L3, formal part).

  With `c_k = Cx.cPhi k` (`φ = Σ c_k z^k`, `c₀ = 1/2`) and `λ_n = Cx.liL n`, Li's recursion reads
  `(n+1)c_{n+1} = Σ_{j ≤ n} λ_{j+1} c_{n−j}` (`Cx.li_conv_rec`), i.e. `φ′ = (Σ λ_{n+1}zⁿ)·φ` coefficientwise.
  Here the reciprocal series is defined by the companion recursion

      d₀ = 2,   (n+1) d_{n+1} = −Σ_{j ≤ n} λ_{j+1} d_{n−j}      (`Cx.ldD`, `Cx.ld_succ`),

  i.e. `ψ′ = −(Σ λ_{n+1}zⁿ)·ψ`, and:

  * `Cx.conv_comm`, `Cx.conv_leib` (`D(a ∗ b) = Da ∗ b + a ∗ Db` for `Da_m = (m+1)a_{m+1}`);
  * **`Cx.ld_inv`**: `Σ_{j ≤ n} d_j c_{n−j} = δ_{n0}` — `ψ = 1/φ` as formal power series; no hypothesis;
  * **`Cx.ld_bd`**: if `λ_n ≥ 0` for all `n ≥ 1`, then `|d_n| ≤ 4 c_n` for all `n` — the majorant that replaces
    Pringsheim's theorem: with nonnegative `λ`, `ψ = 2e^{−Σλ_n zⁿ/n}` is dominated by `4φ = 2e^{+Σλ_n zⁿ/n}`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiSound
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The reciprocal coefficients -/

/-- The values `d₀, …, dₙ`. -/
def ldV : Nat → Nat → R
  | 0 => fun _ => R.ofQ (mq 2)
  | n + 1 => fun i => if i = n + 1 then -(R.ofQ (invSucc n) * liSum (fun j => liL (j + 1) * ldV n (n - j)) (n + 1))
      else ldV n i

/-- **The coefficients of `1/φ`.** -/
def ldD (n : Nat) : R := ldV n n

theorem ldV_eq : ∀ n i, i ≤ n → ldV n i = ldD i
  | 0, i, h => by rw [Nat.le_zero.mp h]; rfl
  | n + 1, i, h => by
    by_cases hi : i = n + 1
    · rw [hi]; rfl
    · show (if i = n + 1 then _ else ldV n i) = ldD i
      rw [if_neg hi]; exact ldV_eq n i (by omega)

/-- **`d_{n+1} = −(1/(n+1))·Σ_{j ≤ n} λ_{j+1} d_{n−j}`.** -/
theorem ld_succ (n : Nat) : ldD (n + 1) = -(R.ofQ (invSucc n) * conv liGs ldD n) := by
  show (if n + 1 = n + 1 then _ else _) = _
  rw [if_pos rfl]
  unfold conv
  rw [liSum_congr (n + 1) (fun j hj => by rw [ldV_eq n (n - j) (by omega)])]

theorem ld_zero : ldD 0 = R.ofQ (mq 2) := rfl

/-- `(n+1) d_{n+1} = −(λ ∗ d)_n`. -/
theorem ld_rec (n : Nat) : R.Eqv (R.ofQ (mq (n + 1)) * ldD (n + 1)) (-conv liGs ldD n) := by
  rw [ld_succ n]
  refine RE.eqv [conv liGs ldD n] (e1 := .mul (.const (mq (n + 1))) (.neg (.mul (.const (invSucc n)) (.var 0))))
    (e2 := .neg (.var 0)) fun v => ?_
  simp only [RE.ev]; generalize v 0 = x
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, neg_num, neg_den]; push_cast; iring

/-! ## Commutativity and the Leibniz rule -/

theorem liSum_rev (f : Nat → R) : ∀ n, R.Eqv (liSum f n) (liSum (fun i => f (n - 1 - i)) n)
  | 0 => R.eqv_refl _
  | n + 1 => by
    refine R.eqv_trans (R.add_respects (liSum_rev f n) (R.eqv_refl _)) (R.eqv_trans ?_
      (R.eqv_symm (liSum_first _ n)))
    have e : liSum (fun i => f (n + 1 - 1 - (i + 1))) n = liSum (fun i => f (n - 1 - i)) n :=
      liSum_congr n fun i _ => by rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
    show R.Eqv (liSum (fun i => f (n - 1 - i)) n + f n) (f (n + 1 - 1 - 0) + liSum (fun i => f (n + 1 - 1 - (i + 1))) n)
    rw [e, show n + 1 - 1 - 0 = n by omega]
    exact RE.eqv [liSum (fun i => f (n - 1 - i)) n, f n] (e1 := .add (.var 0) (.var 1))
      (e2 := .add (.var 1) (.var 0)) fun v => by qr2

/-- **`a ∗ b = b ∗ a`.** -/
theorem conv_comm (a b : Nat → R) (m : Nat) : R.Eqv (conv a b m) (conv b a m) := by
  unfold conv
  refine R.eqv_trans (liSum_rev _ (m + 1)) (liSum_congrE (m + 1) fun i hi => ?_)
  rw [show m + 1 - 1 - i = m - i by omega, show m - (m - i) = i by omega]
  exact RE.eqv [a (m - i), b i] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by qr2

/-- The formal derivative `(Da)_m = (m+1) a_{m+1}`. -/
def lvD (a : Nat → R) (m : Nat) : R := R.ofQ (mq (m + 1)) * a (m + 1)

theorem lv_split (p q : Nat) (x y : R) :
    R.Eqv (R.ofQ (mq (p + q)) * (x * y)) (R.ofQ (mq p) * x * y + x * (R.ofQ (mq q) * y)) := by
  refine RE.eqv [x, y] (e1 := .mul (.const (mq (p + q))) (.mul (.var 0) (.var 1)))
    (e2 := .add (.mul (.mul (.const (mq p)) (.var 0)) (.var 1)) (.mul (.var 0) (.mul (.const (mq q)) (.var 1))))
    fun v => ?_
  simp only [RE.ev]; generalize v 0 = s; generalize v 1 = t
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; push_cast; iring

/-- **The Leibniz rule**: `(m+1)·(a ∗ b)_{m+1} = (Da ∗ b)_m + (a ∗ Db)_m`. -/
theorem conv_leib (a b : Nat → R) (m : Nat) :
    R.Eqv (R.ofQ (mq (m + 1)) * conv a b (m + 1)) (conv (lvD a) b m + conv a (lvD b) m) := by
  unfold conv
  -- split each term as i·aᵢb_{m+1−i} + aᵢ·(m+1−i)b_{m+1−i}
  have hs : R.Eqv (liSum (fun i => R.ofQ (mq (m + 1)) * (a i * b (m + 1 - i))) (m + 1 + 1))
      (liSum (fun i => R.ofQ (mq i) * a i * b (m + 1 - i)) (m + 1 + 1) +
        liSum (fun i => a i * (R.ofQ (mq (m + 1 - i)) * b (m + 1 - i))) (m + 1 + 1)) := by
    refine R.eqv_trans (liSum_congrE _ fun i hi => ?_) (liSum_addE _ _ _)
    have h := lv_split i (m + 1 - i) (a i) (b (m + 1 - i))
    rw [show i + (m + 1 - i) = m + 1 by omega] at h
    exact h
  refine R.eqv_trans (R.eqv_symm (liSum_mulE _ _ _)) (R.eqv_trans hs (R.add_respects ?_ ?_))
  · refine R.eqv_trans (liSum_first _ (m + 1)) ?_
    refine R.eqv_trans (R.add_respects (RE.eqv [a 0, b (m + 1 - 0)] (e1 := .mul (.mul (.const (mq 0)) (.var 0)) (.var 1))
      (e2 := .const 0) fun v => by qr2) (liSum_congrE _ fun i hi => ?_)) (RE.eqv [liSum (fun i => lvD a i * b (m - i)) (m + 1)]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qr2)
    rw [show m + 1 - (i + 1) = m - i by omega]
    exact R.eqv_refl _
  · show R.Eqv (liSum (fun i => a i * (R.ofQ (mq (m + 1 - i)) * b (m + 1 - i))) (m + 1) +
      a (m + 1) * (R.ofQ (mq (m + 1 - (m + 1))) * b (m + 1 - (m + 1)))) _
    rw [Nat.sub_self]
    refine R.eqv_trans (R.add_respects (liSum_congrE _ fun i hi => ?_) (RE.eqv [a (m + 1), b 0]
      (e1 := .mul (.var 0) (.mul (.const (mq 0)) (.var 1))) (e2 := .const 0) fun v => by qr2))
      (RE.eqv [liSum (fun i => a i * lvD b (m - i)) (m + 1)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
        fun v => by qr2)
    show R.Eqv _ (a i * (R.ofQ (mq (m - i + 1)) * b (m - i + 1)))
    rw [show m + 1 - i = m - i + 1 by omega]
    exact R.eqv_refl _

/-! ## `ψ·φ = 1` -/

theorem ld_D (n : Nat) : R.Eqv (lvD ldD n) (-conv liGs ldD n) := ld_rec n

theorem lc_D (n : Nat) : R.Eqv (lvD cPhi n) (conv liGs cPhi n) := R.eqv_symm (li_conv_rec n)

theorem conv_neg (a b : Nat → R) (m : Nat) : R.Eqv (conv (fun i => -a i) b m) (-conv a b m) :=
  R.eqv_trans (liSum_congrE _ fun i _ => RE.eqv [a i, b (m - i)] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qr2) (liSum_negE _ _)

/-- **`D(d ∗ c) = 0`.** -/
theorem ld_leib0 (n : Nat) : R.Eqv (R.ofQ (mq (n + 1)) * conv ldD cPhi (n + 1)) (R.ofQ 0) := by
  refine R.eqv_trans (conv_leib ldD cPhi n) ?_
  have e1 : R.Eqv (conv (lvD ldD) cPhi n) (-conv liGs (conv ldD cPhi) n) :=
    R.eqv_trans (conv_congr n (fun i _ => ld_D i) (fun i _ => R.eqv_refl _)) (R.eqv_trans (conv_neg _ _ n)
      (R.neg_respects (conv_assoc _ _ _ n)))
  have e2 : R.Eqv (conv ldD (lvD cPhi) n) (conv liGs (conv ldD cPhi) n) :=
    R.eqv_trans (conv_congr n (fun i _ => R.eqv_refl _) (fun i _ => lc_D i)) (R.eqv_trans
      (R.eqv_symm (conv_assoc _ _ _ n)) (R.eqv_trans (conv_congr n (fun i _ => conv_comm _ _ i)
        (fun i _ => R.eqv_refl _)) (conv_assoc _ _ _ n)))
  refine R.eqv_trans (R.add_respects e1 e2) ?_
  exact RE.eqv [conv liGs (conv ldD cPhi) n] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by qr2

/-- **`ψ = 1/φ`**: `Σ_{j ≤ n} d_j c_{n−j} = δ_{n0}` (unconditional). -/
theorem ld_inv (n : Nat) : R.Eqv (conv ldD cPhi n) (R.ofQ (if n = 0 then 1 else 0)) := by
  cases n with
  | zero =>
    show R.Eqv (R.ofQ 0 + ldD 0 * cPhi 0) (R.ofQ 1)
    exact RE.eqv [] (e1 := .add (.const 0) (.mul (.const (mq 2)) (.const (invSucc 1)))) (e2 := .const 1)
      fun v => by simp only [RE.ev]; decide
  | succ n =>
    have h := ld_leib0 n
    rw [if_neg (Nat.succ_ne_zero n)]
    have e : R.Eqv (conv ldD cPhi (n + 1)) (R.ofQ (invSucc n) * (R.ofQ (mq (n + 1)) * conv ldD cPhi (n + 1))) := by
      refine RE.eqv [conv ldD cPhi (n + 1)] (e1 := .var 0)
        (e2 := .mul (.const (invSucc n)) (.mul (.const (mq (n + 1))) (.var 0))) fun v => ?_
      simp only [RE.ev]; generalize v 0 = x
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
    refine R.eqv_trans e (R.eqv_trans (R.mul_respects (R.eqv_refl _) h) ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const 0)) (e2 := .const 0) fun v => by qrc

/-! ## The majorant -/

theorem lv_sum_le {f g : Nat → R} : ∀ n, (∀ i, i < n → R.Le (R.abs (f i)) (g i)) →
    R.Le (R.abs (liSum f n)) (liSum g n)
  | 0, _ => R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))
  | n + 1, h => R.le_trans (R.abs_add_le _ _) (R.add_le_add (lv_sum_le n fun i hi => h i (by omega)) (h n (by omega)))

/-- **The majorant**: if every `λ_n ≥ 0` (`n ≥ 1`), then `|d_n| ≤ 4 c_n`. -/
theorem ld_bd (hL : ∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n)) : ∀ n, R.Le (R.abs (ldD n)) (R.ofQ (mq 4) * cPhi n) := by
  have key : ∀ n, ∀ i, i ≤ n → R.Le (R.abs (ldD i)) (R.ofQ (mq 4) * cPhi i) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [Nat.le_zero.mp hi]
      show R.Le (R.abs (R.ofQ (mq 2))) (R.ofQ (mq 4) * R.ofQ (invSucc 1))
      exact R.le_trans (R.abs_ofQ_le (Q.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .const (Q.abs (mq 2))) (e2 := .mul (.const (mq 4)) (.const (invSucc 1))) fun v => by
          simp only [RE.ev]; decide))
    | succ n ih =>
      intro i hi
      by_cases hin : i ≤ n
      · exact ih i hin
      rw [show i = n + 1 by omega, ld_succ n]
      -- |Σ λ_{j+1} d_{n−j}| ≤ Σ λ_{j+1}·4c_{n−j} = 4(n+1)c_{n+1}
      have hs : R.Le (R.abs (conv liGs ldD n)) (R.ofQ (mq 4) * conv liGs cPhi n) := by
        refine R.le_trans (lv_sum_le (n + 1) fun j hj => ?_) (R.le_of_eqv (R.eqv_trans (liSum_congrE _
          fun j _ => RE.eqv [liGs j, cPhi (n - j)] (e1 := .mul (.var 0) (.mul (.const (mq 4)) (.var 1)))
            (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun v => by qr2) (liSum_mulE _ _ _)))
        have hl := hL (j + 1) (Nat.le_add_left _ _)
        exact R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_nonneg
          (R.le_of_eqv (R.abs_of_nonneg hl)) (R.abs_nonneg _)) (R.mul_le_mul_left' hl (ih (n - j) (by omega))))
      refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _)
        (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg n))) (R.eqv_refl _))))
        (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg n)) hs) (R.le_of_eqv ?_))
      refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (li_conv_rec n))) ?_
      refine RE.eqv [cPhi (n + 1)] (e1 := .mul (.const (invSucc n)) (.mul (.const (mq 4)) (.mul (.const (mq (n + 1)))
        (.var 0)))) (e2 := .mul (.const (mq 4)) (.var 0)) fun v => ?_
      simp only [RE.ev]; generalize v 0 = x
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  exact fun n => key n n (Nat.le_refl n)

end Cx

end TDLean.Constructive

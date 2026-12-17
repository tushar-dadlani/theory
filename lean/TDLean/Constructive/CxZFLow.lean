/-
  TDLean.Constructive.CxZFLow -- **W300a: `|ζ|` bounded below on the whole log⁹ region**.

  With `X = zX (zA T) = O(log⁹ T)` (`Cx.zXT`): for `1 ≤ |t| ≤ T`, `σ ≥ 1 − 1/(4X+4)` and `‖s‖ ≤ zS T`,
  **`|ζ(s)| ≥ 1/(8X+12)`** (`Cx.zeta_low_reg`). A rational reading of `σ` decides between
  `σ ≤ 1 + 1/(X+1)` (the log⁹ region continued past the line, `Cx.zero_free_explicit'`) and
  `σ ≥ 1 + 1/(4X+4)` (the linear bound `|ζ| ≥ 1/(2j+6)` from `Σ μ(n) n^{−s}`, `Cx.zeta_lower_mu`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFRound
import TDLean.Constructive.CxZeroFree
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rloN (y : R) (n : Nat) : R.Le (R.ofQ (y.seq n + -invSucc n)) y := by
  have a := abs_seq_le y n
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (y.seq n + -invSucc n))
    (e2 := .add (.const (y.seq n)) (.neg (.const (invSucc n)))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_abs_self' _) a))) (R.le_of_eqv ?_))
  exact RE.eqv [y] (e1 := .add (.const (y.seq n)) (.neg (.add (.const (y.seq n)) (.neg (.var 0))))) (e2 := .var 0)
    fun v => by qrc

theorem rhiN (y : R) (n : Nat) : R.Le y (R.ofQ (y.seq n + invSucc n)) := by
  have a := abs_seq_le y n
  refine R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const (y.seq n))
    (.neg (.add (.const (y.seq n)) (.neg (.var 0))))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) a))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (y.seq n)) (.const (invSucc n))) (e2 := .const (y.seq n + invSucc n))
        fun _ => Q.eqv_refl _)))

/-- `X = zX (zA T)`. -/
abbrev zXT (T : Nat) : Nat := zX (zA T)

theorem qA (X : Nat) : Q.Le (1 + invSucc (2 * X + 1) + invSucc (4 * X + 3)) (1 + invSucc X) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  have h0 : (0 : Int) ≤ X := Int.natCast_nonneg X
  generalize (X : Int) = x at *
  have h2 : 0 ≤ x * x := Int.mul_nonneg h0 h0
  have h3 : 0 ≤ x * x * x := Int.mul_nonneg h2 h0
  iring_nf; iring_nf at h2 h3; omega

theorem qB (X : Nat) (r : Q) (h : Q.Lt (1 + invSucc (2 * X + 1)) r) :
    Q.Le (1 + invSucc (4 * X + 3)) (r + -invSucc (4 * X + 3)) := by
  have h1 : Q.Le (1 + invSucc (4 * X + 3)) (1 + invSucc (2 * X + 1) + -invSucc (4 * X + 3)) := by
    unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega
  exact Q.le_trans h1 (Q.add_le_add (Q.le_of_lt h) (Q.le_refl _))

theorem qL' (L X : Nat) (hL : 1 ≤ L) : Q.Le (invSucc (8 * X + 11)) (mq L * invSucc (4 * X + 3)) := by
  have h1 : Q.Le (invSucc (8 * X + 11)) (invSucc (4 * X + 3)) := invSucc_anti (by omega)
  refine Q.le_trans h1 ?_
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]
  have h : ((4 * X + 3 + 1 : Nat) : Int) ≤ ((L * (4 * X + 3 + 1) : Nat) : Int) :=
    Int.ofNat_le.2 (Nat.le_trans (by omega : 4 * X + 3 + 1 ≤ 1 * (4 * X + 3 + 1)) (Nat.mul_le_mul_right _ hL))
  push_cast at h ⊢; iring_nf; iring_nf at h; omega

/-- **`|ζ| ≥ 1/(8X+12)` on the whole log⁹ region.** -/
theorem zeta_low_reg (T : Nat) {s : Cx} (ht1 : R.Le (R.ofQ 1) (R.abs s.im)) (htT : R.Le (R.abs s.im) (R.ofQ (mq T)))
    (hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zXT T + 3))) s.re)
    (hs : ZStrip 1 s) (hS : R.Le (norm s) (R.ofQ (mq (zS T)))) :
    R.Le (R.ofQ (invSucc (8 * zXT T + 11))) (norm (zetaC 1 (zS T) s hs hS (apart1 ht1))) := by
  cases (inferInstance : Decidable (Q.Le (s.re.seq (4 * zXT T + 3)) (1 + invSucc (2 * zXT T + 1)))) with
  | isTrue hA =>
    have hσ2 : R.Le s.re (R.ofQ 1 + R.ofQ (invSucc (zXT T))) :=
      R.le_trans (rhiN s.re _) (R.le_trans (R.ofQ_le (Q.le_trans (Q.add_le_add hA (Q.le_refl _)) (qA _)))
        (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + invSucc (zXT T))) (e2 := .add (.const 1) (.const (invSucc (zXT T))))
          fun _ => Q.eqv_refl _)))
    exact R.le_trans (R.ofQ_le (qL' _ _ (zL_pos _))) (zero_free_explicit' (σ := s.re) (t := s.im) ht1 htT hσ1 hσ2 hs hS)
  | isFalse hB =>
    have hj : ZHalf (4 * zXT T + 3) s :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc (4 * zXT T + 3))))
        (e2 := .const (1 + invSucc (4 * zXT T + 3))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.ofQ_le (qB _ _ (Q.lt_of_not_le hB))) (rloN s.re _))
    have l := zeta_lower_mu hj
    have hk : 2 * (4 * zXT T + 3 + 2) + 2 - 1 = 8 * zXT T + 11 := by omega
    rw [hk] at l
    exact R.le_of_le_of_eqv l (norm_respects (zeta_eqv_zetaC hj hs hS (apart1 ht1)))

end Cx

end TDLean.Constructive

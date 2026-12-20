/-
  TDLean.Constructive.CxZFReg -- **W300b: the log⁹ zero-free region as a Newman region**.

  With `X = zX (zA T) = O(log⁹ T)` and the width `δ = 1/(4X+4) · δ_N(2)` (`Cx.zδ`):
  on `[1 − δ, 3] × [−T, T]` (`Cx.ZRg`), `G = 1 + (s−1)η = (s−1)ζ` is apart from `0` with the rate
  `1/(K+1)`, `K = wKr 2 + 16X + 23` (`Cx.zrg_apart`): for `|t| ≥ 1` from `|ζ| ≥ 1/(8X+12)`
  (`Cx.zeta_low_reg`) and `‖G‖² ≥ |G|² = |s−1|²|ζ|²`; for `|t| ≤ 2` from the fixed rectangle `Cx.wden_apart 2 2`.
  So the region is a `Cx.NReg` (`Cx.zReg`), and `Q = −ζ'/ζ − 1/(s−1)` is defined on it (`Cx.rQ`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFLow
import TDLean.Constructive.CxNewmanGlobal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Ring normalisation with `invSucc`. -/
macro "qrzf" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; try (push_cast; iring)))

/-- The width `δ = 1/(4X+4) · δ_N(2)`. -/
abbrev zδ (T : Nat) : Q := invSucc (4 * zXT T + 3) * nδ 2

theorem zδ_nonneg (T : Nat) : Q.Le 0 (zδ T) := Q.mul_nonneg (invSucc_nonneg _) (Q.le_trans (by decide)
  (Q.mul_nonneg (invSucc_nonneg _) (nearRho_nonneg _ _)))

theorem zδ_le_h (T : Nat) : Q.Le (zδ T) (invSucc (4 * zXT T + 3)) :=
  Q.le_trans (Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _) (Q.le_trans (by decide)
    (Q.mul_nonneg (invSucc_nonneg _) (nearRho_nonneg _ _))) (nδ_le_one 2))
    (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring))

theorem zδ_le_n (T : Nat) : Q.Le (zδ T) (nδ 2) :=
  Q.le_trans (Q.mul_le_mul (invSucc_nonneg _) (invSucc_le_one _) (Q.le_trans (by decide)
    (Q.mul_nonneg (invSucc_nonneg _) (nearRho_nonneg _ _))) (Q.le_refl _))
    (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring))

theorem zδ_le_eighth (T : Nat) : Q.Le (zδ T) (invSucc 7) := Q.le_trans (zδ_le_n T) (nδ_le_eighth 2)

/-- **The region** `[1 − δ, 3] × [−T, T]`. -/
abbrev ZRg (T : Nat) (s : Cx) : Prop :=
  (R.Le (R.ofQ (1 + -zδ T)) s.re ∧ R.Le s.re (R.ofQ (mq 3))) ∧ R.Le (R.abs s.im) (R.ofQ (mq T))

theorem zqneg_le {a b : Q} (h : Q.Le a b) : Q.Le (-b) (-a) := by
  unfold Q.Le at *; simp only [neg_num, neg_den]
  rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_le_neg h

theorem zrg_re_lo {T : Nat} {s : Cx} (h : ZRg T s) (q : Q) (hq : Q.Le q (1 + -invSucc 7)) : R.Le (R.ofQ q) s.re :=
  R.le_trans (R.ofQ_le (Q.le_trans hq (Q.add_le_add (Q.le_refl _) (zqneg_le (zδ_le_eighth T))))) h.1.1

theorem zrg_edom (T : Nat) {s : Cx} (h : ZRg T s) : EDom 1 (zS T) s := by
  have hre := zrg_re_lo h (invSucc 1) (by unfold Q.Le invSucc; decide)
  refine ⟨hre, ?_⟩
  have h0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg 1)) hre
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg h0)) h.1.2) h.2) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 3)) (.const (mq T))) (e2 := .const (mq (3 + T)))
    fun v => by qr2)) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by unfold zS; omega))))

theorem zrg_rhalf (T : Nat) {s : Cx} (h : ZRg T s) : RHalf 3 s :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc 3)))
    (e2 := .const (invSucc 1 + invSucc 3)) fun _ => Q.eqv_refl _))
    (zrg_re_lo h _ (by unfold Q.Le invSucc; decide))

theorem zrg_half (T : Nat) {s : Cx} (h : ZRg T s) : R.Le (R.ofQ (invSucc 1)) (norm s) :=
  R.le_trans (zrg_re_lo h (invSucc 1) (by unfold Q.Le invSucc; decide))
    (R.le_trans (R.le_abs_self' _) (abs_re_le s))

/-! ### `G` apart from `0` -/

theorem G_zetaC {S : Nat} {s : Cx} (hs : ZStrip 1 s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    Eqv ((s + -ofR (R.ofQ 1)) * zetaC 1 S s hs hS a) (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hs hS) :=
  eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ a) (eqv_refl _))

/-- `‖G‖ ≥ λ/2` from `|ζ| ≥ λ` and `|Im s| ≥ 1`. -/
theorem zG_low {s Z : Cx} {k : Nat} (him : R.Le (R.ofQ 1) (R.abs (s + -ofR (R.ofQ 1)).im))
    (hZ : R.Le (R.ofQ (invSucc k)) (norm Z)) :
    R.Le (R.ofQ (invSucc (2 * k + 1))) (norm ((s + -ofR (R.ofQ 1)) * Z)) := by
  have hq : (0 : Int) < (invSucc (2 * k + 1)).num := by show (0 : Int) < 1; decide
  refine R.le_of_sq_ge_q hq (norm_nonneg _) ?_
  have h1 : R.Le (R.ofQ (1 * 1)) ((s + -ofR (R.ofQ 1)).im * (s + -ofR (R.ofQ 1)).im) := sq_ge (by decide) him
  have h2 : R.Le (R.ofQ 1) (normSq (s + -ofR (R.ofQ 1))) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .const (1 * 1)) fun v => by qr2)) h1)
      (R.le_trans (R.le_of_eqv (RE.eqv [(s + -ofR (R.ofQ 1)).im * (s + -ofR (R.ofQ 1)).im]
        (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2))
        (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _)))
  have h3 : R.Le (R.ofQ (invSucc k) * R.ofQ (invSucc k)) (R.ofQ (mq 2) * normSq Z) :=
    R.le_trans (rmul_le2 hZ hZ (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _))) (norm_sq_le_two Z)
  have h4 : R.Le (R.ofQ (invSucc k) * R.ofQ (invSucc k)) (R.ofQ (mq 2) * (normSq (s + -ofR (R.ofQ 1)) * normSq Z)) :=
    R.le_trans h3 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans (R.le_of_eqv (RE.eqv [normSq Z]
      (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qr2)) (R.mul_le_mul_nonneg h2 (normSq_nonneg _))))
  have h5 := R.le_trans h4 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans
    (R.le_of_eqv (R.eqv_symm (normSq_mul _ _))) (normSq_le_sq _)))
  have hq2 : Q.Le (invSucc (2 * k + 1) * invSucc (2 * k + 1)) (invSucc 1 * (invSucc k * invSucc k)) := by
    unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast
    have hk : (0 : Int) ≤ k := Int.natCast_nonneg k
    generalize (k : Int) = x at *
    have h2 : 0 ≤ x * x := Int.mul_nonneg hk hk
    iring_nf; iring_nf at h2; omega
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1))))
    (e2 := .const (invSucc (2 * k + 1) * invSucc (2 * k + 1))) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hq2) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * (invSucc k * invSucc k)))
    (e2 := .mul (.const (invSucc 1)) (.mul (.const (invSucc k)) (.const (invSucc k)))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h5) (R.le_of_eqv ?_))
  exact RE.eqv [norm ((s + -ofR (R.ofQ 1)) * Z) * norm ((s + -ofR (R.ofQ 1)) * Z)]
    (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by qrzf

/-- The rate `K = wKr 2 + 16X + 23`. -/
abbrev zrK (T : Nat) : Nat := wKr 2 + 16 * zXT T + 23

theorem zrK_ge1 (T : Nat) : wKr 2 ≤ zrK T := Nat.le_trans (Nat.le_add_right (wKr 2) (16 * zXT T)) (Nat.le_add_right _ 23)

theorem zrK_ge2 (T : Nat) : 2 * (8 * zXT T + 11) + 1 ≤ zrK T :=
  Nat.le_trans (show 2 * (8 * zXT T + 11) + 1 ≤ 16 * zXT T + 23 by omega)
    (Nat.le_trans (Nat.le_add_left _ (wKr 2)) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm))

theorem im_hi_of_read {y : R} (h : Q.Le (Q.abs (y.seq 9)) ⟨3, 2, by decide⟩) : R.Le (R.abs y) (R.ofQ (mq 2)) := by
  have h1 : Q.Le (y.seq 9 + invSucc 9) (mq 2) := by
    unfold Q.Le Q.abs invSucc mq ofInt at *; simp only [add_num, add_den] at *; omega
  have h2 : Q.Le (-(y.seq 9 + -invSucc 9)) (mq 2) := by
    unfold Q.Le Q.abs invSucc mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den] at *; omega
  refine R.abs_le_of_both (R.le_trans (rhiN y 9) (R.ofQ_le h1)) ?_
  exact R.le_trans (R.neg_le_neg (rloN y 9)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const (y.seq 9 + -invSucc 9))) (e2 := .const (-(y.seq 9 + -invSucc 9))) fun _ => Q.eqv_refl _))
    (R.ofQ_le h2))

theorem im_lo_of_read {y : R} (h : ¬ Q.Le (Q.abs (y.seq 9)) ⟨3, 2, by decide⟩) : R.Le (R.ofQ 1) (R.abs y) := by
  cases (inferInstance : Decidable (Q.Le 0 (y.seq 9))) with
  | isTrue h0 =>
    have h1 : Q.Le 1 (y.seq 9 + -invSucc 9) := by
      unfold Q.Le Q.abs invSucc at *; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl] at *; omega
    exact R.le_trans (R.ofQ_le h1) (R.le_trans (rloN y 9) (R.le_abs_self' y))
  | isFalse h0 =>
    have h1 : Q.Le 1 (-(y.seq 9 + invSucc 9)) := by
      unfold Q.Le Q.abs invSucc at *; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl] at *; omega
    refine R.le_trans (R.ofQ_le h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(y.seq 9 + invSucc 9)))
      (e2 := .neg (.const (y.seq 9 + invSucc 9))) fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (rhiN y 9)) ?_))
    exact R.le_trans (R.le_abs_self' (-y)) (R.le_of_eqv (R.abs_neg_eqv y))

theorem shift_lo {d : Q} {x : R} (h : R.Le (R.ofQ (1 + -d)) x) : R.Le (R.ofQ (-d)) (x + -R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-d)) (e2 := .add (.const (1 + -d)) (.neg (.const 1)))
    fun v => by qrzf)) (R.add_le_add h (R.le_refl _))

/-- **`G` is apart from `0` on the region.** -/
theorem zrg_apart (T : Nat) (s : Cx) (h : ZRg T s) :
    R.Le (R.ofQ (invSucc (zrK T)))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 (zS T) s (zrg_edom T h).1 (zrg_edom T h).2)) := by
  cases (inferInstance : Decidable (Q.Le (Q.abs (s.im.seq 9)) ⟨3, 2, by decide⟩)) with
  | isTrue hr =>
    have hW : WRect 2 2 s := ⟨⟨shift_lo (R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl 1) (zqneg_le (zδ_le_n T)))) h.1.1),
      h.1.2⟩, im_hi_of_read hr⟩
    have w := wden_apart 2 2 s hW
    have e := eta_eqv (wrect_edom hW).1 (wrect_edom hW).2 (zrg_edom T h).1 (zrg_edom T h).2 (eqv_refl s)
    exact R.le_trans (R.ofQ_le (invSucc_anti (zrK_ge1 T))) (R.le_of_le_of_eqv w
      (norm_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e))))
  | isFalse hr =>
    have ht1 := im_lo_of_read hr
    have hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zXT T + 3))) s.re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const (invSucc (4 * zXT T + 3)))))
        (e2 := .const (1 + -invSucc (4 * zXT T + 3))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl 1) (zqneg_le (zδ_le_h T)))) h.1.1)
    have hz := zeta_low_reg T ht1 h.2 hσ1 (zrg_edom T h).1 (zrg_edom T h).2
    have him : R.Le (R.ofQ 1) (R.abs (s + -ofR (R.ofQ 1)).im) :=
      R.le_trans ht1 (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
        fun v => by qr2)))
    have g := zG_low him hz
    exact R.le_trans (R.ofQ_le (invSucc_anti (zrK_ge2 T))) (R.le_of_le_of_eqv g
      (norm_respects (G_zetaC _ _ _)))

/-- **The log⁹ region as a Newman region.** -/
def zReg (T : Nat) : NReg :=
  ⟨ZRg T, zS T, zrK T, fun _ h => zrg_edom T h, fun _ h => zrg_rhalf T h, fun _ h => zrg_half T h,
    fun s h => zrg_apart T s h⟩

end Cx

end TDLean.Constructive

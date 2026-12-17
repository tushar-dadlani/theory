/-
  TDLean.Constructive.CxZetaLine -- an explicit lower bound for `|ζ(1+it)|`.

  * Bounds away from the pole, on strip `∩` disk `∩ {‖s−1‖ ≥ 1/(k+1)}`: `‖η'‖ ≤ etaDB`
    (`Cx.etaD_norm_le`), `‖ζ‖ ≤ 2(k+1) + etaB` (`Cx.zetaC_norm_le`), `‖ζ'‖ ≤ (2(k+1))² + etaDB`
    (`Cx.zetaCD_norm_le`); the quadratic remainder of `ζ` (`Cx.zetaC_rem`) gives the
    **one-step Lipschitz bound** `‖ζ(s+h) − ζ(s)‖ ≤ L ‖h‖` (`Cx.zetaC_lip`), with no mean value
    theorem along a path.
  * **The lower bound** (`Cx.zeta_line_lower`): for `1/(m+1) ≤ |t| ≤ T`,
    `|ζ(1+it)| ≥ c(m, T) = L/(X+1)` with `X = 16 L⁴ (B+2)³ D` (`lineC`). If `|ζ(1+it)| ≤ L h`
    (`h = 1/(X+1)`), then `|ζ(1+h+it)| ≤ 2Lh` (`Cx.shift_bound`), and 3–4–1 with
    `|ζ(1+h)| ≤ 2(X+1) + B`, `|ζ(1+h+2it)| ≤ D` gives `1 ≤ X² h² < 1` (`Cx.contra341`) — a
    contradiction in rational arithmetic, turned into the positive bound by `R.le_of_le_imp`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZeta341
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `|z|² ≤ ‖z‖²` -/

theorem normSq_le_sq (z : Cx) : R.Le (normSq z) (norm z * norm z) := by
  have h := R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.im)
  refine R.le_of_eqv_of_le (R.add_respects (R.eqv_symm (abs_sq_eqv z.re))
    (R.eqv_symm (abs_sq_eqv z.im))) (R.le_trans (R.le_of_eqv_of_le (RE.eqv
      [R.abs z.re * R.abs z.re + R.abs z.im * R.abs z.im] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
      (R.add_le_add (R.le_refl _) (R.ofQ_mul_nonneg (show Q.Le 0 2 by unfold Q.Le; decide) h)))
      (R.le_of_eqv (RE.eqv [R.abs z.re, R.abs z.im]
        (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
          (.mul (.const 2) (.mul (.var 0) (.var 1))))
        (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
            Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
          iring)))

/-! ## Bounds away from the pole -/

/-- The bound `‖η'‖ ≤ K + K(2j+2) + 2`, `K = eKd`. -/
def etaDB (j S : Nat) : Nat := eKd j S + eKd j S * (2 * j + 1 + 1) + 2

theorem etaD_norm_le {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le (norm (etaD j S s hs hS)) (R.ofQ (mq (etaDB j S))) := by
  have e := etaD_spec hs hS 0 (dμ (eKd j S) (2 * j + 1) 0) (Nat.le_refl _)
  have t := R.le_trans (dclose (cD_bound hs hS) (Nat.zero_le (dμ (eKd j S) (2 * j + 1) 0)))
    (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow_le_one _ (R.ofQ_le (invSucc_nonneg _)) 0))
  have c0 : R.Le (norm (dsum (cD s) 0)) (R.ofQ (mq (eKd j S)) * R.ofQ 1) :=
    R.le_trans (cD_bound hs hS 0) (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow_le_one _
      (R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .const (invSucc (2 * j + 1))) (e2 := .add (.const 0) (.const (invSucc (2 * j + 1))))
        fun v => by simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
        (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _)))) 0))
  have hZ : R.Le (norm (dsum (cD s) (dμ (eKd j S) (2 * j + 1) 0)))
      (R.ofQ (mq (eKd j S)) * R.ofQ 1 + R.ofQ (mq (eKd j S * (2 * j + 1 + 1))) * R.ofQ 1) :=
    R.le_of_eqv_of_le (norm_respects (sub_back (dsum (cD s) 0)
      (dsum (cD s) (dμ (eKd j S) (2 * j + 1) 0)))) (R.le_trans (norm_add_le _ _) (R.add_le_add c0
        (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_sub_comm _ _) t))))
  generalize dsum (cD s) (dμ (eKd j S) (2 * j + 1) 0) = Sv at e hZ
  generalize etaD j S s hs hS = W at e ⊢
  refine R.le_of_eqv_of_le (norm_respects (sub_back Sv W)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hZ (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.mul (.const (mq (eKd j S))) (.const 1))
    (.mul (.const (mq (eKd j S * (2 * j + 1 + 1)))) (.const 1))) (.const (invSucc 0 + invSucc 0)))
    (e2 := .const (mq (etaDB j S))) fun v => by
      simp only [RE.ev]; unfold etaDB; generalize eKd j S = B
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      first | iring | (push_cast; iring)

/-- `‖ζ‖ ≤ 2(k+1) + etaB` away from the pole. -/
theorem zetaC_norm_le {j S k : Nat} {s : Cx} (hs : CDom j S k s) :
    R.Le (norm (zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩)) (R.ofQ (mq (2 * (k + 1) + etaB j S))) :=
  R.le_trans (norm_add_le _ _) (RE.le_mq_sum (norm_inv_le _ _) (eta_norm_le hs.1.1 hs.1.2))

/-- `‖ζ'‖ ≤ (2(k+1))² + etaDB` away from the pole. -/
theorem zetaCD_norm_le {j S k : Nat} {s : Cx} (hs : CDom j S k s) :
    R.Le (norm (zetaCD j S k s hs)) (R.ofQ (mq (2 * (k + 1) * (2 * (k + 1)) + etaDB j S))) := by
  have hI := norm_inv_le _ (⟨k, hs.2⟩ : Apart0 _)
  have hI0 := norm_nonneg (pinv k s hs.2)
  exact R.le_trans (norm_add_le _ _) (RE.le_mq_sum (R.le_of_eqv_of_le (norm_neg _)
    (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hI hI0) (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) hI) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (2 * (k + 1)))) (.const (mq (2 * (k + 1)))))
        (e2 := .const (mq (2 * (k + 1) * (2 * (k + 1))))) fun v => by
          simp only [RE.ev]; exact mq_mul _ _))))))
    (etaD_norm_le hs.1.1 hs.1.2))

/-- **The remainder of `ζ`** away from the pole: `≤ zpC ‖h‖²` for `‖h‖ ≤ 1/(4j+4)`. -/
theorem zetaC_rem {j S k : Nat} {s h : Cx} (hs : CDom j S k s) (hsh : CDom j S k (s + h))
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (norm (zetaC j S (s + h) hsh.1.1 hsh.1.2 ⟨k, hsh.2⟩
      + -zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩ +
      -(zetaCD j S k s hs * h))) (R.ofQ (mq (zpC j S k)) * (norm h * norm h)) := by
  have r1 := inv_rem hs.2 hsh.2
  have r2 := eta_rem hs.1.1 hs.1.2 hsh.1.1 hsh.1.2 hh
  refine R.le_of_eqv_of_le (norm_respects (sum_id_alg _ _ _ _ _ _ _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add r1 r2) (R.le_of_eqv ?_)))
  generalize norm h * norm h = H
  exact RE.eqv [H] (e1 := .add (.mul (.const (mq (pC k))) (.var 0))
    (.mul (.const (mq (eC j S))) (.var 0))) (e2 := .mul (.const (mq (zpC j S k))) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold zpC; generalize pC k = A; generalize eC j S = B
      generalize v 0 = x
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)

/-- The Lipschitz constant `(2(k+1))² + etaDB + zpC`. -/
def zLip (j S k : Nat) : Nat := 2 * (k + 1) * (2 * (k + 1)) + etaDB j S + zpC j S k

theorem lip_alg (F1 F0 G h : Cx) : Eqv (F1 + -F0) ((F1 + -F0 + -(G * h)) + G * h) :=
  ⟨RE.eqv [F1.re, F0.re, (G * h).re] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
        (.var 2)) fun v => by qring,
    RE.eqv [F1.im, F0.im, (G * h).im] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
        (.var 2)) fun v => by qring⟩

/-- **One-step Lipschitz bound**: `‖ζ(s+h) − ζ(s)‖ ≤ zLip ‖h‖` away from the pole,
  `‖h‖ ≤ 1/(4j+4)`. -/
theorem zetaC_lip {j S k : Nat} {s h : Cx} (hs : CDom j S k s) (hsh : CDom j S k (s + h))
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (norm (zetaC j S (s + h) hsh.1.1 hsh.1.2 ⟨k, hsh.2⟩
      + -zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩))
      (R.ofQ (mq (zLip j S k)) * norm h) := by
  have hh0 := norm_nonneg h
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one _))
  refine R.le_of_eqv_of_le (norm_respects (lip_alg _ _ (zetaCD j S k s hs) h)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (zetaC_rem hs hsh hh) (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_nonneg (zetaCD_norm_le hs) hh0))) ?_))
  have hsq : R.Le (norm h * norm h) (R.ofQ 1 * norm h) := R.mul_le_mul_nonneg hh1 hh0
  refine R.le_trans (R.add_le_add (R.mul_le_mul_ofQ (ofInt_nonneg _) hsq) (R.le_refl _)) ?_
  generalize norm h = η
  exact R.le_of_eqv (RE.eqv [η] (e1 := .add (.mul (.const (mq (zpC j S k))) (.mul (.const 1)
    (.var 0))) (.mul (.const (mq (2 * (k + 1) * (2 * (k + 1)) + etaDB j S))) (.var 0)))
    (e2 := .mul (.const (mq (zLip j S k))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold zLip; generalize zpC j S k = A; generalize etaDB j S = B
      generalize v 0 = x
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))

/-! ## The contradiction, in rational arithmetic -/

/-- The constant `X = 16 L⁴ c₁³ D`, `c₁ = B + 2`; `h = 1/(X+1)`. -/
def lX (B L D : Nat) : Nat := 16 * L ^ 4 * (B + 2) ^ 3 * D

theorem lX_sq (B L D : Nat) :
    lX B L D * lX B L D = (B + 2) ^ 6 * 2 ^ 8 * L ^ 8 * D ^ 2 := by unfold lX; iring

theorem A_le (B L D : Nat) : 2 * (lX B L D + 1) + B ≤ (B + 2) * (lX B L D + 1) := by
  have h1 : B ≤ B * (lX B L D + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : (B + 2) * (lX B L D + 1) = B * (lX B L D + 1) + 2 * (lX B L D + 1) := by iring
  omega

/-- The rational heart: `(c₁K)⁶ (2Lh)⁸ D² = X² h²` with `K h = 1`. -/
theorem U_eqv (B L D : Nat) :
    R.Eqv (R.pw (R.ofQ (mq ((B + 2) * (lX B L D + 1))) * R.ofQ (mq ((B + 2) * (lX B L D + 1)))) 3 *
        R.pw (R.ofQ (mq (2 * L) * invSucc (lX B L D)) * R.ofQ (mq (2 * L) * invSucc (lX B L D))) 4 *
        (R.ofQ (mq D) * R.ofQ (mq D)))
      (R.ofQ (mq (lX B L D * lX B L D) * (invSucc (lX B L D) * invSucc (lX B L D)))) := by
  rw [lX_sq]
  generalize lX B L D = X
  exact RE.eqv [] (e1 := .mul (.mul (RE.pw (.mul (.const (mq ((B + 2) * (X + 1))))
      (.const (mq ((B + 2) * (X + 1))))) 3) (RE.pw (.mul (.const (mq (2 * L) * invSucc X))
        (.const (mq (2 * L) * invSucc X))) 4)) (.mul (.const (mq D)) (.const (mq D))))
    (e2 := .const (mq ((B + 2) ^ 6 * 2 ^ 8 * L ^ 8 * D ^ 2) * (invSucc X * invSucc X)))
    fun v => by
      simp only [RE.pw, RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      iring

/-- **The contradiction**: `|ζ(σ)|² ≤ A²`, `|ζ(σ+it)|² ≤ (2Lh)²`, `|ζ(σ+2it)|² ≤ D²` are
  incompatible with 3–4–1 for `h = 1/(X+1)`. -/
theorem contra341 {B L D X : Nat} (hXd : X = lX B L D) {N0 N1 N2 : R} (h0 : R.Le (R.ofQ 0) N0)
    (h1 : R.Le (R.ofQ 0) N1) (h2 : R.Le (R.ofQ 0) N2)
    (b0 : R.Le N0 (R.ofQ (mq (2 * (X + 1) + B)) * R.ofQ (mq (2 * (X + 1) + B))))
    (b1 : R.Le N1 (R.ofQ (mq (2 * L) * invSucc X) * R.ofQ (mq (2 * L) * invSucc X)))
    (b2 : R.Le N2 (R.ofQ (mq D) * R.ofQ (mq D)))
    (h341 : R.Le (R.ofQ 1) (R.pw N0 3 * R.pw N1 4 * N2)) : False := by
  subst hXd
  have hA := R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (A_le B L D)))
  have hA0 := R.ofQ_le (ofInt_nonneg (2 * (lX B L D + 1) + B))
  have b0' := R.le_trans b0 (R.le_trans (R.mul_le_mul_nonneg hA hA0) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) hA))
  have hU := R.le_trans h341 (R.le_of_le_of_eqv (mul3_le (R.pw_nonneg h0 3) (R.pw_nonneg h1 4) h2
    (R.pw_le_pw h0 b0' 3) (R.pw_le_pw h1 b1 4) b2) (U_eqv B L D))
  have hq := R.ofQ_le_reflect hU
  generalize lX B L D = X at hq
  unfold Q.Le at hq
  simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl] at hq
  push_cast at hq
  iring_nf at hq
  omega

/-! ## The lower bound on `Re s = 1` -/

/-- The constants: disk `S = 2T + 2`, `B = etaB`, `L = zLip`, `D = 2(m+1) + B`, `X`. -/
def lineS (T : Nat) : Nat := 2 * T + 2
def lineB (T : Nat) : Nat := etaB 0 (lineS T)
def lineL (m T : Nat) : Nat := zLip 0 (lineS T) m
def lineD (m T : Nat) : Nat := 2 * (m + 1) + lineB T
def lineX (m T : Nat) : Nat := lX (lineB T) (lineL m T) (lineD m T)

/-- **The explicit constant** `c(m, T) = L/(X+1)`. -/
def lineC (m T : Nat) : Q := mq (lineL m T) * invSucc (lineX m T)

theorem one_le_two_q : Q.Le (invSucc 0) 1 := by unfold Q.Le; decide

theorem abs_add_self_ge (t : R) : R.Le (R.abs t) (R.abs (t + t)) :=
  R.le_of_eqv_of_le (RE.eqv [R.abs t] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.abs_nonneg t)) (R.eqv_symm (R.eqv_trans
      (R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const 2) (.var 0))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
            Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring))
      (R.eqv_trans (R.abs_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.abs_of_nonneg
        (R.ofQ_le (by unfold Q.Le; decide))) (R.eqv_refl _)) (RE.eqv [R.abs t]
          (e1 := .mul (.const 2) (.var 0)) (e2 := .add (.var 0) (.var 0)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
              Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
            iring))))))

theorem abs_sub_zero (t : R) : R.Eqv (R.abs (t + -R.ofQ 0)) (R.abs t) :=
  R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)

theorem pdom_of_im {k : Nat} {z : Cx} (h : R.Le (R.ofQ (invSucc k)) (R.abs z.im)) : PDom k z :=
  R.le_trans (R.le_of_le_of_eqv h (R.eqv_symm (abs_sub_zero z.im)))
    (abs_im_le (z + -ofR (R.ofQ 1)))

theorem norm_mk_le {a b : R} {A Bn : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A)))
    (hb : R.Le (R.abs b) (R.ofQ (mq Bn))) : R.Le (norm (⟨a, b⟩ : Cx)) (R.ofQ (mq (A + Bn))) :=
  RE.le_mq_sum ha hb

theorem abs_one_le : R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq 1)) := R.abs_ofQ_le (by
  unfold Q.Le; simp only [Q.abs, mq, ofInt, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; decide)

theorem abs_sigma_le {h : Q} (h0 : Q.Le 0 h) (h1 : Q.Le h 1) :
    R.Le (R.abs (R.ofQ 1 + R.ofQ h)) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.add_nonneg' (R.ofQ_le (by unfold Q.Le; decide))
    (R.ofQ_le h0))) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.ofQ_le h1)) (RE.eqv []
      (e1 := .add (.const 1) (.const 1)) (e2 := .const (mq 2)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide))

theorem line_s {m T : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) : CDom 0 (lineS T) m ⟨R.ofQ 1, t⟩ :=
  ⟨⟨R.ofQ_le one_le_two_q, R.le_mq_up (norm_mk_le abs_one_le hT) (by unfold lineS; omega)⟩,
    pdom_of_im hm⟩

/-- **`ζ(1+it)`**, for `1/(m+1) ≤ |t| ≤ T`. -/
def zetaLine {m T : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) : Cx :=
  zetaC 0 (lineS T) ⟨R.ofQ 1, t⟩ (line_s hm hT).1.1 (line_s hm hT).1.2 ⟨m, (line_s hm hT).2⟩

theorem add_sub_cancel'' (a b : Cx) : Eqv a ((a + -b) + b) :=
  ⟨RE.eqv [a.re, b.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      fun v => by qring,
    RE.eqv [a.im, b.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      fun v => by qring⟩

theorem normSq_le_of_norm {z : Cx} {q : Q} (h : R.Le (norm z) (R.ofQ q)) :
    R.Le (normSq z) (R.ofQ q * R.ofQ q) :=
  R.le_trans (normSq_le_sq z) (R.sq_le (norm_nonneg z) h)

theorem lineX_ge (m T : Nat) : 3 ≤ lineX m T := by
  have hL : 1 ≤ lineL m T := by
    unfold lineL zLip
    have : 1 ≤ 2 * (m + 1) * (2 * (m + 1)) := Nat.mul_pos (by omega) (by omega)
    omega
  have hp : 1 ≤ lineL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hL) (Nat.pow_pos (by omega)))
      (by unfold lineD; omega)
  unfold lineX lX
  have e : 16 * lineL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T =
    16 * (lineL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T) := by iring
  omega

theorem t_add_zero (t : R) : R.Eqv t (t + R.ofQ 0) :=
  RE.eqv [t] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring

theorem sigma_ge_one {h : Q} (h0 : Q.Le 0 h) : R.Le (R.ofQ (invSucc 0)) (R.ofQ 1 + R.ofQ h) :=
  R.le_trans (R.ofQ_le one_le_two_q) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.le_refl _) (R.ofQ_le h0)))

theorem W_sigma (T X : Nat) :
    CDom 0 (lineS T) X ⟨R.ofQ 1 + R.ofQ (invSucc X), R.ofQ 0⟩ :=
  ⟨⟨sigma_ge_one (invSucc_nonneg X), R.le_mq_up (norm_mk_le (abs_sigma_le (invSucc_nonneg X)
    (invSucc_le_one X)) (R.abs_zero_le 0)) (by unfold lineS; omega)⟩,
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc X))
      (e2 := .add (.add (.const 1) (.const (invSucc X))) (.neg (.const 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)
      (R.le_abs_self' (R.ofQ 1 + R.ofQ (invSucc X) + -R.ofQ 1)))
      (abs_re_le ((⟨R.ofQ 1 + R.ofQ (invSucc X), R.ofQ 0⟩ : Cx) + -ofR (R.ofQ 1)))⟩

theorem W_two {m T X : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) :
    CDom 0 (lineS T) m ⟨R.ofQ 1 + R.ofQ (invSucc X), t + t⟩ :=
  ⟨⟨sigma_ge_one (invSucc_nonneg X), R.le_mq_up (norm_mk_le (abs_sigma_le (invSucc_nonneg X)
    (invSucc_le_one X)) (R.le_trans (R.abs_add_le _ _) (RE.le_mq_sum hT hT)))
      (by unfold lineS; omega)⟩, pdom_of_im (R.le_trans hm (abs_add_self_ge t))⟩

theorem W_shift {m T X : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) :
    CDom 0 (lineS T) m (⟨R.ofQ 1, t⟩ + ofR (R.ofQ (invSucc X))) :=
  ⟨⟨sigma_ge_one (invSucc_nonneg X), R.le_mq_up (norm_mk_le (abs_sigma_le (invSucc_nonneg X)
    (invSucc_le_one X)) (R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (t_add_zero t))) hT))
      (by unfold lineS; omega)⟩,
    pdom_of_im (R.le_of_le_of_eqv hm (R.abs_respects (t_add_zero t)))⟩

/-- `|ζ(1+h+it)| ≤ L h + |ζ(1+it)|`, as a bound on `ζ(σ+it)` from the series side. -/
theorem shift_bound {m T X : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) (hX3 : 3 ≤ X)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc X)) (R.ofQ 1 + R.ofQ (invSucc X))) :
    R.Le (norm (zeta X ⟨R.ofQ 1 + R.ofQ (invSucc X), t⟩ hσ))
      (R.ofQ (mq (lineL m T)) * R.ofQ (invSucc X) + norm (zetaLine hm hT)) := by
  have W1 := line_s hm hT
  have W2 := W_shift (X := X) hm hT
  have hhc : R.Le (norm (ofR (R.ofQ (invSucc X)))) (R.ofQ (invSucc X)) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg X))))
  have lip := zetaC_lip W1 W2 (R.le_trans hhc (R.ofQ_le (invSucc_anti hX3)))
  have e1 : Eqv (zeta X ⟨R.ofQ 1 + R.ofQ (invSucc X), t⟩ hσ)
      (zetaC 0 (lineS T) ((⟨R.ofQ 1, t⟩ : Cx) + ofR (R.ofQ (invSucc X))) W2.1.1 W2.1.2
        ⟨m, W2.2⟩) :=
    eqv_trans (zeta_eqv (s := ⟨R.ofQ 1 + R.ofQ (invSucc X), t⟩)
      (s' := (⟨R.ofQ 1, t⟩ : Cx) + ofR (R.ofQ (invSucc X))) hσ hσ
      (show Eqv (⟨R.ofQ 1 + R.ofQ (invSucc X), t⟩ : Cx) ((⟨R.ofQ 1, t⟩ : Cx) +
        ofR (R.ofQ (invSucc X))) from ⟨R.eqv_refl _, t_add_zero t⟩))
      (zeta_eqv_zetaC (s := (⟨R.ofQ 1, t⟩ : Cx) + ofR (R.ofQ (invSucc X))) hσ W2.1.1 W2.1.2
        ⟨m, W2.2⟩)
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans e1 (add_sub_cancel'' _
    (zetaC 0 (lineS T) ⟨R.ofQ 1, t⟩ W1.1.1 W1.1.2 ⟨m, W1.2⟩)))) (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_trans lip (R.mul_le_mul_ofQ (ofInt_nonneg _) hhc)) (R.le_refl _)))

/-- The core: `|ζ(1+it)| ≤ L/(X+1)` contradicts 3–4–1. -/
theorem line_core {m T X : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) (hX3 : 3 ≤ X)
    (hXd : X = lX (lineB T) (lineL m T) (lineD m T))
    (hx : R.Le (norm (zetaLine hm hT)) (R.ofQ (mq (lineL m T) * invSucc X))) : False := by
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc X)) (R.ofQ 1 + R.ofQ (invSucc X)) := R.le_refl _
  have W3 := W_sigma T X
  have W4 := W_two (X := X) hm hT
  have b0 := normSq_le_of_norm (R.le_of_eqv_of_le (norm_respects (zeta_eqv_zetaC hσ W3.1.1 W3.1.2
    ⟨X, W3.2⟩)) (zetaC_norm_le W3))
  have b2 := normSq_le_of_norm (R.le_of_eqv_of_le (norm_respects (zeta_eqv_zetaC hσ W4.1.1 W4.1.2
    ⟨m, W4.2⟩)) (zetaC_norm_le W4))
  have n1 := R.le_trans (shift_bound hm hT hX3 hσ) (R.le_trans (R.add_le_add (R.le_refl _) hx)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq (lineL m T))) (.const (invSucc X)))
      (.const (mq (lineL m T) * invSucc X)))
      (e2 := .const (mq (2 * lineL m T) * invSucc X)) fun v => by
        simp only [RE.ev]; generalize lineL m T = L; generalize invSucc X = I
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring))))
  exact contra341 (B := lineB T) (L := lineL m T) (D := lineD m T) hXd (normSq_nonneg _)
    (normSq_nonneg _) (normSq_nonneg _) b0 (normSq_le_of_norm n1) b2 (zeta_341 hσ t)

/-- **An explicit lower bound on `Re s = 1`**: for `1/(m+1) ≤ |t| ≤ T`,
  `|ζ(1+it)| ≥ c(m, T) = L/(X+1) > 0` (in the norm `|re| + |im|`), with
  `L = zLip`, `X = 16 L⁴ (B+2)³ D` explicit. -/
theorem zeta_line_lower {m T : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) :
    R.Le (R.ofQ (lineC m T)) (norm (zetaLine hm hT)) :=
  R.le_of_le_imp fun hx => (line_core hm hT (lineX_ge m T) rfl hx).elim

end Cx

end TDLean.Constructive

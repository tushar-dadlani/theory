/-
  TDLean.PureReal.CZetaLineEP308 -- **H384: one-step Lipschitz bound, with no axioms at all** (the parts of `TDLean.Constructive.CxZetaLine` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWaveW484.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZeta341308
import TDLean.PureReal.CZetaLine308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem R.le_mq_upB {z : R} {a b : Nat} (h : R.Le z (R.ofQ (qn a))) (hab : a ≤ b) : R.Le z (R.ofQ (qn b)) :=
  R.le_trans h (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hab)))

/-! ## `|z|² ≤ ‖z‖²` -/

/-! ## Bounds away from the pole -/

/-! ## The contradiction, in rational arithmetic -/

/-- The constant `X = 16 L⁴ c₁³ D`, `c₁ = B + 2`; `h = 1/(X+1)`. -/
def lX (B L D : Nat) : Nat := 16 * L ^ 4 * (B + 2) ^ 3 * D

theorem A_le (B L D : Nat) : 2 * (lX B L D + 1) + B ≤ (B + 2) * (lX B L D + 1) := by
  have h1 : B ≤ B * (lX B L D + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : (B + 2) * (lX B L D + 1) = 2 * (lX B L D + 1) + B * (lX B L D + 1) := by nring
  rw [h2]; exact Nat.add_le_add_left h1 _

theorem cl_U6 {a b : Q} (h : Q.Eqv a b) (r : Q) :
    Q.Eqv (a * a * a * a * a * a * r) (b * b * b * b * b * b * r) :=
  Q.mul_respects (Q.mul_respects (Q.mul_respects (Q.mul_respects (Q.mul_respects (Q.mul_respects h h) h) h) h) h)
    (Q.eqv_refl' r)

theorem cl_U' {A i b : Q} (h1 : Q.Eqv (A * i) b) (c d : Q) :
    Q.Eqv ((((1 * (A * A)) * (A * A)) * (A * A)) * (((((1 * ((c * i) * (c * i))) * ((c * i) * (c * i))) *
        ((c * i) * (c * i))) * ((c * i) * (c * i)))) * (d * d))
      (b * b * b * b * b * b * (c * c * c * c * c * c * c * c * (i * i) * (d * d))) :=
  Q.eqv_trans' (show Q.Eqv _ ((A * i) * (A * i) * (A * i) * (A * i) * (A * i) * (A * i) *
    (c * c * c * c * c * c * c * c * (i * i) * (d * d))) by pring) (cl_U6 h1 _)

/-- The rational heart: `(c₁K)⁶ (2Lh)⁸ D² = X² h²` with `K h = 1`. -/
theorem lX_fac (B L D : Nat) : lX B L D = (2 * L) * (2 * L) * (2 * L) * (2 * L) * ((B + 2) * (B + 2) * (B + 2)) * D := by
  have h : ∀ c L D : Nat, 16 * L ^ 4 * c ^ 3 * D = (2 * L) * (2 * L) * (2 * L) * (2 * L) * (c * c * c) * D :=
    fun c L D => by nring
  exact h (B + 2) L D

theorem qn_prod6 (a1 a2 a3 a4 a5 a6 : Nat) :
    Q.Eqv (qn (a1 * a2 * a3 * a4 * a5 * a6)) (qn a1 * qn a2 * qn a3 * qn a4 * qn a5 * qn a6) := by pring

theorem cl_t2 (b c d i : Q) :
    Q.Eqv (b * b * b * b * b * b * (c * c * c * c * c * c * c * c * (i * i) * (d * d)))
      ((c * c * c * c * (b * b * b) * d) * (c * c * c * c * (b * b * b) * d) * (i * i)) := by pring

theorem cl_t3 (b : Nat) : Q.Eqv (qn (b * b * b)) (qn b * qn b * qn b) := by pring

/-- The rational heart: `(c₁K)⁶ (2Lh)⁸ D² = X² h²` with `K h = 1`. -/
theorem U_eqv (B L D : Nat) :
    R.Eqv (R.pw (R.ofQ (qn ((B + 2) * (lX B L D + 1))) * R.ofQ (qn ((B + 2) * (lX B L D + 1)))) 3 *
        R.pw (R.ofQ (qn (2 * L) * invSucc (lX B L D)) * R.ofQ (qn (2 * L) * invSucc (lX B L D))) 4 *
        (R.ofQ (qn D) * R.ofQ (qn D)))
      (R.ofQ (qn (lX B L D * lX B L D) * (invSucc (lX B L D) * invSucc (lX B L D)))) := by
  have h1 : Q.Eqv (qn ((B + 2) * (lX B L D + 1)) * invSucc (lX B L D)) (qn (B + 2)) := by
    generalize lX B L D = X; pring
  have hX : Q.Eqv (qn (2 * L) * qn (2 * L) * qn (2 * L) * qn (2 * L) * (qn (B + 2) * qn (B + 2) * qn (B + 2)) * qn D)
      (qn (lX B L D)) := by
    rw [lX_fac B L D]
    refine Q.eqv_symm' (Q.eqv_trans' (qn_prod6 _ _ _ _ _ _) ?_)
    exact Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) (cl_t3 (B + 2))) (Q.eqv_refl' _)
  have t4 : Q.Eqv (qn (lX B L D) * qn (lX B L D) * (invSucc (lX B L D) * invSucc (lX B L D)))
      (qn (lX B L D * lX B L D) * (invSucc (lX B L D) * invSucc (lX B L D))) :=
    Q.mul_respects (Q.qn_mul _ _) (Q.eqv_refl' _)
  have chain := Q.eqv_trans' (cl_U' h1 (qn (2 * L)) (qn D)) (Q.eqv_trans' (cl_t2 _ _ _ _)
    (Q.eqv_trans' (Q.mul_respects (Q.mul_respects hX hX) (Q.eqv_refl' _)) t4))
  exact RE.eqv [] (e1 := .mul (.mul (RE.pw (.mul (.const (qn ((B + 2) * (lX B L D + 1))))
      (.const (qn ((B + 2) * (lX B L D + 1))))) 3) (RE.pw (.mul (.const (qn (2 * L) * invSucc (lX B L D)))
        (.const (qn (2 * L) * invSucc (lX B L D)))) 4)) (.mul (.const (qn D)) (.const (qn D))))
    (e2 := .const (qn (lX B L D * lX B L D) * (invSucc (lX B L D) * invSucc (lX B L D)))) fun _ => chain

theorem cl_contra (X : Nat) (hq : Q.Le 1 (qn (X * X) * (invSucc X * invSucc X))) : False := by
  have e1 : Q.Eqv (qn (X * X) * (invSucc X * invSucc X) + qn (X + X + 1) * (invSucc X * invSucc X)) 1 := by pring
  have e2 : Q.Eqv (qn (X + X + 1) * (invSucc X * invSucc X))
      (invSucc (X * X + X + X) + qn (X + X) * (invSucc X * invSucc X)) := by pring
  have hE : Q.Le (invSucc (X * X + X + X)) (qn (X + X + 1) * (invSucc X * invSucc X)) :=
    Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg _)
      (Q.mul_nonneg (Q.invSucc_nonneg X) (Q.invSucc_nonneg X)))) (Q.le_of_eqv (Q.eqv_symm' e2))
  have h3 : Q.Le (1 + invSucc (X * X + X + X)) 1 :=
    Q.le_trans (Q.add_le_add (Q.le_refl 1) hE) (Q.le_trans (Q.add_le_add hq (Q.le_refl _)) (Q.le_of_eqv e1))
  have h4 : Q.Le (invSucc (X * X + X + X)) 0 :=
    Q.le_of_eqv_of_le (show Q.Eqv ((1 + invSucc (X * X + X + X)) + -1) (invSucc (X * X + X + X)) by pring)
      (Q.le_of_le_of_eqv (Q.add_le_add h3 (Q.le_refl (-1))) (show Q.Eqv (1 + -1) 0 by pring))
  exact Q.not_lt_of_le h4 (Q.invSucc_pos _)

/-- **The contradiction**: `|ζ(σ)|² ≤ A²`, `|ζ(σ+it)|² ≤ (2Lh)²`, `|ζ(σ+2it)|² ≤ D²` are
  incompatible with 3–4–1 for `h = 1/(X+1)`. -/
theorem contra341 {B L D X : Nat} (hXd : X = lX B L D) {N0 N1 N2 : R} (h0 : R.Le (R.ofQ 0) N0)
    (h1 : R.Le (R.ofQ 0) N1) (h2 : R.Le (R.ofQ 0) N2)
    (b0 : R.Le N0 (R.ofQ (qn (2 * (X + 1) + B)) * R.ofQ (qn (2 * (X + 1) + B))))
    (b1 : R.Le N1 (R.ofQ (qn (2 * L) * invSucc X) * R.ofQ (qn (2 * L) * invSucc X)))
    (b2 : R.Le N2 (R.ofQ (qn D) * R.ofQ (qn D)))
    (h341 : R.Le (R.ofQ 1) (R.pw N0 3 * R.pw N1 4 * N2)) : False := by
  subst hXd
  have hA := R.ofQ_le (mq_le_of (A_le B L D))
  have hA0 := R.ofQ_le (Q.ofNat_nonneg (2 * (lX B L D + 1) + B))
  have b0' := R.le_trans b0 (R.le_trans (R.mul_le_mul_right_r hA hA0) (R.mul_le_mul_left
    (R.ofQ_le (Q.ofNat_nonneg _)) hA))
  have hU := R.le_trans h341 (R.le_of_le_of_eqv (mul3_le (R.pw_nonneg h0 3) (R.pw_nonneg h1 4) h2
    (R.pw_le_pw h0 b0' 3) (R.pw_le_pw h1 b1 4) b2) (U_eqv B L D))
  exact cl_contra (lX B L D) (R.le_of_ofQ_le hU)

/-! ## The lower bound on `Re s = 1` -/

/-- The constants: disk `S = 2T + 2`, `B = etaB`, `L = zLip`, `D = 2(m+1) + B`, `X`. -/
def lineS (T : Nat) : Nat := 2 * T + 2
def lineB (T : Nat) : Nat := etaB 0 (lineS T)
def lineLL (m T : Nat) : Nat := zLip 0 (lineS T) m
def lineD (m T : Nat) : Nat := 2 * (m + 1) + lineB T
def lineX (m T : Nat) : Nat := lX (lineB T) (lineLL m T) (lineD m T)

/-- **The explicit constant** `c(m, T) = L/(X+1)`. -/
def lineC (m T : Nat) : Q := qn (lineLL m T) * invSucc (lineX m T)

theorem one_le_two_q : Q.Le (invSucc 0) 1 := by unfold Q.Le; decide

theorem abs_add_self_ge (t : R) : R.Le (R.abs t) (R.abs (t + t)) :=
  R.le_of_eqv_of_le (RE.eqvQ [R.abs t] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel))
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.abs_nonneg t)) (R.eqv_symm (R.eqv_trans
      (R.abs_respects (RE.eqvQ [t] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const 2) (.var 0))
        (by decide +kernel)))
      (R.eqv_trans (R.abs_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.abs_of_nonneg'
        (R.ofQ_le (by decide))) (R.eqv_refl _)) (RE.eqvQ [R.abs t]
          (e1 := .mul (.const 2) (.var 0)) (e2 := .add (.var 0) (.var 0)) (by decide +kernel)))))))

theorem abs_sub_zero (t : R) : R.Eqv (R.abs (t + -R.ofQ 0)) (R.abs t) :=
  R.abs_respects (RE.eqvQ [t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel))

theorem pdom_of_im {k : Nat} {z : C} (h : R.Le (R.ofQ (invSucc k)) (R.abs z.im)) : PDom k z :=
  R.le_trans (R.le_of_le_of_eqv h (R.eqv_symm (abs_sub_zero z.im)))
    (abs_im_le (z + -ofR (R.ofQ 1)))

theorem norm_mk_le {a b : R} {A Bn : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A)))
    (hb : R.Le (R.abs b) (R.ofQ (qn Bn))) : R.Le (n1 (⟨a, b⟩ : C)) (R.ofQ (qn (A + Bn))) :=
  RE.le_mq_sum ha hb

theorem abs_one_le : R.Le (R.abs (R.ofQ 1)) (R.ofQ (qn 1)) := R.abs_ofQ_le (by decide)

theorem czetal_re6  :
    Q.Eqv ((1) + (1)) (qn 2) := by pring

theorem abs_sigma_le {h : Q} (h0 : Q.Le 0 h) (h1 : Q.Le h 1) :
    R.Le (R.abs (R.ofQ 1 + R.ofQ h)) (R.ofQ (qn 2)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg' (R.add_nonneg' (R.ofQ_le (by decide))
    (R.ofQ_le h0))) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.ofQ_le h1)) (RE.eqv []
      (e1 := .add (.const 1) (.const 1)) (e2 := .const (qn 2)) fun v => czetal_re6 ))

theorem ls1 (T : Nat) : 1 + T ≤ lineS T :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 T)) (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left T T)
    (Nat.le_trans (Nat.le_of_eq (Nat.two_mul T).symm) (Nat.le_succ _))))

theorem line_s {m T : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T))) : CDom 0 (lineS T) m ⟨R.ofQ 1, t⟩ :=
  ⟨⟨R.ofQ_le one_le_two_q, R.le_mq_upB (norm_mk_le abs_one_le hT) (ls1 T)⟩,
    pdom_of_im hm⟩

/-- **`ζ(1+it)`**, for `1/(m+1) ≤ |t| ≤ T`. -/
def zetaLine {m T : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T))) : C :=
  zetaC 0 (lineS T) ⟨R.ofQ 1, t⟩ (line_s hm hT).1.1 (line_s hm hT).1.2 ⟨m, (line_s hm hT).2⟩

theorem add_sub_cancel'' (a b : C) : Eqv a ((a + -b) + b) :=
  ⟨RE.eqvQ [a.re, b.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (by decide +kernel),
    RE.eqvQ [a.im, b.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (by decide +kernel)⟩

theorem zetaC_norm_le {j S k : Nat} {s : C} (hs : CDom j S k s) :
    R.Le (n1 (zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩)) (R.ofQ (qn (2 * (k + 1) + etaB j S))) := zetaC_n1_le hs

theorem normSq_le_of_norm {z : C} {q : Q} (h : R.Le (n1 z) (R.ofQ q)) :
    R.Le (normSq z) (R.ofQ q * R.ofQ q) :=
  R.le_trans (normSq_le_sq z) (R.sq_le (n1_nonneg z) h)

theorem lineX_ge (m T : Nat) : 3 ≤ lineX m T := by
  have hm : 0 < 2 * (m + 1) := Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos m)
  have hL : 1 ≤ lineLL m T := by
    show 1 ≤ 2 * (m + 1) * (2 * (m + 1)) + etaDB 0 (lineS T) + zpC 0 (lineS T) m
    exact Nat.le_trans (Nat.mul_pos hm hm) (Nat.le_trans (Nat.le_add_right (2 * (m + 1) * (2 * (m + 1))) (etaDB 0 (lineS T)))
      (Nat.le_add_right _ (zpC 0 (lineS T) m)))
  have hD : 1 ≤ lineD m T := by
    show 1 ≤ 2 * (m + 1) + lineB T
    exact Nat.le_trans hm (Nat.le_add_right (2 * (m + 1)) (lineB T))
  have hp : 1 ≤ lineLL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hL) (Nat.pow_pos (Nat.succ_pos (lineB T + 1)))) hD
  show 3 ≤ 16 * lineLL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T
  generalize lineLL m T = a at hp
  generalize lineB T + 2 = b at hp
  generalize lineD m T = d at hp
  have e : 16 * a ^ 4 * b ^ 3 * d = 16 * (a ^ 4 * b ^ 3 * d) := by nring
  rw [e]
  exact Nat.le_trans (by decide : 3 ≤ 16 * 1) (Nat.mul_le_mul_left 16 hp)

theorem t_add_zero (t : R) : R.Eqv t (t + R.ofQ 0) :=
  RE.eqvQ [t] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)

theorem sigma_ge_one {h : Q} (h0 : Q.Le 0 h) : R.Le (R.ofQ (invSucc 0)) (R.ofQ 1 + R.ofQ h) :=
  R.le_trans (R.ofQ_le one_le_two_q) (R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) (by decide +kernel))
    (R.add_le_add (R.le_refl _) (R.ofQ_le h0)))

theorem czetal_re7  (X : Nat) :
    Q.Eqv (invSucc X) (((1) + (invSucc X)) + (-(1))) := by pring

theorem W_sigma (T X : Nat) :
    CDom 0 (lineS T) X ⟨R.ofQ 1 + R.ofQ (invSucc X), R.ofQ 0⟩ :=
  ⟨⟨sigma_ge_one (Q.invSucc_nonneg X), R.le_mq_upB (norm_mk_le (abs_sigma_le (Q.invSucc_nonneg X)
    (Q.invSucc_le_one X)) (R.abs_zero_le 0)) (Nat.le_add_left 2 (2 * T))⟩,
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc X))
      (e2 := .add (.add (.const 1) (.const (invSucc X))) (.neg (.const 1))) fun v => czetal_re7 X)
      (R.le_abs_self' (R.ofQ 1 + R.ofQ (invSucc X) + -R.ofQ 1)))
      (abs_re_le ((⟨R.ofQ 1 + R.ofQ (invSucc X), R.ofQ 0⟩ : C) + -ofR (R.ofQ 1)))⟩

theorem W_two {m T X : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T))) :
    CDom 0 (lineS T) m ⟨R.ofQ 1 + R.ofQ (invSucc X), t + t⟩ :=
  ⟨⟨sigma_ge_one (Q.invSucc_nonneg X), R.le_mq_upB (norm_mk_le (abs_sigma_le (Q.invSucc_nonneg X)
    (Q.invSucc_le_one X)) (R.le_trans (R.abs_add_le _ _) (RE.le_mq_sum hT hT)))
      (Nat.le_of_eq ((Nat.add_comm 2 (T + T)).trans (congrArg (· + 2) (Nat.two_mul T).symm)))⟩, pdom_of_im (R.le_trans hm (abs_add_self_ge t))⟩

theorem W_shift {m T X : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T))) :
    CDom 0 (lineS T) m (⟨R.ofQ 1, t⟩ + ofR (R.ofQ (invSucc X))) :=
  ⟨⟨sigma_ge_one (Q.invSucc_nonneg X), R.le_mq_upB (norm_mk_le (abs_sigma_le (Q.invSucc_nonneg X)
    (Q.invSucc_le_one X)) (R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (t_add_zero t))) hT))
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 2 T)) (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left T T)
        (Nat.le_of_eq (Nat.two_mul T).symm)) 2))⟩,
    pdom_of_im (R.le_of_le_of_eqv hm (R.abs_respects (t_add_zero t)))⟩

/-- `|ζ(1+h+it)| ≤ L h + |ζ(1+it)|`, as a bound on `ζ(σ+it)` from the series side. -/
theorem shift_bound {m T X : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T))) (hX3 : 3 ≤ X)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc X)) (R.ofQ 1 + R.ofQ (invSucc X))) :
    R.Le (n1 (zeta X ⟨R.ofQ 1 + R.ofQ (invSucc X), t⟩ hσ))
      (R.ofQ (qn (lineLL m T)) * R.ofQ (invSucc X) + n1 (zetaLine hm hT)) := by
  have W1 := line_s hm hT
  have W2 := W_shift (X := X) hm hT
  have hhc : R.Le (n1 (ofR (R.ofQ (invSucc X)))) (R.ofQ (invSucc X)) :=
    R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg X))))
  have lip := zetaC_lip W1 W2 (R.le_trans hhc (R.ofQ_le (Q.invSucc_anti hX3)))
  have e1 : Eqv (zeta X ⟨R.ofQ 1 + R.ofQ (invSucc X), t⟩ hσ)
      (zetaC 0 (lineS T) ((⟨R.ofQ 1, t⟩ : C) + ofR (R.ofQ (invSucc X))) W2.1.1 W2.1.2
        ⟨m, W2.2⟩) :=
    eqv_trans (zeta_eqv (s := ⟨R.ofQ 1 + R.ofQ (invSucc X), t⟩)
      (s' := (⟨R.ofQ 1, t⟩ : C) + ofR (R.ofQ (invSucc X))) hσ hσ
      (show Eqv (⟨R.ofQ 1 + R.ofQ (invSucc X), t⟩ : C) ((⟨R.ofQ 1, t⟩ : C) +
        ofR (R.ofQ (invSucc X))) from ⟨R.eqv_refl _, t_add_zero t⟩))
      (zeta_eqv_zetaC (s := (⟨R.ofQ 1, t⟩ : C) + ofR (R.ofQ (invSucc X))) hσ W2.1.1 W2.1.2
        ⟨m, W2.2⟩)
  exact R.le_of_eqv_of_le (n1_respects (eqv_trans e1 (add_sub_cancel'' _
    (zetaC 0 (lineS T) ⟨R.ofQ 1, t⟩ W1.1.1 W1.1.2 ⟨m, W1.2⟩)))) (R.le_trans (n1_add_le _ _)
      (R.add_le_add (R.le_trans lip (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hhc)) (R.le_refl _)))

/-- The core: `|ζ(1+it)| ≤ L/(X+1)` contradicts 3–4–1. -/
theorem czetal_re8  (m T X : Nat) :
    Q.Eqv (((qn (lineLL m T)) * (invSucc X)) + (qn (lineLL m T) * invSucc X)) (qn (2 * lineLL m T) * invSucc X) := by
  generalize lineLL m T = L; pring

theorem line_core {m T X : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T))) (hX3 : 3 ≤ X)
    (hXd : X = lX (lineB T) (lineLL m T) (lineD m T))
    (hx : R.Le (n1 (zetaLine hm hT)) (R.ofQ (qn (lineLL m T) * invSucc X))) : False := by
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc X)) (R.ofQ 1 + R.ofQ (invSucc X)) := R.le_refl _
  have hσ0 : ZHalf X ⟨R.ofQ 1 + R.ofQ (invSucc X), R.ofQ 0⟩ := hσ
  have hσ2 : ZHalf X ⟨R.ofQ 1 + R.ofQ (invSucc X), t + t⟩ := hσ
  have W3 := W_sigma T X
  have W4 := W_two (X := X) hm hT
  have b0 := normSq_le_of_norm (R.le_of_eqv_of_le (n1_respects (zeta_eqv_zetaC hσ0 W3.1.1 W3.1.2
    ⟨X, W3.2⟩)) (zetaC_norm_le W3))
  have b2 := normSq_le_of_norm (R.le_of_eqv_of_le (n1_respects (zeta_eqv_zetaC hσ2 W4.1.1 W4.1.2
    ⟨m, W4.2⟩)) (zetaC_norm_le W4))
  have hn1b := R.le_trans (shift_bound hm hT hX3 hσ) (R.le_trans (R.add_le_add (R.le_refl _) hx)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (qn (lineLL m T))) (.const (invSucc X)))
      (.const (qn (lineLL m T) * invSucc X)))
      (e2 := .const (qn (2 * lineLL m T) * invSucc X)) fun v => czetal_re8 m T X)))
  exact contra341 (B := lineB T) (L := lineLL m T) (D := lineD m T) hXd (normSq_nonneg _)
    (normSq_nonneg _) (normSq_nonneg _) b0 (normSq_le_of_norm hn1b) b2 (zeta_341 hσ t)

/-- **An explicit lower bound on `Re s = 1`**: for `1/(m+1) ≤ |t| ≤ T`,
  `|ζ(1+it)| ≥ c(m, T) = L/(X+1) > 0` (in the n1 `|re| + |im|`), with
  `L = zLip`, `X = 16 L⁴ (B+2)³ D` explicit. -/
theorem zeta_line_lower {m T : Nat} {t : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T))) :
    R.Le (R.ofQ (lineC m T)) (n1 (zetaLine hm hT)) :=
  R.le_of_le_imp fun hx => (line_core hm hT (lineX_ge m T) rfl hx).elim

end C

end TDLean.PureReal

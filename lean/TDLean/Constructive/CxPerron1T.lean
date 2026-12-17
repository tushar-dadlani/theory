/-
  TDLean.Constructive.CxPerron1T -- **W397: each Dirichlet term of `ψ` through the kernel `1/s`**.

  With `x = N + 3/2` and `ℓ_d = log x − log(d+1) = log((2N+3)/(2d+2))` (`Cx.ℓh`), so that `(d+1)^{−s} x^s = e^{sℓ_d}`:
  * `Cx.ℓh_pos`, `Cx.ℓh_neg`: `ℓ_d ≥ 1/(2N+4)` for `d ≤ N`, `ℓ_d ≤ −1/(2N+4)` for `d > N` (`x` is a half-integer);
  * `Cx.efar_pos`, `Cx.efar_neg`: with the width `W + 1 ≥ t(2N+4)`, `(T+1)² ≤ 2^t`, the far side of the rectangle
    carries `e^{∓(W+3)ℓ} ≤ e^{cℓ}/(T+1)²`;
  * **`Cx.term1_bd`**: `‖V(ℓ_d) − 2πi [d ≤ N]‖ ≤ 16(W+6)/(T+1) · e^{cℓ_d}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPerron1
import TDLean.Constructive.CxPsi1C
import TDLean.Constructive.CxBudgetTools
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lnat_add (a b : Nat) : R.Eqv (R.lnat a + R.lnat b) (R.lnat ((a + 1) * (b + 1) - 1)) := by
  refine R.eqv_of_exp_eqv (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat a) (R.exp_lnat b))
    (R.eqv_trans ?_ (R.eqv_symm (R.exp_lnat _)))))
  have e : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) := by
    have : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  rw [e]
  exact RE.eqv [] (e1 := .mul (.const (mq (a + 1))) (.const (mq (b + 1)))) (e2 := .const (mq ((a + 1) * (b + 1))))
    fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- `ℓ_d = log((2N+3)/(2d+2))`: `x = N + 3/2` against `d + 1`. -/
def ℓh (N d : Nat) : R := R.lnat (2 * N + 2) + -R.lnat (2 * d + 1)

/-- `log x`, `x = N + 3/2`. -/
def xlog (N : Nat) : R := R.lnat (2 * N + 2) + -R.lnat 1

theorem ℓh_eq (N d : Nat) : R.Eqv (xlog N + -R.lnat d) (ℓh N d) := by
  unfold xlog ℓh
  have e := lnat_add 1 d
  rw [show (1 + 1) * (d + 1) - 1 = 2 * d + 1 by omega] at e
  refine R.eqv_trans (RE.eqv [R.lnat (2 * N + 2), R.lnat 1, R.lnat d]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
    (e2 := .add (.var 0) (.neg (.add (.var 1) (.var 2)))) fun v => by qr2) ?_
  exact R.add_respects (R.eqv_refl _) (R.neg_respects e)

theorem ℓh_pos {N d : Nat} (h : d ≤ N) : R.Le (R.ofQ (invSucc (2 * N + 3))) (ℓh N d) := by
  have g := R.lnat_gap (2 * N + 1)
  rw [show 2 * N + 1 + 1 = 2 * N + 2 from rfl] at g
  refine R.le_trans (R.ofQ_le (invSucc_anti (show 2 * N + 2 ≤ 2 * N + 3 by omega))) (R.le_trans g ?_)
  exact R.add_le_add (R.le_refl _) (R.neg_le_neg (R.lnat_le (by omega)))

theorem ℓh_neg {N d : Nat} (h : N < d) : R.Le (ℓh N d) (-R.ofQ (invSucc (2 * N + 3))) := by
  have g := R.lnat_gap (2 * N + 2)
  rw [show 2 * N + 2 + 1 = 2 * N + 3 from rfl] at g
  have g2 : R.Le (R.ofQ (invSucc (2 * N + 3))) (R.lnat (2 * d + 1) + -R.lnat (2 * N + 2)) :=
    R.le_trans g (R.add_le_add (R.lnat_le (by omega)) (R.le_refl _))
  unfold ℓh
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat (2 * N + 2), R.lnat (2 * d + 1)]
    (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qr2))
    (R.neg_le_neg g2)

/-! ### The far side -/

theorem q_tW {N W t : Nat} (hW : t * (2 * N + 4) ≤ W + 1) : Q.Le (mq t) (mq (W + 1) * invSucc (2 * N + 3)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have h := Int.ofNat_le.mpr hW; push_cast at h; iring_nf; iring_nf at h; omega

theorem lnat_T2 {T t : Nat} (ht : (T + 1) * (T + 1) ≤ 2 ^ t) : R.Le (R.lnat (T * T + 2 * T)) (R.ofQ (mq t)) :=
  lnat_le_pow2 (by have : (T + 1) * (T + 1) = T * T + 2 * T + 1 := by iring
                   omega)

theorem exp_bd_gen {a b L : R} {T : Nat} (hL : R.Eqv (R.exp (-L)) (R.ofQ (invSucc T))) (h : R.Le a (b + -L)) :
    R.Le (R.exp a) (R.exp b * R.ofQ (invSucc T)) :=
  R.le_trans (R.exp_mono h) (R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) hL)))

/-- **The far side, `ℓ ≥ 1/(2N+4)`**: `e^{−(W+3)ℓ} ≤ e^{cℓ}/(T+1)²`. -/
theorem efar_pos {N W T t : Nat} {c : Q} (hc0 : Q.Le 0 c) {ℓ : R} (hℓ : R.Le (R.ofQ (invSucc (2 * N + 3))) ℓ)
    (hW : t * (2 * N + 4) ≤ W + 1) (ht : (T + 1) * (T + 1) ≤ 2 ^ t) :
    R.Le (R.exp (R.ofQ (-mq (W + 3)) * ℓ)) (R.exp (R.ofQ c * ℓ) * R.ofQ (invSucc (T * T + 2 * T))) := by
  have hℓ0 : R.Le (R.ofQ 0) ℓ := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hℓ
  have h1 : R.Le (R.lnat (T * T + 2 * T)) (R.ofQ (c + mq (W + 3)) * ℓ) :=
    R.le_trans (lnat_T2 ht) (R.le_trans (R.ofQ_le (q_tW hW)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (W + 1) * invSucc (2 * N + 3))) (e2 := .mul (.const (mq (W + 1))) (.const (invSucc (2 * N + 3))))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hℓ)
        (R.mul_le_mul_nonneg (R.ofQ_le (Q.le_trans (show Q.Le (mq (W + 1)) (0 + mq (W + 3)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl]; push_cast; omega) (Q.add_le_add hc0 (Q.le_refl _)))) hℓ0))))
  refine exp_bd_gen (R.exp_neg_lnat _) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [ℓ] (e1 := .mul (.const (-mq (W + 3))) (.var 0))
    (e2 := .add (.mul (.const c) (.var 0)) (.neg (.mul (.const (c + mq (W + 3))) (.var 0)))) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))

/-- **The far side, `ℓ ≤ −1/(2N+4)`**: `e^{(W+3)ℓ} ≤ e^{cℓ}/(T+1)²`. -/
theorem efar_neg {N W T t : Nat} {c : Q} (hc2 : Q.Le c 2) {ℓ : R} (hℓ : R.Le ℓ (-R.ofQ (invSucc (2 * N + 3))))
    (hW : t * (2 * N + 4) ≤ W + 1) (ht : (T + 1) * (T + 1) ≤ 2 ^ t) :
    R.Le (R.exp (R.ofQ (mq (W + 3)) * ℓ)) (R.exp (R.ofQ c * ℓ) * R.ofQ (invSucc (T * T + 2 * T))) := by
  have hμ : R.Le (R.ofQ (invSucc (2 * N + 3))) (-ℓ) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * N + 3)))
      (e2 := .neg (.neg (.const (invSucc (2 * N + 3))))) fun v => by qr2)) (R.neg_le_neg hℓ)
  have hμ0 : R.Le (R.ofQ 0) (-ℓ) := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hμ
  have h1 : R.Le (R.lnat (T * T + 2 * T)) (R.ofQ (mq (W + 3) + -c) * -ℓ) :=
    R.le_trans (lnat_T2 ht) (R.le_trans (R.ofQ_le (q_tW hW)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (W + 1) * invSucc (2 * N + 3))) (e2 := .mul (.const (mq (W + 1))) (.const (invSucc (2 * N + 3))))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hμ)
        (R.mul_le_mul_nonneg (R.ofQ_le (Q.le_trans (show Q.Le (mq (W + 1)) (mq (W + 3) + -2) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (2 : Q).num = 2 from rfl,
            show (2 : Q).den = 1 from rfl]; push_cast; omega) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' hc2)))) hμ0))))
  refine exp_bd_gen (R.exp_neg_lnat _) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [ℓ] (e1 := .mul (.const (mq (W + 3))) (.var 0))
    (e2 := .add (.mul (.const c) (.var 0)) (.neg (.mul (.const (mq (W + 3) + -c)) (.neg (.var 0))))) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))

/-! ### The arithmetic of the error -/

theorem q_err (T W : Nat) :
    Q.Le (mq 2 * (mq 2 * invSucc (T + 1)) * mq (W + 5) * 4 +
      mq 2 * invSucc (T * T + 2 * T) * (mq 2 * invSucc (W + 2)) * mq (2 * T + 4) * 2)
      (mq (16 * (W + 6)) * invSucc T) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, show (4 : Q).num = 4 from rfl,
    show (4 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast
  have hT : (0 : Int) ≤ (T : Int) := Int.natCast_nonneg T
  have hW : (0 : Int) ≤ (W : Int) := Int.natCast_nonneg W
  have h1 := Int.mul_nonneg hT hW
  have h2 := Int.mul_nonneg h1 hT
  have h3 := Int.mul_nonneg h2 hT
  have h4 := Int.mul_nonneg hT hT
  have h5 := Int.mul_nonneg h4 hT
  have h6 := Int.mul_nonneg h5 hT
  have h7 := Int.mul_nonneg h1 hW
  have h8 := Int.mul_nonneg h2 hW
  have h9 := Int.mul_nonneg h3 hW
  have h10 := Int.mul_nonneg h6 hT
  have h11 := Int.mul_nonneg h3 hT
  have h12 := Int.mul_nonneg h5 hW
  have h13 := Int.mul_nonneg hW hW
  iring_nf at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢; omega

/-- **The error of one term**, over abstract `E = e^{cℓ}`, `F = e^{∓(W+3)ℓ} ≤ E/(T+1)²`. -/
theorem err_gen {E F : R} {T W : Nat} (hE : R.Le (R.ofQ 0) E) (hF : R.Le F (E * R.ofQ (invSucc (T * T + 2 * T)))) :
    R.Le ((R.ofQ (mq 2) * E * R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq (W + 5)) +
        R.ofQ (mq 2) * E * R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq (W + 5))) +
      (R.ofQ (mq 2) * E * R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq (W + 5)) +
        R.ofQ (mq 2) * E * R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq (W + 5))) +
      (R.ofQ (mq 2) * F * R.ofQ (mq 2 * invSucc (W + 2)) * R.ofQ (mq (2 * T + 4)) +
        R.ofQ (mq 2) * F * R.ofQ (mq 2 * invSucc (W + 2)) * R.ofQ (mq (2 * T + 4))))
      (R.ofQ (mq (16 * (W + 6)) * invSucc T) * E) := by
  have hF' : R.Le (R.ofQ (mq 2) * F * R.ofQ (mq 2 * invSucc (W + 2)) * R.ofQ (mq (2 * T + 4)))
      (R.ofQ (mq 2) * (E * R.ofQ (invSucc (T * T + 2 * T))) * R.ofQ (mq 2 * invSucc (W + 2)) * R.ofQ (mq (2 * T + 4))) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg _) hF)
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))) (R.ofQ_le (ofInt_nonneg _))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add hF' hF')) (R.le_trans (R.le_of_eqv (RE.eqv [E]
    (e1 := .add (.add (.add (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq 2 * invSucc (T + 1)))) (.const (mq (W + 5))))
        (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq 2 * invSucc (T + 1)))) (.const (mq (W + 5)))))
      (.add (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq 2 * invSucc (T + 1)))) (.const (mq (W + 5))))
        (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq 2 * invSucc (T + 1)))) (.const (mq (W + 5))))))
      (.add (.mul (.mul (.mul (.const (mq 2)) (.mul (.var 0) (.const (invSucc (T * T + 2 * T)))))
          (.const (mq 2 * invSucc (W + 2)))) (.const (mq (2 * T + 4))))
        (.mul (.mul (.mul (.const (mq 2)) (.mul (.var 0) (.const (invSucc (T * T + 2 * T)))))
          (.const (mq 2 * invSucc (W + 2)))) (.const (mq (2 * T + 4))))))
    (e2 := .mul (.const (mq 2 * (mq 2 * invSucc (T + 1)) * mq (W + 5) * 4 +
      mq 2 * invSucc (T * T + 2 * T) * (mq 2 * invSucc (W + 2)) * mq (2 * T + 4) * 2)) (.var 0))
    fun v => by qrp)) (R.mul_le_mul_nonneg (R.ofQ_le (q_err T W)) hE))

/-! ### One term -/

/-- The main-term indicator `[d ≤ N]`. -/
def mh (N d : Nat) : Q := if d ≤ N then 1 else 0

/-- **One Dirichlet term through the kernel `1/s`**: `‖V(ℓ_d) − 2πi [d ≤ N]‖ ≤ 16(W+6)/(T+1)·e^{cℓ_d}`. -/
theorem term1_bd (N d : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W t : Nat)
    (hW : t * (2 * N + 4) ≤ W + 1) (ht : (T + 1) * (T + 1) ≤ 2 ^ t)
    {M : Nat} {ω : Nat → Nat} (hg : UCI (pI1 (ℓh N d) c T) M ω) (ha : Q.Le (Q.abs (-mq (T + 2))) (mq M))
    (hb : Q.Le (Q.abs (mq (T + 2))) (mq M)) :
    R.Le (norm (intI (pI1 (ℓh N d) c T) hg ha hb + -(c2pi * ofR (R.ofQ (mh N d)))))
      (R.ofQ (mq (16 * (W + 6)) * invSucc T) * R.exp (R.ofQ c * ℓh N d)) := by
  have hc0 : Q.Le 0 c := Q.le_trans (by decide) (Q.le_of_lt hc)
  cases Nat.decLe d N with
  | isTrue h =>
    have hm : mh N d = 1 := by unfold mh; rw [if_pos h]
    rw [hm]
    have hℓ := ℓh_pos h
    have p := perron1_pos (ℓh N d) hc hc2 T W (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hℓ) hg ha hb
    exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (cmul1 _))))
      (R.le_trans p (err_gen (R.exp_nonneg _) (efar_pos hc0 hℓ hW ht)))
  | isFalse h =>
    have hm : mh N d = 0 := by unfold mh; rw [if_neg h]
    rw [hm]
    have hℓ := ℓh_neg (Nat.lt_of_not_le h)
    have p := perron1_neg (ℓh N d) hc hc2 T W (R.le_trans hℓ (R.le_trans (R.neg_le_neg (R.ofQ_le (invSucc_nonneg _)))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)))) hg ha hb
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (eqv_trans (neg_respects pc2pi_zero)
      neg_zero_eqv)) (eqv_symm (add_zero' _)))) (R.le_trans p (R.le_trans (R.le_of_eqv ?_)
        (err_gen (R.exp_nonneg _) (efar_neg hc2 hℓ hW ht))))
    exact RE.eqv [eH1 (ℓh N d) c T * R.ofQ (mq (W + 5)), eV1 (ℓh N d) (mq (W + 3)) W * R.ofQ (mq (2 * T + 4))]
      (e1 := .add (.add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1))) (.add (.var 0) (.var 0)))
      (e2 := .add (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))) (.add (.var 1) (.var 1))) fun v => by qr2

end Cx

end TDLean.Constructive

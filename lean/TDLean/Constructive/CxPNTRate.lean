/-
  TDLean.Constructive.CxPNTRate -- **W303a: `|ψ₁(X) − X²/2| ≤ X² · E(T, j)`, the contour bound in real form**.

  From `Cx.psi1_bound` (`‖2πi(ψ₁(X) − X²/2)‖ ≤ …`, `X = N + 1`):
  * `‖2πi u‖ ≥ 4|u|` (`Cx.c2pi_norm_ge`);
  * on the line `Re s = c = 1 + 1/(j+1)`: `X^c ≤ eX` once `log X ≤ j + 1` (`Cx.xc_le`);
  * on the left side `Re s = 1 − δ/2` (`δ = Cx.zdT T`): `X^{1−δ/2} ≤ X/(T+2)³` once
    `6·den(δ)·log(T+2) ≤ log X` (`Cx.xs_le`).
  Then **`|ψ₁(X) − X²/2| ≤ X² (32 e S(j)(T+2) + 16 e (QB+1) + 32 (QB + 2E + 2)) / (T+2)²`** (`Cx.psi1_param`),
  with `S(j) = 2(8j+8)(2j+3)`, `QB = Cx.QB T` (the bound of `−ζ'/ζ − 1/(s−1)` on the contour), `E = Cx.pE1 T j`
  and `e = Cx.eN1 ≥ exp 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPNTPsi1
import TDLean.Constructive.CxBudgetTools
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Ring normalisation with `invSucc`, `mq` and the numerals `0 … 4`. -/
macro "qrpr" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; try (push_cast; iring)))

/-! ### `2πi` -/

theorem pc2pi_im (x : R) : R.Eqv (c2pi * ofR x).im ((R.ofQ 2 * R.pi) * x) :=
  RE.eqv [R.pi, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) fun v => by qrpr

/-- **`‖2πi u‖ ≥ 4|u|`**. -/
theorem c2pi_norm_ge (u : R) : R.Le (R.ofQ 4 * R.abs u) (norm (c2pi * ofR u)) := by
  have h4 : R.Le (R.ofQ 4) (R.ofQ 2 * R.pi) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 4)
    (e2 := .mul (.const 2) (.const 2)) fun v => by qr2))
      (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)
  have h2p : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) h4
  refine R.le_trans (R.mul_le_mul_nonneg h4 (R.abs_nonneg u)) (R.le_trans (R.le_of_eqv ?_) (abs_im_le _))
  exact R.eqv_symm (R.eqv_trans (R.abs_respects (pc2pi_im u)) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg h2p) (R.eqv_refl _))))

theorem c2pi_sub (a b : R) : Eqv (c2pi * ofR a + -(c2pi * ofR b)) (c2pi * ofR (a + -b)) :=
  ⟨RE.eqv [c2pi.re, c2pi.im, a, b]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
      (.neg (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0))))))
    (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 3)))) (.neg (.mul (.var 1) (.const 0))))
    fun v => by qrpr,
   RE.eqv [c2pi.re, c2pi.im, a, b]
    (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))
      (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))))
    (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))))
    fun v => by qrpr⟩

/-! ### The two powers of `X` -/

/-- **`X^c ≤ eX`** on `Re s = c = 1 + 1/(j+1)` once `log X ≤ j + 1`. -/
theorem xc_le {N j : Nat} (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1)))) :
    R.Le (R.exp (R.ofQ (cj j) * R.lnat N)) (R.ofQ (mq (N + 1) * mq eN1)) := by
  have e : R.Eqv (R.ofQ (1 + invSucc j) * R.lnat N) (R.lnat N + R.ofQ (invSucc j) * R.lnat N) :=
    RE.eqv [R.lnat N] (e1 := .mul (.const (1 + invSucc j)) (.var 0))
      (e2 := .add (.var 0) (.mul (.const (invSucc j)) (.var 0))) fun v => by qrpr
  have h1 : R.Le (R.ofQ (invSucc j) * R.lnat N) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg j) hj) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc j)) (.const (mq (j + 1)))) (e2 := .const 1) fun v => by qrpr))
  refine R.le_of_eqv_of_le (R.eqv_trans (R.exp_respects e) (R.exp_add _ _)) ?_
  refine R.le_trans (rmul_le2 (R.le_of_eqv (R.exp_lnat N)) (R.le_trans (R.exp_mono h1) e_le)
    (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.const (mq eN1)))
    (e2 := .const (mq (N + 1) * mq eN1)) fun _ => Q.eqv_refl _)

theorem den3_le (δ : Q) (h : 1 ≤ δ.num) : Q.Le 3 (invSucc 1 * δ * mq (6 * δ.den)) := by
  unfold Q.Le invSucc mq ofInt
  simp only [mul_num, mul_den, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
  have hd : (0 : Int) < (δ.den : Int) := by have := δ.den_pos; omega
  have hP : 0 ≤ (δ.den : Int) * (δ.num - 1) := Int.mul_nonneg (Int.le_of_lt hd) (by omega)
  push_cast
  generalize (δ.den : Int) = d at hd hP ⊢
  generalize δ.num = n at hP ⊢
  iring_nf at hP ⊢
  omega

theorem xs_gen {L ℓ : R} {δ : Q} (hn : 1 ≤ δ.num) (hℓ : R.Le (R.ofQ 0) ℓ)
    (hL : R.Le (R.ofQ (mq (6 * δ.den)) * ℓ) L) :
    R.Le (R.ofQ (mq 3) * ℓ) (R.ofQ (invSucc 1 * δ) * L) := by
  have h0 : Q.Le 0 (invSucc 1 * δ) := by
    unfold Q.Le invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_trans ?_ (R.mul_le_mul_ofQ h0 hL)
  refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (Q.le_trans (by unfold Q.Le mq ofInt; decide) (den3_le δ hn))) hℓ)
    (R.le_of_eqv ?_)
  exact RE.eqv [ℓ] (e1 := .mul (.const (invSucc 1 * δ * mq (6 * δ.den))) (.var 0))
    (e2 := .mul (.const (invSucc 1 * δ)) (.mul (.const (mq (6 * δ.den))) (.var 0))) fun v => by qrpr

/-- **`X^{1−δ/2} ≤ X/(T+2)³`** on the left side, once `6·den(δ)·log(T+2) ≤ log X`. -/
theorem xs_le {N T : Nat} (hL : R.Le (R.ofQ (mq (6 * (zdT T).den)) * R.lnat (T + 1)) (R.lnat N)) :
    R.Le (R.exp (R.ofQ (1 + -(invSucc 1 * zdT T)) * R.lnat N))
      (R.ofQ (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) := by
  have hn := zdT_num T
  generalize zdT T = δ at hL hn ⊢
  have h3 := xs_gen hn (R.lnat_nonneg (T + 1)) hL
  have e : R.Eqv (R.ofQ (1 + -(invSucc 1 * δ)) * R.lnat N) (R.lnat N + -(R.ofQ (invSucc 1 * δ) * R.lnat N)) :=
    RE.eqv [R.lnat N] (e1 := .mul (.const (1 + -(invSucc 1 * δ))) (.var 0))
      (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1 * δ)) (.var 0)))) fun v => by qrpr
  have e3 : R.Eqv (-(R.ofQ (mq 3) * R.lnat (T + 1))) (-R.lnat (T + 1) + (-R.lnat (T + 1) + -R.lnat (T + 1))) :=
    RE.eqv [R.lnat (T + 1)] (e1 := .neg (.mul (.const (mq 3)) (.var 0)))
      (e2 := .add (.neg (.var 0)) (.add (.neg (.var 0)) (.neg (.var 0)))) fun v => by qrpr
  have u := R.exp_neg_lnat (T + 1)
  refine R.le_of_eqv_of_le (R.exp_respects e) (R.le_trans (R.exp_mono (R.add_le_add (R.le_refl _) (R.neg_le_neg h3)))
    (R.le_of_eqv ?_))
  refine R.eqv_trans (R.exp_respects (R.add_respects (R.eqv_refl _) e3)) (R.eqv_trans (R.exp_add _ _)
    (R.eqv_trans (R.mul_respects (R.exp_lnat N) (R.eqv_trans (R.exp_add _ _) (R.mul_respects u
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects u u))))) ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.mul (.const (invSucc (T + 1)))
      (.mul (.const (invSucc (T + 1))) (.const (invSucc (T + 1))))))
    (e2 := .const (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) fun _ => Q.eqv_refl _

/-! ### The bound collapsed to one rational -/

/-- `S(j) = 2(8j+8)(2j+3)`. -/
abbrev SBn (j : Nat) : Nat := 2 * (8 * j + 8) * (2 * j + 3)

/-- `(32 e S(j)(T+2) + 16 e (q+1) + 32 (q + 2p + 2)) / (T+2)²`. -/
abbrev EbdG (e q p j T : Nat) : Q :=
  ⟨((32 * e * SBn j * (T + 2) + 16 * e * (q + 1) + 32 * (q + 2 * p + 2) : Nat) : Int), (T + 2) * (T + 2),
    Nat.mul_pos (by omega) (by omega)⟩

/-- **The error factor** `E(T, j)`. -/
abbrev Ebd (T j : Nat) : Q := EbdG eN1 (QB T) (pE1 T j) j T

theorem tw_eqv (T : Nat) : Q.Eqv (tw T) (mq 2 * invSucc (T + 1)) := by
  unfold tw Q.inv mq ofInt invSucc Q.Eqv
  simp only [mul_num, mul_den, Int.toNat_natCast]; push_cast; iring

theorem pSB_nonneg (j : Nat) : Q.Le 0 (SB j) :=
  Q.mul_nonneg (ofInt_nonneg _) (Q.add_nonneg (by decide) (ofInt_nonneg _))

theorem prate_q (x e q p j T : Nat) :
    Q.Eqv (mq 128 * invSucc (T + 1) * (mq x * (mq x * mq e)) * SB j +
      ((((mq q + 1) * (mq x * (mq 2 * (mq x * mq e)) * ((mq 2 * invSucc (T + 1)) * (mq 2 * invSucc (T + 1))))) * mq 2 +
        ((mq q + 1) * (mq x * (mq 2 * (mq x * mq e)) * ((mq 2 * invSucc (T + 1)) * (mq 2 * invSucc (T + 1))))) * mq 2) +
       (((mq q + 1) * (mq x * (mq 2 * (mq x * mq e)) * ((mq 2 * invSucc (T + 1)) * (mq 2 * invSucc (T + 1))))) * mq 2 +
        ((mq q + 1) * (mq x * (mq 2 * (mq x * mq e)) * ((mq 2 * invSucc (T + 1)) * (mq 2 * invSucc (T + 1))))) * mq 2) +
       (((mq q + mq (2 * (p + 1))) * (mq x * (mq 2 * (mq x * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) *
          (mq (2 * (1 + 1)) * mq (2 * (1 + 1))))) * mq (2 * T + 4) +
        ((mq q + mq (2 * (p + 1))) * (mq x * (mq 2 * (mq x * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) *
          (mq (2 * (1 + 1)) * mq (2 * (1 + 1))))) * mq (2 * T + 4))))
      (4 * (mq x * mq x * EbdG e q p j T)) := by
  unfold Q.Eqv SB
  simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl,
    show (4 : Q).den = 1 from rfl]
  push_cast; iring

theorem tot_le {P E V : R} {a b c m : Q} (hm : Q.Le 0 m) (hP : R.Le P (R.ofQ a)) (hE : R.Le E (R.ofQ b))
    (hV : R.Le V (R.ofQ c)) :
    R.Le (P + ((E * R.ofQ (mq 2) + E * R.ofQ (mq 2)) + (E * R.ofQ (mq 2) + E * R.ofQ (mq 2)) +
        (V * R.ofQ m + V * R.ofQ m)))
      (R.ofQ (a + ((b * mq 2 + b * mq 2) + (b * mq 2 + b * mq 2) + (c * m + c * m)))) := by
  have h2 := R.mul_le_mul_nonneg hE (R.ofQ_le (ofInt_nonneg 2))
  have hm' := R.mul_le_mul_nonneg hV (R.ofQ_le hm)
  refine R.le_trans (R.add_le_add hP (R.add_le_add (R.add_le_add (R.add_le_add h2 h2) (R.add_le_add h2 h2))
    (R.add_le_add hm' hm'))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const a) (.add (.add (.add (.mul (.const b) (.const (mq 2))) (.mul (.const b) (.const (mq 2))))
      (.add (.mul (.const b) (.const (mq 2))) (.mul (.const b) (.const (mq 2)))))
      (.add (.mul (.const c) (.const m)) (.mul (.const c) (.const m)))))
    (e2 := .const (a + ((b * mq 2 + b * mq 2) + (b * mq 2 + b * mq 2) + (c * m + c * m)))) fun _ => Q.eqv_refl _

theorem pB_le {N j : Nat} (T : Nat) (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1)))) :
    R.Le (pB N (cj j) T * R.ofQ (SB j))
      (R.ofQ (mq 128 * invSucc (T + 1) * (mq (N + 1) * (mq (N + 1) * mq eN1)) * SB j)) := by
  have h := R.mul_le_mul_ofQ (Q.mul_nonneg (ofInt_nonneg 128) (invSucc_nonneg (T + 1)))
    (R.mul_le_mul_ofQ (ofInt_nonneg (N + 1)) (xc_le hj))
  refine R.le_trans (R.mul_le_mul_nonneg h (R.ofQ_le (pSB_nonneg j))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq 128 * invSucc (T + 1))) (.mul (.const (mq (N + 1)))
      (.const (mq (N + 1) * mq eN1)))) (.const (SB j)))
    (e2 := .const (mq 128 * invSucc (T + 1) * (mq (N + 1) * (mq (N + 1) * mq eN1)) * SB j)) fun _ => Q.eqv_refl _

theorem ehB_le {N j : Nat} (T : Nat) (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1)))) :
    R.Le (ehB N T j) (R.ofQ ((mq (QB T) + 1) * (mq (N + 1) * (mq 2 * (mq (N + 1) * mq eN1)) *
      ((mq 2 * invSucc (T + 1)) * (mq 2 * invSucc (T + 1)))))) := by
  have hw : R.Eqv (R.ofQ (tw T)) (R.ofQ (mq 2 * invSucc (T + 1))) := R.ofQ_eqv (tw_eqv T)
  have hf : R.Le (R.ofQ (mq (QB T)) + R.ofQ (tw T)) (R.ofQ (mq (QB T) + 1)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (tw_le_one T))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq (QB T))) (.const 1)) (e2 := .const (mq (QB T) + 1)) fun _ => Q.eqv_refl _))
  have hk0 : R.Le (R.ofQ 0) (R.ofQ (tw T) * R.ofQ (tw T)) :=
    R.mul_nonneg (R.ofQ_le (tw_nonneg T)) (R.ofQ_le (tw_nonneg T))
  have hg : R.Le (gzB N (cj j) (R.ofQ (tw T) * R.ofQ (tw T)))
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * R.ofQ (mq (N + 1) * mq eN1)) *
        (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1)))) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.mul_le_mul_ofQ (ofInt_nonneg 2) (xc_le hj))) hk0)
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects hw hw)))
  refine R.le_trans (rmul_le2 hf hg (R.ofQ_le (Q.add_nonneg (ofInt_nonneg _) (by decide)))
    (gzB_nonneg N _ hk0)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (QB T) + 1)) (.mul (.mul (.const (mq (N + 1)))
      (.mul (.const (mq 2)) (.const (mq (N + 1) * mq eN1))))
      (.mul (.const (mq 2 * invSucc (T + 1))) (.const (mq 2 * invSucc (T + 1))))))
    (e2 := .const ((mq (QB T) + 1) * (mq (N + 1) * (mq 2 * (mq (N + 1) * mq eN1)) *
      ((mq 2 * invSucc (T + 1)) * (mq 2 * invSucc (T + 1)))))) fun _ => Q.eqv_refl _

theorem evB_le {N j T : Nat} (hL : R.Le (R.ofQ (mq (6 * (zdT T).den)) * R.lnat (T + 1)) (R.lnat N)) :
    R.Le (evB N T j) (R.ofQ ((mq (QB T) + mq (2 * (pE1 T j + 1))) *
      (mq (N + 1) * (mq 2 * (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) *
        (mq (2 * (1 + 1)) * mq (2 * (1 + 1)))))) := by
  have hk0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (1 + 1))) * R.ofQ (mq (2 * (1 + 1)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have hg := R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg (N + 1)) (R.mul_le_mul_ofQ (ofInt_nonneg 2) (xs_le hL))) hk0
  have hf : R.Le (R.ofQ (mq (QB T)) + R.ofQ (mq (2 * (pE1 T j + 1)))) (R.ofQ (mq (QB T) + mq (2 * (pE1 T j + 1)))) :=
    R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (QB T))) (.const (mq (2 * (pE1 T j + 1)))))
      (e2 := .const (mq (QB T) + mq (2 * (pE1 T j + 1)))) fun _ => Q.eqv_refl _)
  refine R.le_trans (rmul_le2 hf hg (R.ofQ_le (Q.add_nonneg (ofInt_nonneg _) (ofInt_nonneg _)))
    (gzB_nonneg N _ hk0)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (QB T) + mq (2 * (pE1 T j + 1)))) (.mul (.mul (.const (mq (N + 1)))
      (.mul (.const (mq 2)) (.const (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1)))))))
      (.mul (.const (mq (2 * (1 + 1)))) (.const (mq (2 * (1 + 1)))))))
    (e2 := .const ((mq (QB T) + mq (2 * (pE1 T j + 1))) *
      (mq (N + 1) * (mq 2 * (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) *
        (mq (2 * (1 + 1)) * mq (2 * (1 + 1)))))) fun _ => Q.eqv_refl _

theorem quarter_le {u : R} {q : Q} (h : R.Le (R.ofQ 4 * u) (R.ofQ (4 * q))) : R.Le u (R.ofQ q) := by
  have h' := R.mul_le_mul_ofQ (invSucc_nonneg 3) h
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h' ?_)
  · exact RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const (invSucc 3)) (.mul (.const 4) (.var 0))) fun v => by qrpr
  · exact RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const (4 * q))) (e2 := .const q) fun v => by qrpr

/-- **`|ψ₁(X) − X²/2| ≤ X² E(T, j)`** (`X = N + 1`), once `log X ≤ j + 1` and `6·den(δ_T)·log(T+2) ≤ log X`. -/
theorem psi1_param {N j T : Nat} (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * (zdT T).den)) * R.lnat (T + 1)) (R.lnat N)) :
    R.Le (R.abs (psi1 N + -R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)))
      (R.ofQ (mq (N + 1) * mq (N + 1) * Ebd T j)) := by
  have b := psi1_bound N j T
  have t := tot_le (ofInt_nonneg (2 * T + 4)) (pB_le T hj) (ehB_le T hj) (evB_le (j := j) hL)
  refine quarter_le (R.le_trans (c2pi_norm_ge _) (R.le_of_eqv_of_le (norm_respects (eqv_symm (c2pi_sub _ _)))
    (R.le_trans b (R.le_of_le_of_eqv t (R.ofQ_eqv (prate_q (N + 1) eN1 (QB T) (pE1 T j) j T))))))

end Cx

end TDLean.Constructive

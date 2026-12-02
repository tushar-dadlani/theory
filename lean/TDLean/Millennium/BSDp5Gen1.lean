/-
  TDLean.Millennium.BSDp5Gen1 -- **BSD rank 1 for `E_p : y² = x³ − p²x`, `p ≡ 5 (mod 8)`: the certificate
  `Re I'(1) ≥ T`, generic in `p` and in the coefficients** (choice-free `L'(E_p, 1)`, generic part).

  `p = q + 1`, `λₘ = β(m+1)/p = e^{LbP p m}`, `β = 2π/√32`, `ιₘ = 1/λₘ ≤ Umg q m = 0.90033·p/(m+1)`.
  The ratio `r = rr a b = a/(a+b+1)` with `e^{−1.1106/p} ≤ r` (`Gkg_1_le`, one `decide`), so
  `e^{−λₘ} ≤ r^{m+1}` (`epsUg`); `Ktg a b = (a+b+1)/(b+1) = 1/(1 − r)`.
  For any `c` with `c 1 = 1`, `c n ≥ −tN n` (`2 ≤ n ≤ N + 1`) and `CBd c 6`:
  * **`term0g`**: the first term `≥ F0g = (A + ½)·p·0.90025·ε − ½·E₂·r` for any rational `A ≥ −½`,
    `ε ≤ e^{−λ₀}` (`eps0g`), `e^{2A} ≤ E₂` (`e2Ag`) (from `u ≥ A + ½ − ½e^{2A−2u}`, `term0P`);
  * the head `2 ≤ n ≤ N + 1`: `−tN(n) e^{−1} T_λ(2)`, `T(2) ≤ ι(ε + ιε)` (`head_sumg`);
  * the tail `n > N + 1`: `−A (r)ⁿ`, `A = 6·e^{−1}·2·p·0.90033` (`tail_termg`, needs `ι ≤ 1` there);
  * **`IvCP'_one_geg`**: `Re I'(1) ≥ T` as soon as the rational `Ccg … = Lwg N − Kt·A·r^{N+2}` is `≥ T`
    (one `decide +kernel` per curve), and **`LamPD_one_geg`**: `Re Λ'(1) ≥ 2T` for the root number `−1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5LOne3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The ratio `r = a/(a+b+1)` and its powers -/

/-- `r = a/(a+b+1)`. -/
def rr (a b : Nat) : Q := ⟨a, a + b + 1, Nat.succ_pos _⟩

/-- `1/(1 − r) = (a+b+1)/(b+1)`. -/
def Ktg (a b : Nat) : Q := ⟨((a + b + 1 : Nat) : Int), b + 1, Nat.succ_pos _⟩

theorem rr_nonneg (a b : Nat) : Q.Le 0 (rr a b) := by
  unfold rr Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

theorem Ktg_nonneg (a b : Nat) : Q.Le 0 (Ktg a b) := by
  unfold Ktg Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

/-- `rᵏ`. -/
def pwQ (r : Q) : Nat → Q
  | 0 => 1
  | k + 1 => pwQ r k * r

theorem pwQ_nonneg {r : Q} (hr : Q.Le 0 r) : ∀ k, Q.Le 0 (pwQ r k)
  | 0 => by unfold pwQ; decide
  | k + 1 => Q.mul_nonneg (pwQ_nonneg hr k) hr

/-- `ofQ (a b) = ofQ a · ofQ b`. -/
theorem ofQ_mulG (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) :=
  RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b)) fun _ => Q.eqv_refl _

/-- `ofQ (a + b) = ofQ a + ofQ b`. -/
theorem ofQ_addG (a b : Q) : R.Eqv (R.ofQ (a + b)) (R.ofQ a + R.ofQ b) :=
  RE.eqv [] (e1 := .const (a + b)) (e2 := .add (.const a) (.const b)) fun _ => Q.eqv_refl _

section Gen

variable (q : Nat)

/-! ## `λₘ`, `ιₘ = 1/λₘ`, `e^{−λₘ}` for `p = q + 1` -/

theorem expLbPg (m : Nat) :
    R.Eqv (R.exp (LbP (q + 1) m)) (R.exp lB * (R.ofQ (invSucc q) * R.ofQ (mq (m + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat q))) (R.exp_lnat m)) (R.mul_assoc _ _ _))

theorem expLbPg_neg (m : Nat) :
    R.Eqv (R.exp (-LbP (q + 1) m)) (R.exp (-lB) * (R.ofQ (mq (q + 1)) * R.ofQ (invSucc m))) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat q, R.lnat m]
    (e1 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2)))
    (e2 := .add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) fun v => by qrc)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnat q))) (R.exp_neg_lnat m)) ?_)
  exact RE.eqv [R.exp (-lB), R.ofQ (mq (q + 1)), R.ofQ (invSucc m)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrc

/-- `ιₘ ≤ Umg q m = 0.90033·(q+1)/(m+1)`. -/
abbrev Umg (m : Nat) : Q := iq17 * (mq (q + 1) * invSucc m)

theorem Umg_nonneg (m : Nat) : Q.Le 0 (Umg q m) :=
  Q.mul_nonneg (by unfold iq17; decide) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))

theorem iotaUg (m : Nat) : R.Le (R.exp (-LbP (q + 1) m)) (R.ofQ (Umg q m)) :=
  R.le_trans (R.le_of_eqv (expLbPg_neg q m)) (R.le_trans (R.mul_le_mul_nonneg iota0_le
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const iq17) (.mul (.const (mq (q + 1))) (.const (invSucc m)))) (e2 := .const (Umg q m))
      fun _ => Q.eqv_refl _)))

/-- `q₀ = 1.1106/(q+1)`. -/
abbrev q0g : Q := blo17 * invSucc q

theorem lam_geg (m : Nat) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ (q0g q)) (R.exp (LbP (q + 1) m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (m + 1)), R.ofQ blo17, R.ofQ (invSucc q)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg beta_ge17 (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
      (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLbPg q m))))

/-- `e^{−k q₀}`. -/
abbrev Gkg (k : Nat) : R := R.exp (-(R.ofQ (mq k) * R.ofQ (q0g q)))

/-- `e^{−q₀} ≤ r` from a Taylor lower bound of `e^{q₀}` (one `decide` per curve). -/
theorem Gkg_1_le (r : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ (q0g q)) ≤ K)
    (hUL : Q.Le 1 (r * (tay (q0g q) K + -(tm (mq (R.bound (R.ofQ (q0g q)))) K)))) (hr : Q.Le 0 r) :
    R.Le (Gkg q 1) (R.ofQ r) :=
  R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [R.ofQ (q0g q)] (e1 := .neg (.mul (.const (mq 1)) (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qrc))) (exp_neg_hi (R.exp_ofQ_ge (q0g q) hK) hUL hr)

theorem Gkg_succ (k : Nat) : R.Eqv (Gkg q (k + 1)) (Gkg q k * Gkg q 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (q0g q)] (e1 := .neg (.mul (.const (mq (k + 1))) (.var 0)))
    (e2 := .add (.neg (.mul (.const (mq k)) (.var 0))) (.neg (.mul (.const (mq 1)) (.var 0))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; ring)) (R.exp_add _ _)

theorem Gkg_le {r : Q} (h1 : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) : ∀ k, R.Le (Gkg q k) (R.ofQ (pwQ r k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (q0g q)]
      (e1 := .neg (.mul (.const (mq 0)) (.var 0))) (e2 := .const 0) fun v => by qrc))
      R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (Gkg_succ q k)) (R.le_trans (rmul_le2 (Gkg_le h1 hr k) h1
      (R.ofQ_le (pwQ_nonneg hr k)) (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (pwQ r k)) (.const r)) (e2 := .const (pwQ r (k + 1))) fun _ => Q.eqv_refl _)))

/-- `e^{−λₘ} ≤ r^{m+1}`. -/
theorem epsUg {r : Q} (h1 : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (m : Nat) :
    R.Le (R.exp (-R.exp (LbP (q + 1) m))) (R.ofQ (pwQ r (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (lam_geg q m))) (Gkg_le q h1 hr (m + 1))

/-! ## The first term -/

/-- `ε ≤ e^{−λ₀}` from `λ₀ ≤ 1.1108/(q+1) ≤ x` and a Taylor upper bound of `eˣ`. -/
theorem eps0g (x ε : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) (hx : Q.Le (qbU * invSucc q) x)
    (hLH : Q.Le (ε * (tay x K + tm (mq (R.bound (R.ofQ x))) K)) 1) (hε : Q.Le 0 ε) :
    R.Le (R.ofQ ε) (R.exp (-R.exp (LbP (q + 1) 0))) := by
  have hL : R.Le (R.exp (LbP (q + 1) 0)) (R.ofQ x) := by
    refine R.le_trans (R.le_of_eqv (expLbPg q 0)) (R.le_trans (R.mul_le_mul_nonneg expLB_le'
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))) (R.le_trans (R.le_of_eqv (RE.eqv
        [R.ofQ qbU, R.ofQ (invSucc q)] (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq (0 + 1)))))
        (e2 := .mul (.var 0) (.var 1)) fun v => by qrc)) (R.le_trans (R.le_of_eqv (ofQ_mulG _ _))
          (R.ofQ_le hx))))
  exact exp_neg_lo (R.le_trans (R.exp_mono hL) (R.exp_ofQ_le x hK)) hLH hε

/-- `e^{2A} ≤ E₂` from a Taylor upper bound. -/
theorem e2Ag (A E2 : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ (mq 2 * A)) ≤ K)
    (hE : Q.Le (tay (mq 2 * A) K + tm (mq (R.bound (R.ofQ (mq 2 * A)))) K) E2) :
    R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A)) (R.ofQ E2) :=
  R.le_trans (R.le_of_eqv (R.exp_respects (R.eqv_symm (ofQ_mulG _ _)))) (R.le_trans (R.exp_ofQ_le _ hK) (R.ofQ_le hE))

/-- The lower bound of the first term. -/
def F0g (r A ε E2 : Q) : Q := (A + qhf5) * (mq (q + 1) * ilo17 * ε) + -((qhf5 * E2) * pwQ r 1)

section Cert

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **The first term**: `Re ∫ gDP p c 0 ≥ (A + ½)·p·0.90025·ε − ½·E₂·r`. -/
theorem term0g (h1 : c 1 = 1) {r A ε E2 : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (hA : Q.Le 0 (A + qhf5)) (he : R.Le (R.ofQ ε) (R.exp (-R.exp (LbP (q + 1) 0)))) (hε : Q.Le 0 ε)
    (hE2 : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A)) (R.ofQ E2)) (hE20 : Q.Le 0 E2) :
    R.Le (R.ofQ (F0g q r A ε E2)) (termDP (q + 1) c hc 0).re := by
  refine R.le_trans ?_ (term0P (q + 1) c hc h1 (R.ofQ A))
  have hT1 := TT1 (LbP (q + 1) 0) (hlamP (q + 1) 0)
  have hi : R.Le (R.ofQ (mq (q + 1) * ilo17)) (R.exp (-LbP (q + 1) 0)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (q + 1)), R.ofQ ilo17]
      (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.var 1) (.mul (.var 0) (.const (invSucc 0)))) fun v => by qrc)) (R.mul_le_mul_nonneg iota0_ge
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))))
      (R.le_of_eqv (R.eqv_symm (expLbPg_neg q 0)))
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (mq (q + 1) * ilo17)) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (by unfold ilo17; decide))
  have hm := rmul_le2 hi he (R.le_trans hi0 hi) (R.ofQ_le hε)
  have hA1 : R.Le (R.ofQ (mq (q + 1) * ilo17 * ε)) (TT (LbP (q + 1) 0) (hlamP (q + 1) 0) 1).re :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _))) (R.le_trans hm (R.le_of_eqv (R.eqv_symm hT1)))
  have hB : R.Le (TT (LbP (q + 1) 0) (hlamP (q + 1) 0) (-1)).re (R.ofQ (pwQ r 1)) :=
    R.le_trans (TTm1_le (LbP (q + 1) 0) (hlamP (q + 1) 0)) (epsUg q hG hr 0)
  have hB0 := TT_nonneg (LbP (q + 1) 0) (hlamP (q + 1) 0) (-1)
  have hS := rmul_le2 (R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 qhf5 by decide)) hE2) hB
    (R.mul_nonneg (R.ofQ_le (show Q.Le 0 qhf5 by decide)) (R.ofQ_le hE20)) hB0
  have hS' : R.Le ((R.ofQ qhf5 * R.exp (R.ofQ (mq 2) * R.ofQ A)) * (TT (LbP (q + 1) 0) (hlamP (q + 1) 0) (-1)).re)
      (R.ofQ (qhf5 * E2) * R.ofQ (pwQ r 1)) :=
    R.le_trans hS (R.mul_le_mul_nonneg (R.le_of_eqv (ofQ_mulG _ _))
      (R.ofQ_le (pwQ_nonneg hr 1)))
  have h32 : R.Le (R.ofQ 0) (R.ofQ A + R.ofQ qhf5) :=
    R.le_trans (R.ofQ_le hA) (R.le_of_eqv (ofQ_addG _ _))
  refine R.le_trans ?_ (R.add_le_add (R.mul_le_mul_left' h32 hA1) (R.neg_le_neg hS'))
  exact R.le_of_eqv (RE.eqv []
    (e1 := .const (F0g q r A ε E2))
    (e2 := .add (.mul (.add (.const A) (.const qhf5)) (.const (mq (q + 1) * ilo17 * ε)))
      (.neg (.mul (.const (qhf5 * E2)) (.const (pwQ r 1))))) fun _ => Q.eqv_refl _)

/-! ## The head -/

/-- The head bound of the term `m`. -/
def hdTg (r : Q) (tN : Nat → Nat) (m : Nat) : Q := -(mq (tN (m + 1)) * E117 * TU 1 (Umg q m) (pwQ r (m + 1)))

/-- **A term `m`**, from `c(m+1) ≥ −t`. -/
theorem termQg {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (m t : Nat)
    (hct : -((t : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (-(mq t * E117 * TU 1 (Umg q m) (pwQ r (m + 1))))) (termDP (q + 1) c hc m).re := by
  have h := termBtE (q + 1) c hc m t einv_le17 hct
  have hT : R.Le (TT (LbP (q + 1) m) (hlamP (q + 1) m) 2).re (R.ofQ (TU 1 (Umg q m) (pwQ r (m + 1)))) :=
    TT_up (LbP (q + 1) m) (hlamP (q + 1) m) (iotaUg q m) (epsUg q hG hr m) (Umg_nonneg q m)
      (pwQ_nonneg hr (m + 1)) 1
  have htC : Q.Le 0 (mq t * E117) := Q.mul_nonneg (ofInt_nonneg _) (by unfold E117; decide)
  refine R.le_trans ?_ h
  generalize (TT (LbP (q + 1) m) (hlamP (q + 1) m) 2).re = T at hT ⊢
  generalize mq t * E117 = k at htC ⊢
  generalize TU 1 (Umg q m) (pwQ r (m + 1)) = V at hT ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(k * V))) (e2 := .neg (.mul (.const k) (.const V)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le htC) hT))
      (R.le_of_eqv (RE.eqv [T] (e1 := .neg (.mul (.const k) (.var 0))) (e2 := .mul (.const (-k)) (.var 0))
        fun v => by qrc)))

/-- The lower bounds of the partial sums. -/
def Lwg (r : Q) (tN : Nat → Nat) (F0 : Q) : Nat → Q
  | 0 => F0
  | N + 1 => if tN (N + 1 + 1) = 0 then Lwg r tN F0 N else Lwg r tN F0 N + hdTg q r tN (N + 1)

theorem head_sumg {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (tN : Nat → Nat) {F0 : Q}
    (h0 : R.Le (R.ofQ F0) (termDP (q + 1) c hc 0).re) (N0 : Nat)
    (hneg : ∀ n, 2 ≤ n → n ≤ N0 + 1 → -((tN n : Nat) : Int) ≤ c n) :
    ∀ N, N ≤ N0 → R.Le (R.ofQ (Lwg q r tN F0 N)) (dsum (termDP (q + 1) c hc) N).re
  | 0, _ => h0
  | N + 1, h => by
    have ih := head_sumg hG hr tN h0 N0 hneg N (by omega)
    have ht := termQg q c hc hG hr (N + 1) (tN (N + 1 + 1)) (hneg _ (by omega) (by omega))
    show R.Le (R.ofQ (if tN (N + 1 + 1) = 0 then Lwg q r tN F0 N else Lwg q r tN F0 N + hdTg q r tN (N + 1)))
      ((dsum (termDP (q + 1) c hc) N).re + (termDP (q + 1) c hc (N + 1)).re)
    by_cases h0 : tN (N + 1 + 1) = 0
    · rw [if_pos h0]
      rw [h0] at ht
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lwg q r tN F0 N))
        (e2 := .add (.const (Lwg q r tN F0 N)) (.const 0)) fun v => by qrc))
        (R.add_le_add ih (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
          (e2 := .const (-(mq 0 * E117 * TU 1 (Umg q (N + 1)) (pwQ r (N + 1 + 1))))) fun v => by
              simp only [RE.ev]; generalize TU _ _ _ = y
              unfold Q.Eqv mq ofInt E117
              simp only [neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
                show (0 : Q).den = 1 from rfl]; push_cast; ring)) ht))
    · rw [if_neg h0]
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lwg q r tN F0 N + hdTg q r tN (N + 1)))
        (e2 := .add (.const (Lwg q r tN F0 N)) (.const (hdTg q r tN (N + 1)))) fun _ => Q.eqv_refl _))
        (R.add_le_add ih ht)

/-! ## The tail -/

/-- `A = 6 · E · 2 · p · 0.90033`. -/
abbrev Atg : Q := mq 6 * E117 * mq 2 * (mq (q + 1) * iq17)

theorem keyAg (m : Nat) (x : Q) :
    Q.Eqv (mq (6 * (m + 1)) * E117 * (mq 2 * (Umg q m * x))) (Atg q * x) := by
  unfold Atg Umg Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den]
  generalize E117 = C
  generalize iq17 = I
  push_cast
  ring

theorem Umg_le_one {m : Nat} (hm : 90033 * (q + 1) ≤ 100000 * (m + 1)) : R.Le (R.ofQ (Umg q m)) (R.ofQ 1) := by
  refine R.ofQ_le ?_
  unfold Umg iq17 Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- **The tail terms**: `Re ∫ gDP p c m ≥ −A r^{m+1}` when `ιₘ ≤ 1`, from `|c(n)| ≤ 6n`. -/
theorem tail_termg {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (h6 : CBd c 6) {m : Nat}
    (hm : 90033 * (q + 1) ≤ 100000 * (m + 1)) :
    R.Le (-(R.ofQ (Atg q) * R.ofQ (pwQ r (m + 1)))) (termDP (q + 1) c hc m).re := by
  have h := termBtE (q + 1) c hc m (6 * (m + 1)) einv_le17 (neg6_le c h6 m)
  have hT : R.Le (TT (LbP (q + 1) m) (hlamP (q + 1) m) 2).re (R.ofQ (TU 1 (Umg q m) (pwQ r (m + 1)))) :=
    TT_up (LbP (q + 1) m) (hlamP (q + 1) m) (iotaUg q m) (epsUg q hG hr m) (Umg_nonneg q m)
      (pwQ_nonneg hr (m + 1)) 1
  have hU1 := Umg_le_one q hm
  have hU0 := R.ofQ_le (Umg_nonneg q m)
  have hP0 := R.ofQ_le (pwQ_nonneg hr (m + 1))
  have hT2 : R.Le (TT (LbP (q + 1) m) (hlamP (q + 1) m) 2).re
      (R.ofQ (mq 2) * (R.ofQ (Umg q m) * R.ofQ (pwQ r (m + 1)))) := by
    refine R.le_trans hT (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (TU 1 (Umg q m) (pwQ r (m + 1))))
      (e2 := .mul (.const (Umg q m)) (.add (.const (pwQ r (m + 1))) (.mul (.const (mq 1))
        (.mul (.const (Umg q m)) (.const (pwQ r (m + 1))))))) fun _ => Q.eqv_refl _)) ?_)
    refine R.le_trans (R.mul_le_mul_left' hU0 (R.add_le_add (R.le_refl _) (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg hU1 hP0)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ (Umg q m), R.ofQ (pwQ r (m + 1))]
      (e1 := .mul (.var 0) (.add (.var 1) (.mul (.const (mq 1)) (.mul (.const 1) (.var 1)))))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc
  have htC : Q.Le 0 (mq (6 * (m + 1)) * E117) := Q.mul_nonneg (ofInt_nonneg _) (by unfold E117; decide)
  refine R.le_trans ?_ h
  generalize (TT (LbP (q + 1) m) (hlamP (q + 1) m) 2).re = T at hT2 ⊢
  refine R.le_trans ?_ (R.le_trans (R.le_of_eqv (RE.eqv [T] (e1 := .neg (.mul (.const (mq (6 * (m + 1)) * E117))
    (.var 0))) (e2 := .mul (.const (-(mq (6 * (m + 1)) * E117))) (.var 0)) fun v => by qrc)) (R.le_refl _))
  refine R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le htC) hT2) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (pwQ r (m + 1))]
    (e1 := .mul (.const (mq (6 * (m + 1)) * E117)) (.mul (.const (mq 2)) (.mul (.const (Umg q m)) (.var 0))))
    (e2 := .mul (.const (Atg q)) (.var 0)) fun v => by
      simp only [RE.ev]
      exact keyAg q m (v 0)

/-- `C = Lw N − Kt A r^{N+2}`. -/
def Ccg (a b : Nat) (tN : Nat → Nat) (F0 : Q) (N : Nat) : Q :=
  Lwg q (rr a b) tN F0 N + -(Ktg a b * Atg q * pwQ (rr a b) (N + 2))

theorem tail_keyg (a b : Nat) (C K P : Q) :
    R.Eqv (R.ofQ C + R.ofQ (Ktg a b * K) * R.ofQ (P * rr a b))
      ((R.ofQ C + R.ofQ (Ktg a b * K) * R.ofQ P) + -(R.ofQ K * R.ofQ P)) :=
  RE.eqv [] (e1 := .add (.const C) (.mul (.const (Ktg a b * K)) (.const (P * rr a b))))
    (e2 := .add (.add (.const C) (.mul (.const (Ktg a b * K)) (.const P))) (.neg (.mul (.const K) (.const P))))
    fun v => by
      simp only [RE.ev]; unfold rr Ktg Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
      push_cast; ring

theorem tail_sumg {a b : Nat} (hG : R.Le (Gkg q 1) (R.ofQ (rr a b))) (tN : Nat → Nat) {F0 : Q}
    (h0 : R.Le (R.ofQ F0) (termDP (q + 1) c hc 0).re) (N0 : Nat)
    (hneg : ∀ n, 2 ≤ n → n ≤ N0 + 1 → -((tN n : Nat) : Int) ≤ c n) (h6 : CBd c 6)
    (hU : 90033 * (q + 1) ≤ 100000 * (N0 + 2)) :
    ∀ d, R.Le (R.ofQ (Ccg q a b tN F0 N0) + R.ofQ (Ktg a b * Atg q) * R.ofQ (pwQ (rr a b) (N0 + d + 2)))
      (dsum (termDP (q + 1) c hc) (N0 + d)).re
  | 0 => by
    have h := head_sumg q c hc hG (rr_nonneg a b) tN h0 N0 hneg N0 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ (Ccg q a b tN F0 N0) + R.ofQ (Ktg a b * Atg q) * R.ofQ (pwQ (rr a b) (N0 + 0 + 2)))
        (R.ofQ (Lwg q (rr a b) tN F0 N0)) := by
      unfold Ccg
      generalize Lwg q (rr a b) tN F0 N0 = x
      generalize Ktg a b * Atg q = k
      show R.Eqv (R.ofQ (x + -(k * pwQ (rr a b) (N0 + 2))) + R.ofQ k * R.ofQ (pwQ (rr a b) (N0 + 2))) (R.ofQ x)
      generalize pwQ (rr a b) (N0 + 2) = y
      exact RE.eqv [] (e1 := .add (.const (x + -(k * y))) (.mul (.const k) (.const y)))
        (e2 := .const x) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sumg hG tN h0 N0 hneg h6 hU d
    have hT : R.Le (-(R.ofQ (Atg q) * R.ofQ (pwQ (rr a b) (N0 + d + 2)))) (termDP (q + 1) c hc (N0 + d + 1)).re :=
      tail_termg q c hc hG (rr_nonneg a b) h6 (m := N0 + d + 1) (by omega)
    have h := R.le_trans (R.le_of_eqv (tail_keyg a b (Ccg q a b tN F0 N0) (Atg q) (pwQ (rr a b) (N0 + d + 2))))
      (R.add_le_add ih hT)
    exact h

theorem Atg_nonneg : Q.Le 0 (Atg q) := Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _)
  (by unfold E117; decide)) (ofInt_nonneg _)) (Q.mul_nonneg (ofInt_nonneg _) (by unfold iq17; decide))

/-- **`Re I'(1) ≥ T`** for `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√(32p²)}`, `p = q + 1`, from `c 1 = 1` (through `h0`),
  `c n ≥ −tN n` (`2 ≤ n ≤ N0 + 1`), `|c(n)| ≤ 6n` and the rational check `T ≤ Ccg …`. -/
theorem IvCP'_one_geg {a b : Nat} (hG : R.Le (Gkg q 1) (R.ofQ (rr a b))) (tN : Nat → Nat) {F0 : Q}
    (h0 : R.Le (R.ofQ F0) (termDP (q + 1) c hc 0).re) (N0 : Nat)
    (hneg : ∀ n, 2 ≤ n → n ≤ N0 + 1 → -((tN n : Nat) : Int) ≤ c n) (h6 : CBd c 6)
    (hU : 90033 * (q + 1) ≤ 100000 * (N0 + 2)) {T : Q} (hC : Q.Le T (Ccg q a b tN F0 N0)) :
    R.Le (R.ofQ T) (IvCP' (q + 1) c hc oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCP'_tsum (q + 1) c hc).1))
  refine dLim_re_ge _ N0 fun N hN => ?_
  obtain ⟨d, rfl⟩ : ∃ d, N = N0 + d := ⟨N - N0, by omega⟩
  refine R.le_trans (R.ofQ_le hC) (R.le_trans ?_ (tail_sumg q c hc hG tN h0 N0 hneg h6 hU d))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Ccg q a b tN F0 N0))
    (e2 := .add (.const (Ccg q a b tN F0 N0)) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Ktg_nonneg a b) (Atg_nonneg q)))
      (R.ofQ_le (pwQ_nonneg (rr_nonneg a b) _))))

/-- **`Re Λ'(1) ≥ 2T`** for `Λ = LamP p (−1) c` (`Λ'(1) = 2 I'(1)`). -/
theorem LamPD_one_geg {a b : Nat} (hG : R.Le (Gkg q 1) (R.ofQ (rr a b))) (tN : Nat → Nat) {F0 : Q}
    (h0 : R.Le (R.ofQ F0) (termDP (q + 1) c hc 0).re) (N0 : Nat)
    (hneg : ∀ n, 2 ≤ n → n ≤ N0 + 1 → -((tN n : Nat) : Int) ≤ c n) (h6 : CBd c 6)
    (hU : 90033 * (q + 1) ≤ 100000 * (N0 + 2)) {T : Q} (hC : Q.Le T (Ccg q a b tN F0 N0)) :
    R.Le (R.ofQ (T + T)) (LamPD (q + 1) (-1) c hc oneB).re := by
  have h := IvCP'_one_geg q c hc hG tN h0 N0 hneg h6 hU hC
  exact R.le_trans (R.le_trans (R.le_of_eqv (ofQ_addG _ _)) (R.add_le_add h h))
    (R.le_of_eqv (R.eqv_symm (LamPD_one (q + 1) c hc).1))

end Cert

end Gen

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.term0g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0g

/-- info: 'TDLean.Millennium.BSD.MCx.IvCP'_one_geg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCP'_one_geg

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD_one_geg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD_one_geg

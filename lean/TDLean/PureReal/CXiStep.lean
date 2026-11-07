/-
  TDLean.PureReal.CXiStep -- **H106: one step of the walk away from a point where `ξ` is not small, with no axioms at
  all** (the parts of `TDLean.Constructive.CxXiStepQ`, `CxXiStep` the RH chain uses): from `|ξ(p)| ≥ 1/(K+1)` near
  `z₀` the Taylor coefficients of `ξ` at `z₀` have a large one (`C.coef_low`), the finite differences along
  `z₀ + kη` isolate it (`C.fd_main`, with the conditions `C.hT_of`, `C.hE_of`, `C.hΛ_of` from Nat inequalities), and
  the search returns the explicit point `C.sPt` with **`|ξ(sPt)| ≥ 1/(sLev + 1)`** within `1/8` of `z₀`
  (**`C.xi_step`**).
  Changed from the original: the fractions `1/(H+1)ⁿ`, `nᵐ/(H+1)ᵐ` (`qinvp`, `qfr`, built with `Nat.pow_pos`) are
  replaced by `qpw (qn n) m = qn (nᵐ)` and `qpw (1/(H+1)) n · (H+1)ⁿ = 1` (`C.qpw_qn`, `C.qpw_inv_pow`), and the three
  conditions are proved from them with ring identities over free variables; `C.frac_leN` is `Q.ofNat_mul_invSucc_le`.

  Guards: `TDLean/Audit/PureRealWave146.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiIVT

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## The rational conditions (`CxXiStepQ`) -/

theorem qpw_qn (n : Nat) : ∀ m, Q.Eqv (qpw (qn n) m) (qn (n ^ m))
  | 0 => show Q.Eqv 1 (qn 1) by decide
  | m + 1 => Q.eqv_trans' (Q.mul_respects (qpw_qn n m) (Q.eqv_refl' _))
      (show Q.Eqv (qn (n ^ m) * qn n) (qn (n ^ m * n)) by generalize n ^ m = P; pring)

theorem qpw_inv_step (P : Q) (H X : Nat) (h : Q.Eqv (P * qn X) 1) : Q.Eqv (P * invSucc H * qn (X * (H + 1))) 1 :=
  Q.eqv_trans' (show Q.Eqv (P * invSucc H * qn (X * (H + 1))) (P * qn X) by pring) h

theorem qpw_inv_pow (H : Nat) : ∀ n, Q.Eqv (qpw (invSucc H) n * qn ((H + 1) ^ n)) 1
  | 0 => show Q.Eqv (1 * qn 1) 1 by decide
  | n + 1 => qpw_inv_step _ H ((H + 1) ^ n) (qpw_inv_pow H n)

/-- `a/(b+1) ≤ 1/(c+1)` from `a(c+1) ≤ b+1`. -/
theorem frac_leN {a b c : Nat} (h : a * (c + 1) ≤ b + 1) : Q.Le (qn a * invSucc b) (invSucc c) :=
  Q.ofNat_mul_invSucc_le h

theorem ht_alg (A W N1 : Nat) (P i : Q) : Q.Eqv (qn A * qn W * (qn 2 * (qn N1 * (P * i)))) (qn (A * W * 2 * N1) * i * P) := by
  pring

theorem ht_nat (A W N1 Θ : Nat) : A * W * 2 * N1 * (kprod Θ 3 + 1) = 8 * A * W * N1 * (Θ + 1) := by
  show A * W * 2 * N1 * (Θ * 3 + Θ + 3 + 1) = 8 * A * W * N1 * (Θ + 1)
  nring

theorem ht_fin (Θ : Nat) (P : Q) : Q.Eqv (invSucc (kprod Θ 3) * P) (invSucc Θ * P * invSucc 3) :=
  Q.eqv_trans' (Q.mul_respects (Q.eqv_symm' (inv_mul_eqv Θ 3)) (Q.eqv_refl' P))
    (show Q.Eqv (invSucc Θ * invSucc 3 * P) (invSucc Θ * P * invSucc 3) by pring)

/-- **The tail condition** of `C.fd_main` from `8A·2ⁿ·nⁿ⁺¹·(Θ+1) ≤ H+1`. -/
theorem hT_of {A n Θ H : Nat} (h : 8 * A * 2 ^ n * n ^ (n + 1) * (Θ + 1) ≤ H + 1) :
    Q.Le (qn A * qn (2 ^ n) * (qn 2 * qpw (qn n * invSucc H) (n + 1))) (invSucc Θ * qpw (invSucc H) n * invSucc 3) := by
  have hP := qpw_nonneg' (Q.invSucc_nonneg H) n
  have e1 : Q.Eqv (qn A * qn (2 ^ n) * (qn 2 * qpw (qn n * invSucc H) (n + 1)))
      (qn (A * 2 ^ n * 2 * n ^ (n + 1)) * invSucc H * qpw (invSucc H) n) :=
    Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _)
      (Q.eqv_trans' (qpw_mul _ _ (n + 1)) (Q.mul_respects (qpw_qn n (n + 1)) (Q.eqv_refl' _)))))
      (ht_alg A (2 ^ n) (n ^ (n + 1)) (qpw (invSucc H) n) (invSucc H))
  have hnat : A * 2 ^ n * 2 * n ^ (n + 1) * (kprod Θ 3 + 1) ≤ H + 1 := by
    rw [ht_nat]; exact h
  have h2 := frac_leN hnat
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))
    h2 hP (Q.le_refl _)) (Q.le_of_eqv (ht_fin Θ _)))

theorem he_alg (W X Θ E : Nat) (P : Q) (k : Nat) (hk : k = 4) :
    Q.Eqv (qn W * invSucc E * (P * qn X)) (qn (k * W * (Θ + 1) * X) * invSucc E * (invSucc Θ * P * invSucc (k - 1))) := by
  subst hk; show Q.Eqv (qn W * invSucc E * (P * qn X)) (qn (4 * W * (Θ + 1) * X) * invSucc E * (invSucc Θ * P * invSucc 3))
  pring

theorem hl_alg (W X Θ E : Nat) (P : Q) :
    Q.Eqv (qn W * invSucc E * (P * qn X)) (qn (2 * W * (Θ + 1) * X) * invSucc E * (invSucc Θ * P * invSucc 1)) := by
  pring

/-- From `S ≤ E + 1` with `W/(E+1) · (P X) = S/(E+1) · R` and `P X = 1`: `W/(E+1) ≤ R`. -/
theorem cond_of {W X E S : Nat} {P Rr : Q} (hS : S ≤ E + 1) (hR : Q.Le 0 Rr) (hPX : Q.Eqv (P * qn X) 1)
    (e : Q.Eqv (qn W * invSucc E * (P * qn X)) (qn S * invSucc E * Rr)) : Q.Le (qn W * invSucc E) Rr := by
  have h1 : Q.Le (qn S * invSucc E) (invSucc 0) := frac_leN (by rw [Nat.zero_add, Nat.mul_one]; exact hS)
  have h2 : Q.Eqv (qn W * invSucc E) (qn S * invSucc E * Rr) :=
    Q.eqv_trans' (Q.eqv_symm' (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) hPX) (Q.mul_one _))) e
  refine Q.le_trans (Q.le_of_eqv h2) (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))
    h1 hR (Q.le_refl _)) (Q.le_of_eqv ?_))
  show Q.Eqv (invSucc 0 * Rr) Rr
  pring

/-- **The error condition** of `C.fd_main` from `4·2ⁿ·(Θ+1)(H+1)ⁿ ≤ E+1`. -/
theorem hE_of {n Θ H E : Nat} (h : 4 * 2 ^ n * (Θ + 1) * (H + 1) ^ n ≤ E + 1) :
    Q.Le (qn (2 ^ n) * invSucc E) (invSucc Θ * qpw (invSucc H) n * invSucc 3) :=
  cond_of (S := 4 * 2 ^ n * (Θ + 1) * (H + 1) ^ n) h
    (Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (qpw_nonneg' (Q.invSucc_nonneg H) n)) (Q.invSucc_nonneg _))
    (qpw_inv_pow H n) (he_alg (2 ^ n) ((H + 1) ^ n) Θ E (qpw (invSucc H) n) 4 rfl)

/-- **The output condition** of `C.fd_search` from `2·2ⁿ·(Θ+1)(H+1)ⁿ ≤ Λ+1`. -/
theorem hΛ_of {n Θ H Λ : Nat} (h : 2 * 2 ^ n * (Θ + 1) * (H + 1) ^ n ≤ Λ + 1) :
    Q.Le (qn (2 ^ n) * invSucc Λ) (invSucc Θ * qpw (invSucc H) n * invSucc 1) :=
  cond_of (S := 2 * 2 ^ n * (Θ + 1) * (H + 1) ^ n) h
    (Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (qpw_nonneg' (Q.invSucc_nonneg H) n)) (Q.invSucc_nonneg _))
    (qpw_inv_pow H n) (hl_alg (2 ^ n) ((H + 1) ^ n) Θ Λ (qpw (invSucc H) n))

/-! ## The constants of one step (`CxXiStep`) -/

abbrev sB (T0 : Nat) : Nat := XB (T0 + 4)
abbrev sD (T0 K : Nat) : Nat := 128 * sB T0 * (2 * K + 2)
abbrev sΘ (T0 K : Nat) : Nat := cP K (sD T0 K)
/-- The coefficient index. -/
def sN (T0 : Nat) (z0 : C) (h0 : Ball T0 z0) (K : Nat) : Nat := cIdx (xTc T0 z0 h0) K (sD T0 K)
abbrev sHh (T0 K n X : Nat) : Nat := 8 * (4 * sB T0) * 2 ^ n * n ^ (n + 1) * (sΘ T0 K + 1) + 8 * n + 8 + X
abbrev sH (T0 K n c0 X : Nat) : Nat := kprod (sHh T0 K n X) c0
abbrev sE (T0 K n c0 X : Nat) : Nat := 4 * 2 ^ n * (sΘ T0 K + 1) * (sH T0 K n c0 X + 1) ^ n
abbrev sr (T0 K n c0 X : Nat) : Nat := 128 * sB T0 * (sE T0 K n c0 X + 1)
abbrev sΛ (T0 K n c0 X : Nat) : Nat := 2 * 2 ^ n * (sΘ T0 K + 1) * (sH T0 K n c0 X + 1) ^ n
/-- The step `η = e/(Hh+1)`. -/
abbrev sη (T0 K n X : Nat) (e : C) : C := ofR (R.ofQ (invSucc (sHh T0 K n X))) * e

/-- The multiple `k` found. -/
def sKx (T0 : Nat) (z0 : C) (h0 : Ball T0 z0) (K : Nat) (e : C) (c0 X : Nat) : Nat :=
  fdIdx (fun k => Xi (z0 + kN k * sη T0 K (sN T0 z0 h0 K) X e)) (sN T0 z0 h0 K) (sΛ T0 K (sN T0 z0 h0 K) c0 X)

/-- **The new point.** -/
def sPt (T0 : Nat) (z0 : C) (h0 : Ball T0 z0) (K : Nat) (e : C) (c0 X : Nat) : C :=
  z0 + kN (sKx T0 z0 h0 K e c0 X) * sη T0 K (sN T0 z0 h0 K) X e

/-- **Its level.** -/
def sLev (T0 : Nat) (z0 : C) (h0 : Ball T0 z0) (K : Nat) (c0 X : Nat) : Nat :=
  4 * sΛ T0 K (sN T0 z0 h0 K) c0 X + 3

/-! ## Small facts -/

theorem kprod_ge (a b : Nat) : a ≤ kprod a b := by
  show a ≤ a * b + a + b
  exact le_of_eq_add (c := a * b + b) (by nring)

def sub_kηL : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 0))

theorem sub_kη (z0 x : C) : Eqv ((z0 + x) + -z0) x := by
  have e : Eqv (sub_kηL.toC [z0, x]) ((CE.var 1).toC [z0, x]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem norm_kη_le {k : Nat} {η : C} {H : Nat} (hη : R.Le (n1 η) (R.ofQ (invSucc H))) {c : Nat}
    (hk : k * (c + 1) ≤ H + 1) : R.Le (n1 (kN k * η)) (R.ofQ (invSucc c)) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (norm_kN_le (Nat.le_refl k)) (n1_nonneg _))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hη) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn k)) (.const (invSucc H))) (e2 := .const (qn k * invSucc H)) fun _ => Q.eqv_refl' _))
      (R.ofQ_le (frac_leN hk)))))

/-- `|η| = 1/((Hh+1)(c₀+1))` for `|e| = 1/(c₀+1)`. -/
theorem norm_sη {Hh c0 : Nat} {e : C} (he : R.Eqv (n1 e) (R.ofQ (invSucc c0))) :
    R.Eqv (n1 (ofR (R.ofQ (invSucc Hh)) * e)) (R.ofQ (invSucc (kprod Hh c0))) :=
  R.eqv_trans (n1_ofR_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg _))) he)
    (R.eqv_trans (RE.eqv [] (e1 := .mul (.const (invSucc Hh)) (.const (invSucc c0)))
      (e2 := .const (invSucc Hh * invSucc c0)) fun _ => Q.eqv_refl' _) (R.ofQ_eqv (inv_mul_eqv Hh c0))))

theorem sHh_ge_n (T0 K n : Nat) {c0 X : Nat} : 8 * n + 8 ≤ sH T0 K n c0 X := by
  have := kprod_ge (sHh T0 K n X) c0
  have h2 : 8 * n + 8 ≤ sHh T0 K n X :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (8 * n) _) 8) (Nat.le_add_right _ X)
  exact Nat.le_trans h2 this

theorem sHh_ge_T (T0 K n c0 X : Nat) :
    8 * (4 * XB (T0 + 4)) * 2 ^ n * n ^ (n + 1) * (sΘ T0 K + 1) ≤ sH T0 K n c0 X + 1 :=
  Nat.le_succ_of_le (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (8 * n)) (Nat.le_add_right _ 8))
    (Nat.le_add_right _ X)) (kprod_ge (sHh T0 K n X) c0))

theorem sHh_ge_X (T0 K n X : Nat) : X ≤ sHh T0 K n X := Nat.le_add_left _ _

theorem k_mul_le {k n H c : Nat} (hk : k ≤ n) (hH : 8 * n + 8 ≤ H) (hc : c + 1 ≤ 8) : k * (c + 1) ≤ H + 1 :=
  Nat.le_trans (Nat.mul_le_mul_left k hc) (Nat.le_trans (Nat.mul_le_mul_right 8 hk)
    (Nat.le_trans (le_of_eq_add (c := 8) (show 8 * n + 8 = n * 8 + 8 by nring)) (Nat.le_trans hH (Nat.le_succ H))))

/-! ## The step -/

/-- **One step**: `|ξ(p)| ≥ 1/(K+1)` at `n1 (p − z₀) ≤ 1/4`, `e` an axis direction with `|e| = 1/(c₀+1)`
⇒ the explicit point `sPt` is within `1/8` of `z₀` and `|ξ(sPt)| ≥ 1/(sLev + 1)`. -/
theorem xi_step (T0 : Nat) (z0 : C) (h0 : Ball T0 z0) {K : Nat} {p : C}
    (hp : R.Le (n1 (p + -z0)) (R.ofQ (invSucc 3))) (hK : R.Le (R.ofQ (invSucc K)) (n1 (Xi p)))
    (e : C) (c0 X : Nat) (he : R.Eqv (n1 e) (R.ofQ (invSucc c0)))
    (haxis : ∀ (z : C) (h : Q) (m : Nat), Q.Le 0 h →
      R.Le (n1 z * R.ofQ (qpw (h * invSucc c0) m)) (n1 (z * pow (ofR (R.ofQ h) * e) m))) :
    sKx T0 z0 h0 K e c0 X ≤ sD T0 K ∧ R.Le (n1 (sPt T0 z0 h0 K e c0 X + -z0)) (R.ofQ (invSucc 7)) ∧
      R.Le (R.ofQ (invSucc (sLev T0 z0 h0 K c0 X))) (n1 (Xi (sPt T0 z0 h0 K e c0 X))) := by
  -- the coefficient
  have hu : R.Le (n1 (p + -z0)) (R.ofQ 1) := R.le_trans hp (R.ofQ_le (Q.invSucc_le_one _))
  have hrep0 : R.Le (n1 (Xi p + -esum (fun n => pow (p + -z0) n * xTc T0 z0 h0 n) (sD T0 K + 1)))
      (R.ofQ (invSucc (2 * K + 1))) :=
    R.le_trans (xi_rep T0 z0 h0 hp (sD T0 K + 1)) (R.ofQ_le (Q.le_trans (cR_le _ _)
      (frac_leN (Nat.le_add_right (sD T0 K) 2))))
  obtain ⟨hn, han⟩ := coef_low hu hK hrep0
  -- name the constants
  have hsN : sN T0 z0 h0 K = cIdx (xTc T0 z0 h0) K (sD T0 K) := rfl
  rw [← hsN] at hn han
  generalize hnn : sN T0 z0 h0 K = n at hn han
  have hη : R.Le (n1 (sη T0 K n X e)) (R.ofQ (invSucc (sH T0 K n c0 X))) := R.le_of_eqv (norm_sη he)
  have hηlo : R.Le (n1 (xTc T0 z0 h0 n) * R.ofQ (qpw (invSucc (sH T0 K n c0 X)) n))
      (n1 (xTc T0 z0 h0 n * pow (sη T0 K n X e) n)) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (qpw_respects
      (Q.eqv_symm' (inv_mul_eqv (sHh T0 K n X) c0)) n)))) (haxis _ _ n (Q.invSucc_nonneg _))
  -- the representation along the step
  have hrep : ∀ k, k ≤ n → R.Le (n1 (Xi (z0 + kN k * sη T0 K n X e) +
      -esum (fun m => pow (kN k * sη T0 K n X e) m * xTc T0 z0 h0 m) (n + 1 + sr T0 K n c0 X)))
      (R.ofQ (invSucc (sE T0 K n c0 X))) := fun k hk => by
    have hz : R.Le (n1 ((z0 + kN k * sη T0 K n X e) + -z0)) (R.ofQ (invSucc 3)) :=
      R.le_of_eqv_of_le (n1_respects (sub_kη _ _)) (norm_kη_le hη (k_mul_le hk (sHh_ge_n T0 K n) (by decide)))
    have r := xi_rep T0 z0 h0 hz (n + 1 + sr T0 K n c0 X)
    refine R.le_trans (R.le_of_eqv (n1_respects (add_respects (eqv_refl _) (neg_respects
      (esum_respects' fun m _ => mul_respects (pow_respects (eqv_symm (sub_kη z0 _)) m) (eqv_refl _))))))
      (R.le_trans r (R.ofQ_le (Q.le_trans (cR_le _ _) (frac_leN ?_))))
    show 128 * XB (T0 + 4) * (sE T0 K n c0 X + 1) ≤ n + 1 + sr T0 K n c0 X + 1
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  -- the finite difference
  have hmain := fd_main (G := fun k => Xi (z0 + kN k * sη T0 K n X e)) (a := xTc T0 z0 h0) (η := sη T0 K n X e)
    (n := n) (r := sr T0 K n c0 X) (A := 4 * XB (T0 + 4)) (Θ := sΘ T0 K) (ηn := invSucc (sH T0 K n c0 X))
    (ε := invSucc (sE T0 K n c0 X)) (Q.invSucc_nonneg _) (xTc_bd T0 z0 h0) han hη hηlo hrep
    (frac_leN (k_mul_le (Nat.le_refl n) (sHh_ge_n T0 K n) (by decide)))
    (hT_of (sHh_ge_T T0 K n c0 X))
    (hE_of (Nat.le_succ _))
  have hS : R.Le (R.ofQ (qn (2 ^ n)) * R.ofQ (invSucc (sΛ T0 K n c0 X)))
      (n1 (fdn n (fun k => Xi (z0 + kN k * sη T0 K n X e)) 0)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (2 ^ n))) (.const (invSucc (sΛ T0 K n c0 X))))
      (e2 := .const (qn (2 ^ n) * invSucc (sΛ T0 K n c0 X))) fun _ => Q.eqv_refl' _))
      (R.le_trans (R.ofQ_le (hΛ_of (Nat.le_succ _))) hmain)
  obtain ⟨hk, hval⟩ := fd_search hS
  -- the point
  have hkx : sKx T0 z0 h0 K e c0 X = fdIdx (fun k => Xi (z0 + kN k * sη T0 K n X e)) n (sΛ T0 K n c0 X) := by
    unfold sKx; rw [hnn]
  have hpt : sPt T0 z0 h0 K e c0 X = z0 + kN (fdIdx (fun k => Xi (z0 + kN k * sη T0 K n X e)) n (sΛ T0 K n c0 X)) *
      sη T0 K n X e := by unfold sPt sKx; rw [hnn]
  have hlev : sLev T0 z0 h0 K c0 X = 4 * sΛ T0 K n c0 X + 3 := by unfold sLev; rw [hnn]
  rw [hpt, hlev, hkx]
  exact ⟨Nat.le_trans hk hn, R.le_of_eqv_of_le (n1_respects (sub_kη _ _)) (norm_kη_le hη (k_mul_le hk (sHh_ge_n T0 K n) (by decide))),
    hval⟩

end C

end TDLean.PureReal

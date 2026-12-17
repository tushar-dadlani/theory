/-
  TDLean.Constructive.CxUGrowth -- **W375: `ψ(X) = X + O(X exp(−c √log X))`, explicit**.

  On the contour of width `δ_U ≍ 1/log T` (W374), for `T + 8 ≤ 2^m` and `M = m + 1`:
  * `Cx.den_le_mU`: **`den δ_U(T+3) ≤ K_d M`** (against `K_d M⁹` for the log⁹ region): the width is
    `zδ(T₀+2)/(M′(T+4) + zA(T+3) + 1)` with `M′ = O(blen T)` and `zA = O(m)`;
  * `Cx.QBU_le_m`: **`QB_U(T) ≤ (T+5) K_q M³`** (`K_U = O(M)`, `GB_U = O(T M²)`);
  * `Cx.psi1_rateU`: `|ψ₁(X) − X²/2| ≤ X² E` once `log X ≤ j + 1` and **`6K_d M² ≤ log X`**;
  * `Cx.psi_XU`: **`|ψ(X) − X| ≤ X (48 K_E W + 1) / 2^r`**, `W = blen(X+H)² + M³`, for every `m ≥ 4`,
    `2r ≤ m`, `H·2^r ≤ X ≤ 2H·2^r` with `2^{12 K_d M²} ≤ X − H`.
  Taking `M ≍ √log X` and `r = ⌊m/2⌋`: **`ψ(X) = X + O(X exp(−c √log X))`**, de la Vallée Poussin's error
  term, with every constant explicit. The constants depend on the parameters `P` of the region (the degree
  bound `a, b` of W365 and the threshold `T₀`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxURate
import TDLean.Constructive.CxPsiX

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### The constants of the parameters -/

/-- The shape of `U_K`: `M′(T+4) + zA(T+3) + 1 ≤ U_K (m+1)`. -/
def gUKF (a b c A : Nat) : Nat := 448 * a + 224 * b + 168 * c + 1344 + A
abbrev gUK (P : UPar) : Nat := gUKF P.a P.b C0n gA0
/-- **`den δ_U(T+3) ≤ K_d (m+1)`.** -/
abbrev gKdU (P : UPar) : Nat := (zδ (P.T0 + 2)).den * gUK P
/-- The shape of the apartness bound: `K_U(T+3) + 1 ≤ K_c (m+1)`. -/
def gKUF (Z C U : Nat) : Nat := Z + 48 * C + 25 + (16 * C + 16) * U
abbrev gKUc (P : UPar) : Nat := gKUF (zrK (P.T0 + 2)) (2 * (Cbd 34 + 1) + 1) (gUK P)
/-- The shape of `K_q`: `QB_U(T) ≤ (T+5) K_q (m+1)³`. -/
def gKqUF (e A Kd c3 K : Nat) : Nat := 2 * (108 * e * A * (10 * Kd + 1) + c3) * K
abbrev gKqU (P : UPar) : Nat := gKqUF eN1 gA0 (gKdU P) (etaB 1 5 + 3 * etaDB 1 5) (gKUc P)
/-- `E_U(T, j) ≤ K_E ((j+1)² + (m+1)³)/(T+2)`. -/
abbrev gKEU (P : UPar) : Nat := gKEF eN1 (gKqU P) (gKdU P)

/-! ### Generic inequalities -/

theorem blen_le_m2 {n T m : Nat} (hT : T + 8 ≤ 2 ^ m) (hn : n ≤ 2 * T + 24) : blen n ≤ m + 2 := by
  refine blen_le_of_lt (by omega) ?_
  have e : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  omega

theorem UK_gen (a b c A L m z : Nat) (hL : L ≤ m + 2) (hz : z ≤ A * (m + 1)) :
    28 * (8 * (a * L + b) + 6 * c + 47) + 27 + z + 1 ≤ gUKF a b c A * (m + 1) := by
  have e : gUKF a b c A * (m + 1) =
      448 * (a * (m + 1)) + 224 * (b * (m + 1)) + 168 * (c * (m + 1)) + 1344 * (m + 1) + A * (m + 1) := by
    unfold gUKF; iring
  have h1 : a * L ≤ a * (m + 2) := Nat.mul_le_mul_left a hL
  have h2 : a * (m + 2) ≤ 2 * (a * (m + 1)) := by
    have e2 : a * (m + 2) = a * (m + 1) + a := by iring
    have : a ≤ a * (m + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos m)
    omega
  have h3 : b ≤ b * (m + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos m)
  have h4 : c ≤ c * (m + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos m)
  rw [e]; omega

theorem KU_gen (Z C U Mx m : Nat) (hM : Mx ≤ U * (m + 1)) :
    Z + (2 * (Mx + 2) + 2) * 2 * 2 * C * 2 + (2 * (4 * Mx + 3 + 2) + 2) * 2 + 1 ≤ gKUF Z C U * (m + 1) := by
  have eL : (2 * (Mx + 2) + 2) * 2 * 2 * C * 2 = 16 * (C * Mx) + 48 * C := by iring
  have eR : gKUF Z C U * (m + 1) =
      Z * (m + 1) + 48 * (C * (m + 1)) + 25 * (m + 1) + 16 * (C * (U * (m + 1))) + 16 * (U * (m + 1)) := by
    unfold gKUF; iring
  have h1 := Nat.mul_le_mul_left C hM
  have h2 : Z ≤ Z * (m + 1) := Nat.le_mul_of_pos_right Z (Nat.succ_pos m)
  have h3 : C ≤ C * (m + 1) := Nat.le_mul_of_pos_right C (Nat.succ_pos m)
  rw [eL, eR]; omega

theorem QBU_gen (T M a dz dm c3 e A Kd ku K : Nat) (hM : 1 ≤ M) (hdz : dz ≤ 9 * e * a) (ha : a ≤ A * M)
    (hdm : dm ≤ 10 * (Kd * M)) (hku : ku + 1 ≤ K * M) :
    ((T + 5) * dz * (12 * (dm + 1)) + c3) * (2 * (ku + 1)) ≤ (T + 5) * gKqUF e A Kd c3 K * M ^ 3 := by
  unfold gKqUF
  have hdz' : dz ≤ 9 * e * A * M := by
    have := Nat.mul_le_mul_left (9 * e) ha; rw [← Nat.mul_assoc] at this; omega
  have hdm' : dm + 1 ≤ (10 * Kd + 1) * M := by
    have e : (10 * Kd + 1) * M = 10 * (Kd * M) + M := by iring
    omega
  have hG : (T + 5) * dz * (12 * (dm + 1)) ≤ (T + 5) * (9 * e * A * M) * (12 * ((10 * Kd + 1) * M)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hdz') (Nat.mul_le_mul_left 12 hdm')
  have eG : (T + 5) * (9 * e * A * M) * (12 * ((10 * Kd + 1) * M)) =
      (T + 5) * (108 * e * A * (10 * Kd + 1)) * (M * M) := by iring
  have h2 : 1 ≤ (T + 5) * (M * M) := Nat.mul_pos (by omega) (Nat.mul_pos hM hM)
  have hc : c3 ≤ c3 * ((T + 5) * (M * M)) := Nat.le_mul_of_pos_right c3 h2
  have hF : (T + 5) * dz * (12 * (dm + 1)) + c3 ≤ (T + 5) * (108 * e * A * (10 * Kd + 1) + c3) * (M * M) := by
    have e2 : (T + 5) * (108 * e * A * (10 * Kd + 1) + c3) * (M * M) =
        (T + 5) * (108 * e * A * (10 * Kd + 1)) * (M * M) + c3 * ((T + 5) * (M * M)) := by iring
    omega
  have hW : 2 * (ku + 1) ≤ 2 * K * M := by
    have e3 : 2 * K * M = 2 * (K * M) := by iring
    omega
  refine Nat.le_trans (Nat.mul_le_mul hF hW) (Nat.le_of_eq ?_)
  generalize 108 * e * A * (10 * Kd + 1) + c3 = K1
  iring

/-! ### The growth bounds -/

theorem UK_le (P : UPar) {T m : Nat} (hT : T + 8 ≤ 2 ^ m) :
    MmR16 P.a P.b (T + 3 + 1) + zA (T + 3) + 1 ≤ gUK P * (m + 1) :=
  UK_gen P.a P.b C0n gA0 _ m _ (blen_le_m2 hT (by omega)) (zA_le3 hT)

theorem den_le_mU (P : UPar) {T m : Nat} (hT : T + 8 ≤ 2 ^ m) : (udT P T).den ≤ gKdU P * (m + 1) := by
  show (zδ (P.T0 + 2)).den * (MmR16 P.a P.b (T + 3 + 1) + zA (T + 3) + 1) ≤ (zδ (P.T0 + 2)).den * gUK P * (m + 1)
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (UK_le P hT)

theorem KU_le (P : UPar) {T m : Nat} (hT : T + 8 ≤ 2 ^ m) : KU P.a P.b P.T0 (T + 3) + 1 ≤ gKUc P * (m + 1) := by
  have h := UK_le P hT
  exact KU_gen (zrK (P.T0 + 2)) (2 * (Cbd 34 + 1) + 1) (gUK P) (MmR16 P.a P.b (T + 3 + 1)) m
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) h)

theorem QBU_le_m (P : UPar) {T m : Nat} (hT : T + 8 ≤ 2 ^ m) : QBU P T ≤ (T + 5) * gKqU P * (m + 1) ^ 3 := by
  have hdm : umT P T ≤ 10 * (gKdU P * (m + 1)) := by unfold umT; exact Nat.mul_le_mul_left 10 (den_le_mU P hT)
  exact QBU_gen T (m + 1) (zA (T + 3)) (zD (zaT T)) (umT P T) (etaB 1 5 + 3 * etaDB 1 5) eN1 gA0 (gKdU P)
    (KU P.a P.b P.T0 (T + 3)) (gKUc P) (Nat.succ_pos m) (zD_le (zA1 (T + 3))) (zA_le3 hT) hdm (KU_le P hT)

theorem pE1U_le_m (P : UPar) {T m : Nat} (j : Nat) (hT : T + 8 ≤ 2 ^ m) :
    pE1U P T j ≤ 4 * gKdU P * (m + 1) + j + 4 :=
  pE1_gen _ (gKdU P) _ j (den_le_mU P hT)

/-! ### The rate -/

theorem hL_of_mU (P : UPar) {N T m : Nat} (hT : T + 8 ≤ 2 ^ m)
    (hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat N)) :
    R.Le (R.ofQ (mq (6 * (udT P T).den)) * R.lnat (T + 1)) (R.lnat N) := by
  have hl : R.Le (R.lnat (T + 1)) (R.ofQ (mq m)) := lnat_le_pow2 (by omega)
  have hd := den_le_mU P hT
  generalize (udT P T).den = d at hd ⊢
  have hn : 6 * d * m ≤ 6 * gKdU P * (m + 1) ^ 2 := by
    generalize gKdU P = K at hd ⊢
    have h1 : d * m ≤ K * (m + 1) * (m + 1) := Nat.mul_le_mul hd (Nat.le_succ m)
    have e : 6 * K * (m + 1) ^ 2 = 6 * (K * (m + 1) * (m + 1)) := by as_aux_lemma => iring
    have e2 : 6 * d * m = 6 * (d * m) := by as_aux_lemma => iring
    omega
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hl) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (mq_cast_le hn) hL))
  exact RE.eqv [] (e1 := .mul (.const (mq (6 * d))) (.const (mq m))) (e2 := .const (mq (6 * d * m))) fun v => by qrpr

/-- **`ψ₁(X) = X²/2 + O(X² ((j+1)² + (m+1)³)/T)`**, all constants explicit: for `T + 8 ≤ 2^m`, `log X ≤ j + 1`
  and `6K_d (m+1)² ≤ log X`. -/
theorem psi1_rateU (P : UPar) {N j m T : Nat} (hT : T + 8 ≤ 2 ^ m) (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat N)) :
    R.Le (R.abs (psi1 N + -R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)))
      (R.ofQ (mq (N + 1) * mq (N + 1) *
        EbdG eN1 ((T + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + j + 4) j T)) := by
  have hXX : Q.Le 0 (mq (N + 1) * mq (N + 1)) := Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)
  exact R.le_trans (psi1_paramU P hj (hL_of_mU P hT hL)) (R.ofQ_le (Q.mul_le_mul hXX (Q.le_refl _)
    (EbdG_nonneg _ _ _ _ _) (EbdG_mono eN1 j T (QBU_le_m P hT) (pE1U_le_m P j hT))))

theorem psi1_atU (P : UPar) {Pn Bt Tp j m T : Nat} (hT : T + 8 ≤ 2 ^ m) (hPB : Bt ≤ Pn) (hPT : Pn ≤ Tp)
    (hj : R.Le (R.lnat Tp) (R.ofQ (mq (j + 1)))) (hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat Bt)) :
    R.Le (R.abs (psi1 Pn + -R.ofQ (mq (Pn + 1) * mq (Pn + 1) * invSucc 1)))
      (R.ofQ (mq (Tp + 1) * mq (Tp + 1) *
        EbdG eN1 ((T + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + j + 4) j T)) := by
  have hX : Q.Le (mq (Pn + 1) * mq (Pn + 1)) (mq (Tp + 1) * mq (Tp + 1)) :=
    Q.mul_le_mul (ofInt_nonneg _) (mq_le_of (by omega)) (ofInt_nonneg _) (mq_le_of (by omega))
  exact R.le_trans (psi1_rateU P hT (R.le_trans (R.lnat_le hPT) hj) (R.le_trans hL (R.lnat_le hPB)))
    (R.ofQ_le (Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) hX (EbdG_nonneg _ _ _ _ _) (Q.le_refl _)))

/-- **`ψ(X) = X + O(H + X² E/H)`** on the region of width `c/log T`: for `X = B + H + 1` (`H = h + 1`),
  `T + 8 ≤ 2^m`, `log(X + H) ≤ j + 1` and `6K_d (m+1)² ≤ log(X − H)`. -/
theorem psi_rateU (P : UPar) {B h j m T : Nat} (hT : T + 8 ≤ 2 ^ m)
    (hj : R.Le (R.lnat (B + (h + 1) + (h + 1))) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat B)) :
    R.Le (R.abs (psiN (B + (h + 1)) + -R.ofQ (mq (B + (h + 1) + 1))))
      (R.ofQ (invSucc h) * (R.ofQ (mq (h + 1) * mq (h + 1) * invSucc 1) +
        R.ofQ (mq 3 * (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
          EbdG eN1 ((T + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + j + 4) j T)))) := by
  have hm := psi1_atU P (Pn := B) hT (Nat.le_refl _) (by omega) hj hL
  have h0 := psi1_atU P (Pn := B + (h + 1)) hT (by omega) (by omega) hj hL
  have hp := psi1_atU P (Pn := B + (h + 1) + (h + 1)) hT (by omega) (Nat.le_refl _) hj hL
  refine R.le_trans (psi_of_psi1 hm h0 hp) (R.mul_le_mul_ofQ (invSucc_nonneg h) (R.add_le_add (R.le_refl _)
    (R.le_of_eqv ?_)))
  generalize mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
    EbdG eN1 ((T + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + j + 4) j T = z
  exact RE.eqv [] (e1 := .add (.const z) (.add (.const z) (.const z))) (e2 := .const (mq 3 * z)) fun v => by qr2

/-- **`|ψ(X) − X| ≤ X (48 K_E W + 1)/2^r`**, `X = B + H + 1` (`H = h + 1`), `W = blen(X+H)² + (m+1)³`:
  for `m ≥ 4`, `2r ≤ m`, `H·2^r ≤ X ≤ 2H·2^r` and `2^{12K_d(m+1)²} ≤ X − H`. With `m + 1 ≍ √log X` this is
  **`ψ(X) = X + O(X exp(−c √log X))`**. -/
theorem psi_XU (P : UPar) {B h m r : Nat} (hm : 4 ≤ m) (hr : 2 * r ≤ m) (hHX : (h + 1) * 2 ^ r ≤ B + h + 2)
    (hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r)) (hB : 2 ^ (12 * gKdU P * (m + 1) ^ 2) ≤ B + 1) :
    R.Le (R.abs (psiN (B + (h + 1)) + -R.ofQ (mq (B + (h + 1) + 1))))
      (R.ofQ ⟨(((B + h + 2) * (48 * gKEU P * (blen (B + (h + 1) + (h + 1)) ^ 2 + (m + 1) ^ 3) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) := by
  have h16 : 16 ≤ 2 ^ m := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm)
  have hT : 2 ^ m - 8 + 8 ≤ 2 ^ m := by omega
  have hR : 2 ^ r * 2 ^ r ≤ 2 * (2 ^ m - 8 + 2) := by
    have : 2 ^ r * 2 ^ r ≤ 2 ^ m := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hj : R.Le (R.lnat (B + (h + 1) + (h + 1))) (R.ofQ (mq (Nat.log2 (B + (h + 1) + (h + 1)) + 1))) :=
    lnat_le_pow2 (lt_blen _)
  have hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat B) :=
    R.le_of_eqv_of_le (R.ofQ_eqv (half_eqv (gKdU P) ((m + 1) ^ 2))) (lnat_ge_half hB)
  have p := psi_rateU P (B := B) (h := h) (T := 2 ^ m - 8) hT hj hL
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hnum := num_gen eN1 (gKqU P) (gKdU P) (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8) ((m + 1) ^ 3) (m + 1)
    ((Nat.log2 (B + (h + 1) + (h + 1)) + 1) ^ 2) (SBn (Nat.log2 (B + (h + 1) + (h + 1))))
    (by have : (m + 1) ^ 3 = (m + 1) * ((m + 1) * (m + 1)) := by iring
        have : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos hm1 hm1
        have : m + 1 ≤ (m + 1) * ((m + 1) * (m + 1)) := Nat.le_mul_of_pos_right _ this
        omega) (Nat.pow_pos hm1)
    (by generalize Nat.log2 (B + (h + 1) + (h + 1)) = j; unfold SBn; have : 2 * (8 * j + 8) * (2 * j + 3) + 16 * ((j + 1) * j) = 48 * (j + 1) ^ 2 := by iring
        omega)
    (by generalize Nat.log2 (B + (h + 1) + (h + 1)) = j
        have : (j + 1) ^ 2 = (j + 1) * (j + 1) := by iring
        have : j + 1 ≤ (j + 1) * (j + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
        omega)
  have fq := fin_q h (B + h + 2) (B + (h + 1) + (h + 1) + 1) (2 ^ m - 8 + 2) (2 ^ r) (gKEU P)
    ((Nat.log2 (B + (h + 1) + (h + 1)) + 1) ^ 2 + (m + 1) ^ 3) _ (by omega) hHX hXH hR hnum (Nat.two_pow_pos r)
    (Nat.mul_pos (by omega) (by omega))
  refine R.le_trans p (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le fq))
  exact RE.eqv [] (e1 := .mul (.const (invSucc h)) (.add (.const (mq (h + 1) * mq (h + 1) * invSucc 1))
      (.const (mq 3 * (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
        EbdG eN1 ((2 ^ m - 8 + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + Nat.log2 (B + (h + 1) + (h + 1)) + 4)
          (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8))))))
    (e2 := .const (invSucc h * (mq (h + 1) * mq (h + 1) * invSucc 1 + mq 3 * (mq (B + (h + 1) + (h + 1) + 1) *
      mq (B + (h + 1) + (h + 1) + 1) * EbdG eN1 ((2 ^ m - 8 + 5) * gKqU P * (m + 1) ^ 3)
        (4 * gKdU P * (m + 1) + Nat.log2 (B + (h + 1) + (h + 1)) + 4) (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8)))))
    fun _ => Q.eqv_refl _

/-! ### The parameters, unconditionally -/

theorem T0_blen (x y : Nat) :
    2 * blen x + 32 ≤ blen (2 ^ (2 * blen (x + y) + 32) + 8) ∧ 2 * blen y + 32 ≤ blen (2 ^ (2 * blen (x + y) + 32) + 8) := by
  have h := Nat.le_trans (Nat.le_succ _) (blen_ge_of_pow (Nat.le_add_right (2 ^ (2 * blen (x + y) + 32)) 8))
  have hx := blen_mono (Nat.le_add_right x y)
  have hy := blen_mono (Nat.le_add_left y x)
  exact ⟨by omega, by omega⟩

theorem T0_six (k : Nat) : 6 ≤ 2 ^ (k + 32) :=
  Nat.le_trans (by decide : 6 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The threshold height for the degree constants `a, b`. -/
abbrev T0U (a b : Nat) : Nat := 2 ^ (2 * blen (4 * CcZ a b C0n + 4 * CcW a b C0n (Cbd 34 + 1)) + 32)

/-- **The parameters** from degree constants `a, b`, with the threshold `T0U a b`. -/
def mkUPar (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) : UPar :=
  ⟨a, b, T0U a b, hdeg, T0_six _, (T0_blen _ _).1, (T0_blen _ _).2⟩

/-- **The parameters, unconditionally**: `a, b` from `Cx.degZ_le`. -/
def uP0 : UPar := mkUPar (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) degZ_le

/-- **`ψ(X) = X + O(X exp(−c √log X))`, unconditionally**: `|ψ(X) − X| ≤ X (48 K_E W + 1)/2^r`,
  `X = B + H + 1` (`H = h + 1`), `W = blen(X+H)² + (m+1)³`, for `m ≥ 4`, `2r ≤ m`, `H·2^r ≤ X ≤ 2H·2^r` and
  `2^{12 K_d (m+1)²} ≤ X − H`, with the explicit constants `K_d = Cx.gKdU uP0`, `K_E = Cx.gKEU uP0`. -/
theorem psi_sqrt {B h m r : Nat} (hm : 4 ≤ m) (hr : 2 * r ≤ m) (hHX : (h + 1) * 2 ^ r ≤ B + h + 2)
    (hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r)) (hB : 2 ^ (12 * gKdU uP0 * (m + 1) ^ 2) ≤ B + 1) :
    R.Le (R.abs (psiN (B + (h + 1)) + -R.ofQ (mq (B + (h + 1) + 1))))
      (R.ofQ ⟨(((B + h + 2) * (48 * gKEU uP0 * (blen (B + (h + 1) + (h + 1)) ^ 2 + (m + 1) ^ 3) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) :=
  psi_XU uP0 hm hr hHX hXH hB

end Cx

end TDLean.Constructive

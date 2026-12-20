/-
  TDLean.Constructive.CxPNTGrowth -- **W303b: the constants of the `ψ₁` bound are polylogarithmic**.

  For `T + 8 ≤ 2^m`, with `M = m + 1`: the bit length of the log⁹ region is `zA(T+3) ≤ A₀M` (`Cx.zA_le3`), so its width
  has `den δ_T ≤ K_d M⁹` (`Cx.den_le_m`), the bound of `−ζ'/ζ − 1/(s−1)` on the contour is `QB(T) ≤ (T+5) K_q M¹⁹`
  (`Cx.QB_le_m`), and the pole precision is `E(T,j) ≤ 4K_d M⁹ + j + 4` (`Cx.pE1_le_m`). Hence
  **`|ψ₁(X) − X²/2| ≤ X² (32e S(j)(T+2) + 16e(Q+1) + 32(Q + 2E + 2))/(T+2)²`** with the explicit
  `Q = (T+5)K_q M¹⁹`, `E = 4K_d M⁹ + j + 4`, once `log X ≤ j + 1` and `6K_d M¹⁰ ≤ log X` (`Cx.psi1_rate`).
  With `T + 8 = 2^m` this is `O(X² ((j+1)² + M¹⁹)/2^m)` for every `m` with `6K_d (m+1)¹⁰ ≤ log X`.

  The constants `A₀, K_d, K_q` are closed (`Cx.gA0`, `Cx.gKd`, `Cx.gKq`) and astronomically large.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPNTRate

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem pl2_le {a k : Nat} (h : a < 2 ^ (k + 1)) : Nat.log2 a ≤ k := by
  by_cases ha : a = 0
  · subst ha; exact Nat.le_of_lt_succ ((Nat.log2_lt (by decide : (1 : Nat) ≠ 0)).mpr (by
      show 1 < 2 ^ (k + 1); exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 k)))) |>
      Nat.le_trans (by show Nat.log2 0 ≤ Nat.log2 1; exact Nat.le_refl _)
  · exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr h)

/-! ### The closed constants -/

/-- `40 zM (Cbd 1 + 3)`: `zQ(T+3) ≤ c₂ · 2^{m+1}`. -/
abbrev gc2 : Nat := 40 * zM * (Cbd 1 + 2 + 1)
/-- `A₀ = 128(2c₂ + 11)`: `zA(T+3) ≤ A₀(m+1)`. -/
abbrev gA0 : Nat := 128 * (2 * gc2 + 11)
/-- `zX(zA(T+3)) ≤ zM A₀⁹ (m+1)⁹`. -/
abbrev gXc : Nat := zM * gA0 ^ 9
/-- `den δ_T ≤ K_d (m+1)⁹`. -/
abbrev gKd : Nat := (4 * gXc + 4) * (nδ 2).den
/-- The shape of `K_q` (a regular `def`, so the kernel never evaluates the closed constant `K_q`). -/
def gKqF (e A Kd c3 w X : Nat) : Nat := 2 * (108 * e * A * (10 * Kd + 1) + c3) * (w + 16 * X + 24)
/-- `QB(T) ≤ (T+5) K_q (m+1)¹⁹`. -/
abbrev gKq : Nat := gKqF eN1 gA0 gKd (etaB 1 5 + 3 * etaDB 1 5) (wKr 2) gXc

/-! ### Generic inequalities -/

theorem sq_lt_pow (c : Nat) : c * c < 2 ^ (2 * c) := by
  have h := @Nat.lt_two_pow_self c
  have e : 2 ^ (2 * c) = 2 ^ c * 2 ^ c := by rw [Nat.two_mul, Nat.pow_add]
  rw [e]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_of_lt h)) (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos c))

theorem lt_pow_gen (g m : Nat) : g * g * (8 * (2 ^ m * 2 ^ m * 2 ^ m)) < 2 ^ (2 * g + 3 * m + 3) := by
  have hpos : 0 < 8 * (2 ^ m * 2 ^ m * 2 ^ m) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos m)) (Nat.two_pow_pos m))
  have e : 2 ^ (2 * g + 3 * m + 3) = 2 ^ (2 * g) * (8 * (2 ^ m * 2 ^ m * 2 ^ m)) := by
    rw [Nat.pow_add, Nat.pow_add, show 3 * m = m + m + m by omega, Nat.pow_add, Nat.pow_add]
    generalize 2 ^ (2 * g) = A; generalize 2 ^ m = P; iring
  rw [e]; exact Nat.mul_lt_mul_of_pos_right (sq_lt_pow g) hpos

theorem zQ_gen (c z T P : Nat) (hT : T + 8 ≤ P) :
    40 * (1 + c * (2 * (T + 3) + 3 + 1)) * z ≤ 40 * z * (c + 1) * (2 * P) := by
  have h1 : c * (2 * (T + 3) + 3 + 1) ≤ c * (2 * P) := Nat.mul_le_mul_left c (by omega)
  have h2 : 1 + c * (2 * (T + 3) + 3 + 1) ≤ (c + 1) * (2 * P) := by
    have e : (c + 1) * (2 * P) = c * (2 * P) + 2 * P := by iring
    omega
  have h3 := Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right z h2)
  have e1 : 40 * (1 + c * (2 * (T + 3) + 3 + 1)) * z = 40 * ((1 + c * (2 * (T + 3) + 3 + 1)) * z) := by iring
  have e2 : 40 * z * (c + 1) * (2 * P) = 40 * ((c + 1) * (2 * P) * z) := by iring
  rw [e1, e2]; exact h3

theorem zG_gen (a b g m : Nat) (hq : a ≤ g * (2 * 2 ^ m)) (hs : b ≤ 2 * 2 ^ m) :
    Nat.log2 (a * a * b) + 1 ≤ 2 * g + 3 * m + 3 := by
  have hp := Nat.mul_le_mul (Nat.mul_le_mul hq hq) hs
  have e : g * (2 * 2 ^ m) * (g * (2 * 2 ^ m)) * (2 * 2 ^ m) = g * g * (8 * (2 ^ m * 2 ^ m * 2 ^ m)) := by
    generalize 2 ^ m = P; iring
  rw [e] at hp
  have := pl2_le (k := 2 * g + 3 * m + 2) (Nat.lt_of_le_of_lt hp (lt_pow_gen g m))
  omega

theorem zA_gen (z g m : Nat) (h : z ≤ 2 * g + 3 * m + 3) : 128 * (z + 8) ≤ 128 * (2 * g + 11) * (m + 1) := by
  have e : 128 * (2 * g + 11) * (m + 1) = 128 * (2 * g + 11) + 256 * (g * m) + 1408 * m := by iring
  omega

theorem den_gen (x X d M : Nat) (h : x ≤ X * M) (hM : 1 ≤ M) : (4 * x + 3 + 1) * d ≤ (4 * X + 4) * d * M := by
  have h1 : 4 * x + 3 + 1 ≤ (4 * X + 4) * M := by
    have e : (4 * X + 4) * M = 4 * (X * M) + 4 * M := by iring
    omega
  have e : (4 * X + 4) * d * M = (4 * X + 4) * M * d := by iring
  rw [e]; exact Nat.mul_le_mul_right d h1

theorem QB_gen (T M a dz dm x c3 w e A Kd X : Nat) (hM : 1 ≤ M) (hdz : dz ≤ 9 * e * a) (ha : a ≤ A * M)
    (hdm : dm ≤ 10 * (Kd * M ^ 9)) (hx : x ≤ X * M ^ 9) :
    ((T + 5) * dz * (12 * (dm + 1)) + c3) * (2 * (w + 16 * x + 23 + 1)) ≤ (T + 5) * gKqF e A Kd c3 w X * M ^ 19 := by
  unfold gKqF
  have h9 : 1 ≤ M ^ 9 := Nat.pow_pos hM
  have hdz' : dz ≤ 9 * e * A * M := by
    have := Nat.mul_le_mul_left (9 * e) ha; rw [← Nat.mul_assoc] at this; omega
  have hdm' : dm + 1 ≤ (10 * Kd + 1) * M ^ 9 := by
    have e : (10 * Kd + 1) * M ^ 9 = 10 * (Kd * M ^ 9) + M ^ 9 := by iring
    omega
  have hG : (T + 5) * dz * (12 * (dm + 1)) ≤ (T + 5) * (9 * e * A * M) * (12 * ((10 * Kd + 1) * M ^ 9)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hdz') (Nat.mul_le_mul_left 12 hdm')
  have eG : (T + 5) * (9 * e * A * M) * (12 * ((10 * Kd + 1) * M ^ 9)) =
      (T + 5) * (108 * e * A * (10 * Kd + 1)) * (M * M ^ 9) := by iring
  have h10 : 1 ≤ (T + 5) * (M * M ^ 9) := Nat.mul_pos (by omega) (Nat.mul_pos hM h9)
  have hc : c3 ≤ c3 * ((T + 5) * (M * M ^ 9)) := Nat.le_mul_of_pos_right c3 h10
  have hF : (T + 5) * dz * (12 * (dm + 1)) + c3 ≤ (T + 5) * (108 * e * A * (10 * Kd + 1) + c3) * (M * M ^ 9) := by
    have e2 : (T + 5) * (108 * e * A * (10 * Kd + 1) + c3) * (M * M ^ 9) =
        (T + 5) * (108 * e * A * (10 * Kd + 1)) * (M * M ^ 9) + c3 * ((T + 5) * (M * M ^ 9)) := by iring
    omega
  have hW : 2 * (w + 16 * x + 23 + 1) ≤ 2 * (w + 16 * X + 24) * M ^ 9 := by
    have h16 := Nat.mul_le_mul_left 16 hx
    have hw : w ≤ w * M ^ 9 := Nat.le_mul_of_pos_right w h9
    have e : 2 * (w + 16 * X + 24) * M ^ 9 = 2 * (w * M ^ 9) + 32 * (X * M ^ 9) + 48 * M ^ 9 := by iring
    omega
  refine Nat.le_trans (Nat.mul_le_mul hF hW) (Nat.le_of_eq ?_)
  generalize 108 * e * A * (10 * Kd + 1) + c3 = K1
  generalize w + 16 * X + 24 = K2
  iring

theorem pE1_gen (d K M j : Nat) (h : d ≤ K * M) : 4 * d + j + 4 ≤ 4 * K * M + j + 4 := by
  have := Nat.mul_le_mul_left 4 h; rw [← Nat.mul_assoc] at this; omega

/-! ### The growth bounds -/

theorem zG_le3 {T m : Nat} (hT : T + 8 ≤ 2 ^ m) : zG (T + 3) ≤ 2 * gc2 + 3 * m + 3 :=
  zG_gen _ _ gc2 m (zQ_gen (Cbd 1 + 2) zM T (2 ^ m) hT) (by unfold zS; omega)

theorem zA_le3 {T m : Nat} (hT : T + 8 ≤ 2 ^ m) : zA (T + 3) ≤ gA0 * (m + 1) :=
  zA_gen _ gc2 m (zG_le3 hT)

theorem zA1 (T : Nat) : 1 ≤ zA T := by unfold zA; omega

theorem zXA_le {T m : Nat} (hT : T + 8 ≤ 2 ^ m) : zX (zA (T + 3)) ≤ gXc * (m + 1) ^ 9 := by
  refine Nat.le_trans (zX_le (zA1 (T + 3))) (Nat.le_trans (Nat.mul_le_mul_left zM (Nat.pow_le_pow_left (zA_le3 hT) 9))
    (Nat.le_of_eq ?_))
  rw [Nat.mul_pow, ← Nat.mul_assoc]

theorem den_le_m {T m : Nat} (hT : T + 8 ≤ 2 ^ m) : (zdT T).den ≤ gKd * (m + 1) ^ 9 :=
  den_gen _ gXc _ _ (zXA_le hT) (Nat.pow_pos (Nat.succ_pos m))

theorem QB_le_m {T m : Nat} (hT : T + 8 ≤ 2 ^ m) : QB T ≤ (T + 5) * gKq * (m + 1) ^ 19 := by
  have hdm : zmT T ≤ 10 * (gKd * (m + 1) ^ 9) := by unfold zmT; exact Nat.mul_le_mul_left 10 (den_le_m hT)
  exact QB_gen T (m + 1) (zA (T + 3)) (zD (zaT T)) (zmT T) (zXT (T + 3)) (etaB 1 5 + 3 * etaDB 1 5) (wKr 2) eN1 gA0 gKd gXc
    (Nat.succ_pos m) (zD_le (zA1 (T + 3))) (zA_le3 hT) hdm (zXA_le hT)

theorem pE1_le_m {T m : Nat} (j : Nat) (hT : T + 8 ≤ 2 ^ m) : pE1 T j ≤ 4 * gKd * (m + 1) ^ 9 + j + 4 :=
  pE1_gen _ gKd _ j (den_le_m hT)

/-! ### The rate -/

theorem EbdG_mono (e j T : Nat) {q q' p p' : Nat} (hq : q ≤ q') (hp : p ≤ p') :
    Q.Le (EbdG e q p j T) (EbdG e q' p' j T) := by
  have hn : 32 * e * SBn j * (T + 2) + 16 * e * (q + 1) + 32 * (q + 2 * p + 2) ≤
      32 * e * SBn j * (T + 2) + 16 * e * (q' + 1) + 32 * (q' + 2 * p' + 2) := by
    have := Nat.mul_le_mul_left (16 * e) (Nat.add_le_add_right hq 1); omega
  unfold Q.Le
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn) (by omega)

theorem EbdG_nonneg (e q p j T : Nat) : Q.Le 0 (EbdG e q p j T) := by
  unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

private theorem hL_alg1 (K m : Nat) : 6 * K * (m + 1) ^ 10 = 6 * (K * (m + 1) ^ 9 * (m + 1)) := by iring

private theorem hL_alg2 (d m : Nat) : 6 * d * m = 6 * (d * m) := by iring

theorem hL_of_m {N T m : Nat} (hT : T + 8 ≤ 2 ^ m) (hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat N)) :
    R.Le (R.ofQ (mq (6 * (zdT T).den)) * R.lnat (T + 1)) (R.lnat N) := by
  have hl : R.Le (R.lnat (T + 1)) (R.ofQ (mq m)) := lnat_le_pow2 (by omega)
  have hd := den_le_m hT
  generalize (zdT T).den = d at hd ⊢
  have hn : 6 * d * m ≤ 6 * gKd * (m + 1) ^ 10 := by
    generalize gKd = K at hd ⊢
    have h1 : d * m ≤ K * (m + 1) ^ 9 * (m + 1) := Nat.mul_le_mul hd (Nat.le_succ m)
    have e : 6 * K * (m + 1) ^ 10 = 6 * (K * (m + 1) ^ 9 * (m + 1)) := hL_alg1 K m
    have e2 : 6 * d * m = 6 * (d * m) := hL_alg2 d m
    omega
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hl) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (mq_cast_le hn) hL))
  exact RE.eqv [] (e1 := .mul (.const (mq (6 * d))) (.const (mq m))) (e2 := .const (mq (6 * d * m))) fun v => by qrpr

/-- **`ψ₁(X) = X²/2 + O(X² ((j+1)² + (m+1)¹⁹)/T)`**, all constants explicit: for `T + 8 ≤ 2^m`, `log X ≤ j + 1`
  and `6K_d (m+1)¹⁰ ≤ log X`. -/
theorem psi1_rate {N j m T : Nat} (hT : T + 8 ≤ 2 ^ m) (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat N)) :
    R.Le (R.abs (psi1 N + -R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)))
      (R.ofQ (mq (N + 1) * mq (N + 1) *
        EbdG eN1 ((T + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + j + 4) j T)) := by
  have hXX : Q.Le 0 (mq (N + 1) * mq (N + 1)) := Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)
  exact R.le_trans (psi1_param hj (hL_of_m hT hL)) (R.ofQ_le (Q.mul_le_mul hXX (Q.le_refl _) (EbdG_nonneg _ _ _ _ _)
    (EbdG_mono eN1 j T (QB_le_m hT) (pE1_le_m j hT))))

end Cx

end TDLean.Constructive

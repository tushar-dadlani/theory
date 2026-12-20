/-
  TDLean.Constructive.CxLiSmall -- **W1068: the error terms of the damped Li contour are small; RH ⇒ λ_n ≥ 0**
  (move 14, L4).

  The parameter choice for `Cx.li_contour` (W1066): for `m, N` put `D = 4N + 3` and

      u = 72·B_W·B_F·(D+1) + 3648·(m+1)²·W·(D+1) + 56·2^{m+1}·(1369·K_g + W)·(D+1) + 2(m+1),

  `p = 2^u`, `s = 3u`, `a = 2^s = p³`, `X = a + 2`, `L = 4s + 4`, `k = X(L+1)`, `t = 2s + Z₀ + 8`, `L_F = L_C + t`,
  `e_b = 1/2^L`, `N' = 20N + 19`. Then `5/(N'+1)`, `ε_bot`, `ε_right` and `ε_B` are each `≤ 1/(4N+4)`
  (`Cx.lsm_Ebot`, `Cx.lsm_Ert`, `Cx.lsm_EB`; Nat bookkeeping `Cx.lsm_bot`, `Cx.lsm_rt`, `Cx.lsm_nEB` with `u < 2^u`).

  * **`Cx.li_small`**: under RH, `Im(2πi λ_{m+1}) ≥ −1/(N+1)` for every `N`;
  * **`Cx.rh_li_nonneg`**: **RH ⇒ `λ_n ≥ 0` for every `n ≥ 1`** (a consequence of RH; RH is open).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiRHD

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Nat bookkeeping -/

theorem lsm_pow3 (u : Nat) : 2 ^ (u + u + u) = 2 ^ u * 2 ^ u * 2 ^ u := by
  rw [Nat.pow_add, Nat.pow_add]

theorem lsm_powL (s : Nat) : 2 ^ (s + s + s + s + 4) = 2 ^ s * 2 ^ s * 2 ^ s * 2 ^ s * 16 := by
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]

theorem lsm_powt (s Z : Nat) : 2 ^ (s + s + Z + 8) = 2 ^ s * 2 ^ s * 2 ^ Z * 256 := by
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]

theorem lsm_p1 {u p : Nat} (hp : u + 1 ≤ p) : 1 ≤ p := by omega

theorem lsm_p3 {p : Nat} (hp : 1 ≤ p) : p ≤ p * p * p := Nat.le_mul_of_pos_left p (Nat.mul_le_mul hp hp)

theorem lsm_hn {m u p a : Nat} (hu : 2 * (m + 1) ≤ u) (hp : u + 1 ≤ p) (ha : p ≤ a) : 2 * (m + 1) ≤ a + 1 := by
  omega

theorem lsm_L {u s L : Nat} (hs : s = u + u + u) (hL : L = s + s + s + s + 4) : L = 12 * u + 4 := by omega

theorem lsm_t {u s Z t : Nat} (hs : s = u + u + u) (ht : t = s + s + Z + 8) : t = 6 * u + Z + 8 := by omega

theorem lsm_k1 (a L : Nat) : 1 ≤ (a + 2) * (L + 1) := Nat.mul_le_mul (Nat.le_add_left 1 (a + 1)) (Nat.le_add_left 1 L)

/-- `(k+1)² ≥ X² + L(X² + 1)` for `k = X(L+1)`. -/
theorem lsm_y {X L : Nat} (hX : 1 ≤ X) : X * X + L * (X * X + 1) ≤ (X * (L + 1) + 1) * (X * (L + 1) + 1) := by
  have h1 : L ≤ X * L := Nat.le_mul_of_pos_left L hX
  have e1 : (X * (L + 1) + 1) * (X * (L + 1) + 1) =
      X * X * (L * L) + 2 * (L * (X * X)) + X * X + 2 * (X * L) + 2 * X + 1 := by iring
  have e2 : L * (X * X + 1) = L * (X * X) + L := by iring
  omega

theorem lsm_k0 {a p u L k : Nat} (hp : u + 1 ≤ p) (ha1 : 1 ≤ a) (hL : L = 12 * u + 4) (hk : k = (a + 2) * (L + 1)) :
    k ≤ 36 * (a * p) := by
  have h1 : (a + 2) * (L + 1) ≤ (3 * a) * (12 * p) := Nat.mul_le_mul (by omega) (by omega)
  have e : (3 * a) * (12 * p) = 3 * 12 * (a * p) := Nat.mul_mul_mul_comm 3 a 12 p
  omega

theorem lsm_k {a p u L k : Nat} (hp : u + 1 ≤ p) (ha1 : 1 ≤ a) (hL : L = 12 * u + 4) (hk : k = (a + 2) * (L + 1)) :
    k + 2 ≤ 38 * (a * p) := by
  have h0 := lsm_k0 hp ha1 hL hk
  have h2 : 1 * 1 ≤ a * p := Nat.mul_le_mul ha1 (lsm_p1 hp)
  omega

theorem lsm_k' {a p u L k : Nat} (hp : u + 1 ≤ p) (ha1 : 1 ≤ a) (hL : L = 12 * u + 4) (hk : k = (a + 2) * (L + 1)) :
    k + 1 ≤ 37 * (a * p) := by
  have h0 := lsm_k0 hp ha1 hL hk
  have h2 : 1 * 1 ≤ a * p := Nat.mul_le_mul ha1 (lsm_p1 hp)
  omega

theorem lsm_LF {LC Z u p t : Nat} (hp : u + 1 ≤ p) (ht : t = 6 * u + Z + 8) : LC + t ≤ (LC + Z + 14) * p := by
  have h : (LC + Z + 8) * 1 ≤ (LC + Z + 8) * p := Nat.mul_le_mul_left _ (lsm_p1 hp)
  have e : (LC + Z + 14) * p = (LC + Z + 8) * p + 6 * p := by
    rw [show LC + Z + 14 = (LC + Z + 8) + 6 by omega, Nat.add_mul]
  omega

/-- The log argument fits under `2^t`. -/
theorem lsm_log {a p k Z q : Nat} (hp1 : 1 ≤ p) (hpa : p ≤ a) (hk : k + 2 ≤ 38 * (a * p)) (hq : Z + 1 ≤ q) :
    2 * (a + k + 4) + 1 + 1 + (Z + 1) + 2 + 1 ≤ a * a * q * 256 := by
  have h2 : 1 ≤ a := Nat.le_trans hp1 hpa
  have h1 : a * p ≤ a * a := Nat.mul_le_mul_left a hpa
  have h3 : a ≤ a * a := Nat.le_mul_of_pos_left a h2
  have h6 : 1 * 1 ≤ a * a := Nat.mul_le_mul h2 h2
  have h4 : a * a ≤ a * a * q := Nat.le_mul_of_pos_right (a * a) (by omega)
  have h5 : q ≤ a * a * q := Nat.le_mul_of_pos_left q (by omega)
  omega

theorem lsm_log' {S Z T : Nat} (h : S + 1 + (Z + 1) + 2 + 1 ≤ T) : S + (Z + 1) + 2 + 1 ≤ T := by omega

theorem lsm_u1 {x1 x2 x3 x4 u : Nat} (h : u = x1 + x2 + x3 + x4) : x1 ≤ u := by omega
theorem lsm_u2 {x1 x2 x3 x4 u : Nat} (h : u = x1 + x2 + x3 + x4) : x2 ≤ u := by omega
theorem lsm_u3 {x1 x2 x3 x4 u : Nat} (h : u = x1 + x2 + x3 + x4) : x3 ≤ u := by omega
theorem lsm_u4 {x1 x2 x3 x4 u : Nat} (h : u = x1 + x2 + x3 + x4) : x4 ≤ u := by omega

/-- The residue box: `72·B_W·B_F·(D+1) ≤ X² + 1`. -/
theorem lsm_nEB {BW BF D u p a : Nat} (h : 72 * (BW * BF * (D + 1)) ≤ u) (hp : u + 1 ≤ p) (hpa : p ≤ a) :
    4 * BW * 3 * BF * 6 * (D + 1) ≤ ((a + 2) * (a + 2) + 1) * (0 + 1) := by
  have e : 4 * BW * 3 * BF * 6 * (D + 1) = 72 * (BW * BF * (D + 1)) := by iring
  have h1 : a ≤ (a + 2) * (a + 2) := Nat.le_trans (Nat.le_add_right a 2) (Nat.le_mul_of_pos_left _ (by omega))
  omega

/-- The right edge. -/
theorem lsm_rt {m LF k D W u p a : Nat} (hV : 3648 * ((m + 1) * (m + 1) * W * (D + 1)) ≤ u) (hp : u + 1 ≤ p)
    (hLF : LF ≤ W * p) (hk : k + 2 ≤ 38 * (a * p)) (ha : a = p * p * p) :
    2 * (m + 1) * (2 * (m + 1)) * (2 * 3) * LF * (k + 2 + (k + 2)) * 2 * (D + 1) ≤ (a + 1) * (a + 1) := by
  have e1 : 2 * (m + 1) * (2 * (m + 1)) * (2 * 3) * LF * (k + 2 + (k + 2)) * 2 * (D + 1) =
      96 * ((m + 1) * (m + 1) * (D + 1)) * LF * (k + 2) := by iring
  have h1 : 96 * ((m + 1) * (m + 1) * (D + 1)) * LF * (k + 2) ≤ 96 * ((m + 1) * (m + 1) * (D + 1)) * (W * p) * (38 * (a * p)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hLF) hk
  have e2 : 96 * ((m + 1) * (m + 1) * (D + 1)) * (W * p) * (38 * (a * p)) =
      3648 * ((m + 1) * (m + 1) * W * (D + 1)) * (a * p * p) := by iring
  have h2 : 3648 * ((m + 1) * (m + 1) * W * (D + 1)) * (a * p * p) ≤ p * (a * p * p) :=
    Nat.mul_le_mul_right _ (by omega)
  have e3 : p * (a * p * p) = a * a := by rw [ha]; iring
  have h3 : a * a ≤ (a + 1) * (a + 1) := Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ a)
  rw [e1]; exact Nat.le_trans h1 (by rw [e2]; exact Nat.le_trans h2 (by rw [e3]; exact h3))

/-- The bottom side. -/
theorem lsm_bot {F Kg LF k D W u p a P0 : Nat} (hE : 56 * (F * ((1369 * Kg + W) * (D + 1))) ≤ u) (hp : u + 1 ≤ p)
    (hLF : LF ≤ W * p) (hk : k + 1 ≤ 37 * (a * p)) (ha : a = p * p * p) (hP0 : P0 + 1 = a * a * a * a * 16) :
    (F + F) * 2 * (Kg * (k + 1) * (k + 1) + LF) * (a + 2 + (a + 3)) * 2 * (D + 1) ≤ (P0 + 1) * (0 + 1) := by
  have hp1 := lsm_p1 hp
  have ha1 : 1 ≤ a := Nat.le_trans hp1 (ha ▸ lsm_p3 hp1)
  have hap : 1 * 1 ≤ a * p := Nat.mul_le_mul ha1 hp1
  have hpp : p ≤ a * p * (a * p) := by
    have := Nat.le_mul_of_pos_left p (Nat.mul_le_mul (Nat.mul_le_mul ha1 hp1) ha1)
    rwa [Nat.mul_assoc (a * p) a p] at this
  have hk2 : (k + 1) * (k + 1) ≤ (37 * (a * p)) * (37 * (a * p)) := Nat.mul_le_mul hk hk
  have hs1 : Kg * (k + 1) * (k + 1) ≤ 1369 * Kg * (a * p * (a * p)) := by
    have := Nat.mul_le_mul_left Kg hk2
    have e : Kg * (37 * (a * p) * (37 * (a * p))) = 1369 * Kg * (a * p * (a * p)) := by iring
    rw [Nat.mul_assoc]; omega
  have hs2 : LF ≤ W * (a * p * (a * p)) := Nat.le_trans hLF (Nat.mul_le_mul_left W hpp)
  have hs : Kg * (k + 1) * (k + 1) + LF ≤ (1369 * Kg + W) * (a * p * (a * p)) := by
    have e : (1369 * Kg + W) * (a * p * (a * p)) = 1369 * Kg * (a * p * (a * p)) + W * (a * p * (a * p)) := Nat.add_mul _ _ _
    omega
  have hx : a + 2 + (a + 3) ≤ 7 * a := by omega
  have h1 : (F + F) * 2 * (Kg * (k + 1) * (k + 1) + LF) * (a + 2 + (a + 3)) * 2 * (D + 1) ≤
      (F + F) * 2 * ((1369 * Kg + W) * (a * p * (a * p))) * (7 * a) * 2 * (D + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hx) (Nat.le_refl _)) (Nat.le_refl _)
  have e2 : (F + F) * 2 * ((1369 * Kg + W) * (a * p * (a * p))) * (7 * a) * 2 * (D + 1) =
      56 * (F * ((1369 * Kg + W) * (D + 1))) * (a * p * (a * p) * a) := by iring
  have h2 : 56 * (F * ((1369 * Kg + W) * (D + 1))) * (a * p * (a * p) * a) ≤ p * (a * p * (a * p) * a) :=
    Nat.mul_le_mul_right _ (by omega)
  have e3 : p * (a * p * (a * p) * a) = a * a * a * a := by rw [ha]; iring
  have h3 : a * a * a * a ≤ (P0 + 1) * (0 + 1) := by
    rw [hP0, Nat.zero_add, Nat.mul_one]; exact Nat.le_mul_of_pos_right _ (by decide)
  exact Nat.le_trans h1 (by rw [e2]; exact Nat.le_trans h2 (by rw [e3]; exact h3))

/-! ## Rational canonical forms -/

theorem lsm_frac {P q1 q2 D : Nat} (h : P * (D + 1) ≤ (q1 + 1) * (q2 + 1)) :
    Q.Le (mq P * invSucc q1 * invSucc q2) (invSucc D) := by
  have h' := Int.ofNat_le.2 h
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast at h' ⊢; iring_nf; iring_nf at h'; omega

theorem lsm_eqb (F Kg k LF P0 B : Nat) :
    Q.Eqv (mq (F + F) * (mq 2 * invSucc P0) * (mq (Kg * (k + 1) * (k + 1)) + mq LF) * mq B +
        mq (F + F) * (mq 2 * invSucc P0) * (mq (Kg * (k + 1) * (k + 1)) + mq LF) * mq B)
      (mq ((F + F) * 2 * (Kg * (k + 1) * (k + 1) + LF) * B * 2) * invSucc P0 * invSucc 0) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem lsm_eqr (m a LF B : Nat) :
    Q.Eqv (mq (2 * (m + 1)) * invSucc a * (mq (2 * (m + 1)) * invSucc a) * (mq 2 * mq 3) * mq LF * mq B +
        mq (2 * (m + 1)) * invSucc a * (mq (2 * (m + 1)) * invSucc a) * (mq 2 * mq 3) * mq LF * mq B)
      (mq (2 * (m + 1) * (2 * (m + 1)) * (2 * 3) * LF * B * 2) * invSucc a * invSucc a) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem lsm_eqB (BW BF C : Nat) :
    Q.Eqv (mq 4 * (mq BW * (mq 3 * invSucc C) * mq BF) * mq 6) (mq (4 * BW * 3 * BF * 6) * invSucc C * invSucc 0) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-! ## The absolute values -/

theorem lsm_absX (a : Nat) : Q.Le (Q.abs (mq (a + 2) - (hfQ - mq (a + 2)))) (mq (a + 2 + (a + 3))) :=
  Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add (mq_abs_le _)
    (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (lq_abs1 a (a + 3) (Nat.le_refl _)))) (Q.le_of_eqv (mq_addQ _ _)))

theorem lsm_absY {k Kg : Nat} (G : WSide k Kg) : Q.Le (Q.abs (G.y - -G.y)) (mq (k + 2 + (k + 2))) :=
  Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add (wqabs_y G)
    (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (wqabs_ny G))) (Q.le_of_eqv (mq_addQ _ _)))

theorem lsm_absB (B : Nat) :
    Q.Le (Q.abs ((hfQ + invSucc B) - (hfQ - invSucc B)) + Q.abs (invSucc B - -invSucc B)) (mq 6) := by
  have h1 : Q.Le (Q.abs ((hfQ + invSucc B) - (hfQ - invSucc B))) (mq 2 + mq 2) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (lq_abs_hb' B)
      (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (lq_abs_hb B)))
  have h2 : Q.Le (Q.abs (invSucc B - -invSucc B)) (mq 1 + mq 1) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (lq_abs_b B)
      (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (lq_abs_nb B)))
  exact Q.le_trans (Q.add_le_add h1 h2) (by decide)

/-! ## The four error terms -/

theorem lsm_Ebot {k Kg : Nat} (G : WSide k Kg) (a m LF P0 D : Nat)
    (h : (2 ^ (m + 1) + 2 ^ (m + 1)) * 2 * (Kg * (k + 1) * (k + 1) + LF) * (a + 2 + (a + 3)) * 2 * (D + 1) ≤
      (P0 + 1) * (0 + 1)) :
    Q.Le (lcEbot G a m LF (invSucc P0)) (invSucc D) := by
  have hc : Q.Le 0 (mq (2 ^ (m + 1) + 2 ^ (m + 1)) * (mq 2 * invSucc P0) * (mq (Kg * (k + 1) * (k + 1)) + mq LF)) :=
    Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
      (Q.add_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
  have hT := Q.mul_le_mul hc (Q.le_refl _) (Q.abs_nonneg _) (lsm_absX a)
  exact Q.le_trans (Q.add_le_add hT hT) (Q.le_of_eqv_of_le (Q.eqv_symm (lsm_eqb _ _ _ _ _ _)) (lsm_frac h))

theorem lsm_Ert {k Kg : Nat} (G : WSide k Kg) (a m LF D : Nat)
    (h : 2 * (m + 1) * (2 * (m + 1)) * (2 * 3) * LF * (k + 2 + (k + 2)) * 2 * (D + 1) ≤ (a + 1) * (a + 1)) :
    Q.Le (lcErt G a m LF) (invSucc D) := by
  have hc : Q.Le 0 (mq (2 * (m + 1)) * invSucc a * (mq (2 * (m + 1)) * invSucc a) * (mq 2 * mq 3) * mq LF) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
      (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))) (ofInt_nonneg _)
  have hT := Q.mul_le_mul hc (Q.le_refl _) (Q.abs_nonneg _) (lsm_absY G)
  exact Q.le_trans (Q.add_le_add hT hT) (Q.le_of_eqv_of_le (Q.eqv_symm (lsm_eqr _ _ _ _)) (lsm_frac h))

theorem lsm_EB (m a Eb D : Nat)
    (h : 4 * lpBW m (2 * (2 * Eb + 1) + 1) 2 * 3 * lcBF * 6 * (D + 1) ≤ (lcC a + 1) * (0 + 1)) :
    Q.Le (lcEB m a Eb) (invSucc D) := by
  have hc : Q.Le 0 (mq 4 * (mq (lpBW m (2 * (2 * Eb + 1) + 1) 2) * (mq 3 * invSucc (lcC a)) * mq lcBF)) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _)
      (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (ofInt_nonneg _))
  exact Q.le_trans (Q.mul_le_mul hc (Q.le_refl _) (Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)) (lsm_absB _))
    (Q.le_of_eqv_of_le (Q.eqv_symm (lsm_eqB _ _ _)) (lsm_frac h))

theorem lsm_five (N : Nat) : Q.Le (mq 5 * invSucc (20 * N + 19)) (invSucc (4 * N + 3)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem lsm_sum {N : Nat} {e1 e2 e3 e4 : Q} (h1 : Q.Le e1 (invSucc (4 * N + 3))) (h2 : Q.Le e2 (invSucc (4 * N + 3)))
    (h3 : Q.Le e3 (invSucc (4 * N + 3))) (h4 : Q.Le e4 (invSucc (4 * N + 3))) :
    Q.Le (e1 + (e2 + e3) + e4) (invSucc N) := by
  refine Q.le_trans (Q.add_le_add (Q.add_le_add h1 (Q.add_le_add h2 h3)) h4) ?_
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast; iring_nf; omega

/-! ## The damping bound `e^{c(X² − y²)} ≤ 2^{−L}` -/

theorem lsm_expQ {X K1 L : Nat} (h : X * X + L * (X * X + 1) ≤ K1 * K1) :
    Q.Le (invSucc (X * X) * (mq X * mq X) + -(invSucc (X * X) * (mq K1 * mq K1))) (-(mq L)) := by
  have h' := Int.ofNat_le.2 (Nat.mul_le_mul_right (X * X + 1) h)
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
  push_cast at h' ⊢; iring_nf; iring_nf at h'; omega

theorem lsm_expy {X K1 : Nat} {y : Q} (hy : Q.Le (mq K1) y) :
    Q.Le (invSucc (X * X) * (mq X * mq X) + -(invSucc (X * X) * (y * y)))
      (invSucc (X * X) * (mq X * mq X) + -(invSucc (X * X) * (mq K1 * mq K1))) :=
  Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _)
    (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (Q.mul_le_mul (ofInt_nonneg _) hy (ofInt_nonneg _) hy)))

theorem lsm_heb {X K1 L P0 : Nat} {y : Q} (hy : Q.Le (mq K1) y) (h : X * X + L * (X * X + 1) ≤ K1 * K1)
    (hP : P0 + 1 = 2 ^ L) :
    R.Le (R.exp (R.ofQ (invSucc (X * X) * (mq X * mq X) + -(invSucc (X * X) * (y * y))))) (R.ofQ (invSucc P0)) := by
  have hq := Q.le_trans (lsm_expy (X := X) hy) (lsm_expQ h)
  have h2 : R.Le (R.ofQ (mq (P0 + 1))) (R.exp (R.ofQ (mq L))) := by rw [hP]; exact exp_ge_two_pow L
  exact R.le_trans (R.exp_mono (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq L)))
    (e2 := .neg (.const (mq L))) fun v => by qrc)))) (le_expneg h2)

/-! ## The log growth of `ξ′/ξ` -/

theorem lsm_tree (b1 b2 b3 c1 d1 d2 d3 d4 d5 : Q) (x y : R) :
    R.Eqv (R.ofQ b1 + ((R.ofQ b2 + (R.ofQ c1 + (x + y + R.ofQ 2 + (R.ofQ d1 + R.ofQ d2) + R.ofQ d3) + R.ofQ d4 +
        R.ofQ d5)) + R.ofQ b3))
      (x + (y + R.ofQ (b1 + (b2 + (c1 + 2 + d1 + d2 + d3 + d4 + d5) + b3)))) :=
  RE.eqv [x, y] (e1 := .add (.const b1) (.add (.add (.const b2) (.add (.add (.add (.const c1)
      (.add (.add (.add (.add (.var 0) (.var 1)) (.const 2)) (.add (.const d1) (.const d2))) (.const d3))) (.const d4))
        (.const d5))) (.const b3)))
    (e2 := .add (.var 0) (.add (.var 1) (.const (b1 + (b2 + (c1 + 2 + d1 + d2 + d3 + d4 + d5) + b3))))) fun v => by qrc

/-- The constant part of `lfB`. -/
abbrev lsmLq : Q :=
  mq (8 + 16) + (mq 4 + (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1) + 2 + mq 1 +
    mq (2 * (2 * 1 + 1 + 1)) + mq 1 + mq (8 * (Z0 + 1)) + mq (2 * (3 + 1))) + mq (578 * 2))

theorem lsm_lnat3 : R.Le (R.lnat (2 * 1 + 1)) (R.ofQ (mq 2)) := lnat_le_pow2 (by decide)

theorem lsm_mq3 (t B : Nat) :
    R.Eqv (R.ofQ (mq t) + (R.ofQ (mq 2) + R.ofQ (mq B))) (R.ofQ (mq (2 + B + t))) :=
  RE.eqv [] (e1 := .add (.const (mq t)) (.add (.const (mq 2)) (.const (mq B)))) (e2 := .const (mq (2 + B + t)))
    fun v => by qrc

theorem lsm_lfB {S t : Nat} (h : S + (Z0 + 1) + 2 + 1 ≤ 2 ^ t) :
    R.Le (lfB S) (R.ofQ (mq (2 + R.bound (R.ofQ lsmLq) + t))) := by
  have e := lsm_tree (mq (8 + 16)) (mq 4) (mq (578 * 2)) (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1))
    (mq 1) (mq (2 * (2 * 1 + 1 + 1))) (mq 1) (mq (8 * (Z0 + 1))) (mq (2 * (3 + 1))) (R.lnat (S + (Z0 + 1) + 2))
    (R.lnat (2 * 1 + 1))
  have h2 : R.Le (R.lnat (S + (Z0 + 1) + 2) + (R.lnat (2 * 1 + 1) + R.ofQ lsmLq))
      (R.ofQ (mq t) + (R.ofQ (mq 2) + R.ofQ (mq (R.bound (R.ofQ lsmLq))))) :=
    R.add_le_add (lnat_le_pow2 h) (R.add_le_add lsm_lnat3 (le_bound_mq _))
  exact R.le_trans (R.le_of_eqv e) (R.le_trans h2 (R.le_of_eqv (lsm_mq3 _ _)))

/-- **`L_C`**: `lfB S ≤ L_C + t` whenever `S + Z₀ + 4 ≤ 2^t` (the constant kept opaque). -/
theorem lsm_lfC : ∃ LC : Nat, ∀ {S t : Nat}, S + (Z0 + 1) + 2 + 1 ≤ 2 ^ t → R.Le (lfB S) (R.ofQ (mq (LC + t))) :=
  ⟨2 + R.bound (R.ofQ lsmLq), fun h => lsm_lfB h⟩

/-! ## The parameter choice -/

set_option maxHeartbeats 1000000 in
/-- `Cx.li_small` with the constants (`K_z` of the good heights, `A` of the Taylor bound, `L_C` of `lfB`) as
  hypotheses. -/
theorem lsm_main (hRH : RiemannHypothesis) {Kz : Nat} (hKz : ∀ k, 1 ≤ k → Nonempty (ZSide k Kz)) {A : Nat}
    (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A))) {LC : Nat}
    (hLC : ∀ {S t : Nat}, S + (Z0 + 1) + 2 + 1 ≤ 2 ^ t → R.Le (lfB S) (R.ofQ (mq (LC + t)))) (m N : Nat) :
    R.Le (-(R.ofQ (invSucc N))) (c2pi * ofR (liL (m + 1))).im := by
  obtain ⟨Eb, hEb⟩ : ∃ Eb, 8 * (2 * A + 1) + ωh 1 ≤ Eb := ⟨_, Nat.le_refl _⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 72 * (lpBW m (2 * (2 * Eb + 1) + 1) 2 * lcBF * (4 * N + 3 + 1)) +
      3648 * ((m + 1) * (m + 1) * (LC + Z0 + 14) * (4 * N + 3 + 1)) +
      56 * (2 ^ (m + 1) * ((1369 * KZw Kz + (LC + Z0 + 14)) * (4 * N + 3 + 1))) + 2 * (m + 1) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ u := ⟨_, rfl⟩
  have hpu : u + 1 ≤ p := hp ▸ Nat.lt_two_pow_self
  have hp1 := lsm_p1 hpu
  obtain ⟨s, hs⟩ : ∃ s, s = u + u + u := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ s := ⟨_, rfl⟩
  have hap : a = p * p * p := by rw [ha, hs, hp]; exact lsm_pow3 u
  have hpa : p ≤ a := hap ▸ lsm_p3 hp1
  have ha1 : 1 ≤ a := Nat.le_trans hp1 hpa
  obtain ⟨L, hL⟩ : ∃ L, L = s + s + s + s + 4 := ⟨_, rfl⟩
  have hL12 := lsm_L hs hL
  obtain ⟨k, hk⟩ : ∃ k, k = (a + 2) * (L + 1) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ lsm_k1 a L
  obtain ⟨Zs⟩ := hKz k hk1
  have G := wside_of_zside Zs
  obtain ⟨t, ht⟩ : ∃ t, t = s + s + Z0 + 8 := ⟨_, rfl⟩
  have ht6 := lsm_t hs ht
  obtain ⟨P0, hP0d⟩ : ∃ P0, P0 = 2 ^ L - 1 := ⟨_, rfl⟩
  have hP0 : P0 + 1 = 2 ^ L := by rw [hP0d]; exact Nat.sub_add_cancel Nat.one_le_two_pow
  have hP0' : P0 + 1 = a * a * a * a * 16 := by rw [hP0, hL, ha]; exact lsm_powL s
  -- the log growth of `ξ′/ξ`
  have hkb := lsm_k hpu ha1 hL12 hk
  have hkb' := lsm_k' hpu ha1 hL12 hk
  have hq : Z0 + 1 ≤ 2 ^ Z0 := Nat.lt_two_pow_self
  have h2t : a * a * 2 ^ Z0 * 256 = 2 ^ t := by rw [ht, ha]; exact (lsm_powt s Z0).symm
  have hlog : 2 * lcM a k + 1 + 1 + (Z0 + 1) + 2 + 1 ≤ 2 ^ t := h2t ▸ lsm_log hp1 hpa hkb hq
  have hLF2 := hLC hlog
  have hLF1 := hLC (lsm_log' hlog)
  -- the damping factor
  have hy : (a + 2) * (a + 2) + L * ((a + 2) * (a + 2) + 1) ≤ (k + 1) * (k + 1) := by
    rw [hk]; exact lsm_y (Nat.succ_le_succ (Nat.zero_le _))
  have heb := lsm_heb G.ylo hy hP0
  have hn := lsm_hn (lsm_u4 hu) hpu hpa
  have hc := li_contour hRH G m a (20 * N + 19) hn hA hEb (invSucc_nonneg P0) hLF1 hLF2 heb
  -- the four error terms
  have hLFb : LC + t ≤ (LC + Z0 + 14) * p := lsm_LF hpu ht6
  have e1 := lsm_five N
  have e2 := lsm_Ebot G a m (LC + t) P0 (4 * N + 3) (lsm_bot (lsm_u3 hu) hpu hLFb hkb' hap hP0')
  have e3 := lsm_Ert G a m (LC + t) (4 * N + 3) (lsm_rt (lsm_u2 hu) hpu hLFb hkb hap)
  have e4 := lsm_EB m a Eb (4 * N + 3) (lsm_nEB (lsm_u1 hu) hpu hpa)
  have hQ := lsm_sum e1 e2 e3 e4
  exact R.le_trans (R.neg_le_neg (R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _))
    R.ofQ_add)) (R.ofQ_le hQ))) hc

/-- **Under RH, `Im(2πi λ_{m+1}) ≥ −1/(N+1)` for every `N`** (the damped contour with the parameters above). -/
theorem li_small (hRH : RiemannHypothesis) (m N : Nat) :
    R.Le (-(R.ofQ (invSucc N))) (c2pi * ofR (liL (m + 1))).im := by
  obtain ⟨Kz, hKz⟩ := zside_exists
  obtain ⟨A, hA⟩ := lxd_hA
  obtain ⟨LC, hLC⟩ := lsm_lfC
  exact lsm_main hRH hKz hA hLC m N

/-- **RH ⇒ `λ_n ≥ 0` for every `n ≥ 1`** (Li's coefficients). A consequence of RH; RH is open. -/
theorem rh_li_nonneg : RiemannHypothesis → ∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n) :=
  rh_li_nonneg_of li_small

end Cx

end TDLean.Constructive

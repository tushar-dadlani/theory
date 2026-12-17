/-
  TDLean.Constructive.CxHardyThm -- **Hardy's theorem: infinitely many zeros of `ζ` on the critical line**.

  For every `T` there is `γ ≥ T` with `ζ(½ + iγ) = 0` (`Cx.hardy_inf`), with every parameter of the argument chosen
  explicitly: the window from local non-vanishing of `Ξ` (`hardy_window`), then `n`, `K`, `J`, `L`, `k_η`, `k_g` so that
  the gap holds (`hardy_gap`), and the grid search returns the sign change (`hardy_of_gap`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyGap
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem e8c_le {U L Lw qX : Nat} (hU : U + 1 = 1 + 4 * (L + 1)) (hLe8 : hE8 * ((2 * Lw + 2) * (qX + 1)) ≤ L + 1 + 1) :
    R.Le (e8 U) (R.ofQ (invSucc (2 * Lw + 1)) * R.ofQ (invSucc qX)) := by
  refine R.le_trans (e8_le U L hU) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))))
  unfold hE8 at hLe8; generalize E1 = e at hLe8 ⊢
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have k := Int.ofNat_le.mpr hLe8; push_cast at k ⊢
  have e1 : (8 * (9 * (256 * (e : Int)))) * 1 * ((2 * (Lw : Int) + 1 + 1) * ((qX : Int) + 1)) =
      8 * (9 * (256 * (e : Int))) * ((2 * (Lw : Int) + 2) * ((qX : Int) + 1)) := by iring
  rw [e1, Int.one_mul, Int.one_mul]; exact k

theorem gp_end (lo w D : Nat) : Q.Eqv (gHp (mq lo) w (D * (w + 1))) (mq (lo + D)) := by
  unfold gHp Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem hEb_of {E B : Nat} {b : Q} (hb0 : Q.Le 0 b) (hb : Q.Le b (mq B)) (h : 2 * (B * B) ≤ E + 1) :
    Q.Le (invSucc E * (b * b)) (invSucc 1) := by
  have sq : R.Le (R.ofQ (b * b)) (R.ofQ (mq (B * B))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.le_trans (rmul_le2 (R.ofQ_le hb) (R.ofQ_le hb) (mq_nn B) (R.ofQ_le hb0))
      (R.le_of_eqv (mqmul _ _)))
  refine Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg E) (R.ofQ_le_reflect sq)) ?_
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have k := Int.ofNat_le.mpr h; push_cast at k ⊢
  have e1 : (1 : Int) * ((B : Int) * (B : Int)) * 2 = 2 * ((B : Int) * B) := by iring
  rw [e1, Int.mul_one, Int.one_mul]; exact k

theorem qle_sub_of {x y d e : Q} (h : Q.Le (x + d) y) (he : Q.Le e d) : Q.Le x (y + -e) :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ x, R.ofQ d] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    fun v => by qring)) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_add _ _))) (R.ofQ_le h))
      (R.neg_le_neg (R.ofQ_le he))) (R.le_of_eqv (R.eqv_symm (qofQ_sub _ _)))))

theorem qle_add_of {x y d e : Q} (h : Q.Le x (y + -d)) (he : Q.Le e d) : Q.Le (x + e) y :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_add _ _)) (R.le_trans (R.add_le_add (R.le_trans (R.ofQ_le h) (R.le_of_eqv (qofQ_sub _ _)))
    (R.ofQ_le he)) (R.le_of_eqv (RE.eqv [R.ofQ y, R.ofQ d] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0)
      fun v => by qring))))

theorem mq_le_q {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; simp only []; have := Int.ofNat_le.mpr h; push_cast at this ⊢; rw [Int.mul_one, Int.mul_one]; exact this

theorem mq_lt_q {a b : Nat} (h : a < b) : Q.Lt (mq a) (mq b) := by
  unfold Q.Lt mq ofInt; simp only []; have := Int.ofNat_lt.mpr h; push_cast at this ⊢; rw [Int.mul_one, Int.mul_one]; exact this

theorem qlt_pm {x w : Q} (h : Q.Lt 0 w) : Q.Lt (x + -w) (x + w) := by
  unfold Q.Lt at h ⊢; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl] at h ⊢
  have hx := x.den_pos_int; have hw := w.den_pos_int
  have wp : 0 < w.num := by omega
  have p0 : 0 < w.num * (x.den : Int) * ((x.den : Int) * (w.den : Int)) :=
    Int.mul_pos (Int.mul_pos wp hx) (Int.mul_pos hx hw)
  push_cast
  have e : (x.num * (w.den : Int) + w.num * (x.den : Int)) * ((x.den : Int) * (w.den : Int)) =
      (x.num * (w.den : Int) + -w.num * (x.den : Int)) * ((x.den : Int) * (w.den : Int)) +
        2 * (w.num * (x.den : Int) * ((x.den : Int) * (w.den : Int))) := by iring
  rw [e]; omega

theorem nat_j {X q t j : Nat} (h : j = X + q + t) : X ≤ j + 1 ∧ q + t ≤ j := ⟨by omega, by omega⟩

theorem nat_K (j D : Nat) : ∃ K, K + 1 = 81 * (j + 1) * (D + 1) :=
  ⟨81 * (j + 1) * (D + 1) - 1, Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (show 0 < 81 by decide) (Nat.succ_pos j)) (Nat.succ_pos D))⟩

theorem nat_K2 {j D K : Nat} (h : K + 1 = 81 * (j + 1) * (D + 1)) : 79 ≤ K ∧ j ≤ K := by
  have a : j + 1 ≤ 81 * (j + 1) * (D + 1) :=
    Nat.le_trans (Nat.le_mul_of_pos_left (j + 1) (by decide : 0 < 81)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have b : 81 ≤ 81 * (j + 1) * (D + 1) :=
    Nat.le_trans (Nat.le_mul_of_pos_right 81 (Nat.succ_pos j)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact ⟨by omega, by omega⟩

theorem hEp_ge (K : Nat) : 16 * (K + 1) ≤ hEp K := by
  unfold hEp; have : 1 ≤ (hXi K + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc 16 * (K + 1) = 16 * 1 * (K + 1) := by iring
    _ ≤ 16 * (hXi K + 1) ^ 2 * (K + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)

theorem nat_N (H J : Nat) (hH : 1 ≤ H) (hJ : 1 ≤ J) : ∃ N, N + 1 = H * J ∧ H - 1 ≤ N ∧ H ≤ N + 1 := by
  have : 1 ≤ H * J := Nat.mul_pos hH hJ
  have h2 : H ≤ H * J := Nat.le_mul_of_pos_right _ hJ
  exact ⟨H * J - 1, Nat.sub_add_cancel this, by omega, by omega⟩

theorem nat_L (a b c : Nat) : a ≤ a + b + c + 1 + 1 ∧ b ≤ a + b + c + 1 + 1 ∧ c ≤ a + b + c + 1 + 1 :=
  ⟨by omega, by omega, by omega⟩

theorem nat_sq (t : Nat) : t + 1 ≤ (t + 1) * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)

theorem chainN {tl qX K Ep N T : Nat} (h1 : tl + 1 ≤ qX) (h2 : qX + (T + 1) ≤ K) (h3 : 16 * (K + 1) ≤ Ep) (h4 : Ep ≤ N + 1) :
    tl + 1 < N + 1 ∧ T + 1 < N + 1 ∧ 2 * qX ≤ Ep ∧ T + 1 ≤ K ∧ qX ≤ K :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem gridH_lo (T N w : Nat) : Q.Le (-(mq (N + 1))) (mq (T + 1) + -(invSucc w + invSucc w)) := by
  have i2 : Q.Le (invSucc w + invSucc w) (mq 2) := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_add _ _))
    (R.le_trans (R.add_le_add (R.ofQ_le (invSucc_le_one w)) (R.ofQ_le (invSucc_le_one w))) (R.le_of_eqv (R.eqv_trans
      (R.eqv_symm (qofQ_add _ _)) (R.ofQ_eqv (by decide))))))
  refine Q.le_trans ?_ (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_refl _)
    (R.neg_le_neg (R.ofQ_le i2))) (R.le_of_eqv (R.eqv_symm (qofQ_sub _ _))))))
  unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega

theorem hT1_of {n K T : Nat} (h : T ≤ K) : Q.Le (hH n K * mq T) (mq 1) := by
  have k : T ≤ 8 * (n + 1) * (K + 1) + 1 := by
    have : K + 1 ≤ 8 * (n + 1) * (K + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos n))
    omega
  unfold Q.Le hH mq ofInt invSucc; simp only [mul_num, mul_den]
  have k' := Int.ofNat_le.mpr k; push_cast at k' ⊢; rw [Int.mul_one]; simpa using k'

theorem hh2_of (n K : Nat) : Q.Le (invSucc 1 * hH n K) (mq 1) :=
  Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg 1) (invSucc_le_one _)) (by decide)

theorem negT_lt (T : Nat) : Q.Lt (-(mq (T + 1))) (mq (T + 1)) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

theorem nat38 (K : Nat) : 3 ≤ 8 * K + 7 := by omega

theorem nat3K (K : Nat) : 3 * (K + 1) ≤ 8 * K + 7 := by omega

/-- **Hardy's theorem**: `ζ(½ + iγ) = 0` for some `γ ≥ T`, every `T`. -/
theorem hardy_inf (T0 : Nat) : ∃ γ : R, R.Le (R.ofQ (mq T0)) γ ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) := by
  obtain ⟨σ, t0, Lw, hσ', hlo, hhi, hwin0⟩ := hardy_window (T0 + 1)
  -- the window
  have w4 : Q.Le (invSucc (xiω (4 * (Cbd 3 + 1) * (T0 + 1 + 1) + 1 + 2) (2 * Lw + 1) + 3)) (invSucc 3) := invSucc_anti (Nat.le_add_left 3 _)
  generalize hlw : xiω (4 * (Cbd 3 + 1) * (T0 + 1 + 1) + 1 + 2) (2 * Lw + 1) + 3 = lw at w4 hwin0
  generalize htl : 4 * (Cbd 3 + 1) * (T0 + 1 + 1) + 1 = tl at hlo hhi hlw
  have ha_tl : Q.Le (mq tl) (t0 + -invSucc lw) := qle_sub_of hlo w4
  have hb_tl : Q.Le (t0 + invSucc lw) (mq (tl + 1)) := qle_add_of hhi w4
  have hT1tl : T0 + 1 + 1 ≤ tl := by
    rw [← htl]; have : T0 + 1 + 1 ≤ 4 * (Cbd 3 + 1) * (T0 + 1 + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ha : Q.Le (mq (4 * (Cbd 3 + 1) * (T0 + 1 + 1))) (t0 + -invSucc lw) := Q.le_trans (mq_le_q (by omega)) ha_tl
  have hTa : Q.Le (mq (T0 + 1)) (t0 + -invSucc lw) := Q.le_trans (mq_le_q (by omega)) ha_tl
  have ha1 : Q.Le 1 (t0 + -invSucc lw) := Q.le_trans (show Q.Le 1 (mq 1) by decide) (Q.le_trans (mq_le_q (by omega)) ha_tl)
  have a0 : Q.Le 0 (t0 + -invSucc lw) := Q.le_trans (by decide) ha1
  have l45 : Q.Lt (t0 + -invSucc lw) (t0 + invSucc lw) := qlt_pm (xi_pos lw)
  -- `n`
  obtain ⟨qX, hqX⟩ : ∃ q, q = (tl + 1) * (tl + 1) := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = 8 * hZw Lw lw qX * (eB (T0 + 1) * (2 * bH0 + 1) * (2 * (T0 + 1))) := ⟨_, rfl⟩
  have hn : 8 * hZw Lw lw qX * (eB (T0 + 1) * (2 * bH0 + 1) * (2 * (T0 + 1))) ≤ 2 ^ (n + 1) := by
    rw [← hn_def]; exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  -- `K`
  obtain ⟨Xj, hXj⟩ : ∃ X, X = (hCq n Lw lw qX * hCx n) * (81 * (2 * (n + 1) + 12 + 1)) ^ (2 * (n + 1) + 12) := ⟨_, rfl⟩
  obtain ⟨j, hj_def⟩ : ∃ j, j = Xj + qX + (T0 + 1) := ⟨_, rfl⟩
  have hj : (hCq n Lw lw qX * hCx n) * (81 * (2 * (n + 1) + 12 + 1)) ^ (2 * (n + 1) + 12) ≤ j + 1 := by
    rw [← hXj]; exact (nat_j hj_def).1
  obtain ⟨K, hKj⟩ : ∃ K, K + 1 = 81 * (j + 1) * (2 * (n + 1) + 12 + 1) := nat_K j _
  have hK79 : 79 ≤ K := (nat_K2 hKj).1
  have hKq : qX + (T0 + 1) ≤ K := Nat.le_trans (nat_j hj_def).2 (nat_K2 hKj).2
  -- `E`, `J`, `N`
  have hEp1 := hEp_pos K
  have hEpK := hEp_ge K
  obtain ⟨J, hJ_def⟩ : ∃ J, J = 16 * hQP n K Lw lw qX * (36 * (128 * E1) * (2 ^ (n + 1) * (353 * (K + 1) ^ 2))) := ⟨_, rfl⟩
  have hJ : 16 * hQP n K Lw lw qX * (36 * (128 * E1) * (2 ^ (n + 1) * (353 * (K + 1) ^ 2))) ≤ J + 1 := by
    rw [← hJ_def]; exact Nat.le_succ J
  have hJ1 : 1 ≤ J := by
    rw [hJ_def]; exact Nat.mul_pos (Nat.mul_pos (by decide) (hQP_pos _ _ _ _ _)) (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.mul_pos (by decide) (Nat.succ_pos _))) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide)
        (Nat.pow_pos (Nat.succ_pos K)))))
  obtain ⟨N, hNJ, hEN, hEpN⟩ := nat_N (hEp K) J hEp1 hJ1
  have hN : N + 1 = (hEp K - 1 + 1) * J := by rw [Nat.sub_add_cancel hEp1]; exact hNJ
  have hsq := nat_sq tl
  obtain ⟨c1, c2, c3, c4, c5⟩ := chainN (hqX ▸ hsq) hKq hEpK hEpN
  have hbN : Q.Le (t0 + invSucc lw) (mq (N + 1)) := Q.le_trans hb_tl (mq_le_q (Nat.le_of_lt c1))
  have l56 : Q.Lt (t0 + invSucc lw) (mq (N + 1)) := Q.lt_of_le_of_lt hb_tl (mq_lt_q c1)
  have hTN : T0 + 1 ≤ N + 1 := Nat.le_of_lt c2
  have b0 : Q.Le 0 (t0 + invSucc lw) := Q.le_trans a0 (Q.le_of_lt l45)
  have hEb : Q.Le (invSucc (hEp K - 1) * ((t0 + invSucc lw) * (t0 + invSucc lw))) (invSucc 1) :=
    hEb_of b0 hb_tl (by rw [Nat.sub_add_cancel hEp1, ← hqX]; exact c3)
  -- `L`, `U`, `k_η`, `k_g`
  obtain ⟨Lx, hLx⟩ : ∃ x, x = hE8 * ((2 * Lw + 2) * (qX + 1)) := ⟨_, rfl⟩
  obtain ⟨Ly, hLy⟩ : ∃ x, x = 16 * hQP n K Lw lw qX * (2 ^ (n + 1) * (256 * eB (1 * (N + 1)) * eB (N + 1) * bHD 0 (8 * K + 7) * (N + 1))) :=
    ⟨_, rfl⟩
  obtain ⟨Lz, hLz⟩ : ∃ x, x = 2 * (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N) * hE8) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Lx + Ly + Lz := ⟨_, rfl⟩
  obtain ⟨bx, by', bz⟩ := nat_L Lx Ly Lz
  have hLe8 : hE8 * ((2 * Lw + 2) * (qX + 1)) ≤ L + 1 + 1 := by rw [hL, ← hLx]; exact bx
  have hLA : 2 * (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N) * hE8) ≤ L + 1 + 1 := by rw [hL, ← hLz]; exact bz
  obtain ⟨U, hU_def⟩ : ∃ U, U = 4 * (L + 1) := ⟨_, rfl⟩
  have hU : U + 1 = 1 + 4 * (L + 1) := by rw [hU_def, Nat.add_comm]
  have hL3 : 16 * hQP n K Lw lw qX * (2 ^ (n + 1) * (256 * eB (1 * (N + 1)) * eB (N + 1) * bHD (U + 3) (8 * K + 7) * (N + 1))) ≤
      L + 1 + 1 := by
    show 16 * hQP n K Lw lw qX * (2 ^ (n + 1) * (256 * eB (1 * (N + 1)) * eB (N + 1) * bHD 0 (8 * K + 7) * (N + 1))) ≤ L + 1 + 1
    rw [hL, ← hLy]; exact by'
  obtain ⟨kη, hkη⟩ : ∃ k, k = 2 * (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N) * 32) := ⟨_, rfl⟩
  have hη : 2 * (16 * hQP n K Lw lw qX * (3 * (N + 1) * hWb n N) * 32) ≤ kη + 1 := by rw [← hkη]; exact Nat.le_succ _
  obtain ⟨kg, hkg_def⟩ : ∃ k, k = 16 * hQP n K Lw lw qX := ⟨_, rfl⟩
  have hkg : 16 * hQP n K Lw lw qX ≤ kg + 1 := by rw [← hkg_def]; exact Nat.le_succ _
  -- `p ≈ π/2`
  obtain ⟨p, hp_def⟩ : ∃ p, p = R.piHalf.seq (8 * K + 7) := ⟨_, rfl⟩
  have hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc (8 * K + 7))) := by rw [hp_def]; exact R.abs_sub_seq _ _
  have hgap := hardy_gap (U + 3) hp hK79 ha ha1 hTa hbN hTN hEb hn hKj hj hN hJ hU hL3 hLe8 hLA hη hkg
  -- the strip and the family
  obtain ⟨hy1', hcos', hy0', hy', hy10'⟩ := strip_par hp
  obtain ⟨hξ, hξ0, hξ1⟩ := xi_par K
  obtain ⟨hp1, hp2⟩ := p_bounds hp
  have hfam := fun (j : Int) h1 h2 => hfam_par hp1 hp2 (n := n) hK79 j h1 h2
  have hβ0 : Q.Le 0 (bJ (hα p K) (hH n K) 0) := half_nn (hfam_par hp1 hp2 (n := n) hK79 (0 : Int)
    (by rw [Int.sub_zero]; exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (by rw [Int.sub_zero]; exact Int.natCast_nonneg _)).2.1
  -- the grid
  obtain ⟨Gm, hGm⟩ : ∃ G, G = (N + 1 - (T0 + 1)) * (2 * xiω (N + 1) kη + 1 + 1) := ⟨_, rfl⟩
  have gE : Q.Eqv (gHp (mq (T0 + 1)) (2 * xiω (N + 1) kη + 1) Gm) (mq (N + 1)) := by
    rw [hGm]; refine Q.eqv_trans (gp_end _ _ _) ?_; rw [Nat.add_sub_of_le hTN]; exact Q.eqv_refl _
  -- the window inequalities
  have hwin : ∀ τ, R.Le (R.ofQ (t0 + -invSucc lw)) τ → R.Le τ (R.ofQ (t0 + invSucc lw)) →
      R.Le (R.ofQ (invSucc (2 * Lw + 1))) (R.ofQ σ * RXi τ) := fun τ a b => hwin0 τ (R.abs_le_of_both
    (R.le_trans (R.add_le_add (R.le_trans b (R.le_of_eqv (qofQ_add _ _))) (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.ofQ t0,
      R.ofQ (invSucc lw)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring)))
    (R.le_trans (R.le_of_eqv (RE.eqv [τ, R.ofQ t0] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0)))
      fun v => by qring)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_sub _ _))) a)))
        (R.le_of_eqv (RE.eqv [R.ofQ t0, R.ofQ (invSucc lw)] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
          (e2 := .var 1) fun v => by qring)))))
  have hXQ : ∀ τ, R.Le (R.ofQ (t0 + -invSucc lw)) τ → R.Le τ (R.ofQ (t0 + invSucc lw)) →
      R.Le (R.ofQ (invSucc 3) + τ * τ) (R.ofQ (mq (qX + 1))) := fun τ a b => by
    have t0' : R.Le (R.ofQ 0) τ := R.le_trans (R.ofQ_le a0) a
    have t1 : R.Le τ (R.ofQ (mq (tl + 1))) := R.le_trans b (R.ofQ_le hb_tl)
    have sq := R.le_trans (rmul_le2 t1 t1 (mq_nn _) t0') (R.le_of_eqv (mqmul _ _))
    refine R.le_trans (R.add_le_add (R.ofQ_le (show Q.Le (invSucc 3) (mq 1) by decide)) sq) (R.le_of_eqv ?_)
    rw [hqX]; exact R.eqv_trans (RE.eqv [R.ofQ (mq 1), R.ofQ (mq ((tl + 1) * (tl + 1)))] (e1 := .add (.var 0) (.var 1))
      (e2 := .add (.var 1) (.var 0)) fun v => by qring) (mqadd _ _)
  have hL1 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (R.ofQ (invSucc (2 * Lw + 1)) * R.ofQ (invSucc qX)) + -e8 U) := by
    have e := e8c_le hU hLe8
    have c0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * Lw + 1)) * R.ofQ (invSucc qX)) :=
      R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (invSucc_nonneg _))
    refine R.le_trans c0 (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc (2 * Lw + 1)) * R.ofQ (invSucc qX)] (e1 := .var 0)
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.var 0))) fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _)
        (R.neg_le_neg e)))
  -- the bounds `≤ M`
  have hNM : N + 1 ≤ (N + 1) + (U + 1) := Nat.le_add_right _ _
  have hUM : U + 1 ≤ (N + 1) + (U + 1) := Nat.le_add_left _ _
  have hTM' : T0 + 1 ≤ (N + 1) + (U + 1) := Nat.le_trans hTN hNM
  have absQ : ∀ {x : Q}, Q.Le 0 x → Q.Le x (mq (N + 1)) → Q.Le (Q.abs x) (mq ((N + 1) + (U + 1))) := fun {x} h0 h1 =>
    Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h0)) (Q.le_trans h1 (mq_le_q hNM))
  obtain ⟨γ, hγ, hz⟩ := hardy_of_gap (U + 3) hy0' hcos' hy' (nat38 K) (Nat.le_refl _) hy1' hy10'
    hEN (Nat.le_refl _) (Nat.le_succ _) hU (negmq_abs_le' hNM) (mq_abs_le' hNM) (negmq_abs_le' hUM) (mq_abs_le' hUM)
    (invSucc_nonneg _) hβ0 n hK79 (nat3K K) hp hξ0 hξ1 hξ hfam hσ'
    (negmq_abs_le' hTM') (mq_abs_le' hTM') (absQ a0 (Q.le_trans (Q.le_of_lt l45) hbN)) (absQ b0 hbN) a0
    (negmq_ltN c2) (negT_lt T0) (Q.lt_of_lt_of_le (mq_lt_q (Nat.lt_of_succ_le hT1tl)) ha_tl) l45 l56 (hT1_of c4) (hh2_of n K)
    (xi_pos _) hXQ hwin hL1 (gridH_lo T0 N _) (Q.le_of_eqv gE) (Q.le_of_eqv (Q.eqv_symm gE)) hgap
  exact ⟨γ, R.le_trans (R.ofQ_le (mq_le_q (Nat.le_succ T0))) hγ, hz⟩

end Cx

end TDLean.Constructive

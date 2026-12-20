/-
  TDLean.Constructive.CxSelFin3 -- **H5d (Selberg): the balance conditions and the count** (W713).

  On the schedule (W710–W712), with the main-term constant `G` kept abstract (`G = 8` since W716, `6^{n_G}` before) (`1 ≤ G ≤ 2^{80i}`) and
  Selberg's condition `2^{52}G²c_S ≤ 2^a`, the remaining hypotheses of `selberg_sched` hold for explicit choices:
  the threshold `θ = 1/(2^{10i+20}Gr)`, `δ_l = θ/2`, the decision indices `kk + 1 = n + 1 = 2^{10i+24}Gr`, the race weights
  `λ = 1/(2^{10i+10}G·24r)` and `ν = 2^{50}Gc_S·2^{−10i}`. All rational comparisons are reduced to natural numbers through
  fractions `A/B` (`sfr`, `sfr_le`, `sfr_mul`, `sfr_add`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelFin2
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Fractions -/

/-- The rational `A/B` (for `B ≥ 1`). -/
abbrev sfr (A B : Nat) : Q := mq A * invSucc (B - 1)

theorem sfr_le {A B C D : Nat} (hB : 1 ≤ B) (hD : 1 ≤ D) (h : A * D ≤ C * B) : Q.Le (sfr A B) (sfr C D) := by
  have e1 : B - 1 + 1 = B := by omega
  have e2 : D - 1 + 1 = D := by omega
  unfold sfr Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; rw [e1, e2]
  have hZ := Int.ofNat_le.mpr h; push_cast at hZ ⊢; simp only [Int.mul_one, Int.one_mul]; exact hZ

theorem sfr_mul {A B C D : Nat} (hB : 1 ≤ B) (hD : 1 ≤ D) : Q.Eqv (sfr A B * sfr C D) (sfr (A * C) (B * D)) := by
  have e1 : B - 1 + 1 = B := by omega
  have e2 : D - 1 + 1 = D := by omega
  have e3 : B * D - 1 + 1 = B * D := by have := Nat.mul_pos hB hD; omega
  unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; rw [e1, e2, e3]; push_cast; iring

theorem sfr_add {A B C D : Nat} (hB : 1 ≤ B) (hD : 1 ≤ D) : Q.Eqv (sfr A B + sfr C D) (sfr (A * D + C * B) (B * D)) := by
  have e1 : B - 1 + 1 = B := by omega
  have e2 : D - 1 + 1 = D := by omega
  have e3 : B * D - 1 + 1 = B * D := by have := Nat.mul_pos hB hD; omega
  unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; rw [e1, e2, e3]; push_cast; iring

theorem sfr_mq (A : Nat) : Q.Eqv (mq A) (sfr A 1) := by
  unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem sfr_inv (k : Nat) : Q.Eqv (invSucc k) (sfr 1 (k + 1)) := by
  unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Nat.add_sub_cancel]; push_cast; iring

theorem sfr_q2i (k : Nat) : Q.Eqv (q2i k) (sfr 1 (2 ^ k)) := by
  unfold sfr q2i; exact sfr_inv _ |> fun h => by
    unfold sfr at h; rw [two_pow_sub_one_add] at h; exact h

theorem sfr_nn (A B : Nat) : Q.Le 0 (sfr A B) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem sfr_ge {A B C D : Nat} (hB : 1 ≤ B) (hD : 1 ≤ D) (h : Q.Le (sfr A B) (sfr C D)) : A * D ≤ C * B := by
  have e1 : B - 1 + 1 = B := by omega
  have e2 : D - 1 + 1 = D := by omega
  unfold sfr Q.Le mq ofInt invSucc at h; simp only [mul_num, mul_den] at h; rw [e1, e2] at h
  push_cast at h; simp only [Int.mul_one, Int.one_mul] at h
  exact Int.ofNat_le.mp (by push_cast; exact h)

theorem q2E_alg (x c : Q) (A : Nat) :
    Q.Eqv (mq 2 * mq eN1 * ((mq 408 * mq 2 + 1) * (x + c)) + mq 2 * (c * c) * (mq A + -(-mq A)))
      (mq 8170 * x + (mq 8170 * c + mq (4 * A) * (c * c))) := by
  have h5 : eN1 = 5 := by decide
  have o1 : (1 : Q).num = 1 := rfl
  have o2 : (1 : Q).den = 1 := rfl
  rw [h5]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, o1, o2]; iring

theorem q2E_tail {A D : Nat} (hAD : 8170 * (A + 1) ≤ D) :
    Q.Le (mq 8170 * sfr 1 D + mq (4 * A) * (sfr 1 D * sfr 1 D)) (mq 2) := by
  have hD : 1 ≤ D := by omega
  have hDD : 1 ≤ D * D := Nat.mul_pos hD hD
  refine Q.le_trans (Q.le_of_eqv (Q.add_respects (Q.mul_respects (sfr_mq _) (Q.eqv_refl _))
    (Q.mul_respects (sfr_mq _) (sfr_mul hD hD)))) ?_
  refine Q.le_trans (Q.le_of_eqv (Q.add_respects (sfr_mul (Nat.le_refl 1) hD) (sfr_mul (Nat.le_refl 1) hDD))) ?_
  refine Q.le_trans (Q.le_of_eqv (sfr_add (by omega) (by omega)))
    (Q.le_trans (sfr_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_refl 1) ?_) (Q.le_of_eqv (Q.eqv_symm (sfr_mq 2))))
  have h4 : 4 * A ≤ D := by omega
  have h2 : 8171 ≤ 2 * D := by omega
  calc (8170 * 1 * (1 * (D * D)) + 4 * A * (1 * 1) * (1 * D)) * 1 = 8170 * (D * D) + (4 * A) * D := by iring
    _ ≤ 8170 * (D * D) + D * D := Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
    _ = 8171 * (D * D) := by iring
    _ ≤ 2 * D * (D * D) := Nat.mul_le_mul_right _ h2
    _ = 2 * (1 * D * (1 * (D * D))) := by iring

/-- **`q2E` on a rational above `1`**: `q2E(x) ≤ 8172x` once `32680·S′(A_p+1) ≤ K_q+1`. -/
theorem q2E_rat {S' Kq Ap : Nat} {x : Q} (hx : Q.Le 1 x) (hK : 32680 * S' * (Ap + 1) ≤ Kq + 1) :
    R.Le (q2E S' Kq Ap (R.ofQ x)) (R.ofQ (mq 8172 * x)) := by
  iset e1 := invSucc Kq * Q.abs (mq S' - -mq S') with he1
  have hx0 : Q.Le 0 x := Q.le_trans (by decide) hx
  have he0 : Q.Le 0 e1 := Q.mul_nonneg (invSucc_nonneg _) (Q.abs_nonneg _)
  have h0 : R.Le (R.ofQ 0) (R.ofQ x + epsRS S' Kq) := R.add_nn (R.ofQ_le hx0) (R.add_nn (R.ofQ_le he0) (R.ofQ_le he0))
  refine R.le_trans (q2E_le h0) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.mul (.mul (.const (mq 2)) (.const (mq eN1))) (.mul (.add (.mul (.const (mq 408)) (.const (mq 2))) (.const 1))
      (.add (.const x) (.add (.const e1) (.const e1)))))
      (.mul (.mul (.const (mq 2)) (.mul (.add (.const e1) (.const e1)) (.add (.const e1) (.const e1)))) (.const (mq Ap + -(-mq Ap)))))
    (e2 := .const (mq 2 * mq eN1 * ((mq 408 * mq 2 + 1) * (x + (e1 + e1))) + mq 2 * ((e1 + e1) * (e1 + e1)) * (mq Ap + -(-mq Ap))))
    fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
  -- `e₁ = 2S′/(K_q+1)` is tiny
  have hab : Q.Eqv (Q.abs (mq S' - -mq S')) (mq (2 * S')) := by
    have e : Q.Eqv (mq S' - -mq S') (mq (2 * S')) := by
      show Q.Eqv (mq S' + - -mq S') (mq (2 * S'))
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
    exact Q.eqv_trans (Q.abs_of_nonneg (Q.le_trans (ofInt_nonneg _) (Q.le_of_eqv (Q.eqv_symm e)))) e
  have hE : Q.Le (e1 + e1) (sfr 1 (8170 * (Ap + 1))) := by
    refine Q.le_trans (Q.le_of_eqv (Q.add_respects (Q.mul_respects (sfr_inv Kq) hab) (Q.mul_respects (sfr_inv Kq) hab))) ?_
    refine Q.le_trans (Q.le_of_eqv (Q.add_respects (Q.mul_respects (Q.eqv_refl _) (sfr_mq _)) (Q.mul_respects (Q.eqv_refl _) (sfr_mq _)))) ?_
    refine Q.le_trans (Q.le_of_eqv (Q.add_respects (sfr_mul (by omega) (Nat.le_refl 1)) (sfr_mul (by omega) (Nat.le_refl 1)))) ?_
    refine Q.le_trans (Q.le_of_eqv (sfr_add (by omega) (by omega))) (sfr_le (Nat.mul_pos (by omega) (by omega)) (by omega) ?_)
    have hK' := Nat.mul_le_mul_left ((Kq + 1) * 1) hK
    calc (1 * (2 * S') * ((Kq + 1) * 1) + 1 * (2 * S') * ((Kq + 1) * 1)) * (8170 * (Ap + 1))
        = 4 * S' * (8170 * (Ap + 1)) * ((Kq + 1) * 1) := by iring
      _ ≤ (Kq + 1) * 1 * ((Kq + 1) * 1) := by
          calc 4 * S' * (8170 * (Ap + 1)) * ((Kq + 1) * 1) = 32680 * S' * (Ap + 1) * ((Kq + 1) * 1) := by iring
            _ ≤ (Kq + 1) * ((Kq + 1) * 1) := Nat.mul_le_mul_right _ hK
            _ = (Kq + 1) * 1 * ((Kq + 1) * 1) := by iring
      _ = 1 * ((Kq + 1) * 1 * ((Kq + 1) * 1)) := by iring
  have hE0 : Q.Le 0 (e1 + e1) := Q.add_nonneg he0 he0
  have hc0 := sfr_nn 1 (8170 * (Ap + 1))
  refine Q.le_trans (Q.add_le_add (Q.mul_le_mul (by decide) (Q.le_refl _) (Q.mul_nonneg (by decide) (Q.add_nonneg hx0 hE0))
    (Q.mul_le_mul (by decide) (Q.le_refl _) (Q.add_nonneg hx0 hE0) (Q.add_le_add (Q.le_refl x) hE)))
    (Q.mul_le_mul (Q.mul_nonneg (by decide) (Q.mul_nonneg hE0 hE0)) (Q.mul_le_mul (by decide) (Q.le_refl _) (Q.mul_nonneg hE0 hE0)
      (Q.mul_le_mul hE0 hE hE0 hE)) (Q.le_trans (ofInt_nonneg _) (Q.le_add_of_nonneg_right (by
        show Q.Le 0 (-(-mq Ap)); have z1 : (0 : Q).num = 0 := rfl
        have z2 : (0 : Q).den = 1 := rfl
        unfold Q.Le mq ofInt; simp only [neg_num, neg_den, z1, z2]; push_cast; omega))) (Q.le_refl _))) ?_
  refine Q.le_trans (Q.le_of_eqv (q2E_alg x _ Ap)) (Q.le_trans (Q.add_le_add (Q.le_refl _) (q2E_tail (Nat.le_refl _))) ?_)
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul (by decide) (Q.le_refl (mq 2)) (by decide) hx)) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; iring

theorem sfr_pos {A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) : Q.Lt 0 (sfr A B) := by
  have e1 : B - 1 + 1 = B := by omega
  have z1 : (0 : Q).num = 0 := rfl
  have z2 : (0 : Q).den = 1 := rfl
  unfold sfr Q.Lt mq ofInt invSucc; simp only [mul_num, mul_den, z1, z2]; rw [e1]; push_cast; omega

/-! ## The main term as a fraction -/

/-- `(1/32)·(1/G)·2^{−k}·(1/2)·Λ = Λ/(64G·2^k)`. -/
theorem lo_eqv {G k L : Nat} (hG : 1 ≤ G) :
    R.Eqv (R.ofQ (invSucc 31) * ((R.ofQ (invSucc (G - 1)) * (R.ofQ (q2i k) * R.ofQ (invSucc 1))) * R.ofQ (mq L)))
      (R.ofQ (sfr L (64 * G * 2 ^ k))) := by
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (R.eqv_refl _))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e1 : G - 1 + 1 = G := by omega
  have e2 : 64 * G * 2 ^ k - 1 + 1 = 64 * G * 2 ^ k := by have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 64) hG) h2; omega
  unfold sfr q2i Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; rw [e1, e2, two_pow_sub_one_add]; push_cast; iring

/-! ## The balance conditions, generic -/

/-- **`h₁`**: `λ(1 + Λ(h_d+1)) ≤ Lo/4` for `λ = 1/(1024·GW·24r)`. -/
theorem bal1 {G W Lm r hd clam : Nat} {Lo : R} (hG : 1 ≤ G) (hW : 1 ≤ W) (hr : 1 ≤ r) (hL : 1 ≤ Lm)
    (hhd : hd + 1 = 24 * r) (hc : clam + 1 = 1024 * (G * W) * (24 * r)) (hLo : R.Le (R.ofQ (sfr Lm (64 * G * W))) Lo) :
    R.Le (R.ofQ (invSucc clam) * R.ofQ (mq (1 + Lm * (hd + 1)))) (R.ofQ (invSucc 3) * Lo) := by
  have hP : 1 ≤ G * W := Nat.mul_pos hG hW
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (Q.mul_respects (sfr_inv _) (sfr_mq _)))))
    (R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (ofQ_mulE' _ _)) (R.mul_le_mul_ofQ (invSucc_nonneg _) hLo)))
  have hP64 : 1 ≤ 64 * G * W := Nat.mul_pos (Nat.mul_pos (by decide) hG) hW
  refine Q.le_trans (Q.le_of_eqv (sfr_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl 1))) (Q.le_trans ?_ (Q.le_of_eqv (Q.eqv_symm
    (Q.eqv_trans (Q.mul_respects (sfr_inv 3) (Q.eqv_refl _)) (sfr_mul (by decide) hP64)))))
  refine sfr_le (Nat.mul_pos (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl 1)) (Nat.mul_pos (by decide) hP64) ?_
  rw [hhd, hc]
  have hrL : 1 ≤ r * Lm := Nat.mul_pos hr hL
  have k : 1 + Lm * (24 * r) ≤ 25 * (r * Lm) := by
    have : Lm * (24 * r) = 24 * (r * Lm) := by iring
    omega
  calc 1 * (1 + Lm * (24 * r)) * ((3 + 1) * (64 * G * W)) = (1 + Lm * (24 * r)) * (256 * (G * W)) := by iring
    _ ≤ 25 * (r * Lm) * (256 * (G * W)) := Nat.mul_le_mul_right _ k
    _ ≤ 24576 * (r * Lm) * (G * W) := by
        calc 25 * (r * Lm) * (256 * (G * W)) = 6400 * ((r * Lm) * (G * W)) := by iring
          _ ≤ 24576 * ((r * Lm) * (G * W)) := Nat.mul_le_mul_right _ (by decide)
          _ = 24576 * (r * Lm) * (G * W) := by iring
    _ = 1 * Lm * (1024 * (G * W) * (24 * r) * 1) := by iring

/-- `τ ≤ 48/M` when `θ = 16/M`, `δ_l = 8/M`, `kk + 1 = n + 1 = M`. -/
theorem sel_tau_le {M kk n hd : Nat} (hM : 1 ≤ M) (hk : kk + 1 = M) (hn : n + 1 = M) :
    Q.Le (selτ (sfr 16 M) (sfr 8 M) kk n hd) (sfr 48 M) := by
  have hk' : Q.Eqv (invSucc kk) (sfr 1 M) := by
    have := sfr_inv kk; rw [hk] at this; exact this
  have hn' : Q.Eqv (invSucc n) (sfr 1 M) := by
    have := sfr_inv n; rw [hn] at this; exact this
  have hh : Q.Le (invSucc hd) 1 := invSucc_le_one _
  have h0 := sfr_nn 1 M
  have hθ := sfr_nn 16 M
  unfold selτ
  refine Q.le_trans (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.add_le_add
    (Q.mul_le_mul (Q.mul_nonneg (by decide) (Q.add_nonneg (Q.add_nonneg hθ (invSucc_nonneg _)) (invSucc_nonneg _)))
      (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _) (Q.add_respects (Q.add_respects (Q.eqv_refl _) hk') hk'))) (invSucc_nonneg _) hh)
    (Q.mul_le_mul (Q.mul_nonneg (by decide) (invSucc_nonneg _)) (Q.mul_le_mul (by decide) (Q.le_refl _) (invSucc_nonneg _) hh)
      (invSucc_nonneg _) (Q.le_of_eqv hk'))) (Q.le_refl _)) (Q.le_of_eqv hn')) (Q.le_of_eqv hn')) (Q.le_of_eqv ?_)
  have e1 : M - 1 + 1 = M := by omega
  have o1 : (1 : Q).num = 1 := rfl
  have o2 : (1 : Q).den = 1 := rfl
  unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, o1, o2]; rw [e1]; push_cast; iring

/-- **`h₃`**: `(1 + Λ(h_d+1))·τ ≤ Lo/8` for `M = 2^{24}·GW·r`. -/
theorem bal3 {G W Lm r hd kk n M : Nat} {Lo : R} (hG : 1 ≤ G) (hW : 1 ≤ W) (hr : 1 ≤ r) (hL : 1 ≤ Lm)
    (hhd : hd + 1 = 24 * r) (hMd : M = 16777216 * (G * W) * r) (hk : kk + 1 = M) (hn : n + 1 = M)
    (hLo : R.Le (R.ofQ (sfr Lm (64 * G * W))) Lo) :
    R.Le (R.ofQ (mq (1 + Lm * (hd + 1))) * R.ofQ (selτ (sfr 16 M) (sfr 8 M) kk n hd)) (R.ofQ (invSucc 7) * Lo) := by
  have hP : 1 ≤ G * W := Nat.mul_pos hG hW
  have hM : 1 ≤ M := by rw [hMd]; exact Nat.mul_pos (Nat.mul_pos (by decide) hP) hr
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.ofQ_le (sel_tau_le hM hk hn)))
    (R.le_trans (R.le_of_eqv (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (Q.mul_respects (sfr_mq _) (Q.eqv_refl _)))))
    (R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (ofQ_mulE' _ _)) (R.mul_le_mul_ofQ (invSucc_nonneg _) hLo))))
  have hP64 : 1 ≤ 64 * G * W := Nat.mul_pos (Nat.mul_pos (by decide) hG) hW
  refine Q.le_trans (Q.le_of_eqv (sfr_mul (Nat.le_refl 1) hM)) (Q.le_trans ?_ (Q.le_of_eqv (Q.eqv_symm
    (Q.eqv_trans (Q.mul_respects (sfr_inv 7) (Q.eqv_refl _)) (sfr_mul (by decide) hP64)))))
  refine sfr_le (Nat.mul_pos (Nat.le_refl 1) hM) (Nat.mul_pos (by decide) hP64) ?_
  rw [hhd, hMd]
  have hrL : 1 ≤ r * Lm := Nat.mul_pos hr hL
  have k : 1 + Lm * (24 * r) ≤ 25 * (r * Lm) := by
    have : Lm * (24 * r) = 24 * (r * Lm) := by iring
    omega
  calc (1 + Lm * (24 * r)) * 48 * ((7 + 1) * (64 * G * W)) = (1 + Lm * (24 * r)) * (24576 * (G * W)) := by iring
    _ ≤ 25 * (r * Lm) * (24576 * (G * W)) := Nat.mul_le_mul_right _ k
    _ ≤ 16777216 * (r * Lm) * (G * W) := by
        calc 25 * (r * Lm) * (24576 * (G * W)) = 614400 * ((r * Lm) * (G * W)) := by iring
          _ ≤ 16777216 * ((r * Lm) * (G * W)) := Nat.mul_le_mul_right _ (by decide)
          _ = 16777216 * (r * Lm) * (G * W) := by iring
    _ = 1 * Lm * (1 * (16777216 * (G * W) * r)) := by iring

/-- **`h_η`**: the pointwise error plus `δ_l = 8/M` stays below `θ = 16/M` once `M ≤ 2^{100i}`. -/
theorem bal_eta {i M : Nat} {X : R} (hX : R.Le X (R.ofQ (q2i (100 * i)))) (hM1 : 1 ≤ M) (hM : M ≤ 2 ^ (100 * i)) :
    R.Le (X + R.ofQ (sfr 8 M)) (R.ofQ (sfr 16 M)) := by
  have hP : 1 ≤ 2 ^ (100 * i) := Nat.one_le_two_pow
  refine R.le_trans (R.add_le_add hX (R.le_refl _)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.ofQ_le ?_))
  refine Q.le_trans (Q.le_of_eqv (Q.add_respects (sfr_q2i _) (Q.eqv_refl _)))
    (Q.le_trans (Q.le_of_eqv (sfr_add hP hM1)) (sfr_le (Nat.mul_pos hP hM1) hM1 ?_))
  calc (1 * M + 8 * 2 ^ (100 * i)) * M ≤ (2 ^ (100 * i) + 8 * 2 ^ (100 * i)) * M :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ 16 * (2 ^ (100 * i) * M) := by
        calc (2 ^ (100 * i) + 8 * 2 ^ (100 * i)) * M = 9 * (2 ^ (100 * i) * M) := by iring
          _ ≤ 16 * (2 ^ (100 * i) * M) := Nat.mul_le_mul_right _ (by decide)

/-- **`h₄`**: `q2E(Q₂) ≤ ν·Lo/2` for `ν = 2^{50}GC/W`, `Q₂ ≤ 2^{27}EC`, `W² = E`, `4Λ = E²`. -/
theorem bal4 {G W Lm E C S' Kq Ap : Nat} {Lo Q2 : R} (hG : 1 ≤ G) (hW : 1 ≤ W) (hC : 1 ≤ C) (hE : 1 ≤ E)
    (hWE : W * W = E) (hLE : Lm * 4 = E * E) (hK : 32680 * S' * (Ap + 1) ≤ Kq + 1)
    (hQ : R.Le Q2 (R.ofQ (mq (E * 134217728 * C)))) (hLo : R.Le (R.ofQ (sfr Lm (64 * G * W))) Lo) :
    R.Le (q2E S' Kq Ap Q2) (R.ofQ (invSucc 1) * (R.ofQ (sfr (1125899906842624 * G * C) W) * Lo)) := by
  have hX : Q.Le 1 (mq (E * 134217728 * C)) := by
    have : 1 ≤ E * 134217728 * C := Nat.mul_pos (Nat.mul_pos hE (by decide)) hC
    have hZ := Int.ofNat_le.mpr this
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; omega
  refine R.le_trans (q2E_mono hQ) (R.le_trans (q2E_rat hX hK) ?_)
  refine R.le_trans ?_ (R.mul_le_mul_ofQ (invSucc_nonneg _) (R.mul_le_mul_ofQ (sfr_nn _ _) hLo))
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (ofQ_mulE _ _))))
  have hP : 1 ≤ 64 * G * W := Nat.mul_pos (Nat.mul_pos (by decide) hG) hW
  refine Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.mul_respects (sfr_mq _) (sfr_mq _)) (sfr_mul (Nat.le_refl 1) (Nat.le_refl 1))))
    (Q.le_trans ?_ (Q.le_of_eqv (Q.eqv_symm (Q.eqv_trans (Q.mul_respects (sfr_inv 1) (sfr_mul hW hP))
      (sfr_mul (by omega) (Nat.mul_pos hW hP))))))
  refine sfr_le (Nat.le_refl 1) (Nat.mul_pos (by omega) (Nat.mul_pos hW hP)) ?_
  -- `8172·2^{27}EC·128GW² ≤ 2^{50}GCΛ`, i.e. `4·… ≤ 2^{50}GC·E²`
  have h4 : 4 * (8172 * (E * 134217728 * C) * ((1 + 1) * (W * (64 * G * W)))) ≤ 4 * (1 * (1125899906842624 * G * C * Lm) * (1 * 1)) := by
    calc 4 * (8172 * (E * 134217728 * C) * ((1 + 1) * (W * (64 * G * W))))
        = 561575563886592 * (G * C * (E * (W * W))) := by iring
      _ ≤ 1125899906842624 * (G * C * (E * (W * W))) := Nat.mul_le_mul_right _ (by decide)
      _ = 4 * (1 * (1125899906842624 * G * C * Lm) * (1 * 1)) := by
          rw [hWE]
          calc 1125899906842624 * (G * C * (E * E)) = 1125899906842624 * G * C * (E * E) := by iring
            _ = 1125899906842624 * G * C * (Lm * 4) := by rw [hLE]
            _ = 4 * (1 * (1125899906842624 * G * C * Lm) * (1 * 1)) := by iring
  exact Nat.le_of_mul_le_mul_left h4 (by decide)

/-- **`h₂`**: `(q2E(P_K) + 1)(h_d+1) ≤ λ·Lo/4` under Selberg's condition `2^{52}G²Cr ≤ s` and `2^{44}(rG)² ≤ E`. -/
theorem bal2 {G W Lm E C X8 s r hd clam kq S' Kq Ap : Nat} {Lo PK : R} (hG : 1 ≤ G) (hW : 1 ≤ W) (hC : 1 ≤ C)
    (hr : 1 ≤ r) (hE : 1 ≤ E) (hWE : W * W = E) (hLE : Lm * 4 = E * E) (hX8 : X8 = E * 8) (hhd : hd + 1 = 24 * r)
    (hc : clam + 1 = 1024 * (G * W) * (24 * r)) (hkq : kq = Lm)
    (hsel : 2 ^ 52 * (G * G * C * r) ≤ s) (hrG : 2 ^ 44 * (r * G * (r * G)) ≤ E)
    (hK : 32680 * S' * (Ap + 1) ≤ Kq + 1)
    (hPK : R.Le PK (R.ofQ (mq 32 * (mq (X8 * C) * invSucc (2 * s)) * invSucc (r - 1))))
    (hLo : R.Le (R.ofQ (sfr Lm (64 * G * W))) Lo) :
    R.Le ((q2E S' Kq Ap PK + R.ofQ (invSucc kq * (mq Lm + 1))) * R.ofQ (mq (hd + 1)))
      (R.ofQ (invSucc 3) * (R.ofQ (invSucc clam) * Lo)) := by
  subst hX8; rw [hkq]
  obtain ⟨D, hDd⟩ : ∃ D, D = (2 * s + 1) * r := ⟨_, rfl⟩
  have hD : 1 ≤ D := by rw [hDd]; exact Nat.mul_pos (by omega) hr
  have er : r - 1 + 1 = r := by omega
  have eD : D - 1 + 1 = D := by omega
  have o1 : (1 : Q).num = 1 := rfl
  have o2 : (1 : Q).den = 1 := rfl
  iset Y := mq 32 * (mq (E * 8 * C) * invSucc (2 * s)) * invSucc (r - 1) with hYd
  have hY : Q.Eqv Y (sfr (32 * (E * 8 * C)) D) := by
    rw [hYd]; unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; rw [er, eD, hDd]; push_cast; iring
  have hY0 : Q.Le 0 Y := Q.le_trans (sfr_nn _ _) (Q.le_of_eqv (Q.eqv_symm hY))
  have hq := q2E_rat (S' := S') (Kq := Kq) (Ap := Ap) (Q.le_add_of_nonneg_left hY0 : Q.Le 1 (Y + 1)) hK
  have hq' := R.le_trans (q2E_mono (S' := S') (Kq := Kq) (Ap := Ap)
    (R.le_trans hPK (R.ofQ_le (Q.le_add_of_nonneg_right (by decide) : Q.Le Y (Y + 1))))) hq
  have h1 : Q.Eqv (invSucc Lm * (mq Lm + 1)) 1 := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, o1, o2]; push_cast; iring
  refine R.le_trans (R.mul_le_mul_nonneg (R.add_le_add hq' (R.le_of_eqv (R.ofQ_eqv h1))) (R.ofQ_le (ofInt_nonneg _))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (ofQ_add' _ _)) (R.eqv_refl _)) (ofQ_mulE _ _))) ?_
  have hP64 : 1 ≤ 64 * G * W := Nat.mul_pos (Nat.mul_pos (by decide) hG) hW
  have hR1 : 1 ≤ 4 * ((clam + 1) * (64 * G * W)) := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) hP64)
  refine R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _))
    (ofQ_mulE _ _)))) (R.mul_le_mul_ofQ (invSucc_nonneg _) (R.mul_le_mul_ofQ (invSucc_nonneg _) hLo)))
  refine Q.le_trans (Q.le_of_eqv (Q.mul_respects (Q.add_respects (Q.mul_respects (Q.eqv_refl _) (Q.add_respects hY (Q.eqv_refl _)))
    (Q.eqv_refl _)) (Q.eqv_refl _))) ?_
  have eL : Q.Eqv ((mq 8172 * (sfr (32 * (E * 8 * C)) D + 1) + 1) * mq (hd + 1))
      (sfr ((8172 * (32 * (E * 8 * C) + D) + D) * (24 * r)) D) := by
    unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, o1, o2]; rw [eD, hhd]; iring
  have eR : Q.Eqv (invSucc 3 * (invSucc clam * sfr Lm (64 * G * W))) (sfr Lm (4 * ((clam + 1) * (64 * G * W)))) := by
    have e64 : 64 * G * W - 1 + 1 = 64 * G * W := by omega
    have e4 : 4 * ((clam + 1) * (64 * G * W)) - 1 + 1 = 4 * ((clam + 1) * (64 * G * W)) := by omega
    unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; rw [e64, e4]; push_cast; iring
  refine Q.le_trans (Q.le_of_eqv eL) (Q.le_trans (sfr_le hD hR1 ?_) (Q.le_of_eqv (Q.eqv_symm eR)))
  rw [hc]
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = r * G * (r * G) := ⟨_, rfl⟩
  have hA : 2527090037489664 * (Q1 * C * (E * E)) ≤ E * E * D := by
    calc 2527090037489664 * (Q1 * C * (E * E)) ≤ 2 ^ 53 * (Q1 * C * (E * E)) := Nat.mul_le_mul_right _ (by decide)
      _ = E * E * (2 * (2 ^ 52 * (G * G * C * r)) * r) := by rw [hQ1]; iring
      _ ≤ E * E * (2 * s * r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsel))
      _ ≤ E * E * D := Nat.mul_le_mul_left _ (by rw [hDd]; exact Nat.mul_le_mul_right _ (by omega))
  have hB : 9872653418496 * (Q1 * E * D) ≤ E * E * D := by
    calc 9872653418496 * (Q1 * E * D) ≤ 2 ^ 44 * (Q1 * E * D) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 44 * Q1 * (E * D) := by iring
      _ ≤ E * (E * D) := Nat.mul_le_mul_right _ (by rw [hQ1]; exact hrG)
      _ = E * E * D := by iring
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add hA hB) (Nat.le_of_eq ?_))) (by decide : 0 < 8)
  · rw [hQ1, ← hWE]; iring
  · calc E * E * D + E * E * D = 2 * ((Lm * 4) * D) := by rw [hLE]; iring
      _ = 8 * (Lm * D) := by iring

/-- Reading off the count: `¾·Lo ≤ ν·(2/(h_d+1))·ℓ` with `Lo ≥ Λ/(64GW)` gives `9r·4Λ ≤ 2^{58}G²C·ℓ`. -/
theorem sel_read {G C W Lm r hd ℓ : Nat} {Lo : R} (hG : 1 ≤ G) (hC : 1 ≤ C) (hW : 1 ≤ W) (hr : 1 ≤ r)
    (hhd : hd + 1 = 24 * r) (hLo : R.Le (R.ofQ (sfr Lm (64 * G * W))) Lo)
    (h : R.Le (R.ofQ ⟨3, 4, by decide⟩ * Lo)
      (R.ofQ (sfr (1125899906842624 * G * C) W) * (R.ofQ (mq 2 * invSucc hd) * R.ofQ (mq ℓ)))) :
    9 * r * (Lm * 4) ≤ 2 ^ 58 * (G * G * C) * ℓ := by
  have hq := R.ofQ_le_reflect (R.le_trans (R.le_trans (R.le_of_eqv (ofQ_mulE' _ _)) (R.mul_le_mul_ofQ (by decide) hLo))
    (R.le_trans h (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (ofQ_mulE _ _)))))
  have hP64 : 1 ≤ 64 * G * W := Nat.mul_pos (Nat.mul_pos (by decide) hG) hW
  have hB1 : 1 ≤ 4 * (64 * G * W) := Nat.mul_pos (by decide) hP64
  have hD1 : 1 ≤ W * (24 * r) := Nat.mul_pos hW (by omega)
  have eL : Q.Eqv (⟨3, 4, by decide⟩ * sfr Lm (64 * G * W)) (sfr (3 * Lm) (4 * (64 * G * W))) := by
    have e1 : 64 * G * W - 1 + 1 = 64 * G * W := by omega
    have e2 : 4 * (64 * G * W) - 1 + 1 = 4 * (64 * G * W) := by omega
    unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; rw [e1, e2]; push_cast; iring
  have eR : Q.Eqv (sfr (1125899906842624 * G * C) W * (mq 2 * invSucc hd * mq ℓ))
      (sfr (1125899906842624 * G * C * (2 * ℓ)) (W * (24 * r))) := by
    have e1 : W - 1 + 1 = W := by omega
    have e2 : W * (24 * r) - 1 + 1 = W * (24 * r) := by omega
    unfold sfr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; rw [e1, e2, hhd]; iring
  have hN := sfr_ge hB1 hD1 (Q.le_trans (Q.le_of_eqv (Q.eqv_symm eL)) (Q.le_trans hq (Q.le_of_eqv eR)))
  refine Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hN (Nat.le_of_eq ?_))) hW) (by decide : 0 < 2)
  · iring
  · iring

/-! ## The count on the schedule -/

theorem sel_exp_ge {a k : Nat} (h : 2 ^ k ≤ 2 ^ a) : k ≤ a := by
  rcases Nat.lt_or_ge a k with h' | h'
  · have h2 : 2 ^ (a + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h'
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [Nat.pow_succ]
    have h4 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  · exact h'

/-- Selberg's main-term constant `G` (`= kapG = 8` since W716, from `Cx.zgam_norm8`). -/
abbrev selG : Nat := kapG

set_option maxHeartbeats 8000000 in
/-- **Selberg's positive proportion at the special heights** `T + 1 = 2^{40i}`, `i = 3s` (the first argument `a`
is the height parameter `s`, W715): under Selberg's condition `2^{52}G²c_S·r ≤ s` there is a `δ`-separated list of
`ℓ` zeros of `ζ(½+it)`, `0 ≤ t ≤ T`, with `9r·2^{40i} ≤ 2^{59}G²c_S·ℓ`. With `r ≈ s/(2^{52}G²c_S)` and
`log T ≈ 120 s·log 2`, this is `ℓ ≥ c·T log T` at every `T + 1 = 2^{120 s}`. -/
theorem selberg_count {a r : Nat} (hr : 1 ≤ r) (hsel : 2 ^ 52 * (selG * selG * cSN) * r ≤ a) {p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc (8 * schK a r + 7)))) :
    ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ 0) γ ∧ R.Le γ (R.ofQ (mq (schT a r)))) ∧
      (∃ δ : Q, Q.Lt 0 δ ∧ gapsDesc (R.ofQ δ) l) ∧
      9 * r * 2 ^ (40 * schI a r) ≤ 2 ^ 59 * (selG * selG * cSN) * l.length := by
  obtain ⟨G, hGd⟩ : ∃ G, G = selG := ⟨_, rfl⟩
  rw [← hGd] at hsel ⊢
  obtain ⟨C, hCd⟩ : ∃ C, C = cSN := ⟨_, rfl⟩
  rw [← hCd] at hsel ⊢
  have hG : 1 ≤ G := by rw [hGd]; decide
  have hC : 1 ≤ C := by rw [hCd]; exact cSN_pos
  obtain ⟨A, hAd⟩ : ∃ A, A = 2 ^ 52 * (G * G * C) := ⟨_, rfl⟩
  rw [← hAd] at hsel
  have hGA : G ≤ A := by
    rw [hAd]
    calc G = 1 * (G * 1 * 1) := by iring
      _ ≤ 2 ^ 52 * (G * G * C) := Nat.mul_le_mul Nat.one_le_two_pow (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) hG) hC)
  have hA52 : 2 ^ 52 ≤ A := by
    rw [hAd]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hG hG) hC)
  have hAr : A ≤ A * r := Nat.le_mul_of_pos_right _ hr
  have ha : 1 ≤ a := by have : 1 ≤ 2 ^ 52 := Nat.one_le_two_pow
                        omega
  have ha18 : 2 ^ 18 * r ≤ schS a r := by
    have h1 : 2 ^ 18 * r ≤ A * r := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hA52)
    unfold schS; omega
  -- the sizes
  obtain ⟨s, hsd'⟩ : ∃ s, s = schS a r := ⟨_, rfl⟩
  have hsA : A ≤ s := by rw [hsd']; unfold schS; omega
  have hs15 : 15 * r ≤ schS a r := by
    have : 15 ≤ 2 ^ 18 := by decide
    have := Nat.mul_le_mul_right r this
    omega
  obtain ⟨i, hid⟩ : ∃ i, i = schI a r := ⟨_, rfl⟩
  have his : i = 3 * s := by rw [hid, hsd']
  have hs1 : 1 ≤ s := by omega
  have hrG : r * G ≤ s := by
    have := Nat.mul_le_mul_right r hGA
    rw [hsd']; unfold schS; rw [Nat.mul_comm r G]; omega
  have hs2 : s < 2 ^ s := Nat.lt_two_pow_self
  have hpw : ∀ x y : Nat, x ≤ y → 2 ^ x ≤ 2 ^ y := fun x y h => Nat.pow_le_pow_right (by decide) h
  have hrG2 : r * G ≤ 2 ^ s := by omega
  obtain ⟨W, hWd⟩ : ∃ W, W = 2 ^ (10 * i) := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = 2 ^ (20 * i) := ⟨_, rfl⟩
  have hW : 1 ≤ W := by rw [hWd]; exact Nat.one_le_two_pow
  have hE : 1 ≤ E := by rw [hEd]; exact Nat.one_le_two_pow
  have hWE : W * W = E := by rw [hWd, hEd, ← Nat.pow_add]; congr 1; omega
  have hΛ : schΛ a r = 2 ^ (40 * i - 2) := by unfold schΛ; rw [hid]
  have hL : 1 ≤ schΛ a r := Nat.one_le_two_pow
  have hLE : schΛ a r * 4 = E * E := by
    rw [hΛ, hEd, ← Nat.pow_add, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have hT1 : 2 ^ (40 * i) = schT a r + 1 := by unfold schT; rw [hid, two_pow_sub_one_add]
  have hhd : schhd r + 1 = 24 * r := by unfold schhd; omega
  -- `M = 2^{24}·GW·r ≤ 2^{100i}`
  obtain ⟨M, hMd⟩ : ∃ M, M = 16777216 * (G * W) * r := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMd]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hG hW)) hr
  have hM : M ≤ 2 ^ (100 * i) := by
    calc M = 2 ^ 24 * W * (r * G) := by rw [hMd]; iring
      _ ≤ 2 ^ 24 * 2 ^ (10 * i) * 2 ^ s := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_eq hWd)) hrG2
      _ = 2 ^ (24 + 10 * i + s) := by rw [Nat.pow_add, Nat.pow_add]
      _ ≤ 2 ^ (100 * i) := hpw _ _ (by omega)
  have hrGE : 2 ^ 44 * (r * G * (r * G)) ≤ E := by
    calc 2 ^ 44 * (r * G * (r * G)) ≤ 2 ^ 44 * (2 ^ s * 2 ^ s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hrG2 hrG2)
      _ = 2 ^ (44 + s + s) := by rw [Nat.pow_add, Nat.pow_add]; iring
      _ ≤ E := by rw [hEd]; exact hpw _ _ (by omega)
  have hsel' : 2 ^ 52 * (G * G * C * r) ≤ s := by
    calc 2 ^ 52 * (G * G * C * r) = 2 ^ 52 * (G * G * C) * r := by iring
      _ = A * r := by rw [hAd]
      _ ≤ s := by rw [hsd']; exact hsel
  have hG80 : G ≤ 2 ^ (80 * i) := Nat.le_trans hGA (Nat.le_trans hsA (Nat.le_trans (Nat.le_of_lt hs2) (hpw _ _ (by omega))))
  -- the strip facts
  obtain ⟨_, _, _, _, hy10'⟩ := strip_par hp
  obtain ⟨_, hp2⟩ := p_bounds hp
  have hyq0 : Q.Le 0 (schyq p a r) := hy10'
  have hy2 : Q.Le (schyq p a r) 2 := Q.le_trans (Q.add_le_add hp2 (Q.neg_le_neg' (invSucc_nonneg _)))
    (by decide : Q.Le (2 + -0) 2)
  -- the main term
  have hGd' : G = kapG := hGd
  have hLo0 := schLo_ge ha hr hs15 hyq0 hy2 (by rw [← hGd', ← hid]; exact hG80)
  have hLo : R.Le (R.ofQ (sfr (schΛ a r) (64 * G * W)))
      (selLo (schT a r) (schN0 a r) (schN a r) (schΛ a r)
        (ptE1 (schA' a r 0 + 1) (schC0 a r) (schU a r 0) (schD a r) (schRb a r) (schc0 a r) (schDt a r 0)
            (cMol (betaM (invSucc (schmη a r)) (schN a r))) (schN a r) +
          R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) * R.exp (R.ofQ (mq (schT a r))) *
            ptE2 (schA' a r 0 + 1) (schC0 a r) (schT a r) (schU a r 0) (schyq p a r) +
          R.ofQ (invSucc 1) * kap0 (schT a r) * (R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) *
            zhE (schTl a r) (schT a r) (schN0 a r) (schMz a r)))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm ?_)) hLo0
    have := lo_eqv (G := G) (k := 10 * i) (L := schΛ a r) hG
    rw [← hWd] at this
    unfold schq0; rw [← hGd', ← hid]; exact this
  -- the closed bounds
  have hPK := sch_PK ha hr hs15 ha18
  rw [← hCd] at hPK
  have hQ2 := sch_Q2 ha hr hs15
  have hE100 := schE_le ha hr hs15 hyq0 hy2
  rw [← hid] at hE100
  have eQ : 2 ^ (20 * schI a r + 28) * cSN = E * 134217728 * (2 * C) := by
    rw [hEd, ← hCd, ← hid, Nat.pow_add, show (2 : Nat) ^ 28 = 134217728 * 2 from rfl]; iring
  rw [eQ] at hQ2
  obtain ⟨X, hXd⟩ : ∃ X, X = 32680 * schS' a r * (schT a r + 1 + 1) := ⟨_, rfl⟩
  have hK : 32680 * schS' a r * (schT a r + 1 + 1) ≤ X - 1 + 1 := by rw [← hXd]; exact Nat.sub_le_iff_le_add.mp (Nat.le_refl _)
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = 1024 * (G * W) * (24 * r) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [hYd]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hG hW)) (by omega)
  have hc : Y - 1 + 1 = 1024 * (G * W) * (24 * r) := by rw [← hYd]; exact Nat.sub_add_cancel hY1
  have hMk : M - 1 + 1 = M := Nat.sub_add_cancel hM1
  have hX8 : 2 ^ (20 * schI a r + 3) = E * 8 := by rw [hEd, ← hid, Nat.pow_add]
  have hsel2 : 2 ^ 52 * (G * G * C * r) ≤ schS a r := by rw [← hsd']; exact hsel'
  have hC2 : 1 ≤ 2 * C := by omega
  have hν0 : 1 ≤ 1125899906842624 * G * (2 * C) := Nat.mul_pos (Nat.mul_pos (by decide) hG) hC2
  have hνc : Q.Le (invSucc (W - 1)) (sfr (1125899906842624 * G * (2 * C)) W) := by
    have e := sfr_inv (W - 1); rw [Nat.sub_add_cancel hW] at e
    exact Q.le_trans (Q.le_of_eqv e) (sfr_le hW hW (Nat.mul_le_mul_right _ hν0))
  obtain ⟨l, hl1, hl2, hl3⟩ := selberg_sched ha hr hs15 0 hp (M - 1) (M - 1) (schΛ a r) (X - 1)
    (sfr_pos (by decide) hM1) (sfr_pos (by decide) hM1) (bal_eta hE100 hM1 hM) (R.le_refl _) hνc (Q.le_refl _)
    (bal1 hG hW hr hL hhd hc hLo)
    (bal2 (s := schS a r) hG hW hC hr hE hWE hLE hX8 hhd hc rfl hsel2 hrGE hK hPK hLo)
    (bal3 hG hW hr hL hhd hMd hMk hMk hLo)
    (bal4 hG hW hC2 hE hWE hLE hK hQ2 hLo)
  refine ⟨l, hl1, hl2, ?_⟩
  -- read off the count
  have h40 : 2 ^ (40 * i) = schΛ a r * 4 := by
    rw [hLE, hEd]; exact Eq.trans (congrArg (2 ^ ·) (by iring : 40 * i = 20 * i + 20 * i)) (Nat.pow_add _ _ _)
  rw [← hid, h40]
  have e2 : 2 ^ 59 * (G * G * C) = 2 ^ 58 * (G * G * (2 * C)) := by iring
  rw [e2]
  exact sel_read hG hC2 hW hr hhd hLo hl3

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxPsiDiff -- **W303c: `ψ` from `ψ₁` by differencing**.

  With `ψ(N+1) = Σ_{n ≤ N+1} Λ(n)` (`Cx.psiN`) and `ψ₁(N+1) = Σ_{n ≤ N+1} Λ(n)(N+1−n)` (`Cx.p1`, equal to `Cx.psi1` by
  `Cx.psi1_eq`): `ψ₁(X+1) = ψ₁(X) + ψ(X)` (`Cx.p1_succ`), and since `ψ` is nondecreasing, for a step `H`
  `ψ₁(X) + Hψ(X) ≤ ψ₁(X+H)` (`Cx.p1_lower`) and `ψ₁(X) ≤ ψ₁(X−H) + Hψ(X)` (`Cx.p1_upper`). Hence
  **`|ψ(X) − X| ≤ (H²/2 + e₋ + e₀ + e₊)/H`** whenever `|ψ₁(Y) − Y²/2| ≤ e` at `Y = X − H, X, X + H` (`Cx.psi_of_psi1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPNTGrowth
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`ψ(N+1) = Σ_{d ≤ N} Λ(d+1)`**. -/
def psiN (N : Nat) : R := rs (fun d => R.vonM (d + 1)) N

/-- `ψ₁(N+1) = Σ_{d ≤ N} Λ(d+1)(N − d)`. -/
def p1 (N : Nat) : R := rs (fun d => R.vonM (d + 1) * R.ofQ (mq (N - d))) N

theorem rs_congr_le {f g : Nat → R} : ∀ K, (∀ d, d ≤ K → R.Eqv (f d) (g d)) → R.Eqv (rs f K) (rs g K)
  | 0, h => h 0 (Nat.le_refl 0)
  | K + 1, h => R.add_respects (rs_congr_le K fun d hd => h d (Nat.le_succ_of_le hd)) (h (K + 1) (Nat.le_refl _))

theorem rs_add (f g : Nat → R) : ∀ K, R.Eqv (rs (fun d => f d + g d) K) (rs f K + rs g K)
  | 0 => R.eqv_refl _
  | K + 1 => R.eqv_trans (R.add_respects (rs_add f g K) (R.eqv_refl _))
      (RE.eqv [rs f K, rs g K, f (K + 1), g (K + 1)] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qr2)

theorem mt_mul {N d : Nat} (h : d ≤ N) : Q.Eqv (mq (N + 1) * mt N d) (mq (N - d)) := by
  unfold mt; rw [if_pos h]
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem psi1_eq (N : Nat) : R.Eqv (psi1 N) (p1 N) := by
  unfold psi1 p1
  refine rs_congr_le N fun d hd => ?_
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (mt_mul hd)))
  exact RE.eqv [R.vonM (d + 1)] (e1 := .mul (.mul (.var 0) (.const (mq (N + 1)))) (.const (mt N d)))
    (e2 := .mul (.var 0) (.const (mq (N + 1) * mt N d))) fun v => by qr2

theorem p1_succ (N : Nat) : R.Eqv (p1 (N + 1)) (p1 N + psiN N) := by
  have hz : R.Eqv (R.vonM (N + 1 + 1) * R.ofQ (mq (N + 1 - (N + 1)))) (R.ofQ 0) := by
    rw [Nat.sub_self]
    exact RE.eqv [R.vonM (N + 1 + 1)] (e1 := .mul (.var 0) (.const (mq 0))) (e2 := .const 0) fun v => by qr2
  have hc : R.Eqv (rs (fun d => R.vonM (d + 1) * R.ofQ (mq (N + 1 - d))) N)
      (rs (fun d => R.vonM (d + 1) * R.ofQ (mq (N - d)) + R.vonM (d + 1)) N) :=
    rs_congr_le N fun d hd => by
      rw [show N + 1 - d = N - d + 1 by omega]
      exact RE.eqv [R.vonM (d + 1)] (e1 := .mul (.var 0) (.const (mq (N - d + 1))))
        (e2 := .add (.mul (.var 0) (.const (mq (N - d)))) (.var 0)) fun v => by qr2
  have e := R.eqv_trans hc (rs_add (fun d => R.vonM (d + 1) * R.ofQ (mq (N - d))) (fun d => R.vonM (d + 1)) N)
  show R.Eqv (rs (fun d => R.vonM (d + 1) * R.ofQ (mq (N + 1 - d))) N + R.vonM (N + 1 + 1) * R.ofQ (mq (N + 1 - (N + 1))))
    (rs (fun d => R.vonM (d + 1) * R.ofQ (mq (N - d))) N + rs (fun d => R.vonM (d + 1)) N)
  generalize rs (fun d => R.vonM (d + 1) * R.ofQ (mq (N + 1 - d))) N = a at e ⊢
  generalize rs (fun d => R.vonM (d + 1) * R.ofQ (mq (N - d))) N = b at e ⊢
  generalize rs (fun d => R.vonM (d + 1)) N = c at e ⊢
  refine R.eqv_trans (R.add_respects e hz) ?_
  exact RE.eqv [b, c] (e1 := .add (.add (.var 0) (.var 1)) (.const 0)) (e2 := .add (.var 0) (.var 1)) fun v => by qr2

/-! ### `ψ` is nondecreasing -/

theorem psiN_succ (N : Nat) : R.Le (psiN N) (psiN (N + 1)) := by
  show R.Le (psiN N) (psiN N + R.vonM (N + 1 + 1))
  exact R.le_trans (R.le_of_eqv (RE.eqv [psiN N] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.vonM_nonneg _))

theorem psiN_mono (N : Nat) : ∀ k, R.Le (psiN N) (psiN (N + k))
  | 0 => R.le_refl _
  | k + 1 => R.le_trans (psiN_mono N k) (psiN_succ (N + k))

/-! ### Differencing -/

/-- **`ψ₁(X) + Hψ(X) ≤ ψ₁(X+H)`**. -/
theorem p1_lower (N : Nat) : ∀ H, R.Le (p1 N + R.ofQ (mq H) * psiN N) (p1 (N + H))
  | 0 => R.le_of_eqv (RE.eqv [p1 N, psiN N] (e1 := .add (.var 0) (.mul (.const (mq 0)) (.var 1))) (e2 := .var 0)
      fun v => by qr2)
  | H + 1 => by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (p1_succ (N + H))))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (p1_lower N H) (psiN_mono N H))
    exact RE.eqv [p1 N, psiN N] (e1 := .add (.var 0) (.mul (.const (mq (H + 1))) (.var 1)))
      (e2 := .add (.add (.var 0) (.mul (.const (mq H)) (.var 1))) (.var 1)) fun v => by qr2

/-- **`ψ₁(X+H) ≤ ψ₁(X) + Hψ(X+H)`**. -/
theorem p1_upper (N : Nat) : ∀ H, R.Le (p1 (N + H)) (p1 N + R.ofQ (mq H) * psiN (N + H))
  | 0 => R.le_of_eqv (RE.eqv [p1 N, psiN N] (e1 := .var 0) (e2 := .add (.var 0) (.mul (.const (mq 0)) (.var 1)))
      fun v => by qr2)
  | H + 1 => by
    refine R.le_trans (R.le_of_eqv (p1_succ (N + H))) ?_
    have hs := psiN_succ (N + H)
    refine R.le_trans (R.add_le_add (R.le_trans (p1_upper N H) (R.add_le_add (R.le_refl _)
      (R.mul_le_mul_ofQ (ofInt_nonneg _) hs))) hs) (R.le_of_eqv ?_)
    exact RE.eqv [p1 N, psiN (N + H + 1)] (e1 := .add (.add (.var 0) (.mul (.const (mq H)) (.var 1))) (.var 1))
      (e2 := .add (.var 0) (.mul (.const (mq (H + 1))) (.var 1))) fun v => by qr2

/-! ### From `ψ₁` to `ψ` -/

theorem up_gen {y a b z0 z1 : R} {H X A0 A1 D : Q} (h : R.Le (a + R.ofQ H * y) b)
    (ha : R.Le (R.abs (a + -R.ofQ A0)) z0) (hb : R.Le (R.abs (b + -R.ofQ A1)) z1) (hD : Q.Eqv A1 (A0 + H * X + D)) :
    R.Le (R.ofQ H * (y + -R.ofQ X)) (R.ofQ D + (z0 + z1)) := by
  have hb' : R.Le (b + -R.ofQ (A0 + H * X + D)) z1 :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.ofQ_eqv (Q.eqv_symm hD))))) hb)
  have ha' : R.Le (-(a + -R.ofQ A0)) z0 := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) ha
  have h0 : R.Le ((a + R.ofQ H * y) + -b) (R.ofQ 0) :=
    R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _)) (RE.eqv [b] (e1 := .add (.var 0) (.neg (.var 0)))
      (e2 := .const 0) fun v => by qr2)
  refine R.le_of_eqv_of_le ?_ (R.le_trans (R.add_le_add (R.add_le_add h0 (R.add_le_add hb' ha')) (R.le_refl (R.ofQ D)))
    (R.le_of_eqv ?_))
  · exact RE.eqv [y, a, b] (e1 := .mul (.const H) (.add (.var 0) (.neg (.const X))))
      (e2 := .add (.add (.add (.add (.var 1) (.mul (.const H) (.var 0))) (.neg (.var 2)))
        (.add (.add (.var 2) (.neg (.const (A0 + H * X + D)))) (.neg (.add (.var 1) (.neg (.const A0)))))) (.const D))
      fun v => by qr2
  · exact RE.eqv [z0, z1] (e1 := .add (.add (.const 0) (.add (.var 1) (.var 0))) (.const D))
      (e2 := .add (.const D) (.add (.var 0) (.var 1))) fun v => by qr2

theorem down_gen {y a b z0 z1 : R} {H X A0 A1 D : Q} (h : R.Le a (b + R.ofQ H * y))
    (ha : R.Le (R.abs (a + -R.ofQ A0)) z0) (hb : R.Le (R.abs (b + -R.ofQ A1)) z1) (hD : Q.Eqv A0 (A1 + H * X + -D)) :
    R.Le (R.ofQ H * (R.ofQ X + -y)) (R.ofQ D + (z0 + z1)) := by
  have ha' : R.Le (-(a + -R.ofQ (A1 + H * X + -D))) z0 :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_of_eqv_of_le (R.abs_respects
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv (Q.eqv_symm hD))))) ha)
  have hb' : R.Le (b + -R.ofQ A1) z1 := R.le_trans (R.le_abs_self' _) hb
  have h0 : R.Le (a + -(b + R.ofQ H * y)) (R.ofQ 0) :=
    R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _)) (RE.eqv [b + R.ofQ H * y] (e1 := .add (.var 0) (.neg (.var 0)))
      (e2 := .const 0) fun v => by qr2)
  refine R.le_of_eqv_of_le ?_ (R.le_trans (R.add_le_add (R.add_le_add h0 (R.add_le_add ha' hb')) (R.le_refl (R.ofQ D)))
    (R.le_of_eqv ?_))
  · exact RE.eqv [y, a, b] (e1 := .mul (.const H) (.add (.const X) (.neg (.var 0))))
      (e2 := .add (.add (.add (.var 1) (.neg (.add (.var 2) (.mul (.const H) (.var 0)))))
        (.add (.neg (.add (.var 1) (.neg (.const (A1 + H * X + -D))))) (.add (.var 2) (.neg (.const A1))))) (.const D))
      fun v => by qr2
  · exact RE.eqv [z0, z1] (e1 := .add (.add (.const 0) (.add (.var 0) (.var 1))) (.const D))
      (e2 := .add (.const D) (.add (.var 0) (.var 1))) fun v => by qr2

theorem idA (N H : Nat) : Q.Eqv (mq (N + H + 1) * mq (N + H + 1) * invSucc 1)
    (mq (N + 1) * mq (N + 1) * invSucc 1 + mq H * mq (N + 1) + mq H * mq H * invSucc 1) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem idB (B H : Nat) : Q.Eqv (mq (B + H + 1) * mq (B + H + 1) * invSucc 1)
    (mq (B + 1) * mq (B + 1) * invSucc 1 + mq H * mq (B + H + 1) + -(mq H * mq H * invSucc 1)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring

theorem widen_p {a D z0 zm zp : R} (h : R.Le a (D + (z0 + zp))) (hm : R.Le (R.ofQ 0) zm) :
    R.Le a (D + (z0 + (zm + zp))) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [D, z0, zp] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.const 0)) fun v => by qr2))
    (R.le_trans (R.add_le_add (R.le_refl _) hm) (R.le_of_eqv (RE.eqv [D, z0, zp, zm]
      (e1 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.var 3))
      (e2 := .add (.var 0) (.add (.var 1) (.add (.var 3) (.var 2)))) fun v => by qr2))))

theorem widen_m {a D z0 zm zp : R} (h : R.Le a (D + (z0 + zm))) (hp : R.Le (R.ofQ 0) zp) :
    R.Le a (D + (z0 + (zm + zp))) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [D, z0, zm] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.const 0)) fun v => by qr2))
    (R.le_trans (R.add_le_add (R.le_refl _) hp) (R.le_of_eqv (RE.eqv [D, z0, zm, zp]
      (e1 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.var 3))
      (e2 := .add (.var 0) (.add (.var 1) (.add (.var 2) (.var 3)))) fun v => by qr2))))

theorem div_side {u c : R} {h : Nat} (hu : R.Le (R.ofQ (mq (h + 1)) * u) c) : R.Le u (R.ofQ (invSucc h) * c) :=
  R.le_of_eqv_of_le (RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const (invSucc h)) (.mul (.const (mq (h + 1))) (.var 0)))
    fun v => by qrpr) (R.mul_le_mul_ofQ (invSucc_nonneg h) hu)

/-- **`|ψ(X) − X| ≤ (H²/2 + e₀ + e₋ + e₊)/H`** (`X = B + H + 1`, `H = h + 1`) from `|ψ₁(Y) − Y²/2|` at
  `Y = X − H, X, X + H`. -/
theorem psi_of_psi1 {B h : Nat} {zm z0 zp : R}
    (hm : R.Le (R.abs (psi1 B + -R.ofQ (mq (B + 1) * mq (B + 1) * invSucc 1))) zm)
    (h0 : R.Le (R.abs (psi1 (B + (h + 1)) + -R.ofQ (mq (B + (h + 1) + 1) * mq (B + (h + 1) + 1) * invSucc 1))) z0)
    (hp : R.Le (R.abs (psi1 (B + (h + 1) + (h + 1)) +
      -R.ofQ (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) * invSucc 1))) zp) :
    R.Le (R.abs (psiN (B + (h + 1)) + -R.ofQ (mq (B + (h + 1) + 1))))
      (R.ofQ (invSucc h) * (R.ofQ (mq (h + 1) * mq (h + 1) * invSucc 1) + (z0 + (zm + zp)))) := by
  have em := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_symm (psi1_eq B)) (R.eqv_refl _))) hm
  have e0 := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_symm (psi1_eq (B + (h + 1)))) (R.eqv_refl _))) h0
  have ep := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_symm (psi1_eq (B + (h + 1) + (h + 1))))
    (R.eqv_refl _))) hp
  have zm0 : R.Le (R.ofQ 0) zm := R.le_trans (R.abs_nonneg _) hm
  have zp0 : R.Le (R.ofQ 0) zp := R.le_trans (R.abs_nonneg _) hp
  have U := up_gen (p1_lower (B + (h + 1)) (h + 1)) e0 ep (idA (B + (h + 1)) (h + 1))
  have Dn := down_gen (p1_upper B (h + 1)) e0 em (idB B (h + 1))
  generalize psiN (B + (h + 1)) = y at U Dn ⊢
  generalize R.ofQ (mq (h + 1) * mq (h + 1) * invSucc 1) = D at U Dn ⊢
  refine R.abs_le_of_both (div_side (widen_p U zm0)) (R.le_of_eqv_of_le ?_ (div_side (widen_m Dn zp0)))
  exact RE.eqv [y] (e1 := .neg (.add (.var 0) (.neg (.const (mq (B + (h + 1) + 1))))))
    (e2 := .add (.const (mq (B + (h + 1) + 1))) (.neg (.var 0))) fun v => by qr2

/-! ### The rate for `ψ` -/

theorem psi1_at {P Bt Tp j m T : Nat} (hT : T + 8 ≤ 2 ^ m) (hPB : Bt ≤ P) (hPT : P ≤ Tp)
    (hj : R.Le (R.lnat Tp) (R.ofQ (mq (j + 1)))) (hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat Bt)) :
    R.Le (R.abs (psi1 P + -R.ofQ (mq (P + 1) * mq (P + 1) * invSucc 1)))
      (R.ofQ (mq (Tp + 1) * mq (Tp + 1) *
        EbdG eN1 ((T + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + j + 4) j T)) := by
  have hX : Q.Le (mq (P + 1) * mq (P + 1)) (mq (Tp + 1) * mq (Tp + 1)) :=
    Q.mul_le_mul (ofInt_nonneg _) (mq_le_of (by omega)) (ofInt_nonneg _) (mq_le_of (by omega))
  exact R.le_trans (psi1_rate hT (R.le_trans (R.lnat_le hPT) hj) (R.le_trans hL (R.lnat_le hPB)))
    (R.ofQ_le (Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) hX (EbdG_nonneg _ _ _ _ _) (Q.le_refl _)))

/-- **`ψ(X) = X + O(H + X² E/H)`**, all constants explicit: for `X = B + H + 1` (`H = h + 1`), `T + 8 ≤ 2^m`,
  `log(X + H) ≤ j + 1` and `6K_d (m+1)¹⁰ ≤ log(X − H)`,
  `|ψ(X) − X| ≤ (H²/2 + 3 (X+H)² E)/H` with `E = (32e S(j)(T+2) + 16e(Q+1) + 32(Q + 2E' + 2))/(T+2)²`,
  `Q = (T+5) K_q (m+1)¹⁹`, `E' = 4K_d(m+1)⁹ + j + 4`. With `T + 8 = 2^m` and `H ≈ X 2^{−m/2}` this is
  `ψ(X) = X + O(X ((j+1)² + (m+1)¹⁹) 2^{−m/2})`, `m ≍ (log X)^{1/10}`. -/
theorem psi_rate {B h j m T : Nat} (hT : T + 8 ≤ 2 ^ m)
    (hj : R.Le (R.lnat (B + (h + 1) + (h + 1))) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat B)) :
    R.Le (R.abs (psiN (B + (h + 1)) + -R.ofQ (mq (B + (h + 1) + 1))))
      (R.ofQ (invSucc h) * (R.ofQ (mq (h + 1) * mq (h + 1) * invSucc 1) +
        R.ofQ (mq 3 * (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
          EbdG eN1 ((T + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + j + 4) j T)))) := by
  have hm := psi1_at (P := B) hT (Nat.le_refl _) (by omega) hj hL
  have h0 := psi1_at (P := B + (h + 1)) hT (by omega) (by omega) hj hL
  have hp := psi1_at (P := B + (h + 1) + (h + 1)) hT (by omega) (Nat.le_refl _) hj hL
  refine R.le_trans (psi_of_psi1 hm h0 hp) (R.mul_le_mul_ofQ (invSucc_nonneg h) (R.add_le_add (R.le_refl _)
    (R.le_of_eqv ?_)))
  generalize mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
    EbdG eN1 ((T + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + j + 4) j T = z
  exact RE.eqv [] (e1 := .add (.const z) (.add (.const z) (.const z))) (e2 := .const (mq 3 * z)) fun v => by qr2

end Cx

end TDLean.Constructive

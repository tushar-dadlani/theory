/-
  TDLean.Constructive.CxThetaRate -- **W378: `ψ` and `θ` within `X·e^{−c√log X}` of `X`, uniformly past a threshold**.

  `Cx.psi_XU` fixes `m, r` and asks for a step `H` with `H·2^r ≤ X ≤ 2H·2^r`; taking `H = ⌊X/2^r⌋` at every `X`:
  * **`Cx.psi_unif`**: for fixed `m ≥ 4`, `1 ≤ r`, `2r ≤ m`, and **every** `X ≥ 2^{12K_d(m+1)²+1}`,
    `|ψ(X) − X| ≤ X (48 K_E (blen(2X)² + (m+1)³) + 1)/2^r`;
  * **`Cx.theta_unif`**: the same for `θ`, with `ψ − θ ≤ 2a·a·2^a` (W377) absorbed as `2·blen(2X)²·X/2^r`.
  These bounds are monotone in `X` (for fixed `m, r`), which is what partial summation needs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiTheta
import TDLean.Constructive.CxUMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gUKF_pos (a b c A : Nat) : 1 ≤ gUKF a b c A := by unfold gUKF; omega

theorem gKdU_pos (P : UPar) : 1 ≤ gKdU P :=
  Nat.mul_pos (zδ (P.T0 + 2)).den_pos (gUKF_pos _ _ _ _)

theorem qnum_le {a b d : Nat} (hd : 0 < d) (h : a ≤ b) :
    Q.Le ⟨((a : Nat) : Int), d, hd⟩ ⟨((b : Nat) : Int), d, hd⟩ := by
  unfold Q.Le; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) (Int.natCast_nonneg _)

theorem exp_ge_r (K m r : Nat) (hK : 1 ≤ K) (hm : 4 ≤ m) (hr : 2 * r ≤ m) : 2 * r + 16 ≤ 12 * K * (m + 1) ^ 2 := by
  have h1 : (m + 1) ^ 2 = (m + 1) * (m + 1) := Nat.pow_two _
  have h2 : 5 * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (m + 1) ^ 2 ≤ K * (m + 1) ^ 2 := Nat.le_mul_of_pos_left _ hK
  have e : 12 * K * (m + 1) ^ 2 = 12 * (K * (m + 1) ^ 2) := by rw [Nat.mul_assoc]
  omega

theorem pow_two_succ (E : Nat) : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ]; omega

/-- **`|ψ(X) − X| ≤ X (48 K_E (blen(2X)² + (m+1)³) + 1)/2^r`** for every `X = n + 1 ≥ 2^{12K_d(m+1)²+1}`. -/
theorem psi_unif (P : UPar) {m r n : Nat} (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ m)
    (hn : 2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1) ≤ n + 1) :
    R.Le (R.abs (psiN n + -R.ofQ (mq (n + 1))))
      (R.ofQ ⟨(((n + 1) * (48 * gKEU P * (blen (2 * n + 2) ^ 2 + (m + 1) ^ 3) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) := by
  have hrE := exp_ge_r (gKdU P) m r (gKdU_pos P) hm hr
  obtain ⟨E, hE⟩ : ∃ E, E = 12 * gKdU P * (m + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hE] at hn hrE
  have hE2 := pow_two_succ E
  have h2r : 2 ^ r ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
  have hr2 : 2 ≤ 2 ^ r := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr1)
  obtain ⟨H, hH⟩ : ∃ H, H = (n + 1) / 2 ^ r := ⟨_, rfl⟩
  have hdm : H * 2 ^ r ≤ n + 1 := hH ▸ Nat.div_mul_le_self (n + 1) (2 ^ r)
  have hmod : n + 1 < H * 2 ^ r + 2 ^ r := by
    have h1 := Nat.div_add_mod (n + 1) (2 ^ r)
    have h2 := Nat.mod_lt (n + 1) (Nat.two_pow_pos r)
    rw [← hH, Nat.mul_comm] at h1; omega
  have hH1 : 1 ≤ H := hH ▸ (Nat.le_div_iff_mul_le (Nat.two_pow_pos r)).2 (by rw [Nat.one_mul]; omega)
  have hH2 : H * 2 ≤ H * 2 ^ r := Nat.mul_le_mul_left H hr2
  have hHr : 2 ^ r ≤ H * 2 ^ r := Nat.le_mul_of_pos_left _ hH1
  obtain ⟨B, hB⟩ : ∃ B, B = n - H := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = H - 1 := ⟨_, rfl⟩
  have hh1 : h + 1 = H := by omega
  have hHX : (h + 1) * 2 ^ r ≤ B + h + 2 := by rw [hh1]; omega
  have hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r) := by rw [hh1]; omega
  have hBB : 2 ^ (12 * gKdU P * (m + 1) ^ 2) ≤ B + 1 := by rw [← hE]; omega
  have p := psi_XU P (B := B) (h := h) hm hr hHX hXH hBB
  rw [show B + (h + 1) = n by omega, show B + h + 2 = n + 1 by omega] at p
  refine R.le_trans p (R.ofQ_le (qnum_le _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (blen_mono (by omega)) 2) _)) 1))))

/-- `t ≤ p ≤ t + E ⇒ |t − x| ≤ |p − x| + E`. -/
theorem sandwich {t p x E : R} (h1 : R.Le t p) (h2 : R.Le p (t + E)) :
    R.Le (R.abs (t + -x)) (R.abs (p + -x) + E) := by
  have hE0 : R.Le (R.ofQ 0) E := by
    have := R.add_le_add (R.le_trans h1 h2) (R.le_refl (-t))
    exact R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0)))
      fun v => by qr2)) (R.le_trans this (R.le_of_eqv (RE.eqv [t, E] (e1 := .add (.add (.var 0) (.var 1))
        (.neg (.var 0))) (e2 := .var 1) fun v => by qr2)))
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_trans (R.le_abs_self' _) ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs (p + -x)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qr2)) (R.add_le_add (R.le_refl _) hE0)
  · have k1 : R.Le (p + -E) t := R.le_trans (R.add_le_add h2 (R.le_refl (-E))) (R.le_of_eqv
      (RE.eqv [t, E] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qr2))
    have k2 : R.Le (x + -t) (x + -(p + -E)) := R.add_le_add (R.le_refl x) (R.neg_le_neg k1)
    have h3 : R.Le (-(t + -x)) (-(p + -x) + E) :=
      R.le_trans (R.le_of_eqv (RE.eqv [t, x] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qr2)) (R.le_trans k2 (R.le_of_eqv
          (RE.eqv [x, p, E] (e1 := .add (.var 0) (.neg (.add (.var 1) (.neg (.var 2)))))
            (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.var 2)) fun v => by qr2)))
    exact R.le_trans h3 (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_refl _))

theorem pp_q (n r L a b : Nat) (hL : 2 * r + 18 ≤ L) (hLn : 2 ^ (L - 1) ≤ n + 2) (ha : a = L / 2 + 1)
    (hb : L ≤ b) :
    Q.Le (mq (2 ^ a * (2 * a) * a)) ⟨((((n + 1) * (2 * b ^ 2)) : Nat) : Int), 2 ^ r, Nat.two_pow_pos r⟩ := by
  have har : a + r + 3 ≤ L - 1 := by omega
  have h1 : 2 ^ (a + r + 3) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) har
  have e1 : 2 ^ (a + r + 3) = 2 ^ a * 2 ^ r * 8 := by rw [Nat.pow_add, Nat.pow_add]
  have h2 : 2 ^ a * 2 ^ r ≤ n + 1 := by omega
  have h3 : 2 * a * a ≤ 2 * b ^ 2 := by
    rw [Nat.pow_two, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have h4 := Nat.mul_le_mul h2 h3
  unfold Q.Le mq ofInt
  show ((2 ^ a * (2 * a) * a : Nat) : Int) * ((2 ^ r : Nat) : Int) ≤ (((n + 1) * (2 * b ^ 2) : Nat) : Int) * ((1 : Nat) : Int)
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  refine Int.ofNat_le.2 (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h4 (Nat.le_of_eq (Nat.mul_one _).symm)))
  rw [Nat.mul_assoc (2 ^ a), Nat.mul_assoc]; iring

theorem q_add_same (A B d : Nat) (hd : 0 < d) :
    Q.Eqv ((⟨((A : Nat) : Int), d, hd⟩ : Q) + ⟨((B : Nat) : Int), d, hd⟩) ⟨(((A + B) : Nat) : Int), d, hd⟩ := by
  unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring

/-- **`|θ(X) − X| ≤ X ((48 K_E + 2) blen(2X)² + 48 K_E (m+1)³ + 1)/2^r`** for every `X = n + 1 ≥ 2^{12K_d(m+1)²+1}`. -/
theorem theta_unif (P : UPar) {m r n : Nat} (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ m)
    (hn : 2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1) ≤ n + 1) :
    R.Le (R.abs (R.theta (n + 1) + -R.ofQ (mq (n + 1))))
      (R.ofQ ⟨(((n + 1) * ((48 * gKEU P + 2) * blen (2 * n + 2) ^ 2 + 48 * gKEU P * (m + 1) ^ 3 + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) := by
  have hp := psi_unif P hm hr1 hr hn
  have hrE := exp_ge_r (gKdU P) m r (gKdU_pos P) hm hr
  obtain ⟨E, hE⟩ : ∃ E, E = 12 * gKdU P * (m + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hE] at hn hrE
  obtain ⟨L, hL⟩ : ∃ L, L = blen (n + 2) := ⟨_, rfl⟩
  have hLE : E + 2 ≤ L := hL ▸ blen_ge_of_pow (Nat.le_trans hn (Nat.le_succ _))
  have hLn : 2 ^ (L - 1) ≤ n + 2 := by
    have := Nat.log2_self_le (show n + 2 ≠ 0 by omega)
    rw [hL]; exact this
  have hLlt : n + 2 < 2 ^ L := hL ▸ lt_blen (n + 2)
  obtain ⟨a, ha⟩ : ∃ a, a = L / 2 + 1 := ⟨_, rfl⟩
  have hN : n + 2 ≤ 2 ^ (2 * a) := Nat.le_trans (Nat.le_of_lt hLlt) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨h1, h2⟩ := psi_theta (N := n) hN
  have hb : L ≤ blen (2 * n + 2) := hL ▸ blen_mono (by omega)
  have hq := pp_q n r L a (blen (2 * n + 2)) (by omega) hLn ha hb
  refine R.le_trans (sandwich h1 h2) (R.le_trans (R.add_le_add hp (R.ofQ_le hq)) ?_)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_add_same _ _ _ _)))) (R.ofQ_le (qnum_le _ (Nat.le_of_eq ?_)))
  iring

end Cx

end TDLean.Constructive

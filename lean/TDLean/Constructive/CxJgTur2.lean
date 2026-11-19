/-
  TDLean.Constructive.CxJgTur2 -- **W1081: Turán for every `n ≥ 2` from the log-concavity of CNV's kernel** (move 15, P4).

  `JgLC` (`Cx.JgLC`) is the log-concavity of `Φ(√s)` in the division-free two-point form, for the truncated kernels
  with an arbitrarily small slack: for every `ε = 1/(e+1)` there is `M₀` with `W_M(u,v) ≥ −ε·ω(u)ω(v)` for all
  `M ≥ M₀`, `u, v ≥ 0` (`W_M`, `ω` from W1080). It holds for the full kernel by Csordas–Norfolk–Varga (1986); it is
  **not proved here** (see the plan, §7 P4 state). From it:

      **`turan_ge2 : JgLC → ∀ n, 2 ≤ n → γ(n−1)·γ(n+1) ≤ γ(n)²`**   (`Cx.turan_ge2`)

  via the truncated form of W1080 at `a = 2n − 1`, the summed integration by parts `B'_{k+1} = −(k+1)B_k`
  (`Cx.jt_ibpS`), the moment tails `jt_D_tail` (perturbation `Cx.jt_pert`, with all moments ≥ 0) and the rational
  algebra `jt_red` of W1079.

  The Turán inequalities for `γ` are an unconditional infinite family (Csordas–Norfolk–Varga 1986); they do **not**
  bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgTur1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **Log-concavity of CNV's kernel (two-point form, truncated, with slack).** -/
def JgLC : Prop :=
  ∀ e : Nat, ∃ M0 : Nat, ∀ M, M0 ≤ M → ∀ u v : R, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) v →
    R.Le (-(R.ofQ (invSucc e) * (jωt u * jωt v))) (jW M u v)

/-! ## Summed integration by parts -/

theorem jt_negm_alg (C X : Cx) : Eqv (-(C * X)) ((-C) * X) :=
  CE.eqv [C, X] (e1 := .neg (.mul (.var 0) (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem jt_re_negmul (c : R) (z : Cx) : R.Eqv ((-(ofR c)) * z).re (-(c * z.re)) :=
  RE.eqv [c, z.re, z.im] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qr2

/-- **`Re B'_{k+1} = −(k+1)·Re B_k`.** -/
theorem jt_ibpS (M k : Nat) : R.Eqv (jBQ M (k + 1)).re (-(R.ofQ (mq (k + 1)) * (jBP M k).re)) :=
  R.eqv_trans (jt_dsum_p (-(ofR (R.ofQ (mq (k + 1))))) (fun m => eqv_trans (jt_ibp (jmAh m) k) (jt_negm_alg _ _)) M).1
    (jt_re_negmul _ _)

/-! ## Signs and tails -/

theorem jt_BP_nonneg (M j : Nat) : R.Le (R.ofQ 0) (jBP M (j + 1 + 1)).re :=
  jm_dsum_ge0 (p := fun m => jtB (jmAh m) (j + 1 + 1))
    (fun m => R.le_trans (jm_D_nonneg (jmA2 m) j) (R.le_of_eqv (jm_comb (jmAh m) j).1))
    (R.le_trans (jm_D_nonneg (jmA2 0) j) (R.le_of_eqv (jm_comb (jmAh 0) j).1)) M

theorem jt_β_nonneg (j : Nat) : R.Le (R.ofQ 0) (jβ j) := R.le_trans (R.exp_nonneg _) (jm_Dtot_ge j)

theorem jt_re_sub (z w : Cx) : R.Eqv (z + -w).re (z.re + -w.re) := R.eqv_refl _

theorem jt_tail_re (j M : Nat) :
    R.Le (R.abs (jβ j + -(jBP M (j + 1 + 1)).re)) (R.ofQ (ofInt ((jmB j : Nat) : Int) * invSucc M)) :=
  R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (jt_re_sub (jmDt j) (jBP M (j + 1 + 1)))))
    (R.le_trans (abs_re_le _) (jt_D_tail j M))

/-! ## Perturbation of the quadratic form -/

theorem jt_abs_split {t d : R} (h : R.Le (R.abs t) d) : R.Le (R.ofQ 0) (t + d) ∧ R.Le (R.ofQ 0) (d + -t) := by
  refine ⟨?_, R.sub_nonneg (R.le_trans (R.le_abs_self' t) h)⟩
  have h2 : R.Le (-t) d := R.le_trans (R.le_abs_self' (-t)) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv t)) h)
  exact R.le_trans (R.sub_nonneg h2) (R.le_of_eqv (RE.eqv [t, d] (e1 := .add (.var 1) (.neg (.neg (.var 0))))
    (e2 := .add (.var 0) (.var 1)) fun v => by qring))

theorem jt_pert_alg (k1 k2 x y z x' y' z' dx dy dz : R) :
    R.Eqv (k1 * ((y + y') * ((y + -y') + dy)) + k2 * (z * (dx + -(x + -x')) + x' * (dz + -(z + -z'))))
      ((k1 * (y * y) + -(k2 * (x * z))) +
        -(k1 * (y' * y') + -(k2 * (x' * z')) + -(k1 * (dy * (y + y')) + k2 * (dx * z + dz * x')))) :=
  RE.eqv [k1, k2, x, y, z, x', y', z', dx, dy, dz]
    (e1 := .add (.mul (.var 0) (.mul (.add (.var 3) (.var 6)) (.add (.add (.var 3) (.neg (.var 6))) (.var 9))))
      (.mul (.var 1) (.add (.mul (.var 4) (.add (.var 8) (.neg (.add (.var 2) (.neg (.var 5))))))
        (.mul (.var 5) (.add (.var 10) (.neg (.add (.var 4) (.neg (.var 7)))))))))
    (e2 := .add (.add (.mul (.var 0) (.mul (.var 3) (.var 3))) (.neg (.mul (.var 1) (.mul (.var 2) (.var 4)))))
      (.neg (.add (.add (.mul (.var 0) (.mul (.var 6) (.var 6))) (.neg (.mul (.var 1) (.mul (.var 5) (.var 7)))))
        (.neg (.add (.mul (.var 0) (.mul (.var 9) (.add (.var 3) (.var 6))))
          (.mul (.var 1) (.add (.mul (.var 8) (.var 4)) (.mul (.var 10) (.var 5)))))))))
    fun v => by qring

/-- **`T(x′,y′,z′) − penalty ≤ T(x,y,z)`** for `T = k₁y² − k₂xz`, `|x − x′| ≤ d_x` etc., signs as stated. -/
theorem jt_pert {k1 k2 x y z x' y' z' dx dy dz : R} (h1 : R.Le (R.ofQ 0) k1) (h2 : R.Le (R.ofQ 0) k2)
    (hx' : R.Le (R.ofQ 0) x') (hy : R.Le (R.ofQ 0) y) (hy' : R.Le (R.ofQ 0) y') (hz : R.Le (R.ofQ 0) z)
    (ex : R.Le (R.abs (x + -x')) dx) (ey : R.Le (R.abs (y + -y')) dy) (ez : R.Le (R.abs (z + -z')) dz) :
    R.Le (k1 * (y' * y') + -(k2 * (x' * z')) + -(k1 * (dy * (y + y')) + k2 * (dx * z + dz * x')))
      (k1 * (y * y) + -(k2 * (x * z))) := by
  refine R.le_of_sub_nonneg (R.le_trans ?_ (R.le_of_eqv (jt_pert_alg _ _ _ _ _ _ _ _ _ _ _)))
  exact R.add_nonneg' (R.mul_nonneg h1 (R.mul_nonneg (R.add_nonneg' hy hy') (jt_abs_split ey).1))
    (R.mul_nonneg h2 (R.add_nonneg' (R.mul_nonneg hz (jt_abs_split ex).2) (R.mul_nonneg hx' (jt_abs_split ez).2)))

/-! ## The truncated form after integration by parts -/

theorem jt_T_alg (x y z K1 K2 : R) :
    R.Eqv (z * -(K2 * x) + -(-(K1 * y)) * y + -y * -(K1 * y) + -(K2 * x) * z)
      ((K1 * (y * y) + -(K2 * (x * z))) + (K1 * (y * y) + -(K2 * (x * z)))) :=
  RE.eqv [x, y, z, K1, K2]
    (e1 := .add (.add (.add (.mul (.var 2) (.neg (.mul (.var 4) (.var 0)))) (.mul (.neg (.neg (.mul (.var 3) (.var 1))))
      (.var 1))) (.mul (.neg (.var 1)) (.neg (.mul (.var 3) (.var 1))))) (.mul (.neg (.mul (.var 4) (.var 0))) (.var 2)))
    (e2 := .add (.add (.mul (.var 3) (.mul (.var 1) (.var 1))) (.neg (.mul (.var 4) (.mul (.var 0) (.var 2)))))
      (.add (.mul (.var 3) (.mul (.var 1) (.var 1))) (.neg (.mul (.var 4) (.mul (.var 0) (.var 2))))))
    fun v => by qring

/-- `d·(t + t′) ≤ τ·(B(2t + B))` from `d ≤ Bτ`, `t′ ≤ t + d`, `τ ≤ 1`. -/
theorem jt_dbound {d B τ t t' : R} (hd : R.Le d (B * τ)) (hτ1 : R.Le τ (R.ofQ 1))
    (hB : R.Le (R.ofQ 0) B) (hτ : R.Le (R.ofQ 0) τ) (ht : R.Le (R.ofQ 0) t) (ht' : R.Le (R.ofQ 0) t')
    (htt : R.Le t' (t + d)) : R.Le (d * (t + t')) (τ * (B * (t + t + B))) := by
  have hBτ : R.Le (B * τ) B := R.le_trans (R.mul_le_mul_left' hB hτ1) (R.le_of_eqv (RE.eqv [B]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2))
  have hs : R.Le (t + t') (t + t + B) := R.le_trans (R.add_le_add (R.le_refl t) htt)
    (R.le_trans (R.le_of_eqv (RE.eqv [t, d] (e1 := .add (.var 0) (.add (.var 0) (.var 1)))
      (e2 := .add (.add (.var 0) (.var 0)) (.var 1)) fun v => by qring)) (R.add_le_add (R.le_refl _) (R.le_trans hd hBτ)))
  refine R.le_trans (rmul_le2 hd hs (R.mul_nonneg hB hτ) (R.add_nonneg' ht ht')) (R.le_of_eqv ?_)
  exact RE.eqv [B, τ, t] (e1 := .mul (.mul (.var 0) (.var 1)) (.add (.add (.var 2) (.var 2)) (.var 0)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.add (.add (.var 2) (.var 2)) (.var 0)))) fun v => by qring

theorem jt_le_of_abs {y y' d : R} (h : R.Le (R.abs (y + -y')) d) : R.Le y' (y + d) :=
  R.le_trans (R.le_of_eqv (RE.eqv [y, y'] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
    fun v => by qring)) (R.add_le_add (R.le_refl y) (R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv _))) h))

theorem jt_pen_alg (K1 K2 τ A B C : R) :
    R.Eqv (K1 * (τ * A) + K2 * (τ * B + τ * C)) (τ * (K1 * A + K2 * (B + C))) :=
  RE.eqv [K1, K2, τ, A, B, C]
    (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 3))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.mul (.var 2) (.var 5)))))
    (e2 := .mul (.var 2) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.add (.var 4) (.var 5))))) fun v => by qring

/-- **The penalty is `≤ τ·G`**, `G = K₁B_y(2y + B_y) + K₂(B_x z + B_z(x + B_x))`. -/
theorem jt_penb {K1 K2 x y z x' y' BX BY BZ τ : R} (hK1 : R.Le (R.ofQ 0) K1) (hK2 : R.Le (R.ofQ 0) K2)
    (_hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) (_hx' : R.Le (R.ofQ 0) x') (hy' : R.Le (R.ofQ 0) y')
    (hBX : R.Le (R.ofQ 0) BX) (hBY : R.Le (R.ofQ 0) BY) (hBZ : R.Le (R.ofQ 0) BZ) (hτ : R.Le (R.ofQ 0) τ)
    (hτ1 : R.Le τ (R.ofQ 1)) (ey : R.Le y' (y + BY * τ)) (ex : R.Le x' (x + BX * τ)) :
    R.Le (K1 * ((BY * τ) * (y + y')) + K2 * ((BX * τ) * z + (BZ * τ) * x'))
      (τ * (K1 * (BY * (y + y + BY)) + K2 * (BX * z + BZ * (x + BX)))) := by
  have a1 := jt_dbound (R.le_refl (BY * τ)) hτ1 hBY hτ hy hy' ey
  have a2 : R.Le ((BX * τ) * z) (τ * (BX * z)) := R.le_of_eqv (RE.eqv [BX, τ, z]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qring)
  have hBXτ : R.Le (BX * τ) BX := R.le_trans (R.mul_le_mul_left' hBX hτ1) (R.le_of_eqv (RE.eqv [BX]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2))
  have a3 : R.Le ((BZ * τ) * x') (τ * (BZ * (x + BX))) :=
    R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hBZ hτ) (R.le_trans ex (R.add_le_add (R.le_refl x) hBXτ)))
      (R.le_of_eqv (RE.eqv [BZ, τ, x, BX] (e1 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (e2 := .mul (.var 1) (.mul (.var 0) (.add (.var 2) (.var 3)))) fun v => by qring))
  exact R.le_trans (R.add_le_add (R.mul_le_mul_left' hK1 a1) (R.mul_le_mul_left' hK2 (R.add_le_add a2 a3)))
    (R.le_of_eqv (jt_pen_alg _ _ _ _ _ _))

theorem jt_fin_alg (T T' pen G τ O : R) :
    R.Eqv (((T' + -pen) + pen) + ((T' + -pen) + pen) + (τ * O) * O) ((T' + T') + (τ * O) * O) :=
  RE.eqv [T, T', pen, G, τ, O]
    (e1 := .add (.add (.add (.add (.var 1) (.neg (.var 2))) (.var 2)) (.add (.add (.var 1) (.neg (.var 2))) (.var 2)))
      (.mul (.mul (.var 4) (.var 5)) (.var 5)))
    (e2 := .add (.add (.var 1) (.var 1)) (.mul (.mul (.var 4) (.var 5)) (.var 5))) fun v => by qring

theorem jt_fin_alg2 (T G τ O : R) :
    R.Eqv ((T + τ * G) + (T + τ * G) + (τ * O) * O) ((T + T) + τ * ((G + G) + O * O)) :=
  RE.eqv [T, G, τ, O]
    (e1 := .add (.add (.add (.var 0) (.mul (.var 2) (.var 1))) (.add (.var 0) (.mul (.var 2) (.var 1))))
      (.mul (.mul (.var 2) (.var 3)) (.var 3)))
    (e2 := .add (.add (.var 0) (.var 0)) (.mul (.var 2) (.add (.add (.var 1) (.var 1)) (.mul (.var 3) (.var 3)))))
    fun v => by qring

/-- **Closing**: `0 ≤ 2T + τ(2G + Ω²)` from the truncated inequality, the perturbation and the penalty bound. -/
theorem jt_final {T T' pen G τ O : R} (h1 : R.Le (-(τ * O) * O) (T' + T')) (h2 : R.Le (T' + -pen) T)
    (h3 : R.Le pen (τ * G)) : R.Le (R.ofQ 0) ((T + T) + τ * ((G + G) + O * O)) := by
  have h0 : R.Le (R.ofQ 0) ((T' + T') + (τ * O) * O) :=
    R.le_trans (R.sub_nonneg h1) (R.le_of_eqv (RE.eqv [T', τ, O]
      (e1 := .add (.add (.var 0) (.var 0)) (.neg (.mul (.neg (.mul (.var 1) (.var 2))) (.var 2))))
      (e2 := .add (.add (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 2)) (.var 2))) fun v => by qring))
  have hT : R.Le ((T' + -pen) + pen) (T + τ * G) := R.add_le_add h2 h3
  exact R.le_trans h0 (R.le_trans (R.le_of_eqv (R.eqv_symm (jt_fin_alg T T' pen G τ O)))
    (R.le_trans (R.add_le_add (R.add_le_add hT hT) (R.le_refl _)) (R.le_of_eqv (jt_fin_alg2 _ _ _ _))))

theorem jt_half {T : R} (h : R.Le (R.ofQ 0) (T + T)) : R.Le (R.ofQ 0) T :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.const 0))
    fun v => by qr2)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h))
    (R.le_of_eqv (RE.eqv [T] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by qrc))

theorem jt_tail_le (j M n : Nat) (h : n ≤ M) :
    R.Le (R.ofQ (ofInt ((jmB j : Nat) : Int) * invSucc M)) (R.ofQ (mq (jmB j)) * R.ofQ (invSucc n)) :=
  R.le_trans (R.ofQ_le (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (invSucc_nonneg _) (invSucc_anti h))) (R.le_of_eqv (ofQ_mul2 _ _))

/-- **CNV's form at `n = p + 2`: `(2n−1)β_{2n−2}β_{2n+2} ≤ (2n+1)β_{2n}²`**, given `JgLC`. -/
theorem jt_cnv (hLC : JgLC) (p : Nat) :
    R.Le (R.ofQ (mq (2 * p + 1 + 1 + 1)) * (jβ (2 * p) * jβ (2 * (p + 1 + 1))))
      (R.ofQ (mq (2 * p + 1 + 1 + 1 + 1 + 1)) * (jβ (2 * (p + 1)) * jβ (2 * (p + 1)))) := by
  have hK1 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * p + 1 + 1 + 1 + 1 + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hK2 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * p + 1 + 1 + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hB : ∀ j, R.Le (R.ofQ 0) (R.ofQ (mq (jmB j))) := fun j => R.ofQ_le (ofInt_nonneg _)
  refine R.le_of_sub_nonneg (jt_half ?_)
  refine R.le_of_le_add_small (c := R.bound ((
      (R.ofQ (mq (2 * p + 1 + 1 + 1 + 1 + 1)) * (R.ofQ (mq (jmB (2 * (p + 1)))) * (jβ (2 * (p + 1)) + jβ (2 * (p + 1)) +
        R.ofQ (mq (jmB (2 * (p + 1)))))) + R.ofQ (mq (2 * p + 1 + 1 + 1)) * (R.ofQ (mq (jmB (2 * p))) * jβ (2 * (p + 1 + 1)) +
        R.ofQ (mq (jmB (2 * (p + 1 + 1)))) * (jβ (2 * p) + R.ofQ (mq (jmB (2 * p)))))) +
      (R.ofQ (mq (2 * p + 1 + 1 + 1 + 1 + 1)) * (R.ofQ (mq (jmB (2 * (p + 1)))) * (jβ (2 * (p + 1)) + jβ (2 * (p + 1)) +
        R.ofQ (mq (jmB (2 * (p + 1)))))) + R.ofQ (mq (2 * p + 1 + 1 + 1)) * (R.ofQ (mq (jmB (2 * p))) * jβ (2 * (p + 1 + 1)) +
        R.ofQ (mq (jmB (2 * (p + 1 + 1)))) * (jβ (2 * p) + R.ofQ (mq (jmB (2 * p))))))) +
      jΩ (2 * p + 1 + 1 + 1) * jΩ (2 * p + 1 + 1 + 1))) fun n => ?_
  obtain ⟨M0, hM⟩ := hLC n
  have hn : n ≤ M0 + n := Nat.le_add_left n M0
  have tr := jt_trunc (M0 + n) (2 * p + 1 + 1 + 1) n (hM (M0 + n) (Nat.le_add_right M0 n))
  have hτ0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := R.ofQ_le (invSucc_nonneg _)
  have hτ1 : R.Le (R.ofQ (invSucc n)) (R.ofQ 1) := R.ofQ_le (invSucc_le_one _)
  have q0 := jt_ibpS (M0 + n) (2 * p + 1 + 1)
  have q2 := jt_ibpS (M0 + n) (2 * p + 1 + 1 + 1 + 1)
  have hx'0 : R.Le (R.ofQ 0) (jBP (M0 + n) (2 * p + 1 + 1)).re := jt_BP_nonneg (M0 + n) (2 * p)
  have hy'0 : R.Le (R.ofQ 0) (jBP (M0 + n) (2 * p + 1 + 1 + 1 + 1)).re := jt_BP_nonneg (M0 + n) (2 * (p + 1))
  have ex : R.Le (R.abs (jβ (2 * p) + -(jBP (M0 + n) (2 * p + 1 + 1)).re)) (R.ofQ (mq (jmB (2 * p))) * R.ofQ (invSucc n)) :=
    R.le_trans (jt_tail_re (2 * p) (M0 + n)) (jt_tail_le _ _ _ hn)
  have ey : R.Le (R.abs (jβ (2 * (p + 1)) + -(jBP (M0 + n) (2 * p + 1 + 1 + 1 + 1)).re))
      (R.ofQ (mq (jmB (2 * (p + 1)))) * R.ofQ (invSucc n)) :=
    R.le_trans (jt_tail_re (2 * (p + 1)) (M0 + n)) (jt_tail_le _ _ _ hn)
  have ez : R.Le (R.abs (jβ (2 * (p + 1 + 1)) + -(jBP (M0 + n) (2 * p + 1 + 1 + 1 + 1 + 1 + 1)).re))
      (R.ofQ (mq (jmB (2 * (p + 1 + 1)))) * R.ofQ (invSucc n)) :=
    R.le_trans (jt_tail_re (2 * (p + 1 + 1)) (M0 + n)) (jt_tail_le _ _ _ hn)
  have tr2 := R.le_trans tr (R.le_of_eqv (R.eqv_trans (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) q0) (R.mul_respects (R.neg_respects q2) (R.eqv_refl _)))
    (R.mul_respects (R.eqv_refl _) q2)) (R.mul_respects q0 (R.eqv_refl _))) (jt_T_alg _ _ _ _ _)))
  have pe := jt_pert hK1 hK2 hx'0 (jt_β_nonneg _) hy'0 (jt_β_nonneg _) ex ey ez
  have pb := jt_penb hK1 hK2 (jt_β_nonneg (2 * p)) (jt_β_nonneg (2 * (p + 1))) hx'0 hy'0 (hB _) (hB _) (hB _) hτ0 hτ1
    (jt_le_of_abs ey) (jt_le_of_abs ex) (z := jβ (2 * (p + 1 + 1))) (BZ := R.ofQ (mq (jmB (2 * (p + 1 + 1)))))
  have fin := jt_final tr2 pe pb
  refine R.le_trans fin (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_left' hτ0
    (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))) (R.le_of_eqv ?_)))
  exact R.eqv_trans (RE.eqv [R.ofQ (invSucc n), R.ofQ (mq (R.bound _))] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.var 1) (.var 0)) fun v => by qring) (R.eqv_symm (ofQ_mul2 _ _))

/-- **Turán for every `n ≥ 2`, given the log-concavity `JgLC`** (an unconditional family in the literature, CNV 1986;
  it does not bear on RH). -/
theorem turan_ge2 (hLC : JgLC) : ∀ n, 2 ≤ n → R.Le (jgam (n - 1) * jgam (n + 1)) (jgam n * jgam n) := by
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 + 1 := ⟨n - 2, by omega⟩
  exact jt_red p (jt_cnv hLC p)

end Cx

end TDLean.Constructive

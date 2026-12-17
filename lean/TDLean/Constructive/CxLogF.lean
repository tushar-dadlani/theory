/-
  TDLean.Constructive.CxLogF -- **W383: a logarithm of a function apart from `0`, along segments**.

  For `F` on the disk `DB c₀ m` with `‖F‖ ≥ 1/(K+1)` and `‖F(w) − F(w')‖ ≤ B‖w − w'‖` (bundled in `Cx.LogHyp`),
  cut the segment `c₀ → z` into `N + 1` steps `pᵢ` (`Cx.pS`, clamped at `z`). If `B·(4ρ/(N+1))·2(K+1) ≤ 1/2`
  each ratio `F(pᵢ₊₁)/F(pᵢ) = 1 + uᵢ` has `‖uᵢ‖ ≤ 1/2` (`Cx.uS_small`), so the principal logarithm applies, and
  * **`Cx.lgS z = Σᵢ log(1 + uᵢ)`** (`Cx.lgS`);
  * **`exp (lgS z) = F(z)/F(c₀)`** (`Cx.exp_lgS`), by telescoping.
  No integral is used: the logarithm is a finite sum of principal logarithms near `1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLog1p
import TDLean.Constructive.CxTaylorRep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lf_ratio (A B I : Cx) : Eqv (ofR (R.ofQ 1) + (A + -B) * I) (A * I + (ofR (R.ofQ 1) + -(B * I))) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (I).re, (I).im]
      (e1 := (.add (.const 1) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.const 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (B).re, (B).im, (I).re, (I).im]
      (e1 := (.add (.const 0) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.const 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      fun v => by qr2⟩

theorem lf_tel (P J Q I : Cx) : Eqv ((P * J) * (Q * I)) ((Q * J) * (P * I)) :=
  ⟨RE.eqv [(P).re, (P).im, (J).re, (J).im, (Q).re, (Q).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))))))
      fun v => by qr2,
   RE.eqv [(P).re, (P).im, (J).re, (J).im, (Q).re, (Q).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))))
      fun v => by qr2⟩

theorem lf_one (X : Cx) : Eqv (X * ofR (R.ofQ 1)) (X) :=
  ⟨RE.eqv [(X).re, (X).im]
      (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
      (e2 := (.var 1))
      fun v => by qr2⟩

theorem lf_pc (C T Z : Cx) : Eqv ((C + T * (Z + -C)) + -C) (T * (Z + -C)) :=
  ⟨RE.eqv [(C).re, (C).im, (T).re, (T).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 1))))))) (.neg (.var 0))))
      (e2 := (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 1)))))))
      fun v => by qr2,
   RE.eqv [(C).re, (C).im, (T).re, (T).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 1)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 0)))))) (.neg (.var 1))))
      (e2 := (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 1)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 0))))))
      fun v => by qr2⟩

theorem lf_ps (C T1 T0 Z : Cx) : Eqv ((C + T1 * (Z + -C)) + -(C + T0 * (Z + -C))) ((T1 + -T0) * (Z + -C)) :=
  ⟨RE.eqv [(C).re, (C).im, (T1).re, (T1).im, (Z).re, (Z).im, (T0).re, (T0).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 1))))))) (.neg (.add (.var 0) (.add (.mul (.var 6) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.var 7) (.add (.var 5) (.neg (.var 1))))))))))
      (e2 := (.add (.mul (.add (.var 2) (.neg (.var 6))) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.add (.var 3) (.neg (.var 7))) (.add (.var 5) (.neg (.var 1)))))))
      fun v => by qr2,
   RE.eqv [(C).re, (C).im, (T1).re, (T1).im, (Z).re, (Z).im, (T0).re, (T0).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 1)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 0)))))) (.neg (.add (.var 1) (.add (.mul (.var 6) (.add (.var 5) (.neg (.var 1)))) (.mul (.var 7) (.add (.var 4) (.neg (.var 0)))))))))
      (e2 := (.add (.mul (.add (.var 2) (.neg (.var 6))) (.add (.var 5) (.neg (.var 1)))) (.mul (.add (.var 3) (.neg (.var 7))) (.add (.var 4) (.neg (.var 0))))))
      fun v => by qr2⟩


/-! ### The hypotheses -/

/-- **The data of a logarithm**: `F` on the disk `DB c₀ m`, apart from `0` with rate `K`, `B`-Lipschitz, and a
  number of steps `N + 1` fine enough that each step changes `F` by at most half of `|F|`. -/
structure LogHyp where
  F : Cx → Cx
  c0 : Cx
  m : Nat
  K : Nat
  B : Nat
  N : Nat
  hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)
  low : ∀ w, DB c0 m w → R.Le (R.ofQ (invSucc K)) (norm (F w))
  lip : ∀ w w', DB c0 m w → DB c0 m w' → R.Le (norm (F w + -F w')) (R.ofQ (mq B) * norm (w + -w'))
  step : Q.Le (mq B * (invSucc N * (mq 4 * rho m)) * mq (2 * (K + 1))) (invSucc 1)

namespace LogHyp

variable (H : LogHyp)

/-! ### The partition of the segment -/

/-- The fraction `min(i, N+1)/(N+1)`. -/
abbrev tS (i : Nat) : Q := mq (min i (H.N + 1)) * invSucc H.N

/-- **The partition point** `pᵢ = c₀ + tᵢ(z − c₀)`. -/
def pS (z : Cx) (i : Nat) : Cx := H.c0 + ofR (R.ofQ (H.tS i)) * (z + -H.c0)

theorem tS_nonneg (i : Nat) : Q.Le 0 (H.tS i) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem tS_le_one (i : Nat) : Q.Le (H.tS i) 1 := by
  have h := Nat.min_le_right i (H.N + 1)
  unfold tS Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  have : ((min i (H.N + 1) : Nat) : Int) ≤ ((H.N + 1 : Nat) : Int) := Int.ofNat_le.2 h
  push_cast at this; omega

theorem tS_step (i : Nat) : Q.Le 0 (H.tS (i + 1) + -H.tS i) ∧ Q.Le (H.tS (i + 1) + -H.tS i) (invSucc H.N) := by
  unfold tS
  rcases Nat.lt_or_ge i (H.N + 1) with h | h
  · rw [Nat.min_eq_left (show i + 1 ≤ H.N + 1 by omega), Nat.min_eq_left (Nat.le_of_lt h)]
    constructor
    · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
      have h2 := Int.mul_nonneg (Int.natCast_nonneg H.N) (Int.natCast_nonneg H.N)
      iring_nf at h2 ⊢; omega
    · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
      have h2 := Int.mul_nonneg (Int.natCast_nonneg H.N) (Int.natCast_nonneg H.N)
      iring_nf at h2 ⊢; omega
  · rw [Nat.min_eq_right (show H.N + 1 ≤ i + 1 by omega), Nat.min_eq_right h]
    constructor
    · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
      have h2 := Int.mul_nonneg (Int.natCast_nonneg H.N) (Int.natCast_nonneg H.N)
      iring_nf at h2 ⊢; omega
    · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
      have h2 := Int.mul_nonneg (Int.natCast_nonneg H.N) (Int.natCast_nonneg H.N)
      iring_nf at h2 ⊢; omega

theorem ofR_sub (a b : Q) : Eqv (ofR (R.ofQ a) + -ofR (R.ofQ b)) (ofR (R.ofQ (a + -b))) :=
  ⟨RE.eqv [] (e1 := .add (.const a) (.neg (.const b))) (e2 := .const (a + -b)) fun _ => Q.eqv_refl _,
   RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩

theorem norm_tmul {t : Q} (h0 : Q.Le 0 t) (w : Cx) : R.Eqv (norm (ofR (R.ofQ t) * w)) (R.ofQ t * norm w) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le h0)) (R.eqv_refl _))

/-- The partition points stay in the disk. -/
theorem pS_D {z : Cx} (hz : DB H.c0 H.m z) (i : Nat) : DB H.c0 H.m (H.pS z i) := by
  show R.Le (norm (H.pS z i + -H.c0)) _
  refine R.le_of_eqv_of_le (norm_respects (lf_pc _ _ _)) (R.le_of_eqv_of_le (norm_tmul (H.tS_nonneg i) _) ?_)
  refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (H.tS_le_one i)) (norm_nonneg _)) (R.le_trans (R.le_of_eqv
    (RE.eqv [norm (z + -H.c0)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2)) hz)

/-- **One step**: `‖pᵢ₊₁ − pᵢ‖ ≤ 4ρ/(N+1)`. -/
theorem pS_step {z : Cx} (hz : DB H.c0 H.m z) (i : Nat) :
    R.Le (norm (H.pS z (i + 1) + -H.pS z i)) (R.ofQ (invSucc H.N * (mq 4 * rho H.m))) := by
  obtain ⟨s0, s1⟩ := H.tS_step i
  refine R.le_of_eqv_of_le (norm_respects (lf_ps _ _ _ _)) (R.le_of_eqv_of_le (norm_respects (mul_respects
    (ofR_sub _ _) (eqv_refl _))) (R.le_of_eqv_of_le (norm_tmul s0 _) ?_))
  exact R.le_trans (rmul_le2 (R.ofQ_le s1) hz (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _)) (R.le_of_eqv
    (RE.eqv [] (e1 := .mul (.const (invSucc H.N)) (.const (mq 4 * rho H.m)))
      (e2 := .const (invSucc H.N * (mq 4 * rho H.m))) fun _ => Q.eqv_refl _))

theorem pS_zero (z : Cx) : Eqv (H.pS z 0) H.c0 := by
  have e : Q.Eqv (H.tS 0) 0 := by
    unfold tS; rw [Nat.zero_min]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  show Eqv (H.c0 + ofR (R.ofQ (H.tS 0)) * (z + -H.c0)) H.c0
  exact ⟨RE.eqv [H.c0.re, z.re, H.c0.im, z.im] (e1 := .add (.var 0) (.add (.mul (.const (H.tS 0)) (.add (.var 1) (.neg (.var 0))))
      (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 2))))))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
          (Q.eqv_refl _))) ?_; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [H.c0.re, z.re, H.c0.im, z.im] (e1 := .add (.var 2) (.add (.mul (.const (H.tS 0)) (.add (.var 3) (.neg (.var 2))))
      (.mul (.const 0) (.add (.var 1) (.neg (.var 0)))))) (e2 := .var 2) fun v => by
        simp only [RE.ev]; refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
          (Q.eqv_refl _))) ?_; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem pS_end (z : Cx) : Eqv (H.pS z (H.N + 1)) z := by
  have e : Q.Eqv (H.tS (H.N + 1)) 1 := by
    unfold tS; rw [Nat.min_self]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  show Eqv (H.c0 + ofR (R.ofQ (H.tS (H.N + 1))) * (z + -H.c0)) z
  exact ⟨RE.eqv [H.c0.re, z.re, H.c0.im, z.im] (e1 := .add (.var 0) (.add (.mul (.const (H.tS (H.N + 1))) (.add (.var 1) (.neg (.var 0))))
      (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 2))))))) (e2 := .var 1) fun v => by
        simp only [RE.ev]; refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
          (Q.eqv_refl _))) ?_; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [H.c0.re, z.re, H.c0.im, z.im] (e1 := .add (.var 2) (.add (.mul (.const (H.tS (H.N + 1))) (.add (.var 3) (.neg (.var 2))))
      (.mul (.const 0) (.add (.var 1) (.neg (.var 0)))))) (e2 := .var 3) fun v => by
        simp only [RE.ev]; refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
          (Q.eqv_refl _))) ?_; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring⟩

/-! ### The ratios and their logarithms -/

/-- `F(w)` apart from `0`, as data. -/
def apF {w : Cx} (hw : DB H.c0 H.m w) : Apart0 (H.F w) := ⟨H.K, H.low w hw⟩

/-- `uᵢ = (F(pᵢ₊₁) − F(pᵢ))/F(pᵢ)`. -/
def uS {z : Cx} (hz : DB H.c0 H.m z) (i : Nat) : Cx :=
  (H.F (H.pS z (i + 1)) + -H.F (H.pS z i)) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i))

theorem uS_small {z : Cx} (hz : DB H.c0 H.m z) (i : Nat) : R.Le (norm (H.uS hz i)) (R.ofQ (invSucc 1)) := by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (H.lip _ _ (H.pS_D hz (i + 1)) (H.pS_D hz i))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (H.pS_step hz i))) (norm_inv_le _ _)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (ofInt_nonneg _)
      (invSucc_nonneg _))))) (norm_nonneg _)) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le H.step)))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq H.B)) (.const (invSucc H.N * (mq 4 * rho H.m)))) (.const (mq (2 * (H.K + 1)))))
    (e2 := .const (mq H.B * (invSucc H.N * (mq 4 * rho H.m)) * mq (2 * (H.K + 1)))) fun _ => Q.eqv_refl _

/-- **The logarithm along the segment**: `Σ_{i ≤ N} log(1 + uᵢ)`. -/
def lgS {z : Cx} (hz : DB H.c0 H.m z) : Cx :=
  esum (fun i => lgD 1 2 (ofR (R.ofQ 1) + H.uS hz i) (ld1p (H.uS_small hz i))) (H.N + 1)

theorem ratio_eq {z : Cx} (hz : DB H.c0 H.m z) (i : Nat) :
    Eqv (ofR (R.ofQ 1) + H.uS hz i) (H.F (H.pS z (i + 1)) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i))) := by
  have hm := mul_inv _ (H.apF (H.pS_D hz i))
  refine eqv_trans (lf_ratio _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans (add_respects (eqv_refl _)
    (neg_respects hm)) (sub_self_zero _))) (eqv_symm (cz_eqv _)))

/-- **Telescoping**: `exp(Σ_{i<n} log(1 + uᵢ)) = F(pₙ)/F(p₀)`. -/
theorem exp_esum_tel {z : Cx} (hz : DB H.c0 H.m z) : ∀ n,
    Eqv (exp (esum (fun i => lgD 1 2 (ofR (R.ofQ 1) + H.uS hz i) (ld1p (H.uS_small hz i))) n))
      (H.F (H.pS z n) * inv (H.F (H.pS z 0)) (H.apF (H.pS_D hz 0)))
  | 0 => eqv_trans exp_zero (eqv_symm (mul_inv _ _))
  | n + 1 => by
    refine eqv_trans (exp_add _ _) (eqv_trans (mul_respects (exp_esum_tel hz n) (eqv_trans (Cx.exp_log _ _)
      (H.ratio_eq hz n))) (eqv_trans (lf_tel _ _ _ _) (eqv_trans (mul_respects (eqv_refl _)
        (mul_inv _ _)) (lf_one _))))

theorem inv_F_resp {a b : Cx} (ha : DB H.c0 H.m a) (hb : DB H.c0 H.m b) (h : Eqv a b) :
    Eqv (inv (H.F a) (H.apF ha)) (inv (H.F b) (H.apF hb)) :=
  inv_resp (H.hFe h) _ _

/-- **`exp (lgS z) = F(z)/F(c₀)`.** -/
theorem exp_lgS {z : Cx} (hz : DB H.c0 H.m z) (hc : DB H.c0 H.m H.c0) :
    Eqv (exp (H.lgS hz)) (H.F z * inv (H.F H.c0) (H.apF hc)) :=
  eqv_trans (H.exp_esum_tel hz (H.N + 1)) (mul_respects (H.hFe (H.pS_end z))
    (H.inv_F_resp _ _ (H.pS_zero z)))

end LogHyp

end Cx

end TDLean.Constructive

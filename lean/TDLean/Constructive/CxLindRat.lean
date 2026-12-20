/-
  TDLean.Constructive.CxLindRat -- **W425: Lindelöf at rational heights**.

  Under a uniformly zero-free half-plane `Re s > 1/2`: for every `m` there is `K` with
  **`|ζ(1/2 + iy₀)| ≤ K (Sy+1)^{1/(m+1)}`** for every rational `y₀ ≥ 8`, `|y₀| ≤ Sy` (`Cx.lind_rat`): the rectangle
  bound `Cx.lind_zeta` with `λ = 6 log(A+1)`, `n = 2m+1`, `δ = (1673/256)/(M+1)`, `M = 336c(m+1) + 48`,
  using `V ≤ 8(Sy+1)^{1/(n+1)}` (`Cx.vroot8`) and `log A ≤ c(2 log(Sy+1) + 10) + 1` (`Cx.lnat_Az`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLindZeta
import TDLean.Constructive.CxMuPS

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem vroot8 {V N e : Nat} (hV : 1 ≤ V) (h : V ^ (e + 1) ≤ 8 * (N + 1)) :
    R.Le (R.ofQ (mq V)) (R.ofQ 8 * R.exp (R.ofQ (invSucc e) * R.lnat N)) := by
  obtain ⟨k, rfl⟩ : ∃ k, V = k + 1 := ⟨V - 1, by omega⟩
  have h1 : R.Le (R.exp (R.ofQ (mq (e + 1)) * R.lnat k)) (R.exp (R.lnat 7 + R.lnat N)) := by
    refine R.le_of_eqv_of_le (R.exp_mul_lnat k (e + 1)) (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h)))
      (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_respects (lnat_add 7 N)) (R.eqv_trans (R.exp_lnat _)
        (R.ofQ_eqv (by
          have e : (7 + 1) * (N + 1) - 1 + 1 = 8 * (N + 1) := by omega
          rw [e]; exact Q.eqv_refl _)))))))
  have h2 := R.le_of_exp_le h1
  have h3 : R.Le (R.lnat k) (R.ofQ (invSucc e) * (R.lnat 7 + R.lnat N)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.lnat k] (e1 := .var 0)
      (e2 := .mul (.const (invSucc e)) (.mul (.const (mq (e + 1))) (.var 0))) fun v => by qrp))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) h2)
  have h4 : R.Le (R.exp (R.ofQ (invSucc e) * R.lnat 7)) (R.ofQ 8) :=
    R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one e)) (R.lnat_nonneg 7))
      (R.le_of_eqv (RE.eqv [R.lnat 7] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))))
      (R.le_of_eqv (R.eqv_trans (R.exp_lnat 7) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide))))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_lnat k))) (R.le_trans (R.exp_mono h3) ?_)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 7, R.lnat N]
    (e1 := .mul (.const (invSucc e)) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.const (invSucc e)) (.var 0)) (.mul (.const (invSucc e)) (.var 1))) fun v => by qr2))
    (R.exp_add _ _))) (R.mul_le_mul_nonneg h4 (R.exp_nonneg _))

theorem v_pow8 (Sy n : Nat) : (2 ^ (Nat.log2 (Sy + 1 + 7) / (n + 1))) ^ (n + 1) ≤ 8 * (Sy + 1) := by
  rw [← Nat.pow_mul]
  refine Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
    (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))

/-- The slope `c` of `log A(Sy)` at `j = 3`. -/
def c3 : Nat := 2 * ((Cbd 1 + 2) + 3 + 5) * (3 + 2) + 20

theorem Az3_bits (T L : Nat) (hL : T + 6 ≤ 2 ^ L) : Az 3 (T + 1) ≤ 2 ^ (c3 * (L + 1)) :=
  Az_bits 3 T L hL

/-- **`log A ≤ c(2 log(Sy+1) + 10) + 1`.** -/
theorem lnat_Az (Sy : Nat) (h1 : 1 ≤ Sy) :
    R.Le (R.lnat (Az 3 Sy)) (R.ofQ (mq c3) * (R.ofQ (mq 2) * R.lnat Sy + R.ofQ (mq 10)) + R.ofQ 1) := by
  obtain ⟨T, rfl⟩ : ∃ T, Sy = T + 1 := ⟨Sy - 1, by omega⟩
  have hL : T + 6 ≤ 2 ^ (Nat.log2 (T + 6) + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hA := Az3_bits T _ hL
  generalize c3 = c at hA ⊢
  generalize Az 3 (T + 1) = A at hA ⊢
  have l1 : R.Le (R.lnat A) (R.ofQ (mq (c * (Nat.log2 (T + 6) + 1 + 1) + 1))) :=
    lnat_le_pow2 (by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := c * (Nat.log2 (T + 6) + 1 + 1)); omega)
  -- `log₂(T+6) ≤ 2 log(T+5)` and `log(T+5) ≤ log 4 + log(T+1)`
  have b := bits_le_log (T + 5)
  have l2 : R.Le (R.lnat (T + 5)) (R.lnat 4 + R.lnat (T + 1)) :=
    R.le_trans (R.lnat_le (show T + 5 ≤ (4 + 1) * (T + 1 + 1) - 1 by omega)) (R.le_of_eqv (R.eqv_symm (lnat_add 4 (T + 1))))
  have l3 := R.lnat_le_nat 4
  have hb : R.Le (R.ofQ (mq (Nat.log2 (T + 6) + 1 + 1))) (R.ofQ (mq 2) * R.lnat (T + 1) + R.ofQ (mq 10)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Nat.log2 (T + 6) + 1 + 1)))
      (e2 := .add (.const (mq (Nat.log2 (T + 5 + 1)))) (.const 2)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring)) ?_
    refine R.le_trans (R.add_le_add (R.le_trans b (R.mul_le_mul_left' (R.ofQ_le (by decide))
      (R.le_trans l2 (R.add_le_add l3 (R.le_refl _))))) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.lnat (T + 1)] (e1 := .add (.mul (.const 2) (.add (.const (mq 4)) (.var 0))) (.const 2))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.const (mq 10))) fun v => by qrp
  refine R.le_trans l1 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (c * (Nat.log2 (T + 6) + 1 + 1) + 1)))
    (e2 := .add (.mul (.const (mq c)) (.const (mq (Nat.log2 (T + 6) + 1 + 1)))) (.const 1)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
    (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb) (R.le_refl _)))

theorem qδ14 (M : Nat) (hM : 6 ≤ M) : Q.Le (δM M * δM M + δM M) (mq 14 * invSucc M) := by
  have h1 : Q.Le (δM M) 1 := by
    unfold δM Q.Le invSucc; simp only [mul_num, mul_den, show q1673.num = 1673 from rfl, show q1673.den = 256 from rfl,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; omega
  have h2 : Q.Le (δM M * δM M) (δM M) :=
    Q.le_trans (Q.mul_le_mul_left' (δM_nonneg M) h1) (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      iring))
  refine Q.le_trans (Q.add_le_add h2 (Q.le_refl _)) ?_
  unfold δM Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, show q1673.num = 1673 from rfl,
    show q1673.den = 256 from rfl]
  show (((1673 * 1 * (256 * (M + 1)) + 1673 * 1 * (256 * (M + 1))) * (1 * (M + 1)) : Nat) : Int) ≤
    ((14 * 1 * (256 * (M + 1) * (256 * (M + 1))) : Nat) : Int)
  refine Int.ofNat_le.mpr ?_
  have e1 : (1673 * 1 * (256 * (M + 1)) + 1673 * 1 * (256 * (M + 1))) * (1 * (M + 1)) =
      3346 * (256 * (M + 1) * (M + 1)) := by iring
  have e2 : 14 * 1 * (256 * (M + 1) * (256 * (M + 1))) = 3584 * (256 * (M + 1) * (M + 1)) := by iring
  calc _ = 3346 * (256 * (M + 1) * (M + 1)) := e1
    _ ≤ 3584 * (256 * (M + 1) * (M + 1)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := e2.symm

theorem qlam12 {m M c : Nat} (hM : 336 * c * (m + 1) ≤ M) :
    Q.Le (mq 12 * (mq 14 * invSucc M) * mq c) (invSucc (2 * m + 1)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  show ((12 * (14 * 1) * c * (2 * m + 1 + 1) : Nat) : Int) ≤ ((1 * (1 * (1 * (M + 1)) * 1) : Nat) : Int)
  refine Int.ofNat_le.mpr ?_
  have e : 12 * (14 * 1) * c * (2 * m + 1 + 1) = 336 * c * (m + 1) := by iring
  rw [e]; generalize 336 * c * (m + 1) = X at hM ⊢; omega

theorem qlam6 {M : Nat} (hM : 84 ≤ M) : Q.Le (mq 6 * (mq 14 * invSucc M)) 1 := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem lwidth_le (δ : Q) (h0 : Q.Le 0 δ) (h4 : Q.Le δ (invSucc 3)) :
    Q.Le (Q.abs ((invSucc 1 + δ) - invSucc 3)) 1 := by
  have e : Q.Eqv ((invSucc 1 + δ) - invSucc 3) (invSucc 3 + δ) := by
    unfold Q.Eqv invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring
  refine Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_respects e) (Q.abs_of_nonneg (Q.add_nonneg (invSucc_nonneg 3) h0))))
    (Q.le_trans (Q.add_le_add (Q.le_refl _) h4) (by decide))

theorem lheight_le (y0 : Q) : Q.Le (Q.abs ((y0 + 1) - (y0 + -1))) 2 := by
  have e : Q.Eqv ((y0 + 1) - (y0 + -1)) 2 := by
    unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_of_eqv (Q.eqv_trans (Q.abs_respects e) (by decide))

theorem q_mqA_inv (A : Nat) : Q.Le (mq A * invSucc A) 1 := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem q_two_inv : Q.Eqv (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))) 2 := by
  unfold Q.Eqv Q.inv mq ofInt; simp only [mul_num, mul_den]; decide

/-- `(a + b)·c·w ≤ (A + 4)·c·3 · E` from `a ≤ A E`, `b ≤ 4`, `w ≤ 3`, `E ≥ 1`. -/
theorem comb_lind {a b c w A E : R} (ha : R.Le a (A * E)) (hb : R.Le b (R.ofQ 4)) (hw : R.Le w (R.ofQ 3))
    (hA : R.Le (R.ofQ 0) A) (hE : R.Le (R.ofQ 1) E) (hc : R.Le (R.ofQ 0) c) (hw0 : R.Le (R.ofQ 0) w) :
    R.Le ((a + b) * c * w) (((A + R.ofQ 4) * c * R.ofQ 3) * E) := by
  have hE0 : R.Le (R.ofQ 0) E := R.le_trans (R.ofQ_le (by decide)) hE
  have hb' : R.Le b (R.ofQ 4 * E) := R.le_trans hb (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 4)
    (e2 := .mul (.const 4) (.const 1)) fun _ => by qr2)) (R.mul_le_mul_left' (R.ofQ_le (by decide)) hE))
  have h1 : R.Le (a + b) ((A + R.ofQ 4) * E) := R.le_trans (R.add_le_add ha hb') (R.le_of_eqv (RE.eqv [A, E]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const 4) (.var 1))) (e2 := .mul (.add (.var 0) (.const 4)) (.var 1))
    fun v => by qr2))
  have hP : R.Le (R.ofQ 0) ((A + R.ofQ 4) * E * c) :=
    R.mul_nonneg (R.mul_nonneg (R.add_nonneg' hA (R.ofQ_le (by decide))) hE0) hc
  refine R.le_trans (rmul_le2 (R.mul_le_mul_nonneg h1 hc) hw hP hw0) (R.le_of_eqv ?_)
  exact RE.eqv [A, E, c] (e1 := .mul (.mul (.mul (.add (.var 0) (.const 4)) (.var 1)) (.var 2)) (.const 3))
    (e2 := .mul (.mul (.mul (.add (.var 0) (.const 4)) (.var 2)) (.const 3)) (.var 1)) fun v => by qr2

/-- **Lindelöf at rational heights**, under a uniformly zero-free half-plane `Re s > 1/2`:
`|ζ(1/2 + iy₀)| ≤ K (Sy+1)^{1/(m+1)}` for rational `y₀ ≥ 8`, `|y₀| ≤ Sy`. -/
theorem lind_rat (hz : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1))) (m : Nat) :
    ∃ K : Nat, ∀ (Sy : Nat) (y0 : Q) (hy : Q.Le (Q.abs y0) (mq Sy)) (_ : Q.Le 8 y0),
      R.Le (norm (Hz hy (ctr (invSucc 1) y0))) (R.ofQ (mq K) * R.exp (R.ofQ (invSucc m) * R.lnat Sy)) := by
  obtain ⟨C, hC⟩ := lind_zeta hz (2 * m + 1) (336 * c3 * (m + 1) + 84) (by omega)
  have hMc : 336 * c3 * (m + 1) ≤ 336 * c3 * (m + 1) + 84 := Nat.le_add_right _ _
  have hM84 : 84 ≤ 336 * c3 * (m + 1) + 84 := Nat.le_add_left _ _
  generalize 336 * c3 * (m + 1) + 84 = M at hC hMc hM84
  refine ⟨((32 * (C * E1 ^ (10 * c3 + 1)) + 4) * (2 * (M + 1))) * 3, fun Sy y0 hy hy8 => ?_⟩
  have hS1 : 1 ≤ Sy := by
    have h := Q.le_trans hy8 (Q.le_trans (Q.le_abs_self y0) hy)
    unfold Q.Le mq ofInt at h; simp only [show (8 : Q).num = 8 from rfl, show (8 : Q).den = 1 from rfl] at h
    push_cast at h; omega
  have hl : R.Le (R.ofQ 0) (R.ofQ (mq 6) * R.lnat (Az 3 Sy)) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.lnat_nonneg _)
  have b := hC Sy y0 hy hy8 (R.ofQ (mq 6) * R.lnat (Az 3 Sy)) hl
  refine R.le_trans b ?_
  have hV := vroot8 (V := 2 ^ (Nat.log2 (Sy + 1 + 7) / (2 * m + 1 + 1))) Nat.one_le_two_pow (v_pow8 Sy (2 * m + 1))
  have hAz := lnat_Az Sy hS1
  generalize c3 = c at hAz hMc ⊢
  have hℓ0 := R.lnat_nonneg Sy
  have hLA0 := R.lnat_nonneg (Az 3 Sy)
  -- the exponent of the right side
  have hX : R.Le ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (δM M * δM M + δM M))
      (R.ofQ (invSucc (2 * m + 1)) * R.lnat Sy + R.ofQ (mq (10 * c + 1))) := by
    have s1 : R.Le ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (δM M * δM M + δM M))
        ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (mq 14 * invSucc M)) :=
      R.mul_le_mul_left' hl (R.ofQ_le (qδ14 M (by omega)))
    have s2 : R.Eqv ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (mq 14 * invSucc M))
        (R.ofQ (mq 6 * (mq 14 * invSucc M)) * R.lnat (Az 3 Sy)) :=
      RE.eqv [R.lnat (Az 3 Sy)] (e1 := .mul (.mul (.const (mq 6)) (.var 0)) (.const (mq 14 * invSucc M)))
        (e2 := .mul (.const (mq 6 * (mq 14 * invSucc M))) (.var 0)) fun v => by qr2
    have s3 : R.Le (R.ofQ (mq 6 * (mq 14 * invSucc M)) * R.lnat (Az 3 Sy))
        (R.ofQ (mq 6 * (mq 14 * invSucc M)) * (R.ofQ (mq c) * (R.ofQ (mq 2) * R.lnat Sy + R.ofQ (mq 10)) + R.ofQ 1)) :=
      R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _)
        (invSucc_nonneg _)))) hAz
    have s4 : R.Eqv (R.ofQ (mq 6 * (mq 14 * invSucc M)) * (R.ofQ (mq c) * (R.ofQ (mq 2) * R.lnat Sy + R.ofQ (mq 10)) +
        R.ofQ 1)) (R.ofQ (mq 12 * (mq 14 * invSucc M) * mq c) * R.lnat Sy +
          R.ofQ (mq 6 * (mq 14 * invSucc M)) * R.ofQ (mq (10 * c + 1))) :=
      RE.eqv [R.lnat Sy]
        (e1 := .mul (.const (mq 6 * (mq 14 * invSucc M))) (.add (.mul (.const (mq c)) (.add (.mul (.const (mq 2)) (.var 0))
          (.const (mq 10)))) (.const 1)))
        (e2 := .add (.mul (.const (mq 12 * (mq 14 * invSucc M) * mq c)) (.var 0))
          (.mul (.const (mq 6 * (mq 14 * invSucc M))) (.const (mq (10 * c + 1))))) fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring
    have s5 : R.Le (R.ofQ (mq 6 * (mq 14 * invSucc M)) * R.ofQ (mq (10 * c + 1))) (R.ofQ (mq (10 * c + 1))) :=
      R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (qlam6 hM84)) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv
        (RE.eqv [] (e1 := .mul (.const 1) (.const (mq (10 * c + 1)))) (e2 := .const (mq (10 * c + 1))) fun _ => by qr2))
    exact R.le_trans s1 (R.le_trans (R.le_of_eqv s2) (R.le_trans s3 (R.le_trans (R.le_of_eqv s4)
      (R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le (qlam12 hMc)) hℓ0) s5))))
  have hEX : R.Le (R.exp ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (δM M * δM M + δM M)))
      (R.exp (R.ofQ (invSucc (2 * m + 1)) * R.lnat Sy) * R.ofQ (mq (E1 ^ (10 * c + 1)))) :=
    R.le_trans (R.exp_mono hX) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_left' (R.exp_nonneg _)
      (R.le_trans (exp_le_E1 _) (R.le_of_eqv (pw_mq _ _)))))
  -- the left side term
  have hPt : R.Le ((R.ofQ (mq (Az 3 Sy)) * R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)))) *
      (R.ofQ (mq 2) * R.exp ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (-q316)))) (R.ofQ 4) := by
    have he : R.Le (R.exp ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (-q316))) (R.ofQ (invSucc (Az 3 Sy))) := by
      refine R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_neg_lnat _))
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat (Az 3 Sy)] (e1 := .mul (.mul (.const (mq 6)) (.var 0)) (.const (-q316)))
        (e2 := .add (.neg (.var 0)) (.neg (.mul (.const (invSucc 7)) (.var 0)))) fun v => by
          simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show q316.num = 3 from rfl,
            show q316.den = 16 from rfl]; push_cast; iring)) ?_
      refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 7)) hLA0)))
        (R.le_of_eqv (RE.eqv [R.lnat (Az 3 Sy)] (e1 := .add (.neg (.var 0)) (.neg (.const 0))) (e2 := .neg (.var 0))
          fun v => by qr2))
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (by decide)))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) he)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (Az 3 Sy)))
      (.const (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))))) (.mul (.const (mq 2)) (.const (invSucc (Az 3 Sy)))))
      (e2 := .const (mq (Az 3 Sy) * invSucc (Az 3 Sy) * (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)) * mq 2)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring)) (R.ofQ_le ?_)
    refine Q.le_trans (q_mul_le_r (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (by decide)) (ofInt_nonneg _))
      (q_mqA_inv _)) ?_
    unfold Q.Le Q.inv mq ofInt; simp only [mul_num, mul_den]; decide
  -- the right side term
  have hEε0 := R.exp_nonneg (R.ofQ (invSucc (2 * m + 1)) * R.lnat Sy)
  have hQt : R.Le (R.ofQ (mq (2 * (C * 2 ^ (Nat.log2 (Sy + 1 + 7) / (2 * m + 1 + 1))))) *
      (R.ofQ (mq 2) * R.exp ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (δM M * δM M + δM M))))
      (R.ofQ (mq (32 * (C * E1 ^ (10 * c + 1)))) * R.exp (R.ofQ (invSucc m) * R.lnat Sy)) := by
    generalize hV' : 2 ^ (Nat.log2 (Sy + 1 + 7) / (2 * m + 1 + 1)) = V at hV
    have e1 : R.Eqv (R.ofQ (mq (2 * (C * V)))) (R.ofQ (mq (2 * C)) * R.ofQ (mq V)) :=
      RE.eqv [] (e1 := .const (mq (2 * (C * V)))) (e2 := .mul (.const (mq (2 * C))) (.const (mq V))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
    have hEE : R.Eqv (R.exp (R.ofQ (invSucc (2 * m + 1)) * R.lnat Sy) * R.exp (R.ofQ (invSucc (2 * m + 1)) * R.lnat Sy))
        (R.exp (R.ofQ (invSucc m) * R.lnat Sy)) :=
      R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [R.lnat Sy]
        (e1 := .add (.mul (.const (invSucc (2 * m + 1))) (.var 0)) (.mul (.const (invSucc (2 * m + 1))) (.var 0)))
        (e2 := .mul (.const (invSucc m)) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv invSucc
          simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
    generalize R.exp (R.ofQ (invSucc (2 * m + 1)) * R.lnat Sy) = Eε at hV hEX hEε0 hEE
    have hEx0 := R.exp_nonneg ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (δM M * δM M + δM M))
    generalize R.exp ((R.ofQ (mq 6) * R.lnat (Az 3 Sy)) * R.ofQ (δM M * δM M + δM M)) = Ex at hEX hEx0
    refine R.le_trans (R.le_of_eqv (R.mul_respects e1 (R.eqv_refl _))) (R.le_trans (rmul_le2
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hV) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hEX)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (by decide)) hEε0))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hEx0)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [Eε] (e1 := .mul (.mul (.const (mq (2 * C))) (.mul (.const 8) (.var 0)))
      (.mul (.const (mq 2)) (.mul (.var 0) (.const (mq (E1 ^ (10 * c + 1)))))))
      (e2 := .mul (.const (mq (32 * (C * E1 ^ (10 * c + 1))))) (.mul (.var 0) (.var 0))) fun v => by
        simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, show (8 : Q).num = 8 from rfl, show (8 : Q).den = 1 from rfl]; push_cast; iring))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv hEE))
  -- the width
  have hW : R.Le (R.ofQ (Q.abs ((lRct y0 (δM M) (δM_nonneg M)).x2 - (lRct y0 (δM M) (δM_nonneg M)).x1)) +
      R.ofQ (Q.abs ((lRct y0 (δM M) (δM_nonneg M)).y2 - (lRct y0 (δM M) (δM_nonneg M)).y1))) (R.ofQ 3) :=
    R.le_trans (R.add_le_add (R.ofQ_le (lwidth_le _ (δM_nonneg M) (δM_le M (by omega))))
      (R.ofQ_le (lheight_le y0))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 2)) (e2 := .const 3)
        fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
  have hE1' := exp_ge_one (R.mul_nonneg (R.ofQ_le (invSucc_nonneg m)) hℓ0)
  refine R.le_trans (comb_lind hQt hPt hW (R.ofQ_le (ofInt_nonneg _)) hE1' (R.ofQ_le (ofInt_nonneg _))
    (R.add_nonneg' (R.ofQ_le (Q.abs_nonneg _)) (R.ofQ_le (Q.abs_nonneg _)))) (R.le_of_eqv ?_)
  refine R.mul_respects ?_ (R.eqv_refl _)
  exact RE.eqv [] (e1 := .mul (.mul (.add (.const (mq (32 * (C * E1 ^ (10 * c + 1))))) (.const 4))
      (.const (mq (2 * (M + 1))))) (.const 3))
    (e2 := .const (mq (((32 * (C * E1 ^ (10 * c + 1))) + 4) * (2 * (M + 1)) * 3))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl,
        show (3 : Q).den = 1 from rfl]; push_cast; iring

end Cx

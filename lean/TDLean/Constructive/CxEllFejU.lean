/-
  TDLean.Constructive.CxEllFejU -- **Fejér uniqueness at `0`** (route C, C3-4, first piece).

  Let `H` be uniformly continuous and bounded on `[−1, 1]` with `H(1) = H(0)`. If every
  Fourier coefficient vanishes, `∫₀¹ H(u) e(ju) e(−lu) du = 0` for all `j, l`, then
  `∫₀¹ H K_M = 0` for every Fejér kernel (`Cx.int_HK_zero`), and Fejér's estimate
  (`Cx.fejer`) gives **`H(0) = 0`** (`Cx.fejer_unique`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPoisson2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem esum_zeroE : ∀ M, Eqv (esum (fun _ => ofR (R.ofQ 0)) M) (ofR (R.ofQ 0))
  | 0 => eqv_refl _
  | M + 1 => eqv_trans (add_respects (esum_zeroE M) (eqv_refl _)) (zero_add' _)

section
variable {H : R → Cx} {ωH : Nat → Nat} (hH : UC01 H ωH) {B : Nat}
  (hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (H t)) (R.ofQ (mq B)))

include hH hB in
theorem hphi_uc (j l : Nat) : UC01 (fun u => H u * phiJL j l u) (fun k =>
    ωH ((2 * 2) * (2 * k + 1 + 1)) + (eeSω (j + l) 0 + (16 * (j + l) + 1) *
      (B * (2 * k + 1 + 1) + 1))) := by
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (phiJL j l t)) (R.ofQ (mq (2 * 2))) :=
    fun t _ => phiJL_bd j l t
  have h := uc_mul hH (fefc_uc j l) hB b2
  exact h

variable (hc : ∀ j l {ω : Nat → Nat} (h : UC01 (fun u => H u * phiJL j l u) ω),
  Eqv (int01 _ h) (ofR (R.ofQ 0)))

include hH hB hc in
/-- **`∫₀¹ H K_M = 0`** when all Fourier coefficients of `H` vanish. -/
theorem int_HK_zero (M : Nat) {ω : Nat → Nat} (hG : UC01 (fun u => H u * (FS M u * FSc M u)) ω) :
    Eqv (int01 _ hG) (ofR (R.ofQ 0)) := by
  have hin : ∀ j, UC01 (fun u => esum (fun l => H u * phiJL j l u) M) _ := fun j =>
    uc_esum (f := fun l u => H u * phiJL j l u) (fun l => hphi_uc hH hB j l) M
  have hout := uc_esum (f := fun j u => esum (fun l => H u * phiJL j l u) M) hin M
  have e1 := int01_congr hG hout fun u => eqv_trans (mul_respects (eqv_refl _)
    (esum_mul_esum (fun j => fe j u) (fun l => fc l u) M M)) (eqv_trans (mul_esum' _ _ M)
      (esum_respects' fun j _ => mul_esum' _ _ M))
  have e2 := int01_esum (f := fun j u => esum (fun l => H u * phiJL j l u) M) hin M
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (esum_respects' fun j _ => ?_) (esum_zeroE M)))
  exact eqv_trans (int01_esum (f := fun l u => H u * phiJL j l u)
    (fun l => hphi_uc hH hB j l) M) (eqv_trans (esum_respects' fun l _ => hc j l _)
      (esum_zeroE M))

variable (hper : Eqv (H (R.ofQ 1)) (H (R.ofQ 0)))

include hH hB hc hper in
/-- **Fejér uniqueness**: a continuous `1`-periodic `H` whose Fourier coefficients all vanish
  has `H(0) = 0`. -/
theorem fejer_unique : Eqv (H (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 3) fun k => ?_)
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (add_zero' _))) ?_
  generalize hCf : fejC B (ωH k + 1) = Cf
  have b2 : ∀ (M : Nat) t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (FS M t * FSc M t)) (R.ofQ (mq (M * 2 * (M * 2)))) :=
    fun M t _ => bd_mul (FS_bd M t) (FSc_bd M t)
  have main : ∀ M, R.Le (R.ofQ (mq M) * norm (H (R.ofQ 0)))
      (R.ofQ (mq 2) * (R.ofQ (invSucc k) * R.ofQ (mq M) + R.ofQ (mq Cf))) := by
    intro M
    have hG := uc_mul hH (FK_uc M) hB (b2 M)
    have fj := fejer hH hB hper k M hG
    rw [hCf] at fj
    have z := int_HK_zero hH hB hc M hG
    refine R.le_of_eqv_of_le ?_ fj
    refine R.eqv_trans (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects
      (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _)))) ?_
    exact R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects (eqv_trans (eqv_symm (zero_add' _))
      (add_respects (eqv_symm z) (eqv_refl _))))
  have hz := main ((2 * Cf + 1) * (k + 1))
  generalize norm (H (R.ofQ 0)) = x at hz ⊢
  have qf : Q.Le (mq (2 * Cf)) (mq ((2 * Cf + 1) * (k + 1)) * invSucc k) := by
    refine Q.le_trans (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  have hpos : 1 ≤ (2 * Cf + 1) * (k + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (by omega) (by omega))
  generalize (2 * Cf + 1) * (k + 1) = M at hz qf hpos
  have hzM : R.Le (R.ofQ (mq M) * x) (R.ofQ (mq M) * R.ofQ (ofInt ((3 : Nat) : Int) * invSucc k)) := by
    refine R.le_trans hz ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 2)) (.add (.mul (.const (invSucc k)) (.const (mq M))) (.const (mq Cf))))
      (e2 := .add (.mul (.const (mq 2)) (.mul (.const (invSucc k)) (.const (mq M))))
        (.const (mq (2 * Cf)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
          first | iring | (push_cast; iring))) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le qf)) (R.le_of_eqv
            (RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.mul (.const (invSucc k)) (.const (mq M))))
              (.const (mq M * invSucc k)))
              (e2 := .mul (.const (mq M)) (.const (ofInt ((3 : Nat) : Int) * invSucc k)))
              fun v => by
                simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
                simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring))))
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have e1 : Q.Eqv (invSucc M' * mq (M' + 1)) 1 := by
    unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have cancel : ∀ X : R, R.Eqv (R.ofQ (invSucc M') * (R.ofQ (mq (M' + 1)) * X)) X := fun X =>
    R.eqv_trans (RE.eqv [X] (e1 := .mul (.const (invSucc M')) (.mul (.const (mq (M' + 1))) (.var 0)))
      (e2 := .mul (.const (invSucc M' * mq (M' + 1))) (.var 0)) fun v => by qring)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv e1) (R.eqv_refl X)) (RE.eqv [X]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (cancel _))) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (invSucc_nonneg _)) hzM) (R.le_trans (R.le_of_eqv (cancel _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .const (ofInt ((3 : Nat) : Int) * invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((3 : Nat) : Int) * invSucc k))) fun v => by qr2

end

end Cx

end TDLean.Constructive
